/-
A knot with regular vertical projection is cut into arcs that are graphs over the plane, each
passing over or under all the arcs that it crosses.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.UnlinkData
import Canon.Lemmas.Knot.BridgeSystem
import Canon.Lemmas.Knot.Perturbation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Infsep

/-!
# Arc decompositions of knots with regular projection

Let `L` be a knot in `ℝ³` whose vertical projection is a plane diagram.  The tangent direction of
the projection varies uniformly continuously and the crossing parameters are separated, so that
for `N` large the `N` arcs of the knot between consecutive parameters `θ + 2πk/N` project onto
arcs of the plane that are graphs in rotated coordinates, and each of them passes through at most
one crossing; for a suitable `θ` no cut parameter is a crossing parameter.  Each arc then passes
over all the arcs that it crosses, or under all of them.  This is the decomposition
`Knot.IsArcDecomposition` from which a bridge presentation of the knot is built.

## Main results

* `StrictMonoOn.exists_continuous_comp_eq`: a continuous function on a compact interval is a
  continuous function of any strictly increasing continuous parameter of the interval.
* `Diagram.PlaneDiagram.exists_pos_forall_inner_deriv_pos`: tangent vectors of a plane diagram at
  nearby parameters make an acute angle, uniformly.
* `Diagram.PlaneDiagram.exists_planeArc`: a short arc of a plane diagram is a graph in rotated
  coordinates.
* `Diagram.PlaneDiagram.exists_pos_le_abs_sub_crossingParam`: the crossing parameters of a
  component of a plane diagram are separated.
* `Diagram.PlaneDiagram.exists_arc_cuts`: a component of a plane diagram is cut into arcs that
  are graphs, with at most one crossing on each.
* `Knot.Link.exists_isArcDecomposition_of_regular`: a knot with regular vertical projection has
  an arc decomposition.
-/

open Set

open scoped ContDiff Manifold

/-- A continuous function on a compact interval factors continuously through a strictly
increasing continuous parameter of the interval. -/
theorem StrictMonoOn.exists_continuous_comp_eq {a b : ℝ} (hab : a ≤ b) {ξ η : ℝ → ℝ}
    (hmono : StrictMonoOn ξ (Icc a b)) (hξ : ContinuousOn ξ (Icc a b))
    (hη : ContinuousOn η (Icc a b)) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∀ t ∈ Icc a b, f (ξ t) = η t := by
  have hle : ξ a ≤ ξ b := hmono.monotoneOn (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  let φ : Icc a b → Icc (ξ a) (ξ b) := fun t =>
    ⟨ξ t, hmono.monotoneOn (left_mem_Icc.2 hab) t.2 t.2.1,
      hmono.monotoneOn t.2 (right_mem_Icc.2 hab) t.2.2⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro t t' h
      exact Subtype.ext (hmono.injOn t.2 t'.2 (congrArg Subtype.val h))
    · intro y
      obtain ⟨t, ht, hty⟩ := intermediate_value_Icc hab hξ y.2
      exact ⟨⟨t, ht⟩, Subtype.ext hty⟩
  have hφc : Continuous φ :=
    (continuousOn_iff_continuous_domRestrict.1 hξ).subtype_mk _
  let e : Icc a b ≃ₜ Icc (ξ a) (ξ b) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ) hφc
  refine ⟨fun x => (Icc a b).domRestrict η (e.symm (projIcc (ξ a) (ξ b) hle x)),
    (continuousOn_iff_continuous_domRestrict.1 hη).comp
      (e.symm.continuous.comp continuous_projIcc), fun t ht => ?_⟩
  have h1 : projIcc (ξ a) (ξ b) hle (ξ t) = e ⟨t, ht⟩ :=
    projIcc_of_mem hle (φ ⟨t, ht⟩).2
  show (Icc a b).domRestrict η (e.symm (projIcc (ξ a) (ξ b) hle (ξ t))) = η t
  rw [h1, e.symm_apply_apply]
  rfl

/-- The points of a finite subset of a metric space are separated by a positive distance. -/
theorem Set.Finite.exists_pos_le_dist {α : Type*} [MetricSpace α] {s : Set α} (hs : s.Finite) :
    ∃ g > 0, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → g ≤ dist x y := by
  by_cases hn : s.Nontrivial
  · exact ⟨s.infsep, hs.infsep_pos_iff_nontrivial.2 hn,
      fun x hx y hy hxy => Set.infsep_le_dist_of_mem hx hy hxy⟩
  · exact ⟨1, one_pos, fun x hx y hy hxy =>
      absurd (Set.not_nontrivial_iff.1 hn hx hy) hxy⟩

namespace Diagram

/-- The inner product of two vectors of the Euclidean plane, in coordinates. -/
theorem inner_plane (v w : EuclideanSpace ℝ (Fin 2)) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

namespace PlaneDiagram

variable {n : ℕ}

/-- The tangent vectors of a component of a plane diagram at two nearby parameters make an acute
angle, uniformly: there is a `δ > 0` such that the inner product of the tangent vectors at any
two parameters at distance less than `δ` is positive. -/
theorem exists_pos_forall_inner_deriv_pos (D : PlaneDiagram n) (i : Fin n) :
    ∃ δ > 0, ∀ t t', |t - t'| < δ → 0 < inner ℝ (deriv (D i) t) (deriv (D i) t') := by
  have hT : (0 : ℝ) < 2 * Real.pi := by positivity
  have hc : Continuous (deriv (D i)) := (D.contDiff i).continuous_deriv (by simp)
  have hper : Function.Periodic (deriv (D i)) (2 * Real.pi) :=
    Knot.Perturbation.periodic_deriv (D.periodic i)
  obtain ⟨m, hm, hmle⟩ := Knot.Perturbation.exists_pos_le_of_periodic hT hc.norm
    (fun t => by simp [hper t]) (fun t => norm_pos_iff.2 (D.deriv_ne_zero i t))
  have huc := Knot.Perturbation.uniformContinuous_of_periodic hT hc hper
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ, hδlt⟩ := huc m hm
  refine ⟨δ, hδ, fun t t' htt => ?_⟩
  have h3 : ‖deriv (D i) t - deriv (D i) t'‖ < m := by
    rw [← dist_eq_norm]
    exact hδlt (by rw [Real.dist_eq]; exact htt)
  have h1 : inner ℝ (deriv (D i) t) (deriv (D i) t') =
      ‖deriv (D i) t‖ ^ 2 - inner ℝ (deriv (D i) t) (deriv (D i) t - deriv (D i) t') := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
    ring
  have h2 : inner ℝ (deriv (D i) t) (deriv (D i) t - deriv (D i) t') ≤
      ‖deriv (D i) t‖ * ‖deriv (D i) t - deriv (D i) t'‖ := real_inner_le_norm _ _
  have h4 : 0 < ‖deriv (D i) t‖ := lt_of_lt_of_le hm (hmle t)
  rw [h1]
  nlinarith [hmle t, mul_lt_mul_of_pos_left h3 h4]

/-- The coordinates of a component of a plane diagram are differentiable, and their derivatives
are the coordinates of the tangent vector. -/
theorem hasDerivAt_apply (D : PlaneDiagram n) (i : Fin n) (j : Fin 2) (t : ℝ) :
    HasDerivAt (fun x => D i x j) (deriv (D i) t j) t :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    ((D.contDiff i).differentiable (by simp) t).hasDerivAt

/-- **A short arc of a plane diagram is a graph.**  Let `a < b` be parameters of a component of a
plane diagram such that the tangent vector at every parameter of `[a, b]` makes an acute angle
with the tangent vector at `a`.  Then the arc over `[a, b]` is a graph in the coordinates rotated
to the tangent direction at `a`, and the rotated first coordinate is a strictly increasing
continuous parameter of the arc. -/
theorem exists_planeArc (D : PlaneDiagram n) (i : Fin n) {a b : ℝ} (hab : a < b)
    (hpos : ∀ t ∈ Icc a b, 0 < inner ℝ (deriv (D i) a) (deriv (D i) t)) :
    ∃ (A : Knot.PlaneArc) (ξ : ℝ → ℝ), StrictMonoOn ξ (Icc a b) ∧ ContinuousOn ξ (Icc a b) ∧
      ξ a = A.lo ∧ ξ b = A.hi ∧ ∀ τ ∈ Icc a b, (D i τ 0, D i τ 1) = A.point (ξ τ) := by
  set v := deriv (D i) a with hv
  have hr : 0 < ‖v‖ := norm_pos_iff.2 (D.deriv_ne_zero i a)
  have hsq : v 0 * v 0 + v 1 * v 1 = ‖v‖ ^ 2 := by
    rw [← inner_plane, real_inner_self_eq_norm_sq]
  have hcs : (v 0 / ‖v‖) ^ 2 + (v 1 / ‖v‖) ^ 2 = 1 := by
    field_simp
    linarith
  set c := v 0 / ‖v‖ with hc
  set s := v 1 / ‖v‖ with hs
  let ξ : ℝ → ℝ := fun t => c * D i t 0 + s * D i t 1
  let η : ℝ → ℝ := fun t => -s * D i t 0 + c * D i t 1
  have hξd : ∀ t, HasDerivAt ξ (c * deriv (D i) t 0 + s * deriv (D i) t 1) t := fun t =>
    ((D.hasDerivAt_apply i 0 t).const_mul c).add ((D.hasDerivAt_apply i 1 t).const_mul s)
  have hηd : ∀ t, HasDerivAt η (-s * deriv (D i) t 0 + c * deriv (D i) t 1) t := fun t =>
    ((D.hasDerivAt_apply i 0 t).const_mul (-s)).add ((D.hasDerivAt_apply i 1 t).const_mul c)
  have hξc : Continuous ξ := continuous_iff_continuousAt.2 fun t => (hξd t).continuousAt
  have hηc : Continuous η := continuous_iff_continuousAt.2 fun t => (hηd t).continuousAt
  have hmono : StrictMonoOn ξ (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hξc.continuousOn fun t ht => ?_
    rw [(hξd t).deriv]
    have h1 := hpos t (interior_subset ht)
    rw [inner_plane] at h1
    have h2 : c * deriv (D i) t 0 + s * deriv (D i) t 1 =
        (v 0 * deriv (D i) t 0 + v 1 * deriv (D i) t 1) / ‖v‖ := by
      rw [hc, hs]
      ring
    rw [h2]
    exact div_pos h1 hr
  obtain ⟨f, hf, hfξ⟩ := hmono.exists_continuous_comp_eq hab.le hξc.continuousOn hηc.continuousOn
  refine ⟨⟨c, s, hcs, ξ a, ξ b, hmono (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab, f,
    hf⟩, ξ, hmono, hξc.continuousOn, rfl, rfl, fun τ hτ => ?_⟩
  show (D i τ 0, D i τ 1) = (c * ξ τ - s * f (ξ τ), s * ξ τ + c * f (ξ τ))
  rw [hfξ τ hτ]
  refine Prod.ext ?_ ?_
  · show D i τ 0 = c * (c * D i τ 0 + s * D i τ 1) - s * (-s * D i τ 0 + c * D i τ 1)
    linear_combination (-(D i τ 0)) * hcs
  · show D i τ 1 = s * (c * D i τ 0 + s * D i τ 1) + c * (-s * D i τ 0 + c * D i τ 1)
    linear_combination (-(D i τ 1)) * hcs

/-- The crossing parameters of a component of a plane diagram are invariant under shifts by
multiples of the period. -/
theorem crossingParam_sub_zsmul (D : PlaneDiagram n) (i : Fin n) (s : ℝ) (m : ℤ) :
    (∃ j t, D i (s - m • (2 * Real.pi)) = D j t ∧ ¬ SameParam i j (s - m • (2 * Real.pi)) t) ↔
      ∃ j t, D i s = D j t ∧ ¬ SameParam i j s t := by
  refine exists_congr fun j => exists_congr fun t => ?_
  rw [(D.periodic i).sub_zsmul_eq, sameParam_sub_zsmul_left]

/-- **Crossing parameters are separated.**  Two different parameters at which a component of a
plane diagram passes through a crossing are at distance at least `g`, for a `g > 0` that depends
only on the diagram and the component. -/
theorem exists_pos_le_abs_sub_crossingParam (D : PlaneDiagram n) (i : Fin n) :
    ∃ g > 0, ∀ a b : ℝ, (∃ j t, D i a = D j t ∧ ¬ SameParam i j a t) →
      (∃ j t, D i b = D j t ∧ ¬ SameParam i j b t) → a ≠ b → g ≤ |a - b| := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have hfin : {s : ℝ | s ∈ Ico 0 (2 * Real.pi) ∧
      ∃ j t, D i s = D j t ∧ ¬ SameParam i j s t}.Finite :=
    D.finite_crossingParams.preimage (f := fun s : ℝ => (i, s))
      (fun s _ s' _ hss => (Prod.mk.inj hss).2)
  obtain ⟨g₀, hg₀, hsep⟩ := (hfin.union (hfin.image fun s => s + 2 * Real.pi)).exists_pos_le_dist
  have key : ∀ a b : ℝ, (∃ j t, D i a = D j t ∧ ¬ SameParam i j a t) →
      (∃ j t, D i b = D j t ∧ ¬ SameParam i j b t) → a < b → min g₀ (2 * Real.pi) ≤ b - a := by
    intro a b ha hb hab
    by_cases hlt : b - a < 2 * Real.pi
    · set m := toIcoDiv hp 0 a with hm
      have hmem := sub_toIcoDiv_zsmul_mem_Ico hp 0 a
      rw [zero_add, ← hm] at hmem
      have ha' := (D.crossingParam_sub_zsmul i a m).2 ha
      have hb' := (D.crossingParam_sub_zsmul i b m).2 hb
      have h1 : a - m • (2 * Real.pi) ∈ {s : ℝ | s ∈ Ico 0 (2 * Real.pi) ∧
          ∃ j t, D i s = D j t ∧ ¬ SameParam i j s t} ∪ (fun s => s + 2 * Real.pi) ''
          {s : ℝ | s ∈ Ico 0 (2 * Real.pi) ∧ ∃ j t, D i s = D j t ∧ ¬ SameParam i j s t} :=
        Or.inl ⟨hmem, ha'⟩
      have h2 : b - m • (2 * Real.pi) ∈ {s : ℝ | s ∈ Ico 0 (2 * Real.pi) ∧
          ∃ j t, D i s = D j t ∧ ¬ SameParam i j s t} ∪ (fun s => s + 2 * Real.pi) ''
          {s : ℝ | s ∈ Ico 0 (2 * Real.pi) ∧ ∃ j t, D i s = D j t ∧ ¬ SameParam i j s t} := by
        by_cases hb2 : b - m • (2 * Real.pi) < 2 * Real.pi
        · exact Or.inl ⟨⟨by linarith [hmem.1], hb2⟩, hb'⟩
        · refine Or.inr ⟨b - (m + 1) • (2 * Real.pi), ⟨⟨?_, ?_⟩,
            (D.crossingParam_sub_zsmul i b (m + 1)).2 hb⟩, ?_⟩
          · rw [add_smul, one_smul]
            linarith
          · rw [add_smul, one_smul]
            linarith [hmem.2]
          · show b - (m + 1) • (2 * Real.pi) + 2 * Real.pi = b - m • (2 * Real.pi)
            rw [add_smul, one_smul]
            ring
      have h3 := hsep _ h1 _ h2 (by intro h; linarith)
      rw [Real.dist_eq] at h3
      have h4 : |a - m • (2 * Real.pi) - (b - m • (2 * Real.pi))| = b - a := by
        rw [show a - m • (2 * Real.pi) - (b - m • (2 * Real.pi)) = -(b - a) by ring, abs_neg,
          abs_of_pos (sub_pos.2 hab)]
      rw [h4] at h3
      exact (min_le_left _ _).trans h3
    · exact (min_le_right _ _).trans (not_lt.1 hlt)
  refine ⟨min g₀ (2 * Real.pi), lt_min hg₀ hp, fun a b ha hb hab => ?_⟩
  rcases lt_or_gt_of_ne hab with h | h
  · rw [abs_sub_comm, abs_of_pos (sub_pos.2 h)]
    exact key a b ha hb h
  · rw [abs_of_pos (sub_pos.2 h)]
    exact key b a hb ha h

/-- **A component of a plane diagram is cut into arcs that are graphs, with at most one crossing
on each.**  There are a number `N > 0` and a parameter `θ` such that the `N` arcs of the `i`-th
component between the consecutive parameters `θ + 2πk/N` have the following properties: each arc
is a graph in rotated coordinates, with the rotated first coordinate as a strictly increasing
parameter; the curves of the diagram pass only once through the point of each cut parameter;
and if two arcs pass through the same point at different parameter points, then exactly one of
the two has the bit `up` set, and this is the arc that passes over. -/
theorem exists_arc_cuts (D : PlaneDiagram n) (i : Fin n) :
    ∃ (N : ℕ) (θ : ℝ) (arc : Fin N → Knot.PlaneArc) (up : Fin N → Bool), 0 < N ∧
      (∀ k : Fin N, ∃ ξ : ℝ → ℝ,
        StrictMonoOn ξ (Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N)) ∧
        ContinuousOn ξ (Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N)) ∧
        ξ (θ + 2 * Real.pi * k / N) = (arc k).lo ∧
        ξ (θ + 2 * Real.pi * (k + 1) / N) = (arc k).hi ∧
        ∀ τ ∈ Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N),
          (D i τ 0, D i τ 1) = (arc k).point (ξ τ)) ∧
      (∀ (k : Fin N) (τ : ℝ), D i τ = D i (θ + 2 * Real.pi * k / N) →
        SameParam i i τ (θ + 2 * Real.pi * k / N)) ∧
      ∀ (k k' : Fin N) (τ τ' : ℝ),
        τ ∈ Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N) →
        τ' ∈ Icc (θ + 2 * Real.pi * k' / N) (θ + 2 * Real.pi * (k' + 1) / N) →
        D i τ = D i τ' → ¬ SameParam i i τ τ' →
        up k ≠ up k' ∧ (up k = true ↔ D.IsOver i τ) := by
  classical
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨δ, hδ, hinner⟩ := D.exists_pos_forall_inner_deriv_pos i
  obtain ⟨g, hg, hgap⟩ := D.exists_pos_le_abs_sub_crossingParam i
  have hmin : 0 < min δ g := lt_min hδ hg
  set C : Set ℝ := {s | ∃ j t, D i s = D j t ∧ ¬ SameParam i j s t} with hC
  -- the number of arcs
  obtain ⟨N, hN, hstep⟩ : ∃ N : ℕ, 0 < N ∧ 2 * Real.pi / N < min δ g := by
    refine ⟨⌊2 * Real.pi / min δ g⌋₊ + 1, Nat.succ_pos _, ?_⟩
    have h1 := Nat.lt_floor_add_one (2 * Real.pi / min δ g)
    rw [div_lt_iff₀ hmin] at h1
    rw [div_lt_iff₀ (by positivity)]
    push_cast
    linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  -- the first cut parameter
  have hcount : (⋃ k : ℕ, (fun θ : ℝ => θ + 2 * Real.pi * k / N) ⁻¹' C).Countable :=
    Set.countable_iUnion fun k =>
      (D.countable_crossingParams i).preimage (add_left_injective _)
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ ∉ ⋃ k : ℕ, (fun θ : ℝ => θ + 2 * Real.pi * k / N) ⁻¹' C := by
    by_contra h
    push Not at h
    exact Set.not_countable_univ ((Set.eq_univ_of_forall h) ▸ hcount)
  have hcut : ∀ k : ℕ, θ + 2 * Real.pi * k / N ∉ C := fun k hk =>
    hθ (Set.mem_iUnion.2 ⟨k, hk⟩)
  have hlen : ∀ k : ℕ, θ + 2 * Real.pi * (k + 1) / N - (θ + 2 * Real.pi * k / N) =
      2 * Real.pi / N := fun k => by ring
  have hstep' : 0 < 2 * Real.pi / N := div_pos hp hNpos
  -- the arcs
  have harc : ∀ k : Fin N, ∃ (A : Knot.PlaneArc) (ξ : ℝ → ℝ),
      StrictMonoOn ξ (Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N)) ∧
      ContinuousOn ξ (Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N)) ∧
      ξ (θ + 2 * Real.pi * k / N) = A.lo ∧ ξ (θ + 2 * Real.pi * (k + 1) / N) = A.hi ∧
      ∀ τ ∈ Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N),
        (D i τ 0, D i τ 1) = A.point (ξ τ) := by
    intro k
    refine D.exists_planeArc i (by linarith [hlen k]) fun t ht => hinner _ _ ?_
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.1)]
    linarith [ht.2, hlen k, min_le_left δ g]
  choose arc ξ hξ using harc
  -- at most one crossing parameter on each arc
  have huniq : ∀ (k : Fin N) (t t' : ℝ),
      t ∈ Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N) →
      t' ∈ Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N) →
      t ∈ C → t' ∈ C → t = t' := by
    intro k t t' ht ht' hCt hCt'
    by_contra hne
    have h1 := hgap t t' hCt hCt' hne
    have h2 : |t - t'| ≤ 2 * Real.pi / N := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2, hlen k]
    linarith [min_le_right δ g]
  let up : Fin N → Bool := fun k =>
    decide (∀ t ∈ Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N),
      t ∈ C → D.IsOver i t)
  have hup : ∀ (k : Fin N) (t : ℝ),
      t ∈ Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N) → t ∈ C →
      (up k = true ↔ D.IsOver i t) := by
    intro k t ht hCt
    show decide _ = true ↔ _
    rw [decide_eq_true_iff]
    refine ⟨fun h => h t ht hCt, fun h t' ht' hCt' => ?_⟩
    rw [huniq k t' t ht' ht hCt' hCt]
    exact h
  refine ⟨N, θ, arc, up, hN, fun k => ⟨ξ k, hξ k⟩, fun k τ heq => ?_,
    fun k k' τ τ' hτ hτ' heq hns => ?_⟩
  · by_contra hns
    exact hcut k ⟨i, τ, heq.symm, fun h => hns h.symm⟩
  · have hCτ : τ ∈ C := ⟨i, τ', heq, hns⟩
    have hCτ' : τ' ∈ C := ⟨i, τ, heq.symm, fun h => hns h.symm⟩
    have hx := D.isOver_xor heq hns
    have e1 := hup k τ hτ hCτ
    have e2 := hup k' τ' hτ' hCτ'
    refine ⟨fun h => ?_, e1⟩
    rw [h] at e1
    have e3 : D.IsOver i τ ↔ D.IsOver i τ' := e1.symm.trans e2
    by_cases ho : D.IsOver i τ
    · exact hx.1 ho (e3.1 ho)
    · exact ho (hx.2 fun h' => ho (e3.2 h'))

end PlaneDiagram

end Diagram

namespace Knot

/-- Two points of `ℝ³` with the same point of the plane below them have the same vertical
projection. -/
theorem vertProj_eq_of_planePt_eq {p q : EuclideanSpace ℝ (Fin 3)} (h : planePt p = planePt q) :
    Diagram.vertProj p = Diagram.vertProj q := by
  have h0 : p 0 = q 0 := congrArg Prod.fst h
  have h1 : p 1 = q 1 := congrArg Prod.snd h
  unfold Diagram.vertProj
  rw [h0, h1]

/-- **A knot with regular vertical projection has an arc decomposition.**  Let `L` be a knot in
`ℝ³` whose vertical projection is an immersed curve with transversal double points and no triple
points.  Then `L` is cut at equally spaced parameters into arcs each of which lies over a plane
arc that is a graph in rotated coordinates, and each of which passes over all the arcs that it
crosses or under all of them. -/
theorem Link.exists_isArcDecomposition_of_regular
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h1 : ∀ t, Diagram.vertProj (deriv (L 0) t) ≠ 0)
    (h2 : ∀ s t, Diagram.vertProj (L 0 s) = Diagram.vertProj (L 0 t) →
      ¬ Diagram.SameParam (0 : Fin 1) 0 s t →
      LinearIndependent ℝ ![Diagram.vertProj (deriv (L 0) s), Diagram.vertProj (deriv (L 0) t)])
    (h3 : ∀ s t u, Diagram.vertProj (L 0 s) = Diagram.vertProj (L 0 t) →
      Diagram.vertProj (L 0 t) = Diagram.vertProj (L 0 u) →
      Diagram.SameParam (0 : Fin 1) 0 s t ∨ Diagram.SameParam (0 : Fin 1) 0 t u ∨
        Diagram.SameParam (0 : Fin 1) 0 s u) :
    ∃ (N : ℕ) (θ : ℝ) (arc : Fin N → PlaneArc) (up : Fin N → Bool),
      0 < N ∧ IsArcDecomposition (L 0) N θ arc up := by
  have h1' : ∀ (i : Fin 1) t, Diagram.vertProj (deriv (L i) t) ≠ 0 := fun i t => by
    rw [Subsingleton.elim i 0]
    exact h1 t
  have h2' : ∀ (i j : Fin 1) s t, Diagram.vertProj (L i s) = Diagram.vertProj (L j t) →
      ¬ Diagram.SameParam i j s t →
      LinearIndependent ℝ ![Diagram.vertProj (deriv (L i) s),
        Diagram.vertProj (deriv (L j) t)] := fun i j s t => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact h2 s t
  have h3' : ∀ (i j k : Fin 1) s t u, Diagram.vertProj (L i s) = Diagram.vertProj (L j t) →
      Diagram.vertProj (L j t) = Diagram.vertProj (L k u) →
      Diagram.SameParam i j s t ∨ Diagram.SameParam j k t u ∨ Diagram.SameParam i k s u :=
    fun i j k s t u => by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Subsingleton.elim k 0]
      exact h3 s t u
  have hproj := Diagram.PlaneDiagram.isProjectionOf_ofLink L h1' h2' h3'
  obtain ⟨N, θ, arc, up, hN, hparam, hsimple, hcross⟩ :=
    (Diagram.PlaneDiagram.ofLink L h1' h2' h3').exists_arc_cuts 0
  refine ⟨N, θ, arc, up, hN, ⟨fun k => ?_, fun k τ h => ?_, fun k k' τ τ' hτ hτ' h hns => ?_⟩⟩
  · obtain ⟨ξ, m1, m2, m3, m4, m5⟩ := hparam k
    exact ⟨ξ, m1, m2, m3, m4, fun τ hτ => m5 τ hτ⟩
  · exact (hsimple k τ (vertProj_eq_of_planePt_eq h)).2
  · have hns' : ¬ Diagram.SameParam (0 : Fin 1) 0 τ τ' := fun h' => hns h'.2
    obtain ⟨c1, c2⟩ := hcross k k' τ τ' hτ hτ' (vertProj_eq_of_planePt_eq h) hns'
    exact ⟨c1, fun hu => (hproj.2 0 0 τ τ' (vertProj_eq_of_planePt_eq h) hns').1 (c2.1 hu)⟩

end Knot
