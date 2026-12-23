/-
A family of links whose projections stay diagrams is carried by homeomorphisms over the plane.
-/
import Canon.Lemmas.Diagram.FamilyIsotopy
import Canon.Lemmas.Diagram.PlaneDet
import Canon.Lemmas.Reidemeister.GenericOpen

/-!
# Planar isotopies and homeomorphisms over the plane

The links of a smooth family all project to plane diagrams.  Then there are homeomorphisms of
space, one for every time, which start at the identity, carry the first link to the link of that
time and send vertical lines to vertical lines.

## Main definitions and results

* `FurtherProofs.DiscPair.planeLift`: a homeomorphism of the plane, with the heights kept.
* `FurtherProofs.DiscPair.IsCarried`, `FurtherProofs.DiscPair.isCarried_of_isProjectionOf`: the
  homeomorphisms for a family of links.
-/

noncomputable section

open Set Function Topology Diagram
open scoped ContDiff Manifold NNReal

namespace FurtherProofs.DiscPair

/-- A smooth family of maps displaces the points of a compact set, near the time `u₀` and relative
to that time, as a family of homeomorphisms does. -/
theorem exists_displaced {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {E : ℝ × V → V} (hE : ContDiff ℝ ∞ E) {K : Set V} (hK : IsCompact K)
    (u₀ : ℝ) :
    ∃ δ > 0, ∃ (ψ : ℝ → V ≃ₜ V) (C : ℝ), Continuous (fun p : ℝ × V => ψ p.1 p.2) ∧
      (∀ u x, dist (ψ u x) x ≤ C) ∧
      (∀ u x, ∃ a v : ℝ, ψ u x = x + a • (E (v, x) - E (u₀, x))) ∧
      ∀ u, |u - u₀| < δ → ∀ x ∈ K, ψ u x = x + (E (u, x) - E (u₀, x)) := by
  have := FiniteDimensional.complete ℝ V
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : V)
  set R : ℝ := max R₀ 1 with hRdef
  have hRpos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hR : K ⊆ Metric.closedBall (0 : V) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let χ : ContDiffBump (0 : V) := ⟨R, R + 1, hRpos, by linarith⟩
  let H : ℝ × V → V := fun p => χ p.2 • (E p - E (u₀, p.2))
  have hH : ContDiff ℝ ∞ H :=
    (χ.contDiff.comp contDiff_snd).smul (hE.sub (hE.comp (contDiff_const.prodMk contDiff_snd)))
  have h0 : ∀ x, H (u₀, x) = 0 := fun x => by simp [H]
  have hsupp : ∀ u, ∀ x ∉ Metric.closedBall (0 : V) (R + 1), H (u, x) = 0 := by
    intro u x hx
    have h1 : χ x = 0 :=
      χ.zero_of_le_dist (le_of_lt (not_le.mp fun h => hx (Metric.mem_closedBall.mpr h)))
    simp [H, h1]
  have hK' : IsCompact (Metric.closedBall (0 : V) (R + 1)) := isCompact_closedBall _ _
  obtain ⟨δ, hδ, hL⟩ := SmoothPerturbation.exists_forall_lipschitzWith hH hK' hsupp h0
    (c := 1 / 2) (by norm_num)
  have hc : (1 / 2 : ℝ≥0) < 1 := by
    rw [← NNReal.coe_lt_coe]
    norm_num
  set c : ℝ → ℝ := fun u => max (u₀ - δ / 2) (min u (u₀ + δ / 2)) with hcdef
  have hcc : Continuous c := by fun_prop
  have hcmem : ∀ u, c u ∈ Icc (u₀ - δ / 2) (u₀ + δ / 2) := fun u =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hcδ : ∀ u, |c u - u₀| < δ := fun u => by
    have := hcmem u
    rw [abs_lt]
    constructor <;> linarith [this.1, this.2]
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := u₀ - δ / 2) (b := u₀ + δ / 2)).prod
    hK').exists_bound_of_continuousOn hH.continuous.continuousOn
  let ψ : ℝ → V ≃ₜ V := fun u => LipschitzPerturbation.homeomorph _ (hL (c u) (hcδ u)) hc
  have hψ : ∀ u x, ψ u x = x + H (c u, x) := fun u x => rfl
  refine ⟨δ / 2, half_pos hδ, ψ, max C 0, ?_, fun u x => ?_, fun u x => ⟨χ x, c u, hψ u x⟩,
    fun u hu x hx => ?_⟩
  · simp only [hψ]
    exact continuous_snd.add (hH.continuous.comp ((hcc.comp continuous_fst).prodMk continuous_snd))
  · rw [hψ, dist_eq_norm, add_sub_cancel_left]
    by_cases hx : x ∈ Metric.closedBall (0 : V) (R + 1)
    · exact (hC _ ⟨hcmem u, hx⟩).trans (le_max_left _ _)
    · rw [hsupp _ _ hx, norm_zero]
      exact le_max_right _ _
  · have hcu : c u = u := by
      rw [abs_lt] at hu
      simp only [hcdef]
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    have h1 : χ x = 1 := χ.one_of_mem_closedBall (hR hx)
    rw [hψ, hcu]
    simp [H, h1]

theorem continuous_vertProj : Continuous vertProj := contDiff_vertProj.continuous

/-- A continuous family of maps of the plane, with the heights kept, is continuous. -/
theorem continuous_liftPlane {X : Type*} [TopologicalSpace X]
    {g : X → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {f : X → EuclideanSpace ℝ (Fin 3)} (hf : Continuous f)
    (hg : Continuous fun x => g x (vertProj (f x))) :
    Continuous fun x => liftPlane (g x) (f x) := by
  refine (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp (continuous_pi fun k => ?_)
  fin_cases k
  exacts [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hg,
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hg,
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hf]

/-- A homeomorphism of the plane as one of space that keeps the heights. -/
def planeLift (θ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun := liftPlane θ
  invFun := liftPlane θ.symm
  left_inv x := eq_of_vertProj_eq_of_height_eq (by simp [vertProj_liftPlane])
    (by simp [liftPlane_apply_two])
  right_inv x := eq_of_vertProj_eq_of_height_eq (by simp [vertProj_liftPlane])
    (by simp [liftPlane_apply_two])
  continuous_toFun := continuous_liftPlane (g := fun _ => θ) continuous_id
    (θ.continuous.comp continuous_vertProj)
  continuous_invFun := continuous_liftPlane (g := fun _ => θ.symm) continuous_id
    (θ.symm.continuous.comp continuous_vertProj)

theorem planeLift_apply (θ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) : planeLift θ x = liftPlane θ x :=
  rfl

/-- Displacing the projection displaces the point by as much. -/
theorem dist_liftPlane (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) :
    dist (liftPlane g x) x = dist (g (vertProj x)) (vertProj x) := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_three, Fin.sum_univ_two, liftPlane, vertProj]

/-- A vertical displacement does not move the projection. -/
theorem vertProj_add_single (x : EuclideanSpace ℝ (Fin 3)) (a : ℝ) :
    vertProj (x + a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = vertProj x := by
  ext k
  fin_cases k <;> simp [vertProj]

/-- **The homeomorphisms near one time.**  If the link of the time `u₀` projects to a plane
diagram, it is carried to the links of the times near `u₀` by homeomorphisms of space that lie over
homeomorphisms of the plane. -/
theorem exists_carrying_near {n : ℕ}
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {u₀ : ℝ} {D : PlaneDiagram n}
    (hD : D.IsProjectionOf (F u₀)) :
    ∃ δ > 0, ∃ (G : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
      (θ : ℝ → EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)) (φ : ℝ → Fin n → ℝ → ℝ)
      (C : ℝ), Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => G p.1 p.2) ∧
      (∀ u x, dist (G u x) x ≤ C) ∧ (∀ u x, vertProj (G u x) = θ u (vertProj x)) ∧
      ∀ u, |u - u₀| < δ →
        (∀ i, IsCircleReparam (φ u i)) ∧ ∀ i t, G u (F u₀ i t) = F u i (φ u i t) := by
  set P : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2) := fun u i t => vertProj (F u i t) with hPdef
  have hP : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => P q.1 i q.2 := fun i =>
    contDiff_vertProj.comp (hF i)
  have hPu : ∀ i, ContDiff ℝ ∞ (P u₀ i) := fun i => (hP i).comp (contDiff_const.prodMk contDiff_id)
  have hper : ∀ u i, Periodic (P u i) (2 * Real.pi) := fun u i t =>
    congrArg vertProj ((F u).periodic i t)
  have hgen : Reidemeister.IsGeneric (2 * Real.pi) (P u₀) :=
    Reidemeister.isGeneric_of_isProjectionOf hD
  obtain ⟨δ₁, hδ₁, hgen'⟩ := Metric.eventually_nhds_iff.1 (Reidemeister.eventually_isGeneric
    (g := fun i q => P q.1 i q.2) (fun i => (hP i).of_le (by exact_mod_cast le_top))
    (fun i u => hper u i) hgen)
  have htrans : ∀ u ∈ {u | Reidemeister.IsGeneric (2 * Real.pi) (P u)}, ∀ i j s t,
      P u i s = P u j t → ¬ (i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) →
      LinearIndependent ℝ ![deriv (P u i) s, deriv (P u j) t] := fun u hu i j s t h hne =>
    linearIndependent_of_planeDet_ne_zero (hu.transversal i j s t ⟨h, hne⟩)
  obtain ⟨δ₂, hδ₂, Φ, hΦ0, hΦrep, hΦconst, hΦsmooth⟩ := exists_reparam_family hP hper hgen htrans
  -- a smooth clock that stays near `u₀`
  set ε := min δ₁ δ₂ with hε
  have hεpos : 0 < ε := lt_min hδ₁ hδ₂
  let b : ContDiffBump u₀ := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  let c : ℝ → ℝ := fun v => u₀ + b v * (v - u₀)
  have hc : ContDiff ℝ ∞ c := contDiff_const.add (b.contDiff.mul (contDiff_id.sub contDiff_const))
  have hcnear : ∀ v, |c v - u₀| < ε := by
    intro v
    have e : c v - u₀ = b v * (v - u₀) := by simp only [c]; ring
    rw [e, abs_mul, abs_of_nonneg b.nonneg]
    by_cases hv : |v - u₀| < ε / 2
    · exact (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans_lt (by linarith)
    · have : b v = 0 := b.zero_of_le_dist (by rw [Real.dist_eq]; exact not_lt.1 hv)
      rw [this, zero_mul]
      exact hεpos
  have hc₀ : c u₀ = u₀ := by simp [c]
  have hcid : ∀ v, |v - u₀| < ε / 4 → c v = v := by
    intro v hv
    have : b v = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq]
      exact hv.le)
    simp [c, this]
  have hΦc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Φ (c q.1) i q.2 := by
    intro i
    refine contDiff_iff_contDiffAt.2 fun q => ?_
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (c q.1, q.2)) q :=
      ((hc.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
    exact (hΦsmooth (c q.1) (hgen' ((hcnear q.1).trans_le (min_le_left _ _)))
      ((hcnear q.1).trans_le (min_le_right _ _)) i q.2).comp q h1
  have hrep : ∀ v i, IsCircleReparam (Φ (c v) i) := fun v i =>
    hΦrep (c v) ((hcnear v).trans_le (min_le_right _ _)) i
  -- the family with its double points at constant parameters
  set L : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun v i t => F (c v) i (Φ (c v) i t)
    with hLdef
  have hL : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => L q.1 i q.2 := fun i =>
    (hF i).comp ((hc.comp contDiff_fst).prodMk (hΦc i))
  have hLper : ∀ v i, Periodic (L v i) (2 * Real.pi) := fun v i t => by
    simp only [hLdef]
    rw [(hrep v i).2.1]
    exact (F (c v)).periodic i _
  have hL0 : ∀ i t, L u₀ i t = F u₀ i t := fun i t => by
    simp only [hLdef, hc₀, hΦ0]
  obtain ⟨A, hA, hAL⟩ := exists_contDiff_extension_of_crossings (γ := P u₀)
    hPu (hper u₀)
    (fun i t => hgen.deriv_ne_zero i t) (fun i j s t h hne => htrans u₀ hgen i j s t h hne)
    (fun i j k s t r h h' => hgen.no_triple i j k s t r h h')
    (Φ := fun (v : ℝ) i t => vertProj (L v i t)) (fun i => contDiff_vertProj.comp (hL i))
    (fun v i t => congrArg vertProj (hLper v i t))
    (fun v i j s t h => (hΦconst (c v) ((hcnear v).trans_le (min_le_right _ _)) i j s t).2 h)
  obtain ⟨B, hB, hBL⟩ := Knot.exists_contDiff_extension (γ := fun i => F u₀ i)
    (F u₀).contDiff (F u₀).periodic (F u₀).deriv_ne_zero
    (fun i j s t h => (F u₀).injective h)
    (Φ := fun (v : ℝ) i t => L v i t 2)
    (fun i => (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := (2 : Fin 3))).comp (hL i))
    (fun v i t => congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) (hLper v i t))
  obtain ⟨δ₃, hδ₃, ψ, C₁, hψc, hψC, -, hψ⟩ := exists_displaced hA
    (Knot.isCompact_iUnion_range_of_periodic (fun i => (hPu i).continuous) (hper u₀)) u₀
  obtain ⟨δ₄, hδ₄, η, C₂, hηc, hηC, hηv, hη⟩ := exists_displaced
    (E := fun p => B p • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (hB.smul contDiff_const)
    (Knot.isCompact_iUnion_range_of_periodic (fun i => ((F u₀).contDiff i).continuous)
      (F u₀).periodic) u₀
  have hηp : ∀ u x, vertProj (η u x) = vertProj x := by
    intro u x
    obtain ⟨a, v, h⟩ := hηv u x
    rw [h, ← sub_smul, smul_smul, vertProj_add_single]
  refine ⟨min (ε / 4) (min δ₃ δ₄), lt_min (by linarith) (lt_min hδ₃ hδ₄),
    fun u => (η u).trans (planeLift (ψ u)), ψ, Φ, C₁ + C₂, ?_, fun u x => ?_, fun u x => ?_,
    fun u hu => ?_⟩
  · refine continuous_liftPlane (g := fun p : ℝ × EuclideanSpace ℝ (Fin 3) => ψ p.1) hηc ?_
    exact hψc.comp (continuous_fst.prodMk (continuous_vertProj.comp hηc))
  · refine (dist_triangle _ (η u x) _).trans (add_le_add ?_ (hηC u x))
    exact (dist_liftPlane _ _).trans_le (hψC _ _)
  · exact (vertProj_liftPlane _ _).trans (congrArg (ψ u) (hηp u x))
  · have h1 : c u = u := hcid u (hu.trans_le (min_le_left _ _))
    have h2 := hψ u (hu.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have h3 := hη u (hu.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    refine ⟨fun i => h1 ▸ hrep u i, fun i t => ?_⟩
    have hLu : L u i t = F u i (Φ u i t) := by simp only [hLdef, h1]
    have h4 := h2 _ (mem_iUnion.2 ⟨i, mem_range_self t⟩)
    have h5 := h3 _ (mem_iUnion.2 ⟨i, mem_range_self t⟩)
    rw [hAL, hAL, hL0, hLu] at h4
    simp only [hBL, hL0, hLu] at h5
    refine eq_of_vertProj_eq_of_height_eq ?_ ?_
    · change vertProj (liftPlane (ψ u) (η u (F u₀ i t))) = _
      rw [vertProj_liftPlane, hηp]
      exact h4.trans (add_sub_cancel _ _)
    · change liftPlane (ψ u) (η u (F u₀ i t)) 2 = _
      rw [liftPlane_apply_two, h5]
      simp

/-- The links of the family `F` from the time `a` to the time `b` are carried along by
homeomorphisms of space that lie over homeomorphisms of the plane. -/
def IsCarried {n : ℕ}
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (a b : ℝ) :
    Prop :=
  ∃ (G : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (θ : ℝ → EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)) (φ : ℝ → Fin n → ℝ → ℝ)
    (C : ℝ), ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => G p.1 p.2) (Icc a b ×ˢ univ) ∧
    (∀ x, G a x = x) ∧ ∀ u ∈ Icc a b, (∀ x, dist (G u x) x ≤ C) ∧
      (∀ x, vertProj (G u x) = θ u (vertProj x)) ∧ (∀ i, IsCircleReparam (φ u i)) ∧
      ∀ i t, G u (F a i t) = F u i (φ u i t)

theorem IsCarried.trans {n : ℕ}
    {F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (h : IsCarried F a b) (h' : IsCarried F b c) :
    IsCarried F a c := by
  classical
  obtain ⟨G, θ, φ, C, hG, hG0, h⟩ := h
  obtain ⟨G', θ', φ', C', hG', hG0', h'⟩ := h'
  refine ⟨fun u => if u ≤ b then G u else (G b).trans (G' u),
    fun u => if u ≤ b then θ u else (θ b).trans (θ' u),
    fun u => if u ≤ b then φ u else fun i => φ' u i ∘ φ b i, max C (C' + C), ?_, fun x => ?_,
    fun u hu => ?_⟩
  · have hcover : Icc a c ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 3))) =
        Icc a b ×ˢ univ ∪ Icc b c ×ˢ univ := by
      rw [← union_prod, Icc_union_Icc_eq_Icc hab hbc]
    rw [hcover]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_univ)
      (isClosed_Icc.prod isClosed_univ)
    · refine hG.congr fun p hp => ?_
      simp [hp.1.2]
    · have h1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => G' p.1 (G b p.2))
          (Icc b c ×ˢ univ) :=
        hG'.comp (f := fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (p.1, G b p.2))
          (continuous_fst.prodMk ((G b).continuous.comp continuous_snd)).continuousOn
          fun p hp => ⟨hp.1, mem_univ _⟩
      refine h1.congr fun p hp => ?_
      by_cases hb : p.1 ≤ b
      · have : p.1 = b := le_antisymm hb hp.1.1
        simp [this, hG0']
      · simp [hb]
  · simp [hab, hG0]
  · by_cases hb : u ≤ b
    · obtain ⟨h1, h2, h3, h4⟩ := h u ⟨hu.1, hb⟩
      simp only [hb, if_true]
      exact ⟨fun x => (h1 x).trans (le_max_left _ _), h2, h3, h4⟩
    · obtain ⟨h1, h2, h3, h4⟩ := h' u ⟨(not_le.1 hb).le, hu.2⟩
      obtain ⟨k1, k2, k3, k4⟩ := h b ⟨hab, le_rfl⟩
      simp only [hb, if_false]
      refine ⟨fun x => ?_, fun x => ?_, fun i => (h3 i).comp (k3 i), fun i t => ?_⟩
      · exact ((dist_triangle _ (G b x) _).trans (add_le_add (h1 _) (k1 _))).trans
          (le_max_right _ _)
      · exact (h2 _).trans (congrArg (θ' u) (k2 x))
      · exact (congrArg (G' u) (k4 i t)).trans (h4 i _)

/-- **Near one time** the links are carried along. -/
theorem exists_isCarried_near {n : ℕ}
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {u₀ : ℝ} {D : PlaneDiagram n}
    (hD : D.IsProjectionOf (F u₀)) :
    ∃ δ > 0, ∀ a b, |a - u₀| < δ → |b - u₀| < δ → IsCarried F a b := by
  obtain ⟨δ, hδ, G, θ, φ, C, hG, hC, hθ, h⟩ := exists_carrying_near F hF hD
  refine ⟨δ, hδ, fun a b ha hb => ⟨fun u => (G a).symm.trans (G u),
    fun u => (θ a).symm.trans (θ u), fun u i => φ u i ∘ invFun (φ a i), C + C, ?_,
    fun x => (G a).apply_symm_apply x, fun u hu => ⟨fun x => ?_, fun x => ?_, fun i => ?_,
    fun i t => ?_⟩⟩⟩
  · exact (hG.comp (continuous_fst.prodMk
      ((G a).symm.continuous.comp continuous_snd))).continuousOn
  · refine (dist_triangle _ ((G a).symm x) _).trans (add_le_add (hC _ _) ?_)
    have := hC a ((G a).symm x)
    rwa [(G a).apply_symm_apply, dist_comm] at this
  · have h1 : vertProj ((G a).symm x) = (θ a).symm (vertProj x) := by
      rw [← (θ a).apply_symm_apply (vertProj x), ← (θ a).injective.eq_iff, ← hθ]
      simp
    exact (hθ u _).trans (congrArg (θ u) h1)
  all_goals
    have hu' : |u - u₀| < δ := by
      rw [abs_lt] at ha hb ⊢
      constructor <;> linarith [hu.1, hu.2]
  · exact ((h u hu').1 i).comp ((h a ha).1 i).invFun
  · have h1 : (G a).symm (F a i t) = F u₀ i (invFun (φ a i) t) := by
      rw [Homeomorph.symm_apply_eq, (h a ha).2, ((h a ha).1 i).apply_invFun]
    exact (congrArg (G u) h1).trans ((h u hu').2 i _)

/-- **A planar isotopy is carried along over the plane.**  If all links of a smooth family, from
the time `0` to the time `1`, project to plane diagrams, homeomorphisms of space that lie over
homeomorphisms of the plane carry the first link to the others. -/
theorem isCarried_of_isProjectionOf {n : ℕ}
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (hD : ∀ u ∈ Icc (0 : ℝ) 1, ∃ D : PlaneDiagram n, D.IsProjectionOf (F u)) :
    IsCarried F 0 1 := by
  have hnear : ∀ u : Icc (0 : ℝ) 1, ∃ δ > (0 : ℝ), ∀ a b : ℝ, |a - (u : ℝ)| < δ →
      |b - (u : ℝ)| < δ → IsCarried F a b := fun u => by
    obtain ⟨D, hD⟩ := hD u u.2
    exact exists_isCarried_near F hF hD
  choose δ hδ hc using hnear
  obtain ⟨t, ht0, htm, ⟨m, hm⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_Icc
    (c := fun u : Icc (0 : ℝ) 1 => {v : Icc (0 : ℝ) 1 | |(v : ℝ) - u| < δ u}) zero_le_one
    (fun u => isOpen_lt (by fun_prop) continuous_const)
    (fun v _ => mem_iUnion.2 ⟨v, by simpa using hδ v⟩)
  have key : ∀ k, IsCarried F 0 (t k) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨u, hu⟩ := ht 0
      have h0 := hu (left_mem_Icc.2 (htm (Nat.zero_le 1)))
      have := hc u _ _ h0 h0
      rwa [ht0] at this ⊢
    | succ k ih =>
      obtain ⟨u, hu⟩ := ht k
      exact ih.trans (t k).2.1 (htm (Nat.le_succ k)) (hc u _ _
        (hu (left_mem_Icc.2 (htm (Nat.le_succ k)))) (hu (right_mem_Icc.2 (htm (Nat.le_succ k)))))
  have := key m
  rwa [hm m le_rfl] at this

end FurtherProofs.DiscPair

end
