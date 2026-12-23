/-
Rotation invariant plane diagrams are projections of rotation invariant links.
-/
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.RotationParity
import Canon.Lemmas.Knot.RotationIsotopy

/-!
# The rotation invariant link of a rotation invariant plane diagram

A curve that runs forwards along a plane diagram runs along one of its curves, also through the
crossings, where its direction tells the branches apart. So a rotation that carries a plane diagram
to itself carries each curve to a curve. Heights that are averaged over the rotation make the
diagram the projection of a link that is invariant under the rotation of space.

## Main results

* `Published.LinkDiagram.exists_forward_lift`: curves that run forwards along a plane diagram.
* `Published.LinkDiagram.exists_isProjectionOf_of_isRotationInvariant`: the invariant link.
-/

open scoped Manifold ContDiff

namespace Published.LinkDiagram

open _root_.Diagram

variable {n : ℕ}

/-- The rotation by `2π / p` in its two descriptions. -/
theorem planeTurnBy_eq_planeRotation (p : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    planeTurnBy p x = planeRotation (2 * Real.pi / p) x := by
  have h : vertProj !₂[x 0, x 1, 0] = x := by
    ext k
    fin_cases k <;> simp [vertProj]
  rw [← h, ← vertProj_rotZ, ← Knot.axisTurnBy_eq_rotZ]
  ext k
  fin_cases k <;> simp [vertProj, planeTurnBy, Knot.axisTurnBy]

/-- Points of the circles of a plane diagram with the same image and the same direction are the
same. -/
theorem sameParam_of_direction_eq (D : PlaneDiagram n) {i j : Fin n} {s t : ℝ} (h : D i s = D j t)
    {a b : ℝ} (ha : a ≠ 0) (hd : a • deriv (D i) s = b • deriv (D j) t) : SameParam i j s t := by
  by_contra hne
  refine ha (LinearIndependent.pair_iff.1 (D.transversal h hne) a (-b) ?_).1
  rw [neg_smul, hd, add_neg_cancel]

/-- **Forward lifts.** A regular smooth curve that runs forwards along a plane diagram is one of its
curves after an increasing change of parameter. -/
theorem exists_forward_lift (D : PlaneDiagram n) {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ContDiff ℝ ∞ γ) (hγ0 : ∀ t, deriv γ t ≠ 0)
    (h : ∀ t, ∃ (j : Fin n) (s : ℝ), γ t = D j s ∧
      ∃ r : ℝ, 0 < r ∧ deriv γ t = r • deriv (D j) s) :
    ∃ (j : Fin n) (ψ : ℝ → ℝ), ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧ ∀ t, γ t = D j (ψ t) := by
  -- the curves with their directions
  let c (β : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := (β t, ‖deriv β t‖⁻¹ • deriv β t)
  have hc {β : ℝ → EuclideanSpace ℝ (Fin 2)} (hβ : ContDiff ℝ ∞ β) (h0 : ∀ t, deriv β t ≠ 0) :
      ContDiff ℝ ∞ (c β) := by
    have hd : ContDiff ℝ ∞ (deriv β) := (contDiff_infty_iff_deriv.1 hβ).2
    exact hβ.prodMk (((hd.norm ℝ h0).inv fun t => norm_ne_zero_iff.2 (h0 t)).smul hd)
  have hcD (j : Fin n) : ContDiff ℝ ∞ (c (D j)) := hc (D.contDiff j) (D.deriv_ne_zero j)
  have hper (j : Fin n) : Function.Periodic (c (D j)) (2 * Real.pi) := fun t => by
    simp only [c, D.periodic j t, Knot.Link.deriv_periodic_of_periodic (D.periodic j) t]
  have hinj {i j : Fin n} {s t : ℝ} (e : c (D i) s = c (D j) t) : SameParam i j s t :=
    sameParam_of_direction_eq D (congrArg Prod.fst e)
      (inv_ne_zero (norm_ne_zero_iff.2 (D.deriv_ne_zero i s))) (congrArg Prod.snd e)
  have hmem (t : ℝ) : ∃ j, c γ t ∈ Set.range (c (D j)) := by
    obtain ⟨j, s, hs, r, hr, hd⟩ := h t
    refine ⟨j, s, Prod.ext hs.symm ?_⟩
    simp only [c]
    rw [hd, norm_smul, Real.norm_of_nonneg hr.le, mul_inv, smul_smul, mul_right_comm,
      inv_mul_cancel₀ hr.ne', one_mul]
  -- the directed curve stays on one of the directed curves of the diagram
  obtain ⟨j, hj⟩ := hmem 0
  have hclosed (i : Fin n) : IsClosed (c γ ⁻¹' Set.range (c (D i))) :=
    ((hper i).compact_of_continuous (by positivity)
      (hcD i).continuous).isClosed.preimage (hc hγ hγ0).continuous
  have hcompl : (c γ ⁻¹' Set.range (c (D j)))ᶜ =
      ⋃ i : {i // i ≠ j}, c γ ⁻¹' Set.range (c (D i.1)) := by
    ext t
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro hne
      obtain ⟨i, hi⟩ := hmem t
      exact ⟨⟨i, fun he => hne (he ▸ hi)⟩, hi⟩
    · rintro ⟨⟨i, hi⟩, s, hs⟩ ⟨s', hs'⟩
      exact hi (hinj (hs.trans hs'.symm)).1
  have hopen : IsOpen (c γ ⁻¹' Set.range (c (D j))) := by
    rw [← isClosed_compl_iff, hcompl]
    exact isClosed_iUnion_of_finite fun i => hclosed i.1
  have huniv := IsClopen.eq_univ ⟨hclosed j, hopen⟩ ⟨0, hj⟩
  have hd0 (t : ℝ) : deriv (c (D j)) t ≠ 0 := fun e => D.deriv_ne_zero j t <| by
    have h1 := (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivAt t
      ((hcD j).differentiable (by simp) t).hasDerivAt
    rw [e, map_zero] at h1
    exact h1.deriv
  obtain ⟨ψ, hψ, hγψ⟩ := Knot.Link.exists_contDiff_lift_of_range_subset (hcD j) (hper j) hd0
    (fun s t he => (hinj he).2) (hc hγ hγ0)
    (Set.range_subset_iff.2 (Set.eq_univ_iff_forall.1 huniv))
  refine ⟨j, ψ, hψ, fun t => ?_, fun t => congrArg Prod.fst (hγψ t)⟩
  have h2 : HasDerivAt (fun x => D j (ψ x)) (deriv ψ t • deriv (D j) (ψ t)) t :=
    (((D.contDiff j).differentiable (by simp)) _).hasDerivAt.scomp t
      (hψ.differentiable (by simp) t).hasDerivAt
  have h3 : ‖deriv γ t‖⁻¹ • deriv γ t = ‖deriv (D j) (ψ t)‖⁻¹ • deriv (D j) (ψ t) :=
    congrArg Prod.snd (hγψ t)
  have h4 : deriv γ t = deriv ψ t • deriv (D j) (ψ t) := by
    rw [← h2.deriv]
    exact congrArg (fun β => deriv β t) (funext fun x => congrArg Prod.fst (hγψ x))
  conv_lhs at h3 => rw [h4, smul_smul]
  have h5 := smul_left_injective ℝ (D.deriv_ne_zero j (ψ t)) h3
  refine pos_of_mul_pos_right (a := ‖deriv ψ t • deriv (D j) (ψ t)‖⁻¹) ?_ (by positivity)
  rw [h5]
  exact inv_pos.2 (norm_pos_iff.2 (D.deriv_ne_zero j (ψ t)))

/-- **The invariant link.** A plane diagram that the rotation by `2π / p`, `p ≥ 2`, carries to
itself is the vertical projection of a link that the rotation of space carries to itself. -/
theorem exists_isProjectionOf_of_isRotationInvariant {D : PlaneDiagram n} {p : ℕ}
    (hD : D.IsRotationInvariant p) (hp : 1 < p) :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsRotationInvariant p ∧ D.IsProjectionOf L := by
  obtain ⟨-, hoff, hsym⟩ := hD
  simp only [planeTurnBy_eq_planeRotation] at hsym
  set R := planeRotation (2 * Real.pi / p)
  have hRd (i : Fin n) (t : ℝ) : HasDerivAt (fun u => R (D i u)) (R (deriv (D i) t)) t :=
    R.hasFDerivAt.comp_hasDerivAt t ((D.contDiff i).differentiable (by simp) t).hasDerivAt
  -- the curve and the parameter to which the rotation carries a point
  choose σ ψ hψ hpos hlift using fun i => exists_forward_lift D (γ := fun t => R (D i t))
    (R.contDiff.comp (D.contDiff i))
    (fun t => by
      rw [(hRd i t).deriv]
      exact R.map_ne_zero_iff.2 (D.deriv_ne_zero i t))
    (fun t => (hsym i t).imp fun j => Exists.imp fun s => And.imp_right And.right)
  have hdir (i : Fin n) (t : ℝ) :
      R (deriv (D i) t) = deriv (ψ i) t • deriv (D (σ i)) (ψ i t) := by
    have h := (((D.contDiff (σ i)).differentiable (by simp)) _).hasDerivAt.scomp t
      ((hψ i).differentiable (by simp) t).hasDerivAt
    exact ((hRd i t).congr_of_eventuallyEq (.of_forall fun u => (hlift i u).symm)).unique h
  have hover (i : Fin n) (t : ℝ) : D.IsOver (σ i) (ψ i t) ↔ D.IsOver i t := by
    obtain ⟨j, s, hjs, ho, r, hr, hd⟩ := hsym i t
    rw [(hRd i t).deriv, hdir] at hd
    rw [← ho]
    exact (D.over_iff_of_sameParam (sameParam_of_direction_eq D (hjs.symm.trans (hlift i t)) hr.ne'
      hd.symm)).symm
  let T (x : Fin n × ℝ) : Fin n × ℝ := (σ x.1, ψ x.1 x.2)
  have hT {x y : Fin n × ℝ} (h : D x.1 x.2 = D y.1 y.2) :
      D (T x).1 (T x).2 = D (T y).1 (T y).2 := by
    rw [← hlift, ← hlift, h]
  have hTs {x y : Fin n × ℝ} (h : D x.1 x.2 = D y.1 y.2) :
      SameParam (T x).1 (T y).1 (T x).2 (T y).2 ↔ SameParam x.1 y.1 x.2 y.2 := by
    constructor <;> intro hs
    · refine sameParam_of_direction_eq D h (hpos y.1 y.2).ne' (b := deriv (ψ x.1) x.2)
        (R.injective ?_)
      rw [map_smul, map_smul, hdir, hdir, D.deriv_eq_of_sameParam hs, smul_comm]
    · refine sameParam_of_direction_eq D (hT h) (hpos x.1 x.2).ne' (b := deriv (ψ y.1) y.2) ?_
      rw [← hdir, ← hdir, D.deriv_eq_of_sameParam hs]
  have hTk {x y : Fin n × ℝ} (h : D x.1 x.2 = D y.1 y.2) (k : ℕ) :
      D (T^[k] x).1 (T^[k] x).2 = D (T^[k] y).1 (T^[k] y).2 ∧
        (SameParam (T^[k] x).1 (T^[k] y).1 (T^[k] x).2 (T^[k] y).2 ↔
          SameParam x.1 y.1 x.2 y.2) := by
    induction k with
    | zero => exact ⟨h, Iff.rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨hT ih.1, (hTs ih.1).trans ih.2⟩
  -- after a full turn a point comes back
  have hTR (x : Fin n × ℝ) (k : ℕ) : D (T^[k] x).1 (T^[k] x).2 = R^[k] (D x.1 x.2) ∧
      ∃ r : ℝ, 0 < r ∧ R^[k] (deriv (D x.1) x.2) = r • deriv (D (T^[k] x).1) (T^[k] x).2 := by
    induction k with
    | zero => exact ⟨rfl, 1, one_pos, (one_smul ℝ _).symm⟩
    | succ k ih =>
      obtain ⟨he, r, hr, hd⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        ← he, hd, map_smul, hdir, smul_smul]
      exact ⟨(hlift _ _).symm, _, mul_pos hr (hpos _ _), rfl⟩
  have hTp (x : Fin n × ℝ) : SameParam (T^[p] x).1 x.1 (T^[p] x).2 x.2 := by
    obtain ⟨he, r, hr, hd⟩ := hTR x p
    rw [planeRotation_iterate (Knot.exp_two_pi_div_pow (by omega))] at he hd
    exact sameParam_of_direction_eq D he hr.ne' (hd.symm.trans (one_smul ℝ _).symm)
  -- the averaged heights
  obtain ⟨h, h1, h2, h3⟩ := D.exists_height
  have hS {x y : Fin n × ℝ} (hs : SameParam x.1 y.1 x.2 y.2) : h x.1 x.2 = h y.1 y.2 := by
    obtain ⟨e, k, hk⟩ := hs
    rw [e, sub_eq_iff_eq_add'.1 hk, (h2 _).int_mul k]
  let g (i : Fin n) (t : ℝ) : ℝ := ∑ k ∈ Finset.range p, h (T^[k] (i, t)).1 (T^[k] (i, t)).2
  have hg (i : Fin n) (t : ℝ) : g (σ i) (ψ i t) = g i t := by
    refine add_right_cancel (b := h i t) ?_
    refine (Finset.sum_range_succ' (fun k => h (T^[k] (i, t)).1 (T^[k] (i, t)).2) p).symm.trans ?_
    rw [Finset.sum_range_succ, hS (hTp (i, t))]
  have hgs (i : Fin n) : ContDiff ℝ ∞ (g i) := by
    have key (k : ℕ) : ∀ i, ContDiff ℝ ∞ fun t => h (T^[k] (i, t)).1 (T^[k] (i, t)).2 := by
      induction k with
      | zero => exact h1
      | succ k ih => exact fun i => (ih (σ i)).comp (hψ i)
    exact ContDiff.sum fun k _ => key k i
  have hgp (i : Fin n) : Function.Periodic (g i) (2 * Real.pi) := fun t =>
    Finset.sum_congr rfl fun k _ => hS ((hTk (D.periodic i t) k).2.2 ⟨rfl, 1, by ring⟩)
  have hgo (i j : Fin n) (s t : ℝ) (he : D i s = D j t) (hne : ¬ SameParam i j s t) :
      D.IsOver i s ↔ g j t < g i s := by
    have key {i j : Fin n} {s t : ℝ} (he : D i s = D j t) (hne : ¬ SameParam i j s t) :
        (D.IsOver i s → g i s = p) ∧ (¬ D.IsOver i s → g i s = 0) := by
      have ho (k : ℕ) : D.IsOver (T^[k] (i, s)).1 (T^[k] (i, s)).2 ↔ D.IsOver i s := by
        induction k with
        | zero => exact Iff.rfl
        | succ k ih => rw [Function.iterate_succ_apply', hover, ih]
      have hc (k : ℕ) := h3 (T^[k] (i, s)).1 (T^[k] (i, s)).2
        ⟨_, _, (hTk (x := (i, s)) (y := (j, t)) he k).1, mt (hTk he k).2.1 hne⟩
      refine ⟨fun h => ?_, fun h => Finset.sum_eq_zero fun k _ => (hc k).2 (mt (ho k).1 h)⟩
      exact (Finset.sum_congr rfl fun k _ => (hc k).1 ((ho k).2 h)).trans (by simp)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    by_cases ho : D.IsOver i s
    · rw [(key he hne).1 ho, (key he.symm (mt SameParam.symm hne)).2 ((D.isOver_xor he hne).1 ho)]
      exact iff_of_true ho hp0
    · rw [(key he hne).2 ho, (key he.symm (mt SameParam.symm hne)).1
        (not_not.1 (mt (D.isOver_xor he hne).2 ho))]
      exact iff_of_false ho hp0.not_gt
  obtain ⟨L, hL, hLg⟩ := D.exists_isProjectionOf_of_height g hgs hgp hgo
  have hLs (i : Fin n) (t : ℝ) : Knot.axisTurnBy p (L i t) = L (σ i) (ψ i t) := by
    refine eq_of_vertProj_eq_of_apply_two_eq ?_ ?_
    · rw [Knot.axisTurnBy_eq_rotZ, vertProj_rotZ, ← hL.1, ← hL.1, hlift]
    · rw [hLg, hg, Knot.axisTurnBy_eq_rotZ, Knot.rotZ_apply_two, hLg]
  refine ⟨L, ⟨hp, fun i t h0 => hoff i t ?_, fun i t =>
    ⟨σ i, ψ i t, hLs i t, deriv (ψ i) t, hpos i t, ?_⟩⟩, hL⟩
  · rw [hL.1]
    ext k
    fin_cases k
    · exact h0.1
    · exact h0.2
  · rw [show (fun u => Knot.axisTurnBy p (L i u)) = fun u => L (σ i) (ψ i u) from funext (hLs i)]
    exact ((((L.contDiff (σ i)).differentiable (by simp)) _).hasDerivAt.scomp t
      ((hψ i).differentiable (by simp) t).hasDerivAt).deriv

end Published.LinkDiagram
