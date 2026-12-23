/-
Trajectories on which a winding function has a generic value at time zero are regular.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.Regular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.FurtherParameters
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Winding.Condition

/-!
# Generic values of winding functions

The problem of the trajectories on which a winding function has a given value at time zero is
regular for generic values, as far as the dimension is at most one.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsWinding.eq_zero`: the solutions.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsWinding.exists_isRegularTo`: generic values.
-/

open scoped Manifold Real
open Set MeasureTheory Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {f : MonopoleFloer.Field D.Slice → ℝ}

/-- **The solutions with a parameter near zero** are the trajectories on which the winding function
is an integer at time zero. -/
theorem IsWinding.eq_zero (hf : D.IsWinding f) {u : (Unit × ℝ) × (ℝ × D.Slice → PairSpace)}
    (hu : ((D.family (Unit × ℝ)).problem (windingCondition f)).IsSolution u) (hl : -2 < u.1.2)
    {d : ℤ} (hd : ((D.family (Unit × ℝ)).problem (windingCondition f)).HasDimension u d)
    {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hx : D.IsNondegenerate x) (hy : D.IsNondegenerate y)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z)
    (huz : IsGaugeEquivalent D.metric.cylinder u.2 (D.pathEquiv (0, z))) :
    u.1 = ((), 0) ∧ D.flow x y = d + 1 ∧ ∃ m : ℤ, f (z 0) = m := by
  have hP := (D.family (Unit × ℝ)).isGaugeInvariant_problem hf.isCondition
  have hv := isField_flowLine hz hx hy
  have h1 := hP.hasDimension hu.isField hv huz hd
  have h2 := hasDimension_family (l := u.1) hf.isCondition hx hy (isAsymptotic_flowLine hz hx hy)
  have h3 : D.flow x y = d + 1 := by
    have h4 := dimension_eq h1 h2
    have h5 : finrank ℝ Unit = 0 := finrank_zero_of_subsingleton
    rw [finrank_prod, finrank_prod, finrank_self, h5] at h4
    push_cast at h4
    linarith
  have h4 : windingCondition f u.1 (D.pathEquiv (0, z)) = 0 :=
    ((hP.isInvariant (K := univ) fun _ _ _ _ => trivial).mem_solutions
      ⟨hu, trivial⟩ hv huz).1.condition_eq_zero
  obtain ⟨h5, h6⟩ := (windingCondition_eq_zero_iff hl).1 h4
  exact ⟨h5, h3, slice_pathEquiv (D := D) 0 z 0 ▸ h6⟩

variable (f) in
/-- The conditions with the translation `l.2` of the values as a further parameter. -/
private def shiftedCondition (l : (Unit × ℝ) × ℝ) : (ℝ × D.Slice → PairSpace) → ℝ × ℝ :=
  windingCondition (fun x => f x - l.2) l.1

/-- The derivatives in the parameters. -/
private theorem hasDerivAt_shiftedCondition {v : ℝ × D.Slice → PairSpace} {l₀ : (Unit × ℝ) × ℝ}
    {m : ℤ} (h : f (D.neck.slice v 0) - l₀.2 = m) (l : (Unit × ℝ) × ℝ) :
    HasDerivAt (fun s : ℝ => shiftedCondition f (l₀ + s • l) v) (-(2 * π * l.2), l.1.2) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => 2 * π * (f (D.neck.slice v 0) - (l₀.2 + s * l.2)))
      (-(2 * π * l.2)) 0 := by
    have h2 := ((((hasDerivAt_id (0 : ℝ)).mul_const l.2).const_add l₀.2).const_sub
      (f (D.neck.slice v 0))).const_mul (2 * π)
    simpa using h2
  have h2 : 2 * π * (f (D.neck.slice v 0) - (l₀.2 + 0 * l.2)) = m * (2 * π) := by
    rw [zero_mul, add_zero, h, mul_comm]
  have h3 : Real.cos (m * (2 * π)) = 1 := (Real.cos_eq_one_iff _).2 ⟨m, rfl⟩
  have h4 : Real.sin (m * (2 * π)) = 0 := Real.sin_eq_zero_iff_cos_eq.2 (.inl h3)
  refine HasDerivAt.prodMk ?_ ?_
  · refine (h1.sin.congr_deriv ?_)
    rw [h2, h3, one_mul]
  · have h5 := ((((hasDerivAt_id (0 : ℝ)).mul_const l.1.2).const_add l₀.1.2).add_const 1).sub h1.cos
    refine (h5.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
    · rw [h2, h4]
      simp
    · simp

/-- Operators which take all values if the parameters vary. -/
private theorem surjective_of_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {L : ((Unit × ℝ) × ℝ) × X →L[ℝ] Y × ℝ × ℝ}
    {A : X →L[ℝ] Y} (hA : Function.Surjective A) (h1 : ∀ J, (L (0, J)).1 = A J)
    (h2 : ∀ l, L (l, 0) = (0, -(2 * π * l.2), l.1.2)) : Function.Surjective L := by
  rintro ⟨a, b, c⟩
  obtain ⟨J, hJ⟩ := hA a
  let l : (Unit × ℝ) × ℝ := (((), c - (L (0, J)).2.2), ((L (0, J)).2.1 - b) / (2 * π))
  have h3 : L (l, J) = L (l, 0) + L (0, J) := by rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have h4 : 2 * π * l.2 = (L (0, J)).2.1 - b := mul_div_cancel₀ _ (by positivity)
  refine ⟨(l, J), h3.trans ?_⟩
  rw [h2, h4]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [h1, hJ]
  · simp
  · simp [l]

/-- The linearised problem in the direction of the parameters. -/
private theorem linearization_apply_param {l₀ : (Unit × ℝ) × ℝ} {m : ℤ}
    {v : ℝ × D.Slice → PairSpace} (h : f (D.neck.slice v 0) - l₀.2 = m)
    {L : ((Unit × ℝ) × ℝ) × D.spinc.pairs.jets →L[ℝ]
      Lp PairSpace 2 D.metric.cylinder.volume × ℝ × ℝ}
    (hL : ((D.family ((Unit × ℝ) × ℝ)).problem (shiftedCondition f)).IsLinearization (l₀, v) L)
    (l : (Unit × ℝ) × ℝ) : L (l, 0) = (0, -(2 * π * l.2), l.1.2) := by
  have h1 := hL l 0 0 .zero
  have h2 (s : ℝ) : s • (fun _ : ℝ × D.Slice => D.spinc.theory.inclusion 0) = 0 := by
    funext q
    exact (congrArg (s • ·) (map_zero _)).trans (smul_zero s)
  refine Prod.ext (Lp.ext ?_) (h1.2.unique ((hasDerivAt_shiftedCondition h l).congr_of_eventuallyEq
    (.of_forall fun s => ?_)))
  · filter_upwards [h1.1, Lp.coeFn_zero PairSpace 2 D.metric.cylinder.volume] with q h3 h4
    let F (w : ℝ × D.Slice → PairSpace) : PairSpace :=
      ((D.family Unit).problem fun _ _ => ()).sliceEquation ((), v) ((), w) q
    exact (h3.unique ((hasDerivAt_const (0 : ℝ) (F 0)).congr_of_eventuallyEq
      (.of_forall fun s => congrArg F (h2 s)))).trans h4.symm
  · exact congrArg (shiftedCondition f (l₀ + s • l)) ((congrArg (v + ·) (h2 s)).trans (add_zero v))

/-- The linearised problem at a solution on the cylinder is onto if it is so at the trajectories. -/
private theorem exists_surjective (hD : D.IsRegular) {Λ Φ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    [FiniteDimensional ℝ Φ] {C : Λ → (ℝ × D.Slice → PairSpace) → Φ}
    (hC : D.spinc.theory.IsCondition C) {u : Λ × (ℝ × D.Slice → PairSpace)}
    (hu : ((D.family Λ).problem C).IsSolution u)
    {s : ∀ k : Unit ⊕ Unit, (Sum.elim (fun _ => D) (fun _ => D) k).CriticalClass}
    (hs : u.2 ∈ withLimits D.cylinder.toEnd s)
    (h : ∀ z, C u.1 (D.pathEquiv (0, z)) = 0 → ∀ L : Λ × D.spinc.pairs.jets →L[ℝ]
      Lp PairSpace 2 D.metric.cylinder.volume × Φ,
        ((D.family Λ).problem C).IsLinearization (u.1, D.pathEquiv (0, z)) L →
          (∀ J, (L (0, J)).1 = D.operator (D.pathEquiv (0, z)) J) →
            Function.Surjective (D.operator (D.pathEquiv (0, z))) → Function.Surjective L) :
    ∃ L, ((D.family Λ).problem C).IsLinearization u L ∧ L.IsFredholm ∧
      Function.Surjective L := by
  have hP := (D.family Λ).isGaugeInvariant_problem hC
  have h0 := hD.exists_isFlowLine_of_mem_withLimits (C := C) (u := u) hu hs
  obtain ⟨x, y, z, hx', hy', hz, huz⟩ := h0
  have hx := hD.isNondegenerate hx'.1
  have hy := hD.isNondegenerate hy'.1
  have h1 := isField_flowLine hz hx hy
  have h2 := isAsymptotic_flowLine hz hx hy
  have h3 := hasDimension_family (l := u.1) hC hx hy h2
  have h4 := hP.hasDimension h1 hu.isField (D.spinc.theory.equivalence.symm huz) h3
  have h5 := ((hP.isInvariant (K := univ) fun _ _ _ _ => trivial).mem_solutions
    ⟨hu, trivial⟩ h1 huz).1.condition_eq_zero
  have h6 := surjective_operator hz hx' hy' hD.hasRegularLines
  obtain ⟨L, hL, hF, -⟩ := h4
  refine ⟨L, hL, hF, surjective_of_isGaugeEquivalent hP hu.isField h1 huz hL fun L' hL' => ?_⟩
  exact h z h5 L' hL' (fst_linearization_apply hx hy h2 hL') h6

/-- The problem with all translations of the values is regular. -/
private theorem IsWinding.exists_surjective (hf : D.IsWinding f) (hD : D.IsRegular)
    {u : ((Unit × ℝ) × ℝ) × (ℝ × D.Slice → PairSpace)}
    (hu : ((D.family ((Unit × ℝ) × ℝ)).problem (shiftedCondition f)).IsSolution u)
    {s : ∀ k : Unit ⊕ Unit, (Sum.elim (fun _ => D) (fun _ => D) k).CriticalClass}
    (hs : u.2 ∈ withLimits D.cylinder.toEnd s) (hl : -2 < u.1.1.2) : ∃ L,
      ((D.family ((Unit × ℝ) × ℝ)).problem (shiftedCondition f)).IsLinearization u L ∧
        L.IsFredholm ∧ Function.Surjective L := by
  have hC : D.spinc.theory.IsCondition (shiftedCondition f) := hf.isCondition_sub
  refine SliceDatum.exists_surjective hD hC hu hs fun z h0 L hL h1 h2 => ?_
  obtain ⟨-, m, hm⟩ := (windingCondition_eq_zero_iff hl).1 h0
  exact surjective_of_apply h2 h1 (linearization_apply_param hm hL)

/-- **For generic values** the problem is regular, as far as the dimension is at most one. -/
theorem IsWinding.exists_isRegularTo (hf : D.IsWinding f) (hD : D.IsRegular) {Z : Set ℝ}
    (hZ : Z.Countable) : ∃ θ ∉ Z, ∀ s,
      ((D.family (Unit × ℝ)).problem (windingCondition fun x => f x - θ)).IsRegularTo
        {u | u.2 ∈ withLimits D.cylinder.toEnd s ∧ -2 < u.1.2} 1 := by
  have hC : D.spinc.theory.IsCondition (shiftedCondition f) := hf.isCondition_sub
  obtain ⟨G, hG, hGd, h⟩ := (hD.hasRegularEnds_family hC).exists_isGδ_surjective (by simp)
  obtain ⟨θ, hθ, hθZ⟩ := (hGd.inter_of_Gδ hG hZ.isGδ_compl (hZ.dense_compl ℝ)).nonempty
  refine ⟨θ, hθZ, fun s u hu L hL hF hi => ?_⟩
  have h1 : ((D.family ((Unit × ℝ) × ℝ)).problem (shiftedCondition f)).IsSolution
      ((u.1, θ), u.2) := ⟨hu.1.isField, hu.1.equation_eq_zero, hu.1.condition_eq_zero⟩
  obtain ⟨L', hL', -, h2⟩ := hf.exists_surjective hD h1 hu.2.1 hu.2.2
  exact h θ hθ u h1 ⟨s, hu.2.1⟩ ⟨L', hL', h2⟩ L hL hF hi

end FurtherProofs.MonopoleKnot.SliceDatum
