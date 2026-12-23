/-
Parameters with a singular zero, for equations which restrict to smaller spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.StrongZeros
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.SingularParameters

/-!
# Parameters with a singular zero

A family of equations with parameters in a Banach space is of class `C¹` and restricts to smaller
spaces, where it is smooth.  At one zero its derivative is onto together with the parameters.  Then
the parameters with a singular zero nearby form a closed set without interior, although the family
itself is too rough for Sard's theorem.

## Main results

* `FurtherProofs.InstantonKnot.IsRegularRestriction.coprod`: operators with parameters.
* `FurtherProofs.InstantonKnot.IsRegularRestriction.exists_isClosed`,
  `FurtherProofs.InstantonKnot.IsRegularRestriction.exists_isClosed_of_hasFDerivAt`: the singular
  parameters.
-/

open Function Set Filter
open scoped ContDiff Topology

namespace FurtherProofs.InstantonKnot.IsRegularRestriction

variable {P X X' Y Y' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] {i : X' →L[ℝ] X} {j : Y' →L[ℝ] Y}
  {D : X →L[ℝ] Y} {D' : X' →L[ℝ] Y'} (h : IsRegularRestriction i j D D') (r : P →L[ℝ] Y')
include h

/-- **Operators with parameters**, whose directions have values in the smaller space. -/
theorem coprod : IsRegularRestriction ((ContinuousLinearMap.id ℝ P).prodMap i) j
    ((j ∘L r).coprod D) (r.coprod D') where
  injective_left := injective_id.prodMap h.injective_left
  injective_right := h.injective_right
  denseRange := h.denseRange
  apply_eq x := (map_add j _ _).trans (congrArg (_ + ·) (h.apply_eq x.2))
  exists_eq {x y} hxy := by
    have h1 : j (r x.1) + D x.2 = j y := hxy
    obtain ⟨x', hx'⟩ := h.exists_eq (x := x.2) (y := y - r x.1) (by rw [map_sub, ← h1]; abel)
    exact ⟨(x.1, x'), Prod.ext rfl hx'⟩

omit h in
/-- The kernel of an operator with parameters has a complement. -/
private theorem closedComplemented_ker [CompleteSpace P] [CompleteSpace X] [CompleteSpace Y]
    {L : P × X →L[ℝ] Y} (hL : Surjective L) (hD : (L ∘L .inr ℝ P X).IsFredholm) :
    L.ker.ClosedComplemented := by
  set s : (X × P) ≃L[ℝ] P × X := .prodComm ℝ X P
  obtain ⟨π, hπ⟩ := FloerAnalysis.closedComplemented_ker_of_isFredholm_inl
    (L ∘L s.toContinuousLinearMap) (hL.comp s.surjective) hD
  refine ⟨(s.toContinuousLinearMap ∘L Submodule.subtypeL _ ∘L π ∘L
    s.symm.toContinuousLinearMap).codRestrict _ fun x => (π (s.symm x)).2, fun x => Subtype.ext ?_⟩
  have h1 := hπ ⟨s.symm x, by
    show L (s (s.symm x)) = 0
    rw [s.apply_symm_apply]
    exact x.2⟩
  exact (congrArg (fun v => s v.1) h1).trans (s.apply_symm_apply _)

/-- **The parameters with a singular zero** near a regular one form a closed set without
interior. -/
theorem exists_isClosed [CompleteSpace P] [CompleteSpace X] [CompleteSpace X']
    [CompleteSpace Y] [CompleteSpace Y'] {f : P × X → Y} {Φ : P × X' → Y'} (hf : ContDiff ℝ 1 f)
    (hΦ : ContDiff ℝ ∞ Φ) (hfΦ : ∀ z, j (Φ z) = f (z.1, i z.2))
    (hf0 : fderiv ℝ f 0 = (j ∘L r).coprod D) (hD : D.IsFredholm)
    (hs : Surjective (fderiv ℝ f 0)) :
    ∃ Z : Set P, IsClosed Z ∧ interior Z = ∅ ∧ ∀ᶠ z in 𝓝 (0 : P × X), f z = 0 → z.1 ∉ Z →
      DenseRange (fderiv ℝ f z ∘L .inr ℝ P X) := by
  by_cases h0 : f 0 = 0
  swap
  · exact ⟨∅, isClosed_empty, interior_empty,
      (hf.continuous.continuousAt.eventually_ne h0).mono fun z hz hz' => absurd hz' hz⟩
  have hΦ0 : Φ 0 = 0 := h.injective_right (by
    rw [hfΦ, map_zero, Prod.fst_zero, Prod.snd_zero, map_zero]
    exact h0)
  have hΦ' (z : P × X') : HasFDerivAt Φ (fderiv ℝ Φ z) z :=
    (hΦ.differentiable (by simp) z).hasFDerivAt
  -- the derivatives on both spaces
  have hj (z v : P × X') : j (fderiv ℝ Φ z v) = fderiv ℝ f (z.1, i z.2) (v.1, i v.2) := by
    have h1 := (j.hasFDerivAt.comp z (hΦ' z)).congr_of_eventuallyEq
      (.of_forall fun z => (hfΦ z).symm)
    have h2 := (hf.differentiable (by simp) (z.1, i z.2)).hasFDerivAt.comp z
      ((ContinuousLinearMap.id ℝ P).prodMap i).hasFDerivAt
    exact congrArg (fun L => L v) (h1.unique h2)
  have hΦD : fderiv ℝ Φ 0 = r.coprod D' := ContinuousLinearMap.ext fun v => h.injective_right <| by
    have h1 := hj 0 v
    rw [Prod.fst_zero, Prod.snd_zero, map_zero] at h1
    exact h1.trans ((congrArg (fun L => L (v.1, i v.2)) hf0).trans ((h.coprod r).apply_eq v).symm)
  have hr := h.coprod r
  rw [← hf0, ← hΦD] at hr
  have hF := closedComplemented_ker hs (by rwa [hf0, ContinuousLinearMap.coprod_comp_inr])
  -- the smooth family with the parameters in the second place
  let τ : X' × P →L[ℝ] P × X' := (ContinuousLinearMap.snd ℝ X' P).prod (.fst ℝ X' P)
  have hd (z : X' × P) : fderiv ℝ (Φ ∘ τ) z = fderiv ℝ Φ (τ z) ∘L τ :=
    ((hΦ' _).comp z τ.hasFDerivAt).fderiv
  have hτ (z : X' × P) : fderiv ℝ (Φ ∘ τ) z ∘L .inl ℝ X' P =
      fderiv ℝ Φ (τ z) ∘L .inr ℝ P X' := by
    rw [hd]
    rfl
  have hτ0 : τ 0 = 0 := map_zero τ
  have hfr : (fderiv ℝ (Φ ∘ τ) 0 ∘L .inl ℝ X' P).IsFredholm := by
    rw [hτ, hτ0, hΦD, ContinuousLinearMap.coprod_comp_inr]
    exact h.isFredholm hD
  obtain ⟨N, hN, hcl, hint⟩ := PropertyP.exists_nhds_singular_parameters
    (k := (fderiv ℝ (Φ ∘ τ) 0 ∘L .inl ℝ X' P).toLinearMap.index.toNat + 1) (Nat.le_add_left 1 _)
    isOpen_univ (F := Φ ∘ τ) (z₀ := 0)
    ((hΦ.comp τ.contDiff).contDiffOn.of_le (by exact_mod_cast le_top)) (mem_univ _)
    (by rw [comp_apply, hτ0, hΦ0]) (fun y => by
      obtain ⟨z, hz⟩ := hr.surjective hs y
      exact ⟨(z.2, z.1), by rw [hd, hτ0]; exact hz⟩) hfr (by
      push_cast
      exact (Int.self_le_toNat _).trans_lt (lt_add_one _))
  refine ⟨_, hcl, hint, ?_⟩
  have hN' : {z : P × X' | (z.2, z.1) ∈ N} ∈ 𝓝 0 :=
    (by fun_prop : Continuous fun z : P × X' => (z.2, z.1)).continuousAt.preimage_mem_nhds hN
  filter_upwards [hr.eventually_exists hF hs (hf.contDiffAt.hasStrictFDerivAt one_ne_zero)
    (hΦ.contDiffAt.hasStrictFDerivAt (by simp)) hfΦ hN'] with z hz hz0 hzZ
  obtain ⟨⟨p, x⟩, hx, rfl, hx0⟩ := hz hz0
  have h1 : Surjective (fderiv ℝ Φ (p, x) ∘L .inr ℝ P X') := by
    by_contra h1
    exact hzZ ⟨(x, p), ⟨hx, hx0, by rwa [hτ]⟩, rfl⟩
  refine (h.denseRange.comp h1.denseRange j.continuous).mono ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨i v, ((hj (p, x) (0, v)).trans rfl).symm⟩

/-- **The parameters with a singular zero**, if the operator `D` is the derivative of the equation
for the parameter zero. -/
theorem exists_isClosed_of_hasFDerivAt [CompleteSpace P] [CompleteSpace X] [CompleteSpace X']
    [CompleteSpace Y] [CompleteSpace Y'] {f : P × X → Y} {Φ : P × X' → Y'} (hf : ContDiff ℝ 1 f)
    (hΦ : ContDiff ℝ ∞ Φ) (hfΦ : ∀ z, j (Φ z) = f (z.1, i z.2))
    (hfD : HasFDerivAt (fun x => f (0, x)) D 0) (hD : D.IsFredholm)
    (hs : Surjective (fderiv ℝ f 0)) :
    ∃ Z : Set P, IsClosed Z ∧ interior Z = ∅ ∧ ∀ᶠ z in 𝓝 (0 : P × X), f z = 0 → z.1 ∉ Z →
      DenseRange (fderiv ℝ f z ∘L .inr ℝ P X) := by
  have h1 : HasFDerivAt f (fderiv ℝ f 0) 0 := (hf.differentiable (by simp) 0).hasFDerivAt
  refine h.exists_isClosed (fderiv ℝ Φ 0 ∘L .inl ℝ P X') hf hΦ hfΦ ?_ hD hs
  have h2 : fderiv ℝ f 0 ∘L .inr ℝ P X = D :=
    HasFDerivAt.unique (HasFDerivAt.comp (f := fun x => ((0 : P), x)) 0 h1
      (hasFDerivAt_prodMk_right 0 0)) hfD
  have h3 : fderiv ℝ f 0 ∘L .inl ℝ P X = j ∘L fderiv ℝ Φ 0 ∘L .inl ℝ P X' :=
    HasFDerivAt.unique (HasFDerivAt.comp (f := fun p => (p, (0 : X))) 0 h1
      (hasFDerivAt_prodMk_left 0 0)) ((j.hasFDerivAt.comp (0 : P) (HasFDerivAt.comp
        (f := fun p => (p, (0 : X'))) 0 (hΦ.differentiable (by simp) 0).hasFDerivAt
          (hasFDerivAt_prodMk_left 0 0))).congr_of_eventuallyEq (.of_forall fun p => by
            simp [hfΦ]))
  rw [← h2, ← h3, ContinuousLinearMap.coprod_comp_inl_inr]

end FurtherProofs.InstantonKnot.IsRegularRestriction
