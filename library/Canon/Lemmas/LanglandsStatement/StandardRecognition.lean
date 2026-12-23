import Canon.Lemmas.LanglandsStatement.StandardModules

/-!
# Recognition of the standard modules of the Weyl algebra

A vector killed by `∂_i` for the coordinates in `S` and by `X_i` for the others receives a map from
the standard module of `S`; the map is injective when the vector is non-zero and the characteristic
is zero, and bijective when the vector also generates. In particular the local cohomology of the
structure sheaf along a coordinate subspace is the standard module.

## Main results

* `Monodromic.Weyl.exists_hom_of_vacuum`: the map.
* `Monodromic.Weyl.exists_equiv_of_vacuum`: the isomorphism.
-/

noncomputable section

open MvPolynomial

universe u v

namespace Monodromic.Weyl

variable {k : Type u} [Field k] {ι : Type v} (S : ι → Bool)

/-- The generator of the standard module acting as the variable `t_i`. -/
def raising (i : ι) : WeylAlgebra k ι :=
  if S i then WeylAlgebra.X i else WeylAlgebra.D i

/-- The raising operators commute. -/
theorem commute_raising (i j : ι) : Commute (raising (k := k) S i) (raising S j) := by
  rcases eq_or_ne i j with rfl | h
  · exact Commute.refl _
  unfold raising
  split_ifs
  · exact X_comm i j
  · exact (D_X_of_ne h.symm).symm
  · exact D_X_of_ne h
  · exact D_comm i j

/-- A polynomial in the raising operators. -/
def raisingPoly : MvPolynomial ι k →ₐ[k] WeylAlgebra k ι :=
  WeylAction.commutingEval (raising S) (commute_raising S)

/-- A variable goes to its raising operator. -/
theorem raisingPoly_X (i : ι) : raisingPoly (k := k) S (MvPolynomial.X i) = raising S i :=
  WeylAction.commutingEval_X _ _ _

/-- The operator lowering the variable `t_i`, signed. -/
def lowering (i : ι) : WeylAlgebra k ι :=
  if S i then WeylAlgebra.D i else (-1 : k) • WeylAlgebra.X i

/-- Lowering differentiates. -/
theorem lowering_mul_raisingPoly (i : ι) (f : MvPolynomial ι k) :
    lowering S i * raisingPoly S f =
      raisingPoly S f * lowering S i + raisingPoly S (pderiv i f) := by
  classical
  have hcomm : ∀ j, lowering (k := k) S i * raising S j =
      raising S j * lowering S i + if i = j then 1 else 0 := by
    intro j
    rcases eq_or_ne i j with rfl | h
    · rw [if_pos rfl]
      unfold lowering raising
      split_ifs
      · exact D_X_self i
      · rw [mul_smul_comm, smul_mul_assoc, D_X_self, smul_add]
        module
    · rw [if_neg h, add_zero]
      unfold lowering raising
      split_ifs
      · exact D_X_of_ne h
      · exact (D_comm i j).eq
      · rw [smul_mul_assoc, mul_smul_comm, (X_comm i j).eq]
      · rw [smul_mul_assoc, mul_smul_comm, D_X_of_ne h.symm]
  induction f using MvPolynomial.induction_on with
  | C a => simp [← MvPolynomial.algebraMap_eq, Algebra.commutes]
  | add p q hp hq => rw [map_add, map_add, map_add, mul_add, add_mul, hp, hq]; abel
  | mul_X p j hp =>
    rw [map_mul, raisingPoly_X, ← mul_assoc, hp, add_mul, mul_assoc, pderiv_mul, map_add, map_mul,
      map_mul, raisingPoly_X, hcomm j]
    rcases eq_or_ne i j with rfl | h
    · rw [if_pos rfl, pderiv_X_self, map_one, mul_add, mul_one, mul_assoc]
      abel
    · rw [if_neg h, pderiv_X_of_ne h.symm, map_zero, mul_zero, add_zero, ← mul_assoc, add_zero]

variable {M : Type*} [AddCommGroup M] [Module (WeylAlgebra k ι) M] {e : M}
  (hD : ∀ i, S i = true → (WeylAlgebra.D i : WeylAlgebra k ι) • e = 0)
  (hX : ∀ i, S i = false → (WeylAlgebra.X i : WeylAlgebra k ι) • e = 0)

include hD hX in
/-- A vacuum vector is killed by the lowering operators. -/
theorem lowering_smul_vacuum (i : ι) : lowering (k := k) S i • e = 0 := by
  cases h : S i
  · simp only [lowering, h, Bool.false_eq_true, if_false, Algebra.smul_def, mul_smul, hX i h,
      smul_zero]
  · simp [lowering, h, hD i h]

include hD hX in
/-- A vacuum vector receives a map from the standard module, `1 ↦ e`. -/
theorem exists_hom_of_vacuum :
    ∃ φ : standardModule (k := k) S →ₗ[WeylAlgebra k ι] M,
      ∀ f : MvPolynomial ι k, φ (show standardModule S from f) = raisingPoly S f • e := by
  refine ⟨{ toFun := fun f => raisingPoly S (show MvPolynomial ι k from f) • e
            map_add' := fun f g => ?_, map_smul' := fun a f => ?_ }, fun f => rfl⟩
  · rw [← add_smul, ← map_add]
    rfl
  · change raisingPoly S (standardAction S a (show MvPolynomial ι k from f)) • e =
      a • raisingPoly S (show MvPolynomial ι k from f) • e
    generalize (show MvPolynomial ι k from f) = f
    induction a using induction_left generalizing f with
    | one => simp
    | add a b ha hb =>
      rw [map_add, LinearMap.add_apply, map_add, add_smul, add_smul, ha, hb]
    | smul c a ha =>
      rw [map_smul, LinearMap.smul_apply, map_smul, Algebra.smul_def, Algebra.smul_def, mul_smul,
        mul_smul, ha]
    | X i a ha =>
      rw [map_mul, Module.End.mul_apply, standardAction_X, mul_smul _ a, ← ha, ← mul_smul]
      cases h : S i
      · have hw : WeylAlgebra.X i = (-1 : k) • lowering (k := k) S i := by
          simp [lowering, h, smul_smul]
        rw [hw, smul_mul_assoc, lowering_mul_raisingPoly, Algebra.smul_def, mul_smul, add_smul,
          mul_smul, lowering_smul_vacuum S hD hX, smul_zero, zero_add,
          ← mul_smul, ← Algebra.smul_def,
          ← map_smul (raisingPoly S)]
        simp [standardX]
      · simp [standardX, raisingPoly_X, raising, h]
    | D i a ha =>
      rw [map_mul, Module.End.mul_apply, standardAction_D, mul_smul _ a, ← ha, ← mul_smul]
      cases h : S i
      · simp [standardD, raisingPoly_X, raising, h]
      · have hw : WeylAlgebra.D i = lowering (k := k) S i := by simp [lowering, h]
        rw [hw, lowering_mul_raisingPoly, add_smul, mul_smul, lowering_smul_vacuum S hD hX,
          smul_zero, zero_add]
        simp [standardD]

include hD hX in
/-- A non-zero vacuum vector has no relations beyond those of the standard module. -/
theorem eq_zero_of_raisingPoly_smul [CharZero k] (he : e ≠ 0) :
    ∀ f : MvPolynomial ι k, raisingPoly S f • e = 0 → f = 0 := by
  classical
  intro f
  induction hn : f.totalDegree using Nat.strong_induction_on generalizing f with
  | h n ih =>
    intro hf
    subst hn
    have hder : ∀ i, pderiv i f = 0 := by
      intro i
      by_contra hne
      have hlt : (pderiv i f).totalDegree < f.totalDegree := by
        obtain ⟨s, hs, hdeg⟩ := Finset.exists_mem_eq_sup _
          (MvPolynomial.support_nonempty.2 hne) fun s : ι →₀ ℕ => s.sum fun _ e => e
        rw [totalDegree, hdeg]
        have hmem : s + Finsupp.single i 1 ∈ f.support := by
          rw [mem_support_iff, coeff_pderiv] at hs
          exact mem_support_iff.2 (left_ne_zero_of_mul hs)
        refine lt_of_lt_of_le ?_ (le_totalDegree hmem)
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
        exact Nat.lt_succ_self _
      refine hne (ih _ hlt _ rfl ?_)
      have h := congrArg (lowering (k := k) S i • ·) hf
      simpa [← mul_smul, lowering_mul_raisingPoly, add_smul, lowering_smul_vacuum S hD hX,
        mul_smul _ (lowering (k := k) S i)] using h
    have hC : f = C (coeff 0 f) := by
      refine MvPolynomial.ext _ _ fun m => ?_
      rw [coeff_C]
      split_ifs with h
      · rw [h]
      obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra! h0
        exact h (Finsupp.ext fun i => (h0 i).symm)
      have h' : coeff (m - Finsupp.single i 1) (pderiv i f) = 0 := by rw [hder i, coeff_zero]
      rw [coeff_pderiv,
        tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)),
        mul_eq_zero] at h'
      exact h'.resolve_right (Nat.cast_add_one_ne_zero _)
    rw [hC, ← MvPolynomial.algebraMap_eq, AlgHom.commutes] at hf
    by_contra hne
    have hc : coeff 0 f ≠ 0 := fun h0 => hne (by rw [hC, h0, C_0])
    refine he ?_
    rw [← one_smul (WeylAlgebra k ι) e, ← map_one (algebraMap k (WeylAlgebra k ι)),
      ← inv_mul_cancel₀ hc, map_mul, mul_smul, hf, smul_zero]

include hD hX in
/-- A generating non-zero vacuum vector identifies the module with the standard module. -/
theorem exists_equiv_of_vacuum [CharZero k] (he : e ≠ 0)
    (hgen : Submodule.span (WeylAlgebra k ι) {e} = ⊤) :
    Nonempty (standardModule (k := k) S ≃ₗ[WeylAlgebra k ι] M) := by
  obtain ⟨φ, hφ⟩ := exists_hom_of_vacuum S hD hX
  refine ⟨LinearEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero _).2 fun f hf => ?_, ?_⟩⟩
  · exact eq_zero_of_raisingPoly_smul S hD hX he (show MvPolynomial ι k from f)
      ((hφ _).symm.trans hf)
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← hgen, Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨(show standardModule S from (1 : MvPolynomial ι k)), by
      rw [hφ, map_one, one_smul]⟩

end Monodromic.Weyl
