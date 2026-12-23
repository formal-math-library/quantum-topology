/-
The chord-free quotient of a complex of morphisms.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.MorphismComplex
import Canon.Lemmas.FloerTheory.BorderedUniqueness.ChordFreeMatrix

/-!
# The chord-free quotient of a complex of morphisms

The coefficients at the idempotents of the differential of a morphism only depend on those of the
morphism.  So when a complex is identified with the morphisms from `N` to `X`, the basis vectors
at the idempotents span a split quotient with the chord-free differentials of `N` and `X`, and
its cycles that are equivalences there are the morphisms with chord-free equivalences.

## Main results

* `FloerTheory.BorderedUniqueness.unitMatrix_morphismDiff`: the chord-free differential.
* `FloerTheory.BorderedUniqueness.isSplitQuotient_of_morphisms`: the split quotient.
* `FloerTheory.BorderedUniqueness.hasEquivalenceCycle_iff_morphism`: its equivalence cycles.
-/

noncomputable section

namespace FloerTheory.BorderedUniqueness

open BorderedFloer BorderedFloer.CurveClassification BorderedFloer.CurvePairing Matrix TorusAlgebra

variable {G G' G'' : Type*} [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G']
  [Fintype G''] [DecidableEq G''] {N : TypeD G} {X : TypeD G'} {Z : TypeD G''}

/-- The coefficients at the idempotents of a compatible matrix respect idempotents. -/
theorem isIdemCompatible_unitMatrix {f : Matrix G G' TorusAlgebra} (hf : N.IsCompatible X f) :
    IsIdemCompatible N.idem X.idem (unitMatrix N.idem f) := fun x y hxy => by
  simp only [unitMatrix]
  split_ifs
  · exact coe_apply_eq_zero_of_isCompatible hf (k := 0) (l := 0) fun h => hxy (h.1.trans h.2.symm)
  · exact coe_apply_eq_zero_of_isCompatible hf (k := 1) (l := 1) fun h => hxy (h.1.trans h.2.symm)

omit [Fintype G''] [DecidableEq G''] in
/-- The coefficients at the idempotents of a product. -/
theorem unitMatrix_mul {f : Matrix G G' TorusAlgebra} (hf : N.IsCompatible X f)
    (g : Matrix G' G'' TorusAlgebra) :
    unitMatrix N.idem (f * g) = unitMatrix N.idem f * unitMatrix X.idem g := by
  ext x z
  have hbit : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  simp only [unitMatrix, Matrix.mul_apply]
  rcases hbit (N.idem x) with hx | hx <;> simp only [hx, one_ne_zero, if_true, if_false]
  · rw [show e₀ (∑ y, f x y * g y z) = ∑ y, e₀ (f x y * g y z) from by
      simp [e₀, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]]
    refine Finset.sum_congr rfl fun y _ => ?_
    rcases hbit (X.idem y) with hy | hy
    · simp [mul_def, hy]
    · have h0 : e₀ (f x y) = 0 := coe_apply_eq_zero_of_isCompatible hf (k := 0) (l := 0) fun h =>
        absurd (hy.symm.trans h.2) (by decide)
      simp [mul_def, hy, h0]
  · rw [show e₁ (∑ y, f x y * g y z) = ∑ y, e₁ (f x y * g y z) from by
      simp [e₁, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]]
    refine Finset.sum_congr rfl fun y _ => ?_
    rcases hbit (X.idem y) with hy | hy
    · have h1 : e₁ (f x y) = 0 := coe_apply_eq_zero_of_isCompatible hf (k := 1) (l := 1) fun h =>
        absurd (hy.symm.trans h.2) (by decide)
      simp [mul_def, hy, h1]
    · simp [mul_def, hy]

omit [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G'] in
/-- The coefficients at the idempotents of a sum. -/
theorem unitMatrix_add (s : G → ZMod 2) (f g : Matrix G G' TorusAlgebra) :
    unitMatrix s (f + g) = unitMatrix s f + unitMatrix s g := by
  ext x y
  simp only [unitMatrix, Matrix.add_apply]
  split_ifs <;> rfl

/-- **The chord-free differential of morphisms.** -/
theorem unitMatrix_morphismDiff (f : morphisms N X) :
    unitMatrix N.idem (morphismDiff N X f).1 =
      unitMatrix N.idem N.δ * unitMatrix N.idem f.1 +
        unitMatrix N.idem f.1 * unitMatrix X.idem X.δ := by
  show unitMatrix N.idem (N.δ * f.1 + f.1 * X.δ) = _
  rw [unitMatrix_add, unitMatrix_mul isCompatible_δ, unitMatrix_mul f.2]

/-- The matrix of a morphism on the generators of `X` numbered by `σ`. -/
def unitMatrixOn {Y : Type*} (σ : Y → G') (f : Matrix G G' TorusAlgebra) (s : G → ZMod 2) :
    Matrix G Y (ZMod 2) :=
  (unitMatrix s f).submatrix id σ

variable {Z₀ Y : Type*} [Fintype Z₀] [Fintype Y] [DecidableEq Y] {σ : Y → G'}
  {s : G → ZMod 2} {t : Y → ZMod 2} (hs : ∀ x, s x = N.idem x) (ht : ∀ y, t y = X.idem (σ y))
  {e : {p : G × Y // s p.1 = t p.2} → Z₀}
  (Ψ : (Z₀ → ZMod 2) ≃ₗ[ZMod 2] morphisms N X)

omit [Fintype Z₀] [Fintype Y] [DecidableEq Y] in
include hs ht in
/-- The matrix of a chain on the quotient is that of its morphism. -/
theorem quotientMatrix_eq_unitMatrixOn
    (he : ∀ w p, unitMatrix N.idem (Ψ w).1 p.1.1 (σ p.1.2) = w (e p)) (w : Z₀ → ZMod 2) :
    quotientMatrix e w = unitMatrixOn σ (Ψ w).1 N.idem := by
  ext x y
  simp only [quotientMatrix, unitMatrixOn, submatrix_apply, id_eq]
  split_ifs with h
  · exact (he w ⟨(x, y), h⟩).symm
  · exact (isIdemCompatible_unitMatrix (Ψ w).2 x (σ y) fun h' => h ((hs x).trans
      (h'.trans (ht y).symm))).symm

variable {d : Matrix Z₀ Z₀ (ZMod 2)} (hd : ∀ w, Ψ (w ᵥ* d) = morphismDiff N X (Ψ w))
  (hσ : Function.Injective σ)
  (hrange : ∀ y', (∃ x, N.idem x = X.idem y') → y' ∈ Set.range σ)
  (he : ∀ w p, unitMatrix N.idem (Ψ w).1 p.1.1 (σ p.1.2) = w (e p))

omit [DecidableEq Y] in
include hs ht hd he hσ hrange in
/-- The differential of a chain on the quotient. -/
theorem quotientMatrix_vecMul_diff (w : Z₀ → ZMod 2) :
    quotientMatrix e (w ᵥ* d) = unitMatrix N.idem N.δ * quotientMatrix e w +
      quotientMatrix e w * (unitMatrix X.idem X.δ).submatrix σ σ := by
  rw [quotientMatrix_eq_unitMatrixOn hs ht Ψ he, quotientMatrix_eq_unitMatrixOn hs ht Ψ he, hd,
    unitMatrixOn, unitMatrix_morphismDiff, submatrix_add, Pi.add_apply, Pi.add_apply]
  refine congrArg₂ (· + ·) rfl ?_
  ext x y
  simp only [submatrix_apply, id_eq, Matrix.mul_apply, unitMatrixOn]
  refine (Fintype.sum_of_injective σ hσ _ _ (fun y' hy' => ?_) fun _ => rfl).symm
  by_cases h : N.idem x = X.idem y'
  · exact absurd (hrange y' ⟨x, h⟩) hy'
  · rw [isIdemCompatible_unitMatrix (Ψ w).2 x y' h, zero_mul]

include hs ht hd he hσ hrange in
/-- **The basis vectors at the idempotents span a split quotient.** -/
theorem isSplitQuotient_of_morphisms :
    IsSplitQuotient e d (unitMatrix N.idem N.δ) ((unitMatrix X.idem X.δ).submatrix σ σ) := by
  classical
  have hq : ∀ z q, d z (e q) = quotientMatrix e (Pi.single z 1 ᵥ* d) q.1.1 q.1.2 := fun z q => by
    rw [quotientMatrix, dif_pos q.2]
    simp
  have hinj : Function.Injective e := fun p q hpq => by
    set f : Matrix G G' TorusAlgebra :=
      Matrix.of fun x y' => if x = p.1.1 ∧ y' = σ p.1.2 then ι (N.idem x) else 0 with hf
    have hi : ∀ r : {p : G × Y // s p.1 = t p.2}, N.idem r.1.1 = X.idem (σ r.1.2) := fun r =>
      (hs r.1.1).symm.trans (r.2.trans (ht r.1.2))
    have hc : N.IsCompatible X f := fun x y' => by
      simp only [hf, Matrix.of_apply]
      split_ifs with h
      · rw [h.1, h.2, ← hi p, CurveExistence.ι_mul_self, CurveExistence.ι_mul_self]
      · simp
    obtain ⟨w, hw⟩ := Ψ.surjective ⟨f, hc⟩
    have hp := he w p
    have hq := he w q
    rw [hw] at hp hq
    have key : ∀ i : ZMod 2, (if i = 0 then e₀ (ι i) else e₁ (ι i)) = 1 := by decide
    have h1 : unitMatrix N.idem f p.1.1 (σ p.1.2) = 1 := by simp [hf, unitMatrix, key]
    rw [h1, hpq, ← hq] at hp
    by_contra hne
    have h0 : unitMatrix N.idem f q.1.1 (σ q.1.2) = 0 := by
      have : ¬(q.1.1 = p.1.1 ∧ σ q.1.2 = σ p.1.2) := fun h =>
        hne (Subtype.ext (Prod.ext h.1.symm (hσ h.2.symm)))
      simp only [unitMatrix, hf, Matrix.of_apply, if_neg this]
      split_ifs <;> rfl
    exact one_ne_zero (hp.trans h0)
  refine ⟨hinj, fun z hz q => ?_, fun p q => ?_⟩
  · have h0 : quotientMatrix e (Pi.single z 1) = 0 := by
      ext x y
      simp only [quotientMatrix, Matrix.zero_apply]
      split_ifs with h
      · exact Pi.single_eq_of_ne (fun h' => hz ⟨_, h'⟩) 1
      · rfl
    rw [hq, quotientMatrix_vecMul_diff hs ht Ψ hd hσ hrange he, h0, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, Matrix.zero_apply]
  · have h1 : quotientMatrix e (Pi.single (e p) 1) = Matrix.single p.1.1 p.1.2 1 := by
      ext x y
      simp only [quotientMatrix, Matrix.single_apply]
      split_ifs with h h' h'
      · rw [show (⟨(x, y), h⟩ : {p : G × Y // s p.1 = t p.2}) = p from
          Subtype.ext (Prod.ext h'.1.symm h'.2.symm), Pi.single_eq_same]
      · exact Pi.single_eq_of_ne
          (fun h'' => h' (by simp [← hinj h''])) 1
      · exact absurd (h'.1 ▸ h'.2 ▸ p.2) h
      · rfl
    rw [hq, quotientMatrix_vecMul_diff hs ht Ψ hd hσ hrange he, h1, Matrix.add_apply]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases h : p.1.2 = q.1.2
      · rw [if_pos h, ← h, Matrix.mul_single_apply_same, mul_one]
      · rw [if_neg h, Matrix.mul_single_apply_of_ne _ _ _ _ _ (Ne.symm h)]
    · by_cases h : p.1.1 = q.1.1
      · rw [if_pos h, ← h, Matrix.single_mul_apply_same, one_mul]
      · rw [if_neg h, Matrix.single_mul_apply_of_ne _ _ _ _ _ (Ne.symm h)]

include hs ht hd he in
/-- **The equivalence cycles of the quotient are the morphisms that commute with the structures
and are equivalences on the idempotents.** -/
theorem hasEquivalenceCycle_iff_morphism (dR : Matrix Y Y (ZMod 2)) :
    HasEquivalenceCycle e d (unitMatrix N.idem N.δ) dR ↔
      ∃ c : Matrix G G' TorusAlgebra, N.IsCompatible X c ∧ N.δ * c = c * X.δ ∧
        IsMatrixEquivalence s (unitMatrix N.idem N.δ) t dR
          (unitMatrixOn σ c N.idem) := by
  have hzero : ∀ c : morphisms N X, morphismDiff N X c = 0 ↔ N.δ * c.1 = c.1 * X.δ := fun c => by
    rw [Subtype.ext_iff]
    show N.δ * c.1 + c.1 * X.δ = 0 ↔ _
    exact ⟨CurveExistence.eq_of_add_eq_zero, fun h => by
      rw [h]; exact Matrix.ext fun x y => Subtype.ext (Matrix.ext fun _ _ =>
        CharTwo.add_self_eq_zero _)⟩
  constructor
  · rintro ⟨w, hw, hM⟩
    refine ⟨(Ψ w).1, (Ψ w).2, (hzero _).1 ?_, quotientMatrix_eq_unitMatrixOn hs ht Ψ he w ▸ hM⟩
    rw [← hd, hw, map_zero]
  · rintro ⟨c, hc, hcyc, hM⟩
    refine ⟨Ψ.symm ⟨c, hc⟩, Ψ.injective ?_, ?_⟩
    · rw [hd, LinearEquiv.apply_symm_apply, map_zero]
      exact (hzero ⟨c, hc⟩).2 hcyc
    · rwa [quotientMatrix_eq_unitMatrixOn hs ht Ψ he, LinearEquiv.apply_symm_apply]

end FloerTheory.BorderedUniqueness

end
