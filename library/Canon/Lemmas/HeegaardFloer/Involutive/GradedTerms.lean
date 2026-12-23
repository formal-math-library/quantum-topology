/-
The correction terms are invariants of the graded involutive homology.
-/
import Canon.Lemmas.HeegaardFloer.Involutive.Invariance

/-!
# Correction terms and graded isomorphisms

The two involutive correction terms, and the least degrees that define them in the plus flavour, are
read from the graded module over `F[U, Q] / (Q²)`, so a graded isomorphism keeps them.

## Main results

* `HeegaardFloer.Involutive.AreGradedIsomorphic.isLowerCorrectionTerm_iff`,
  `HeegaardFloer.Involutive.AreGradedIsomorphic.isUpperCorrectionTerm_iff`: the minus flavour.
* `HeegaardFloer.Involutive.AreGradedIsomorphic.first_eq`,
  `HeegaardFloer.Involutive.AreGradedIsomorphic.second_eq`: the plus flavour.
-/

open scoped Polynomial
open Polynomial Filter

namespace HeegaardFloer.Involutive

open Cone

variable {B B' : Type*} {U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)}
  {U' δ' ι' : Module.End (ZMod 2) (B' →₀ ZMod 2)} {gr : B → ℤ} {gr' : B' → ℤ} {c c' t r d : ℚ}

/-- The homogeneous classes with a property that fails for zero. -/
theorem exists_degreePiece_iff {p : homology U δ ι → Prop} (h0 : ¬ p 0) :
    (∃ x ∈ degreePiece U δ ι gr c r, p x) ↔
      ∃ (k : ℤ) (x : _), x ∈ homologyPiece (coneU U) (differential δ ι) (grading gr) k ∧ p x ∧
        r = k + c := by
  constructor
  · rintro ⟨x, hx, hp⟩
    by_cases hr : ∃ k : ℤ, (k : ℚ) + c = r
    · obtain ⟨k, hk⟩ := hr
      exact ⟨k, x, degreePiece_eq hk ▸ hx, hp, hk.symm⟩
    · rw [degreePiece_eq_bot fun k hk => hr ⟨k, hk⟩, AddSubgroup.mem_bot] at hx
      exact absurd (hx ▸ hp) h0
  · rintro ⟨k, x, hx, hp, hk⟩
    exact ⟨x, (degreePiece_eq hk.symm).symm ▸ hx, hp⟩

/-- A shift of the grading shifts the degrees. -/
theorem degreePiece_add : degreePiece U δ ι gr (c + t) r = degreePiece U δ ι gr c (r - t) :=
  iSup_congr fun k => iSup_congr_Prop (by rw [← add_assoc, eq_sub_iff_add_eq]) fun _ => rfl

/-- A graded isomorphism carries the degrees of the classes with a property to those of the classes
with the corresponding property. -/
theorem exists_degreePiece_congr {φ : homology U δ ι ≃ₗ[(ZMod 2)[X]] homology U' δ' ι'}
    (hφ : ∀ q v, v ∈ degreePiece U δ ι gr c q ↔ φ v ∈ degreePiece U' δ' ι' gr' c' q)
    {p : homology U δ ι → Prop} {p' : homology U' δ' ι' → Prop} (hp : ∀ v, p v ↔ p' (φ v)) :
    (∃ x ∈ degreePiece U δ ι gr (c + t) r, p x) ↔
      ∃ x ∈ degreePiece U' δ' ι' gr' (c' + t) r, p' x := by
  rw [degreePiece_add, degreePiece_add]
  constructor
  · rintro ⟨x, hx, hx'⟩
    exact ⟨φ x, (hφ _ x).1 hx, (hp x).1 hx'⟩
  · rintro ⟨x, hx, hx'⟩
    obtain ⟨x, rfl⟩ := φ.surjective x
    exact ⟨x, (hφ _ x).2 hx, (hp x).2 hx'⟩

/-- The class `v` is `U ^ n` times another one exactly when its image is. -/
theorem exists_pow_smul_iff (φ : homology U δ ι ≃ₗ[(ZMod 2)[X]] homology U' δ' ι') (n : ℕ)
    (v : homology U δ ι) : (∃ w, v = (X ^ n : (ZMod 2)[X]) • w) ↔
      ∃ w, φ v = (X ^ n : (ZMod 2)[X]) • w := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨φ w, map_smul φ _ _⟩
  · rintro ⟨w, hw⟩
    obtain ⟨w, rfl⟩ := φ.surjective w
    exact ⟨w, φ.injective (hw.trans (map_smul φ _ _).symm)⟩

section Q

variable {φ : homology U δ ι ≃ₗ[(ZMod 2)[X]] homology U' δ' ι'}
  (hQ : ∀ v, φ (qMap U δ ι v) = qMap U' δ' ι' (φ v))
include hQ

/-- The class `v` is `U ^ n Q` times another one exactly when its image is. -/
theorem exists_pow_smul_q_iff (n : ℕ) (v : homology U δ ι) :
    (∃ w, v = (X ^ n : (ZMod 2)[X]) • qMap U δ ι w) ↔
      ∃ w, φ v = (X ^ n : (ZMod 2)[X]) • qMap U' δ' ι' w := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨φ w, by rw [map_smul, hQ]⟩
  · rintro ⟨w, hw⟩
    obtain ⟨w, rfl⟩ := φ.surjective w
    exact ⟨w, φ.injective (by rw [map_smul, hQ, hw])⟩

/-- A class is in `Q L` exactly when its image is. -/
theorem mem_qLocalized_iff (v : homology U δ ι) : toLocalized U δ ι v ∈ qLocalized U δ ι ↔
    toLocalized U' δ' ι' (φ v) ∈ qLocalized U' δ' ι' := by
  rw [mem_qLocalized, mem_qLocalized]
  refine exists_congr fun n => ⟨?_, ?_⟩
  · rintro ⟨w, hw⟩
    exact ⟨φ w, by rw [← map_smul, hw, hQ]⟩
  · rintro ⟨w, hw⟩
    obtain ⟨w, rfl⟩ := φ.surjective w
    exact ⟨w, φ.injective (by rw [map_smul, hw, hQ])⟩

end Q

/-- A class vanishes in the localisation exactly when its image does. -/
theorem toLocalized_eq_zero_iff (φ : homology U δ ι ≃ₗ[(ZMod 2)[X]] homology U' δ' ι')
    (v : homology U δ ι) : toLocalized U δ ι v = 0 ↔ toLocalized U' δ' ι' (φ v) = 0 := by
  rw [toLocalized_eq_zero, toLocalized_eq_zero]
  refine exists_congr fun n => ?_
  rw [← map_smul, map_eq_zero_iff φ φ.injective]

/-- The lower correction term is the greatest degree of a class outside `Q L`. -/
theorem isLowerCorrectionTerm_iff_isGreatest : IsLowerCorrectionTerm U δ gr ι c d ↔
    IsGreatest {r | ∃ v ∈ degreePiece U δ ι gr c r,
      toLocalized U δ ι v ∉ qLocalized U δ ι} d := by
  rw [IsLowerCorrectionTerm]
  simp only [exists_degreePiece_iff (p := fun v => toLocalized U δ ι v ∉ qLocalized U δ ι)
    fun h => h (by rw [map_zero]; exact zero_mem _)]

/-- The upper correction term is one more than the greatest degree of a class of `Q L`. -/
theorem isUpperCorrectionTerm_iff_isGreatest : IsUpperCorrectionTerm U δ gr ι c d ↔
    IsGreatest {r | ∃ v ∈ degreePiece U δ ι gr (c + 1) r,
      toLocalized U δ ι v ≠ 0 ∧ toLocalized U δ ι v ∈ qLocalized U δ ι} d := by
  rw [IsUpperCorrectionTerm]
  simp only [exists_degreePiece_iff (p := fun v => toLocalized U δ ι v ≠ 0 ∧
    toLocalized U δ ι v ∈ qLocalized U δ ι) fun h => h.1 (map_zero _), and_assoc, add_assoc]

namespace AreGradedIsomorphic

variable (h : AreGradedIsomorphic U δ gr c ι U' δ' gr' c' ι')
include h

/-- A graded isomorphism keeps the lower correction term. -/
theorem isLowerCorrectionTerm_iff : IsLowerCorrectionTerm U δ gr ι (c + t) d ↔
    IsLowerCorrectionTerm U' δ' gr' ι' (c' + t) d := by
  obtain ⟨φ, hQ, hφ⟩ := h
  rw [isLowerCorrectionTerm_iff_isGreatest, isLowerCorrectionTerm_iff_isGreatest]
  exact iff_of_eq (congrArg (IsGreatest · d) (Set.ext fun r => exists_degreePiece_congr hφ fun v =>
    not_congr (mem_qLocalized_iff hQ v)))

/-- A graded isomorphism keeps the upper correction term. -/
theorem isUpperCorrectionTerm_iff : IsUpperCorrectionTerm U δ gr ι (c + t) d ↔
    IsUpperCorrectionTerm U' δ' gr' ι' (c' + t) d := by
  obtain ⟨φ, hQ, hφ⟩ := h
  rw [isUpperCorrectionTerm_iff_isGreatest, isUpperCorrectionTerm_iff_isGreatest, add_assoc,
    add_assoc]
  exact iff_of_eq (congrArg (IsGreatest · d) (Set.ext fun r => exists_degreePiece_congr hφ fun v =>
    and_congr (not_congr (toLocalized_eq_zero_iff φ v)) (mem_qLocalized_iff hQ v)))

/-- A graded isomorphism keeps the degrees of the first tower. -/
theorem first_eq : {r : ℚ | ∃ v ∈ degreePiece U δ ι gr (c + t) r, ∀ᶠ n : ℕ in atTop,
      (∃ w, v = (X ^ n : (ZMod 2)[X]) • w) ∧ ¬ ∃ w, v = (X ^ n : (ZMod 2)[X]) • qMap U δ ι w} =
    {r : ℚ | ∃ v ∈ degreePiece U' δ' ι' gr' (c' + t) r, ∀ᶠ n : ℕ in atTop,
      (∃ w, v = (X ^ n : (ZMod 2)[X]) • w) ∧
        ¬ ∃ w, v = (X ^ n : (ZMod 2)[X]) • qMap U' δ' ι' w} := by
  obtain ⟨φ, hQ, hφ⟩ := h
  exact Set.ext fun r => exists_degreePiece_congr hφ fun v => eventually_congr <| .of_forall
    fun n => and_congr (exists_pow_smul_iff φ n v) (not_congr (exists_pow_smul_q_iff hQ n v))

/-- A graded isomorphism keeps the degrees of the second tower. -/
theorem second_eq : {r : ℚ | ∃ v ∈ degreePiece U δ ι gr (c + t) r, v ≠ 0 ∧ ∀ᶠ n : ℕ in atTop,
      ∃ w, v = (X ^ n : (ZMod 2)[X]) • qMap U δ ι w} =
    {r : ℚ | ∃ v ∈ degreePiece U' δ' ι' gr' (c' + t) r, v ≠ 0 ∧ ∀ᶠ n : ℕ in atTop,
      ∃ w, v = (X ^ n : (ZMod 2)[X]) • qMap U' δ' ι' w} := by
  obtain ⟨φ, hQ, hφ⟩ := h
  exact Set.ext fun r => exists_degreePiece_congr hφ fun v => and_congr
    (map_ne_zero_iff φ φ.injective).symm <| eventually_congr <| .of_forall fun n =>
      exists_pow_smul_q_iff hQ n v

end AreGradedIsomorphic

end HeegaardFloer.Involutive
