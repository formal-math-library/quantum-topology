/-
The representations of the orthogonal and symplectic groups with the label `[2, 1]`.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.DeterminationClassical
import Canon.Lemmas.KazhdanWenzl.HookLabel

/-!
# The label `[2, 1]` for the classical groups

* `TubaWenzl.exists_isHookObject_orthogonal`, `TubaWenzl.exists_isHookObject_symplectic`: for
  `O(N)`, `3 ≤ N`, and for `Sp(2m)`, `2 ≤ m`, there is a hook object.
-/

open CategoryTheory MonoidalCategory TensorCat

universe v u

namespace TubaWenzl

/-- With the label `[2, 1]` there is a hook object. -/
theorem IsBoxRuleLabelling.exists_isHookObject {A : Type u} [Category.{v} A] [Preadditive A]
    [Linear ℂ A] [MonoidalCategory A] [IsTensor ℂ A] {S : Set YoungDiagram} {X : YoungDiagram → A}
    (h : IsBoxRuleLabelling S X) (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S) (h₂₁ : hookThree ∈ S) {V : A}
    (e : X oneBox ≅ V) : ∃ W, IsHookObject V W := by
  obtain ⟨sW, hW, Y, Z, sY, sZ, hYZ, hY, hZ, hWY, hWZ⟩ :=
    (isHookObject_iff_nonempty_iso h h₂ h₁₁ h₂₁ _).2 ⟨Iso.refl _⟩
  have move {T U : A} (h : Nontrivial (T ⟶ U ⊗ X oneBox)) : Nontrivial (T ⟶ U ⊗ V) :=
    ((Iso.refl _).homCongr (whiskerLeftIso U e)).symm.nontrivial
  have sq {T : A} (h : Nontrivial (T ⟶ X oneBox ⊗ X oneBox)) : Nontrivial (T ⟶ V ⊗ V) :=
    ((Iso.refl _).homCongr (e ⊗ᵢ e)).symm.nontrivial
  exact ⟨_, sW, ⟨fun i => hW.false (i ≪≫ e.symm)⟩, Y, Z, sY, sZ, hYZ, sq hY, sq hZ, move hWY,
    move hWZ⟩

/-- **The orthogonal groups.** For `3 ≤ N` the vector representation of `O(N)` has a hook object. -/
theorem exists_isHookObject_orthogonal {N : ℕ} (hN : 3 ≤ N) :
    ∃ W, IsHookObject
      (⟨FDRep.vector (Matrix.orthogonalGroup (Fin N) ℂ).subtype, FDRep.isPolynomial_vector _⟩ :
        (FDRep.IsPolynomial (Matrix.orthogonalGroup (Fin N) ℂ).subtype).FullSubcategory) W := by
  have := isTensor_polynomial (isSemisimpleRepresentation_orthogonal N)
    (exists_inv_polynomial_orthogonal N)
  have := isSemisimple_polynomial (isSemisimpleRepresentation_orthogonal N)
  let 𝒞 := BraidedCategorification.self ℂ
    (FDRep.IsPolynomial (Matrix.orthogonalGroup (Fin N) ℂ).subtype).FullSubcategory
  obtain ⟨L, hL, ⟨e⟩, -⟩ := exists_determined_labelling_orthogonal hN 𝒞 𝒞
    ⟨FDRep.vector _, FDRep.isPolynomial_vector _⟩ rfl
  obtain ⟨h₂, h₁₁, -, h₂₁, -⟩ := threeBoxes_permissibleOrthogonal hN
  exact hL.exists_isHookObject h₂ h₁₁ h₂₁ e

/-- **The symplectic groups.** For `2 ≤ m` the vector representation of `Sp(2m)` has a hook
object. -/
theorem exists_isHookObject_symplectic {m : ℕ} (hm : 2 ≤ m) :
    ∃ W, IsHookObject
      (⟨FDRep.vector (Matrix.symplecticGroup (Fin m) ℂ).subtype, FDRep.isPolynomial_vector _⟩ :
        (FDRep.IsPolynomial (Matrix.symplecticGroup (Fin m) ℂ).subtype).FullSubcategory) W := by
  have := isTensor_polynomial (isSemisimpleRepresentation_symplectic m)
    (exists_inv_polynomial_symplectic m)
  have := isSemisimple_polynomial (isSemisimpleRepresentation_symplectic m)
  let 𝒞 := BraidedCategorification.self ℂ
    (FDRep.IsPolynomial (Matrix.symplecticGroup (Fin m) ℂ).subtype).FullSubcategory
  obtain ⟨L, hL, ⟨e⟩, -⟩ := exists_determined_labelling_symplectic hm 𝒞 𝒞
    ⟨FDRep.vector _, FDRep.isPolynomial_vector _⟩ rfl
  obtain ⟨h₂, h₁₁, -, h₂₁, -⟩ := threeBoxes_permissibleSymplectic hm
  exact hL.exists_isHookObject h₂ h₁₁ h₂₁ e

end TubaWenzl
