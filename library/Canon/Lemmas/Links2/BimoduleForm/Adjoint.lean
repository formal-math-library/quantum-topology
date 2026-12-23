import Canon.Lemmas.Subfactor.BimoduleTensor
import Canon.Subfactor.InnerProductBimodule

/-!
# Adjoints of maps between bimodules with inner products

A map `f : X ⟶ Y` of bimodules with inner products with values in the algebra, which have finite
frames, has exactly one adjoint: for a frame `u` of `X` it is `y ↦ ∑ u i ⟨f (u i), y⟩`.
-/

open CategoryTheory TensorProduct MulOpposite Subfactor

universe u

namespace Published2.BimoduleForm

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A] {X Y : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)}

theorem map_add_right (φ : BimodPairing X) (x y z : X) : φ x (y + z) = φ x y + φ x z :=
  φ.2.1 x y z

theorem map_smul_right (φ : BimodPairing X) (x y : X) (a b : A) :
    φ x ((a ⊗ₜ[ℂ] op b) • y) = φ ((star a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • x) y * b := by
  have h : a ⊗ₜ[ℂ] op b = ((1 : A) ⊗ₜ[ℂ] op b) * (a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rw [h, mul_smul, φ.2.2.1, φ.2.2.2.2.1, star_star]

theorem star_apply (φ : BimodPairing X) (x y : X) : star (φ x y) = φ y x :=
  φ.2.2.2.1 x y

theorem map_sum_right (φ : BimodPairing X) {ι : Type*} (s : Finset ι) (x : X) (y : ι → X) :
    φ x (∑ i ∈ s, y i) = ∑ i ∈ s, φ x (y i) :=
  map_sum (AddMonoidHom.mk' (φ x) (map_add_right φ x)) y s

theorem exists_frame (φ : BimodPairing X) : ∃ (ι : Type) (_ : Fintype ι) (u : ι → X),
    ∀ x, ∑ i, ((1 : A) ⊗ₜ[ℂ] op (φ (u i) x)) • u i = x :=
  φ.2.2.2.2.2

/-- The inner product is non-degenerate. -/
theorem ext_right (φ : BimodPairing X) {x y : X} (h : ∀ z, φ z x = φ z y) : x = y := by
  obtain ⟨ι, _, u, hu⟩ := exists_frame φ
  rw [← hu x, ← hu y]
  simp only [h]

/-- A map of bimodules with inner products has exactly one adjoint. -/
theorem existsUnique_adjoint (φ : BimodPairing X) (ψ : BimodPairing Y) (f : X ⟶ Y) :
    ∃! g : Y ⟶ X, ∀ (y : Y) (x : X), φ (g.hom y) x = ψ y (f.hom x) := by
  obtain ⟨ι, _, u, hu⟩ := exists_frame φ
  let g (y : Y) : X := ∑ i, ((1 : A) ⊗ₜ[ℂ] op (ψ (f.hom (u i)) y)) • u i
  have hg (x : X) (y : Y) : φ x (g y) = ψ (f.hom x) y := by
    have h1 : ψ y (f.hom x) = ∑ i, ψ y (f.hom (u i)) * φ (u i) x := by
      conv_lhs => rw [← hu x, map_sum, map_sum_right]
      simp only [map_smul, ψ.2.2.1]
    rw [← star_apply ψ, h1, map_sum_right, star_sum]
    simp only [star_mul, star_apply, φ.2.2.1]
  let G : Y ⟶ X := bimodTensor.homOfPure
    (AddMonoidHom.mk' g fun y z => ext_right φ fun x => by
      rw [map_add_right, hg, hg, hg, map_add_right])
    (fun a b y => ext_right φ fun x => by
      change φ x (g ((a ⊗ₜ[ℂ] b) • y)) = φ x ((a ⊗ₜ[ℂ] op b.unop) • g y)
      rw [hg, map_smul_right, hg, map_smul, ← map_smul_right, op_unop])
  refine ⟨G, fun y x => ?_, fun G' hG' => ?_⟩
  · rw [← star_apply, ← star_apply ψ]
    exact congrArg star (hg x y)
  · ext y
    refine ext_right φ fun x => ?_
    rw [← star_apply, hG', star_apply]
    exact (hg x y).symm

end Published2.BimoduleForm
