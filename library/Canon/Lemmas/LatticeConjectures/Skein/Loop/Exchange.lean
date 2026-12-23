import Canon.Lemmas.FusionTheory.Spin
import Canon.Lemmas.LatticeConjectures.Skein.Loop.Splittings
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Swings and turns as identities of morphisms

The end of a string that swings over or under an edge exchanges the two factors of its junction:
`braid` gives the exchange with the left factor over, `split_braiding_inv` the exchange with the
right factor over, with the entries of `FusionTheory.crossMatrix` as coefficients. A turn back
multiplies by the twist of the label of the string.
-/

universe w v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace LatticeConjectures.Skein.Splittings

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C} (σ : Splittings B θ S)

/-- A junction followed by the inverse exchange, the right factor over. -/
theorem split_braiding_inv (a b c : M) (ψ : T.V a b c) :
    σ.split a b c ψ ≫ (β_ (S b) (S a)).inv =
      ∑ ψ', star (B.R b a c ψ' ψ) • σ.split b a c ψ' := by
  rw [Iso.comp_inv_eq]
  simp only [Preadditive.sum_comp, Linear.smul_comp, σ.braid, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have h : ∀ φ, ∑ ψ', star (B.R b a c ψ' ψ) * B.R b a c ψ' φ = if ψ = φ then 1 else 0 :=
    fun φ => by
      simpa [Matrix.mul_apply, Matrix.one_apply] using
        congrFun (congrFun (B.conjTranspose_mul_R b a c) ψ) φ
  simp only [h, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

include σ in
/-- The inverse twist of a label is the conjugate of its spin. -/
theorem twist_inv (a : M) :
    θ.inv.app (S a) = star (T.topologicalSpin B a) • 𝟙 (S a) := by
  have h : θ.hom.app (S a) ≫ θ.inv.app (S a) = 𝟙 (S a) := by simp
  rw [σ.twist a, Linear.smul_comp] at h
  erw [Category.id_comp] at h
  rw [← h, smul_smul, B.star_topologicalSpin_mul a, one_smul]

end LatticeConjectures.Skein.Splittings
