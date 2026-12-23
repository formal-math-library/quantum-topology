import Canon.Lemmas.Ostrik.Morita
import Canon.Lemmas.Bimod.FPdimCat
import Canon.Lemmas.TensorCat.FPdimCatEquivalence
import Canon.Lemmas.TensorCat.FPdimCatOne

/-!
# Bimodules over an algebra of the vector spaces

If `A` is the category of bimodules over a connected special Frobenius algebra of a fusion
category `D` tensor equivalent to the vector spaces, then `A` is tensor equivalent to the
vector spaces: the two categories have the same Frobenius–Perron dimension, and a fusion
category of Frobenius–Perron dimension `1` is the category of vector spaces.

* `TensorCat.IsAlgebraDual.isTensorEquivalent_fgModuleCat`.
-/

universe w v u u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]

omit [CharZero k] in
attribute [local instance] fgModuleCat_isFusion in
/-- The bimodules over a connected special Frobenius algebra of the vector spaces are the
vector spaces. -/
theorem IsAlgebraDual.isTensorEquivalent_fgModuleCat
    {A : Type u₂} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
    {D : Type (max u v)} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [IsFusion k D] (h : IsAlgebraDual k A D)
    (hD : IsTensorEquivalent k D (FGModuleCat.{w} k)) :
    IsTensorEquivalent k A (FGModuleCat.{w} k) := by
  obtain ⟨_, _, _, _, _, B, -, -, hfus, hAB⟩ := h
  have h1 : FPdimCat k (BimodCatB B) = 1 := by
    rw [BimodCatB.FPdimCat_eq k B, FPdimCat_eq_of_isTensorEquivalent k hD,
      FrobeniusPerron.FPdimCat_fgModuleCat]
  exact hAB.trans (isTensorEquivalent_fgModuleCat_of_FPdimCat_eq_one k h1)

end TensorCat
