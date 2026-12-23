import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableCalculus
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.TensorInverse
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.TwistedKernel

/-!
# Tensoring with a line bundle on homotopy categories

Tensoring with a line bundle is an autoequivalence of the homotopy category of sheaves, and it
commutes with pullback, the line bundle being replaced by any sheaf with the class of its
pullback.  Sheaves of one class have naturally equivalent tensoring functors.

## Main definitions and results

* `LanglandsTheory.twist`: tensoring with a sheaf on homotopy categories.
* `LanglandsTheory.isEquivalence_twist`: for a line bundle it is an equivalence.
* `LanglandsTheory.nonempty_twist_comp_sheafPullback_iso`: it commutes with pullback.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral.RK1

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {X Y : Prestack k}

/-- Tensoring with a sheaf, on homotopy categories. -/
abbrev twist
    (T : (QCoh X : SSet.{u + 1}) ⊗ (QCoh X : SSet.{u + 1}) ⟶ (QCoh X : SSet.{u + 1}))
    (K : (QCoh X : SSet.{u + 1}) _⦋0⦌) : qcohHo.obj (op X) ⥤ qcohHo.obj (op X) :=
  (hoFunctor.map (lift (𝟙 _) (SSet.const K) ≫ T)).toFunctor

include hq in
/-- **Tensoring with a line bundle is an autoequivalence.** -/
theorem isEquivalence_twist
    {T : (QCoh X : SSet.{u + 1}) ⊗ (QCoh X : SSet.{u + 1}) ⟶ (QCoh X : SSet.{u + 1})}
    (hT : (qcohMonoidal hq X).IsTensorProduct T) {K : (QCoh X : SSet.{u + 1}) _⦋0⦌}
    (hK : IsLineBundle X K) : (twist T K).IsEquivalence := by
  obtain ⟨-, K', -, h⟩ := isLineBundle_iff_sheafClass.1 hK
  obtain ⟨e⟩ := sheafClass_mul_eq_one_iff.1 h
  exact isEquivalence_hoFunctor_map
    (LanglandsSpectral.RankOne.isEquivalence_tensor_const (C := qcohMonoidal hq X) hT e)

include hq in
/-- Sheaves of one class have naturally equivalent tensoring functors. -/
theorem areNaturallyEquivalent_tensor_of_sheafClass_eq
    {T : (QCoh X : SSet.{u + 1}) ⊗ (QCoh X : SSet.{u + 1}) ⟶ (QCoh X : SSet.{u + 1})}
    {K K' : (QCoh X : SSet.{u + 1}) _⦋0⦌} (h : sheafClass K = sheafClass K') :
    AreNaturallyEquivalent (lift (𝟙 _) (SSet.const K) ≫ T) (lift (𝟙 _) (SSet.const K') ≫ T) := by
  have : Quasicategory (QCoh X : SSet.{u + 1}) := (underlyingQCat (qcohMonoidal hq X)).property
  obtain ⟨e, he⟩ := exists_edge_of_sheafClass_eq hq h
  exact (areNaturallyEquivalent_lift (areNaturallyEquivalent_refl _)
    (areNaturallyEquivalent_const_of_edge e he)).comp_right T

include hq in
/-- **Tensoring commutes with pullback.** -/
theorem nonempty_twist_comp_sheafPullback_iso (f : X ⟶ Y)
    {S : (QCoh Y : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1})}
    (hS : (qcohMonoidal hq Y).IsTensorProduct S)
    {T : (QCoh X : SSet.{u + 1}) ⊗ (QCoh X : SSet.{u + 1}) ⟶ (QCoh X : SSet.{u + 1})}
    (hT : (qcohMonoidal hq X).IsTensorProduct T)
    {K : (QCoh Y : SSet.{u + 1}) _⦋0⦌} {K' : (QCoh X : SSet.{u + 1}) _⦋0⦌}
    (h : sheafClass K' = pullbackClass f (sheafClass K)) :
    Nonempty (twist S K ⋙ sheafPullback f ≅ sheafPullback f ⋙ twist T K') := by
  have : Quasicategory (QCoh X : SSet.{u + 1}) := (underlyingQCat (qcohMonoidal hq X)).property
  have : Quasicategory (QCoh Y : SSet.{u + 1}) := (underlyingQCat (qcohMonoidal hq Y)).property
  have hK := (areNaturallyEquivalent_tensor_of_sheafClass_eq hq (T := T)
    (h.trans (pullbackClass_sheafClass f K))).comp_left (underlyingPullback f)
  obtain ⟨i⟩ := ((hK.trans
    (areNaturallyEquivalent_pullback_tensor_const hq f K hS hT))).symm.nonempty_iso_hoFunctor
  exact ⟨eqToIso (congrArg Cat.Hom.toFunctor
      (hoFunctor.map_comp (lift (𝟙 _) (SSet.const K) ≫ S) (underlyingPullback f))).symm ≪≫
    i ≪≫ eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp (underlyingPullback f) _))⟩

end LanglandsTheory
