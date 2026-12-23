import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.CobordismLow.DimensionOne.FullyDualizable
import Canon.Lemmas.CobordismProgram.Invertible.GroupExamples
import Canon.Lemmas.HigherCat.GammaMonoidComplete

/-!
# Groups have duals

An invertible object of a symmetric monoidal Segal space is dualizable. So an abelian group, seen as
a symmetric monoidal category with only identity morphisms, has duals.

## Main results

* `CobordismLow.DualLink.isDualizable_of_isInvertibleObj`
* `HigherCat.hasDuals_gammaConst_of_addCommGroup`
-/

universe u

open CategoryTheory MonoidalCategory HigherCat

/-- An invertible object of a symmetric monoidal Segal space is dualizable. -/
theorem CobordismLow.DualLink.isDualizable_of_isInvertibleObj
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1} (hC : IsSymmetricMonoidal C)
    {x : (C.obj (1 : ℕ)).Obj} (h : IsInvertibleObj C x) : CobordismLow.IsDualizable hC x := by
  let m : MonoidalCategory (hoCat (C.obj (1 : ℕ))) := (segalDiagram_hoDiagram hC).monoidalCategory
  let s : SymmetricCategory (hoCat (C.obj (1 : ℕ))) :=
    (segalDiagram_hoDiagram hC).symmetricCategory
  obtain ⟨⟨-, τ, ε, -, -, -⟩⟩ := nonempty_inducedComparisons_hoDiagram hC
  obtain ⟨y, p, e, hx, hy, hxy⟩ := h
  obtain ⟨ix⟩ := nonempty_iso_of_isEquivalentObj hx
  obtain ⟨iy⟩ := nonempty_iso_of_isEquivalentObj hy
  obtain ⟨ixy⟩ := nonempty_iso_of_isEquivalentObj hxy
  have hf : (TensorCat.foldMorphism : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) =
      SegalGamma.ofFun ![1, 1] := SegalGamma.hom_ext (by decide)
  have hu : (TensorCat.unitMorphism : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ)) =
      SegalGamma.unitHom (1 : ℕ) := SegalGamma.hom_ext (by decide)
  have t := τ.app (hoCat.mk p)
  have u := ε.app (hoCat.mk e)
  rw [hoCat.map_obj_mk, ← hu] at u
  simp only [Functor.comp_obj, Functor.prod'_obj, hoCat.map_obj_mk] at t
  rw [← hf] at t
  let i : hoCat.mk x ⊗ hoCat.mk y ≅ 𝟙_ (hoCat (C.obj (1 : ℕ))) :=
    (ix.symm ⊗ᵢ iy.symm) ≪≫ t ≪≫ ixy ≪≫ u.symm
  obtain ⟨q, -, -⟩ := ExactPairing.exists_of_tensorIso i.symm ((β_ _ _) ≪≫ i)
  exact (isDualizable_iff_hasRightDual hC x).2 ⟨@HasRightDual.mk _ _ m _ _ q⟩

/-- An abelian group, seen as a symmetric monoidal category with only identity morphisms, has
duals. -/
theorem HigherCat.hasDuals_gammaConst_of_addCommGroup (G : Type u) [AddCommGroup G] :
    HasDuals ((gammaConst 1).obj (AddCommMonCat.of G)) :=
  (CobordismLow.DualLink.hasDuals_iff_forall_isDualizable
    (isSymmetricMonoidalComplete_gammaConst 1 G).1).2 fun x =>
      CobordismLow.DualLink.isDualizable_of_isInvertibleObj _
        (CobordismProgram.isInvertibleObj_gammaConst_of_addCommGroup G x)
