import Canon.Lemmas.DerivedGeometry.EmptyQCohTensor
import Canon.Lemmas.DerivedGeometry.ZeroSheafPoint
import Canon.Lemmas.InfinityCat.AdjunctionIdRetract
import Canon.Lemmas.InfinityCat.UnitVertexExists
import Canon.Lemmas.FurtherNotions.ModuleUnit.Sheaves
import Canon.Lemmas.FurtherNotions.ModuleUnit.ZeroModule

/-!
# The tensor product of complexes with themselves is not zero

The sheaves on a prestack without points are the zero module over complexes.  Pairs of sheaves have
a functor to them that is bilinear over complexes, but for sheaves on the point, which are the
complexes, it does not exhibit the tensor product.

## Main results

* `FurtherNotions.exists_isBilinearFunctor_of_isEmpty`
* `FurtherNotions.not_isTensorProductOverVect_of_isEmpty`
-/

universe w u

open CategoryTheory SSet Simplicial Limits InfinityCat

/-- The pointed finite sets, as a module over anything above them, are the zero module. -/
theorem InfinityCat.functorModule.isPullback_of_isIso {V B : SSet.{u}} (q : B ⟶ NFin.{u}) [IsIso q]
    (f : V ⟶ B) :
    IsPullback (functorModule.toAlgebra q f) (functorModule.toBase q f) (f ≫ q)
      NMarked.collapse := by
  have : IsIso (coCartesianArrows q).ι := by
    rw [show coCartesianArrows q = ⊤ from eq_top_iff.2 fun Δ x _ => fun w _ σ₀ τ h _ =>
      ⟨τ ≫ inv q, by rw [← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id], by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩]
    infer_instance
  have : IsIso (selfModule.toBase q) := by
    unfold selfModule.toBase
    infer_instance
  exact (IsPullback.of_hasPullback (selfModule.toAlgebra q) f).flip.of_iso (Iso.refl _)
    (Iso.refl _) (asIso (selfModule.toBase q)) (asIso q) (by simp [functorModule.toAlgebra])
    (by simp [functorModule.toBase]) (by simp) (selfModule.toAlgebra_comp q)

namespace FurtherNotions

open DerivedGeometry DerivedGeometry.Prestack

attribute [local instance] quasicategory_dgAlgebra

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- The sheaves on a prestack without points are the zero module over complexes. -/
theorem isPullback_sheafModule_of_isEmpty (hY : ∀ d, IsEmpty (Y.points.obj d)) :
    IsPullback (functorModule.toAlgebra (qcohProj Y) (Prestack.pullback (toPoint Y)))
      (functorModule.toBase (qcohProj Y) (Prestack.pullback (toPoint Y))) (qcohProj (point k))
        NMarked.collapse := by
  have := isIso_qcohProj_of_isEmpty hY
  have h := functorModule.isPullback_of_isIso (qcohProj Y) (Prestack.pullback (toPoint Y))
  rwa [pullback_proj] at h

/-- **Pairs of sheaves have a functor to the sheaves on a prestack without points that is bilinear
over complexes.** -/
theorem exists_isBilinearFunctor_of_isEmpty (X X' : Prestack k)
    (hY : ∀ d, IsEmpty (Y.points.obj d)) :
    ∃ P : sheafPairs X X' ⟶ sheafModule Y, modulePairs.IsBilinearFunctor.{w}
      (functorModule.toBase (qcohProj X) (Prestack.pullback (toPoint X)))
      (functorModule.toAlgebra (qcohProj X) (Prestack.pullback (toPoint X)))
      (functorModule.toBase (qcohProj X') (Prestack.pullback (toPoint X')))
      (functorModule.toAlgebra (qcohProj X') (Prestack.pullback (toPoint X')))
      (functorModule.toBase (qcohProj Y) (Prestack.pullback (toPoint Y)))
      (functorModule.toAlgebra (qcohProj Y) (Prestack.pullback (toPoint Y))) P := by
  have hq := isCoCartesianFamily_moduleFamilyProj k
  exact exists_isBilinearFunctor_zeroModule
    (isCommutativeModule_functorModule (isSymmetricMonoidal_qcohProj hq _)
      (isSymmetricMonoidal_qcohProj hq X) (isSymMonFunctor_pullback hq (toPoint X)))
    (isCommutativeModule_functorModule (isSymmetricMonoidal_qcohProj hq _)
      (isSymmetricMonoidal_qcohProj hq X') (isSymMonFunctor_pullback hq (toPoint X')))
    (isPullback_sheafModule_of_isEmpty hY)

/-- **The sheaves on a prestack without points are not the tensor product over complexes of the
complexes with themselves.** -/
theorem not_isTensorProductOverVect_of_isEmpty [Nontrivial k]
    (hY : ∀ d, IsEmpty (Y.points.obj d)) (P : sheafPairs (point k) (point k) ⟶ sheafModule Y) :
    ¬ IsTensorProductOverVect P := fun hP => by
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have h := isSymmetricMonoidal_qcohProj hq (point k)
  obtain ⟨P', hP'⟩ := exists_isTensorProductOverVect_of_isPerfectStack (isPerfectStack_point k)
  have h₁ := isEquivalence_functorModuleFamily_zero h h
    (isSymMonFunctor_pullback hq (toPoint (point k)))
  have h₂ : IsEquivalence (ZeroCategory.isTerminalPoint.from (QCoh (point k) : SSet.{u + 1})) :=
    h₁.of_comp_left ((congrArg IsEquivalence (ZeroCategory.isTerminalPoint.hom_ext _ _)).mpr
      (hP.isUniversalBilinear.isEquivalence_toPoint (isPullback_sheafModule_of_isEmpty hY)
        hP'.isUniversalBilinear))
  obtain ⟨o, ho⟩ := h.exists_isUnitVertex
  have := h₂.1
  have hi := nonempty_hoObj_iso_of_areNaturallyEquivalent
    (areNaturallyEquivalent_of_isEquivalence_toPoint h₂ (SSet.const o)
      (SSet.const (zeroSheaf (point k)))) (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u + 1}) _⦋0⦌)
  rw [InfinityCat.const_app_vertex, InfinityCat.const_app_vertex] at hi
  exact ZeroOnPoint.not_isTensorOf_empty_of_iso hi.some
    (ZeroOnPoint.isTensorOf_empty_of_isUnitVertex ho)

end FurtherNotions
