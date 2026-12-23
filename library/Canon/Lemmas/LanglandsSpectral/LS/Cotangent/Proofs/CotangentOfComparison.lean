import Canon.Lemmas.InfinityCat.EquivalenceOverOfFibres
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationFibration
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.ComplexArrows
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.LoopsModel
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.LoopsNaturality

/-!
# A cotangent space from a comparison with the loops model

If the deformations of a point over a field are local over modules and the arrows out of a
complex of projectives map to their loops model, weakly equivalently on normalised chains, the
complex is a cotangent space at the point.

## Main results

* `LanglandsSpectral.isCotangentSpace_of_comparison`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
open DerivedGeometry.Prestack (deformations)
open DerivedGeometry.CotangentSpacePoint (pointVertex)

namespace LanglandsSpectral

/-- A pulled back map is a weak equivalence on the fibre over a vertex where the map is one. -/
theorem isWeakEquivalence_overFibreMap_pullbackMap {A B : SSet.{u}} {D D' : Over B} (r : D ⟶ D')
    (w : A ⟶ B) (a : A _⦋0⦌) (h : HigherCat.IsWeakEquivalence (overFibreMap r (w.app _ a))) :
    HigherCat.IsWeakEquivalence (overFibreMap (pullbackMap r w) a) := by
  let φ := fibreMapAlong (X := pullbackOver w D) (Y := D) (pullback.fst D.hom w)
    (pullback.condition (f := D.hom)) a
  let φ' := fibreMapAlong (X := pullbackOver w D') (Y := D') (pullback.fst D'.hom w)
    (pullback.condition (f := D'.hom)) a
  have e : overFibreMap (pullbackMap r w) a ≫ φ' = φ ≫ overFibreMap r (w.app _ a) := by
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, Category.assoc, fibreMapAlong_fst, pathFibreProduct.overFibreMap_comp_fst,
      pathFibreProduct.overFibreMap_comp_fst_assoc, fibreMapAlong_fst_assoc]
    exact congrArg (_ ≫ ·) (pullbackMap_fst r w)
  exact HigherCat.IsWeakEquivalence.of_comp_right
    (HigherCat.isWeakEquivalence_of_isIso φ')
    (e ▸ (HigherCat.isWeakEquivalence_of_isIso φ).comp h)

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k} {Y : Prestack k}
  {σ : Y.points _⦋0⦌}

/-- The arrows out of a complex on normalised chains are the maps out of it. -/
def complexArrowsChainsIso (L : ChainComplex (ModuleCat.{u} K) ℤ) :
    pullbackOver (nerveMap (normalisedChains K)) (complexArrows L) ≅
      Over.mk (mapsFrom.proj L) :=
  Over.isoMk (pullbackLeftPullbackSndIso (underVertex.forget (complexVertex L)) (toComplexes K)
    (nerveMap (normalisedChains K))) (pullbackLeftPullbackSndIso_hom_snd _ _ _)

/-- **A comparison with the loops model makes a complex a cotangent space.** -/
theorem isCotangentSpace_of_comparison (hσ : Y.proj.app _ σ = pointVertex K)
    (L : ChainComplex (ModuleCat.{u} K) ℤ) (hproj : ∀ i, Projective (L.X i))
    (hbd : ∃ n : ℤ, ∀ i < n, IsZero (L.X i))
    (h : IsLocalOverModules (deformationsOver K Y σ))
    (s : Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) ⟶
      deformationsOver K Y σ)
    (g : complexArrows L ⟶ loopsModel s)
    (hg : ∀ M, HigherCat.IsWeakEquivalence
      (overFibreMap g (objectVertex ((normalisedChains K).obj M)))) :
    Prestack.IsCotangentSpace K Y σ L := by
  let N : (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}) ⟶
      nerve (ChainComplex (ModuleCat.{u} K) ℤ) := nerveMap (normalisedChains K)
  obtain ⟨e, he⟩ := h.exists_loopsModel_comparison s
  have hA : leftFibrations (pullbackOver N (complexArrows L)).hom :=
    MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _
      (leftFibrations_complexArrows L)
  have hc : ∀ b, HigherCat.IsWeakEquivalence (overFibreMap (pullbackMap g N ≫ e) b) := fun b => by
    rw [pathFibreProduct.overFibreMap_comp_eq]
    obtain ⟨M, rfl⟩ := ComposableArrows.mk₀_surjective b
    refine (isWeakEquivalence_overFibreMap_pullbackMap g N _ ?_).comp (he _)
    exact (congrArg (fun x => HigherCat.IsWeakEquivalence (overFibreMap g x))
      (ComposableArrows.ext₀ rfl : N.app (op ⦋0⦌) (ComposableArrows.mk₀ M) =
        objectVertex ((normalisedChains K).obj M))).mpr (hg M)
  obtain ⟨f, hf⟩ := exists_fibrewiseInverse hA (leftFibrations_deformationsOver hσ)
    (pullbackMap g N ≫ e) hc
  let i := complexArrowsChainsIso L
  have hi : IsIso i.hom.left := inferInstanceAs (IsIso ((Over.forget _).map i.hom))
  refine ⟨hσ, hproj, hbd, (f ≫ i.hom).left,
    isEquivalenceOver_of_isWeakEquivalence_fibres (X := deformationsOver K Y σ)
      (Y := Over.mk (mapsFrom.proj L)) (leftFibrations_deformationsOver hσ)
      (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _
        (underVertex.leftFibrations_forget (complexVertex L))) (f ≫ i.hom) fun b => ?_⟩
  rw [pathFibreProduct.overFibreMap_comp_eq]
  exact (hf b).comp (HigherCat.isWeakEquivalence_of_isIso (overFibreMap i.hom b))

end LanglandsSpectral

end
