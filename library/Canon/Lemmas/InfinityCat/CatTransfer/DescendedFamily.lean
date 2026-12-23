import Canon.Lemmas.InfinityCat.CatElements.EdgeTransport
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopicDiagrams
import Canon.Lemmas.InfinityCat.CatTransfer.UniverseLifts
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison
import Canon.Lemmas.InfinityCat.SectionsFunctor.Comparison
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.InfinityCat.TransportNaturality

/-!
# A coCartesian family descends along a localisation of its base

Let `L : C ⟶ D` be a localisation of quasicategories at edges along which a coCartesian
fibration over `C` transports by equivalences.  The classifying diagram of the fibration then
inverts these edges, so it extends along `L`, and the elements of the extension are a coCartesian
fibration over `D` whose pullback along `L` is equivalent to the given one over `C`.

## Main results

* `InfinityCat.isInvertibleEdge_app_of_classifying`: the classifying diagram inverts the edges.
* `InfinityCat.exists_descended_coCartesianFibration`: the descended fibration.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open CobordismGeneral.Localisation

namespace InfinityCat

/-- An edge of the infinity-category of infinity-categories whose functor is an equivalence is
invertible. -/
theorem isInvertibleEdge_catInfty_of_isEquivalence {x y : CatInfty.{u} _⦋0⦌} (e : Edge x y)
    (h : IsEquivalence (CatInfty.functor e).hom) : IsInvertibleEdge e := by
  have key : ∀ {A B A' B' : SSet.QCat.{u}} (hA : A' = A) (hB : B = B') (φ : A ⟶ B),
      IsEquivalence (eqToHom hA ≫ φ ≫ eqToHom hB).hom → IsEquivalence φ.hom := by
    rintro A B _ _ rfl rfl φ hφ
    change IsEquivalence (𝟙 _ ≫ φ.hom ≫ 𝟙 _) at hφ
    rw [Category.id_comp, Category.comp_id] at hφ
    exact hφ
  have hs : IsEquivalence (CatInfty.mapOf e.edge).hom := key _ _ _ h
  refine isInvertibleEdge_of_edge_eq ?_
    (CatObj.isInvertibleEdge_ofNerve (A := CatInfty.obj (CatInfty.{u}.δ 1 e.edge))
      (B := CatInfty.obj (CatInfty.{u}.δ 0 e.edge)) _ hs)
  exact (CoherentNerve.eq_ofOrderFunctor_mk₁ (C := CatObj.{u}) e.edge).symm

variable {C X : SSet.{u}} {q : X ⟶ C}

/-- A classifying diagram inverts an edge along which the fibration transports by
equivalences. -/
theorem isInvertibleEdge_app_of_classifying [Quasicategory C]
    {p : SSet.uliftFunctor.{u + 1, u}.obj C ⟶ CatInfty.{u}} {f : catElements p ⟶ X}
    (hf : IsClassifyingEquivalence p q f) (σ : C _⦋1⦌)
    (hσ : ∀ F, IsAssociatedFunctor q (Edge.mk' σ) F → IsEquivalence F) :
    CatInfty.{u}.IsInvertibleEdge (p.app _ ⟨σ⟩) := by
  obtain ⟨hq, he⟩ := hf
  have hp := isCoCartesianFibration_catElementsProj p
  have := hp.1
  have := hq.1
  obtain ⟨hfq, hpres, -⟩ := CatTransfer.exists_inverse_preserving hp hq he
  obtain ⟨G, hG⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp (Edge.mk' σ)
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq (Edge.mk' σ)
  have hsq := IsAssociatedFunctor.areNaturallyEquivalent_comp_fibreMap hq f hfq hpres hG hF
  have : Quasicategory (fibre q (C.δ 1 σ) : SSet.{u}) := quasicategory_fibre q _
  have : Quasicategory (fibre q (C.δ 0 σ) : SSet.{u}) := quasicategory_fibre q _
  have hG' : IsEquivalence G :=
    (he.isEquivalence_fibreMap _).of_comp_right
      (((he.isEquivalence_fibreMap _).comp (hσ F hF)).of_areNaturallyEquivalent hsq.symm)
  have h := areNaturallyEquivalent_fibreInclusion_comp_associated p (Edge.mk' σ) G hG
  have hfun := (isEquivalence_fibreInclusion p (C.δ 0 σ)).of_comp_right
    (((isEquivalence_fibreInclusion p (C.δ 1 σ)).comp hG').of_areNaturallyEquivalent h)
  have : Quasicategory CatInfty.{u} := Straightening.quasicategory_catInfty
  exact (isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_catInfty_of_isEquivalence _ hfun)

/-- Naturally equivalent maps have naturally equivalent lifts to a larger universe. -/
theorem AreNaturallyEquivalent.uliftMap {A B : SSet.{u}} {g g' : A ⟶ B}
    (h : AreNaturallyEquivalent g g') :
    AreNaturallyEquivalent (SSet.uliftFunctor.{u + 1, u}.map g)
      (SSet.uliftFunctor.{u + 1, u}.map g') := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  exact ⟨CatTransfer.uliftTransformation.{u + 1} H,
    (CatTransfer.ι₀_uliftTransformation H).trans (by rw [h₀]),
    (CatTransfer.ι₁_uliftTransformation H).trans (by rw [h₁]),
    CatTransfer.isInvertibleTransformation_uliftTransformation hH⟩

/-- **A coCartesian fibration descends along a localisation of its base at edges along which it
transports by equivalences.** -/
theorem exists_descended_coCartesianFibration [Quasicategory C] {D : SSet.{u}} [Quasicategory D]
    {L : C ⟶ D} {S : C _⦋1⦌ → Prop} (hL : IsLocalizationAt S L) (hq : IsCoCartesianFibration q)
    (hS : ∀ σ, S σ → ∀ F, IsAssociatedFunctor q (Edge.mk' σ) F → IsEquivalence F) :
    ∃ (M : SSet.{u}) (q' : M ⟶ D) (N : SSet.{u}) (t : N ⟶ M) (r : N ⟶ C) (Ψ : N ⟶ X),
      IsCoCartesianFibration q' ∧ IsPullback t r q' L ∧ IsEquivalenceOver r q Ψ := by
  obtain ⟨p, f, hf⟩ := exists_isClassifyingEquivalence hq
  have : Quasicategory CatInfty.{u} := Straightening.quasicategory_catInfty
  obtain ⟨L₀, i, _, hiS, hiL, hi⟩ := CatTransfer.exists_isLocalization_uliftMap.{u, u + 1} S
  obtain ⟨T, hT, hiT⟩ := exists_isEquivalence_of_isLocalizationAt
    (LocalizationExistence.isLocalizationAt_of_liftsInverting i hiS hiL) hL
  obtain ⟨-, -, T', hTT', -⟩ := hT
  obtain ⟨p₀, hp₀⟩ := exists_extension (isLocalizationAt_mem_of_isLocalization hi)
    (inferInstance : Quasicategory CatInfty.{u}) p
    fun e he => isInvertibleEdge_app_of_classifying hf e.down (hS _ he)
  have hLT : AreNaturallyEquivalent (L ≫ T') i := by
    have h := ((areNaturallyEquivalent_of_natEquiv hiT).comp_right T').symm
    refine h.trans ?_
    rw [Category.assoc]
    exact (hTT'.comp_left i).symm.trans (by rw [Category.comp_id]; exact areNaturallyEquivalent_refl _)
  let p' := SSet.uliftFunctor.{u + 1, u}.map T' ≫ p₀
  have hp' : AreNaturallyEquivalent p (SSet.uliftFunctor.{u + 1, u}.map L ≫ p') := by
    refine (areNaturallyEquivalent_of_natEquiv hp₀).symm.trans ?_
    rw [← Category.assoc, ← Functor.map_comp]
    exact hLT.symm.uliftMap.comp_right p₀
  obtain ⟨e, he⟩ := exists_isEquivalenceOver_catElements_of_areNaturallyEquivalent hp'
  have hN := isCoCartesianFibration_catElementsProj (SSet.uliftFunctor.{u + 1, u}.map L ≫ p')
  have := hN.1
  have := (isCoCartesianFibration_catElementsProj p).1
  have := hq.1
  have := quasicategory_of_innerFibration (catElements.proj p)
  have := quasicategory_of_innerFibration (catElements.proj (SSet.uliftFunctor.{u + 1, u}.map L ≫ p'))
  have := quasicategory_of_innerFibration q
  refine ⟨catElements p', catElements.proj p', _, _, _, e ≫ f,
    isCoCartesianFibration_catElementsProj p', isPullback_elementsPull CatObj.forget L p',
    (he.isEquivalence.comp hf.2.isEquivalence).isEquivalenceOver hN hq ?_⟩
  rw [Category.assoc, hf.2.1, he.1]
  rfl

end InfinityCat
