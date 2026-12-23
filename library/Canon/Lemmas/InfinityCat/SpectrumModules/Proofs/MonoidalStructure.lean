import Canon.InfinityCat.SpectrumModules.Proofs
import Canon.Lemmas.InfinityCat.SpectrumModules.Proofs.UnitOfAlgebra
import Canon.Lemmas.InfinityCat.UnitalLifts.EquivalentAlgebras
import Canon.Lemmas.Supplements.AlgebrasUnder.InvertibleObjects

/-!
# The symmetric monoidal structure of spectra

The commutative algebras among presentable infinity-categories whose unit is the sphere spectrum
form a contractible space.  These algebras are the presentably symmetric monoidal
infinity-categories whose underlying infinity-category is that of spectra and whose unit object is
the sphere spectrum, so any two of the latter are equivalent.

See more: Lurie, *Higher algebra*, Proposition 4.8.2.18 and Corollary 4.8.2.19.

## Main results

* `InfinityCat.exists_isEquivalenceOver_of_isContractible`: the unit determines the structure.
* `InfinityCat.areNaturallyEquivalent_of_sphere`: functors out of spectra that agree at the sphere.
* `InfinityCat.exists_isEquivalenceOver_of_sphere`: the structure on spectra is unique.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

/-- Maps that are equivalent vertices of the simplicial set of maps are naturally equivalent. -/
theorem areNaturallyEquivalent_of_vertexIso {K C : SSet.{u}} [Quasicategory C] {F G : K ⟶ C}
    (h : SSet.VertexIso ((ihom K).obj C) (homVertexEquiv K C F) (homVertexEquiv K C G)) :
    AreNaturallyEquivalent F G := by
  have hv (w : K ⟶ C) : homVertexEquiv K C w = MapEdge.mapVertex w :=
    Functor.functorHom_ext fun _ _ => rfl
  rw [hv, hv] at h
  exact areNaturallyEquivalent_of_iso h.some

/-- Equivalent algebras have naturally equivalent diagrams. -/
theorem PrLTensor.areNaturallyEquivalent_algebraDiagram
    {B B' : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}
    (h : SSet.VertexIso (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) B B') :
    AreNaturallyEquivalent (algebraDiagram B) (algebraDiagram B') := by
  have hB (B : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌) :
      B.1 = homVertexEquiv _ _ (algebraSection proj B) :=
    ((homVertexEquiv _ _).apply_symm_apply _).symm
  have key : SSet.VertexIso ((ihom NFin.{u + 1}).obj PrLTensor.{w, u}) B.1 B'.1 :=
    ⟨(hoFunctor.map (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u}).ι).toFunctor.mapIso h.some⟩
  rw [hB, hB] at key
  exact ((areNaturallyEquivalent_of_vertexIso key).comp_right
    (inclusion ≫ CatInftyTimes.product)).comp_left NFin.ofULift

/-- **The unit determines the symmetric monoidal structure.**  Let the algebras among presentable
infinity-categories with unit the object `s` of `T` form a contractible space.  Then any two
presentably symmetric monoidal infinity-categories with underlying infinity-category `T` and unit
object `s` are equivalent. -/
theorem exists_isEquivalenceOver_of_isContractible {T : SSet.{u}} [T.Quasicategory]
    (hT : IsPresentable.{w} T) {s : T _⦋0⦌}
    (h : SSet.IsContractible
      (algebrasWithUnit PrLTensor.proj.{w, u} (PrLTensor.objectOperation hT s)))
    {D D' : SymmetricMonoidalInfinityCategory.{u}} (hD : D.IsPresentablySymmetricMonoidal.{w})
    (hD' : D'.IsPresentablySymmetricMonoidal.{w})
    (hs : ∃ e : (underlying D.proj : SSet.{u}) ⟶ T, IsEquivalence e ∧
      ∀ x, D.IsUnitObject x → SSet.VertexIso T (e.app _ x) s)
    (hs' : ∃ e : (underlying D'.proj : SSet.{u}) ⟶ T, IsEquivalence e ∧
      ∀ x, D'.IsUnitObject x → SSet.VertexIso T (e.app _ x) s) :
    ∃ f : D.total ⟶ D'.total, IsEquivalenceOver D.proj D'.proj f := by
  obtain ⟨B, c, hc⟩ := D.exists_classifyingAlgebra hD
  obtain ⟨B', c', hc'⟩ := D'.exists_classifyingAlgebra hD'
  have : InnerFibration PrLTensor.proj.{w, u} := PrLTensor.innerFibration_proj
  have : Quasicategory (nullaryOperations PrLTensor.proj.{w, u} : SSet.{u + 1}) :=
    quasicategory_fibre ((ihom (Δ[1] : SSet.{u + 1})).map PrLTensor.proj.{w, u}) _
  have := Straightening.quasicategory_catInfty.{u}
  have hBB' := vertexIso_of_isContractible_algebrasWithUnit h
    ((PrLTensor.hasUnit_objectOperation_iff hc hT).2 hs)
    ((PrLTensor.hasUnit_objectOperation_iff hc' hT).2 hs')
  obtain ⟨g, hg⟩ := exists_isEquivalenceOver_catElements_of_areNaturallyEquivalent
    (PrLTensor.areNaturallyEquivalent_algebraDiagram hBB').symm
  have hE := isCoCartesianFibration_catElementsProj (PrLTensor.algebraDiagram B)
  obtain ⟨hD₀, hcD, c₁, hc₁, h₁, h₂⟩ := hc
  refine ⟨c₁ ≫ g ≫ c', CatTransfer.isEquivalenceOver_comp hD₀ hc'.1 ⟨hc₁, c, hcD,
    CatTransfer.areNaturallyEquivalentOver_symm hD₀ h₂,
    CatTransfer.areNaturallyEquivalentOver_symm hE h₁⟩
    (CatTransfer.isEquivalenceOver_comp hE hc'.1 hg hc'.2)⟩

open InfinityFoundations (spectra omegaInfinity)

/-- Functors out of spectra that preserve small colimits and agree at the sphere spectrum are
naturally equivalent. -/
theorem areNaturallyEquivalent_of_sphere {L : infinityCategoryOfSpaces.{w} ⟶ spectra.{w}}
    (hL : IsLeftAdjoint L omegaInfinity.{w}) {C : SSet.{w + 1}} [Quasicategory C]
    (hC : IsPresentable.{w} C) (hCs : SSet.IsStableCategory C) {F G : spectra.{w} ⟶ C}
    (hF : SSet.PreservesSmallColimits.{w} F) (hG : SSet.PreservesSmallColimits.{w} G)
    (h : SSet.VertexIso C (F.app _ (L.app (op ⦋0⦌) SSet.kanComplexNerve.point.{w}))
      (G.app _ (L.app (op ⦋0⦌) SSet.kanComplexNerve.point.{w}))) : AreNaturallyEquivalent F G := by
  have hE := InfinityFoundations.isEquivalence_evalAt_spectra hL C hC hCs
  let v (F : spectra.{w} ⟶ C) (hF : SSet.PreservesSmallColimits.{w} F) :
      (cocontinuousFunctors.{w} spectra.{w} C : SSet.{w + 1}) _⦋0⦌ :=
    ⟨homVertexEquiv _ _ F, (vertex_mem_fullSubcomplex_iff _).2 (by
      change SSet.PreservesSmallColimits.{w} ((homVertexEquiv _ _).symm (homVertexEquiv _ _ F))
      rwa [Equiv.symm_apply_apply])⟩
  have := isEquivalence_hoFunctor_map hE
  have hv (F : spectra.{w} ⟶ C) (hF) (s) : (evalAt C s).app _ (v F hF).1 = F.app _ s := by
    refine Eq.trans (congrArg _ ?_) (evalAt_app_diagramVertex F s)
    exact Functor.functorHom_ext fun _ _ => rfl
  rw [← hv F hF, ← hv G hG] at h
  have key : SSet.VertexIso _ (v F hF) (v G hG) :=
    ⟨(hoFunctor.map ((cocontinuousFunctors.{w} spectra.{w} C).ι ≫ evalAt C _)).toFunctor.preimageIso
      h.some⟩
  exact areNaturallyEquivalent_of_vertexIso
    ⟨(hoFunctor.map (cocontinuousFunctors.{w} spectra.{w} C).ι).toFunctor.mapIso key.some⟩

/-- **The symmetric monoidal structure of spectra is unique.**  Two presentably symmetric monoidal
infinity-categories whose underlying infinity-categories are identified with spectra, the unit
objects with the sphere spectrum, are equivalent, compatibly with these identifications. -/
theorem exists_isEquivalenceOver_of_sphere {L : infinityCategoryOfSpaces.{w} ⟶ spectra.{w}}
    (hL : IsLeftAdjoint L omegaInfinity.{w}) {D D' : SymmetricMonoidalInfinityCategory.{w + 1}}
    (hD : D.IsPresentablySymmetricMonoidal.{w}) (hD' : D'.IsPresentablySymmetricMonoidal.{w})
    {e : (underlying D.proj : SSet.{w + 1}) ⟶ spectra.{w}} (he : IsEquivalence e)
    (hu : ∀ x, D.IsUnitObject x → SSet.VertexIso _ (e.app _ x)
      (L.app (op ⦋0⦌) SSet.kanComplexNerve.point.{w}))
    {e' : (underlying D'.proj : SSet.{w + 1}) ⟶ spectra.{w}} (he' : IsEquivalence e')
    (hu' : ∀ x, D'.IsUnitObject x → SSet.VertexIso _ (e'.app _ x)
      (L.app (op ⦋0⦌) SSet.kanComplexNerve.point.{w})) :
    ∃ (f : D.total ⟶ D'.total) (hf : IsEquivalenceOver D.proj D'.proj f),
      AreNaturallyEquivalent (fibreMap f hf.1 (NFin.pt 1) ≫ e') e := by
  obtain ⟨_, hSp, -, h⟩ := stablePresentableCategories_spectrumModules_proved.{w}
  obtain ⟨f, hf⟩ := exists_isEquivalenceOver_of_isContractible hSp (h L hL).2.2.2.1 hD hD'
    ⟨e, he, hu⟩ ⟨e', he', hu'⟩
  refine ⟨f, hf, ?_⟩
  have hq := D.isSymmetricMonoidal.isCoCartesianFibration
  have hq' := D'.isSymmetricMonoidal.isCoCartesianFibration
  have := hq.1
  have := hq'.1
  have hg := hf.isEquivalence_fibreMap (NFin.pt 1)
  have hgu (x) (hx : D.IsUnitObject x) :
      D'.IsUnitObject ((fibreMap f hf.1 (NFin.pt 1)).app _ x) :=
    Supplements.AlgebrasUnder.isUnitObject_underlyingMap
      ⟨hf.1, (CatTransfer.exists_inverse_preserving hq hq' hf).2.1⟩ hx
  obtain ⟨_, _, G, h₁, h₂⟩ := id he
  have hG : IsEquivalence G := ⟨inferInstance, inferInstance, _, h₂.symm, h₁.symm⟩
  obtain ⟨x, hx⟩ := D.exists_unit_object
  have key : AreNaturallyEquivalent (G ≫ fibreMap f hf.1 (NFin.pt 1) ≫ e') (𝟙 _) := by
    refine areNaturallyEquivalent_of_sphere hL hSp InfinityFoundations.isStableCategory_spectra
      (hG.comp (hg.comp he')).preservesSmallColimits
      (isEquivalence_of_isIso (𝟙 _)).preservesSmallColimits ?_
    have map {X Y : SSet.{w + 1}} (F : X ⟶ Y) {a b : X _⦋0⦌} (h : SSet.VertexIso X a b) :
        SSet.VertexIso Y (F.app _ a) (F.app _ b) := ⟨(hoFunctor.map F).toFunctor.mapIso h.some⟩
    have hx₁ := (vertexIso_app_of_areNaturallyEquivalent h₁ x).some ≪≫ (map G (hu x hx)).some
    exact ⟨(map (fibreMap f hf.1 (NFin.pt 1) ≫ e') ⟨hx₁⟩).some.symm ≪≫ (hu' _ (hgu x hx)).some⟩
  have h₃ := h₁.comp_right (fibreMap f hf.1 (NFin.pt 1) ≫ e')
  have h₄ := key.comp_left e
  simp only [Category.assoc, Category.id_comp, Category.comp_id] at h₃ h₄
  exact h₃.trans h₄

end InfinityCat
