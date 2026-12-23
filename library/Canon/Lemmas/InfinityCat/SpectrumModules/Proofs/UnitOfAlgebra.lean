import Canon.Bridge.Proofs.InfinityCat.PrLTensor.ClassifyingAlgebra
import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.UnitValue
import Canon.Lemmas.InfinityCat.FullyFaithfulLeftAdjointValues
import Canon.Lemmas.InfinityCat.SpectrumModules.Proofs.NullaryOperations
import Canon.Lemmas.InfinityCat.UnitObjectExists

/-!
# The unit of an algebra among presentable infinity-categories

A commutative algebra among presentable infinity-categories classifies a symmetric monoidal
infinity-category.  The unit of the algebra, an object of a presentable infinity-category, is the
unit object of the symmetric monoidal infinity-category.

## Main results

* `InfinityCat.PrLTensor.exists_values`: the values of the diagram of an algebra.
* `InfinityCat.PrLTensor.hasUnit_objectOperation_iff`: the unit of an algebra.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat.PrLTensor

variable {B : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}
  {D : SymmetricMonoidalInfinityCategory.{u}} {c : catElements (algebraDiagram B) ⟶ D.total}

/-- The values of the diagram of an algebra are, along the classifying equivalence, the fibres, and
the functors of the diagram are the transports. -/
theorem exists_values (hc : IsClassifyingEquivalence (algebraDiagram B) D.proj c) :
    ∃ ε : ∀ s : NFin.{u} _⦋0⦌, (CatInfty.obj ((algebraDiagram B).app _ (ULift.up s))).obj ⟶
        (fibre D.proj s : SSet.{u}),
      (∀ s, IsEquivalence (ε s)) ∧ ∀ (s t : NFin.{u} _⦋0⦌) (a : Edge s t)
        (P : (fibre D.proj s : SSet.{u}) ⟶ fibre D.proj t), IsAssociatedFunctor D.proj a P →
          AreNaturallyEquivalent (ε s ≫ P) (diagramFunctor (algebraSection proj B) a ≫ ε t) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hE := isCoCartesianFibration_catElementsProj (algebraDiagram B)
  have := hE.1
  have := hc.1.1
  obtain ⟨hf, hpres, -⟩ := CatTransfer.exists_inverse_preserving hE hc.1 hc.2
  refine ⟨fun s => elements.fibreInclusion CatObj.forget (algebraDiagram B) s ≫ fibreMap c hf s,
    fun s => (isEquivalence_fibreInclusion (algebraDiagram B) s).comp
      (hc.2.isEquivalence_fibreMap s), fun s t a P hP => ?_⟩
  have : Quasicategory (fibre D.proj t : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨F, hF⟩ := hE.exists_isAssociatedFunctor a
  have h₁ := (areNaturallyEquivalent_of_natEquiv
    (natEquiv_fibreMap_comp_associated hE hc.1 hf hpres a hF hP)).comp_left
      (elements.fibreInclusion CatObj.forget (algebraDiagram B) s)
  have h₂ := (areNaturallyEquivalent_fibreInclusion_comp_associated (algebraDiagram B) a F
    hF).comp_right (fibreMap c hf t)
  exact h₁.trans h₂

/-- The unit of an algebra is, up to an equivalence, the unit of the symmetric monoidal
infinity-category that it classifies. -/
theorem exists_isEquivalence_of_hasUnit (hc : IsClassifyingEquivalence (algebraDiagram B) D.proj c)
    {T : SSet.{u}} [T.Quasicategory] (hT : IsPresentable.{w} T) {s : T _⦋0⦌}
    (h : HasUnit proj.{w, u} B (objectOperation hT s)) :
    ∃ e : T ⟶ (underlying D.proj : SSet.{u}), IsEquivalence e ∧
      ∀ x, D.IsUnitObject x → SSet.VertexIso _ (e.app _ s) x := by
  obtain ⟨ε, hε, hnat⟩ := exists_values hc
  obtain ⟨ψ, v, hψ, e₀, he₀⟩ := exists_unitValue hT s B h
  obtain ⟨x', hx', e₁, he₁⟩ := D.exists_isUnitObject_of_values (ε (NFin.pt 0)) (ε (NFin.pt 1))
    (diagramFunctor (algebraSection proj B) (NFin.fold 0)) (hnat _ _ _) v
  refine ⟨ψ ≫ ε (NFin.pt 1), hψ.comp (hε _), fun x hx => ?_⟩
  obtain ⟨i⟩ := hx'.nonempty_iso hx
  obtain ⟨i₀⟩ := nonempty_hoIso_of_edge _ (he₀.map (ε (NFin.pt 1)))
  obtain ⟨i₁⟩ := nonempty_hoIso_of_edge _ he₁
  exact ⟨i₀.symm ≪≫ i₁.symm ≪≫ i⟩

/-- **The unit of an algebra among presentable infinity-categories.**  Let the algebra `B` classify
the symmetric monoidal infinity-category `D`.  Then the object `s` of `T` is the unit of `B` exactly
when an equivalence from the underlying infinity-category of `D` to `T` carries the unit objects of
`D` to `s`. -/
theorem hasUnit_objectOperation_iff (hc : IsClassifyingEquivalence (algebraDiagram B) D.proj c)
    {T : SSet.{u}} [T.Quasicategory] (hT : IsPresentable.{w} T) {s : T _⦋0⦌} :
    HasUnit proj.{w, u} B (objectOperation hT s) ↔
      ∃ e : (underlying D.proj : SSet.{u}) ⟶ T, IsEquivalence e ∧
        ∀ x, D.IsUnitObject x → SSet.VertexIso T (e.app _ x) s := by
  have map {X Y : SSet.{u}} (F : X ⟶ Y) {a b : X _⦋0⦌} (h : SSet.VertexIso X a b) :
      SSet.VertexIso Y (F.app _ a) (F.app _ b) := ⟨(hoFunctor.map F).toFunctor.mapIso h.some⟩
  refine ⟨fun h => ?_, fun ⟨e, he, hs⟩ => ?_⟩
  · obtain ⟨e, he, hx⟩ := exists_isEquivalence_of_hasUnit hc hT h
    obtain ⟨_, _, G, h₁, h₂⟩ := id he
    refine ⟨G, ⟨inferInstance, inferInstance, _, h₂.symm, h₁.symm⟩, fun x hx' => ?_⟩
    exact ⟨(map G (hx x hx')).some.symm ≪≫ (vertexIso_app_of_areNaturallyEquivalent h₁ s).some.symm⟩
  · obtain ⟨C, _, hC, y, hy⟩ := exists_objectOperation_eq ((algebraUnit proj.{w, u}).app _ B)
    obtain ⟨e', he', hx⟩ := exists_isEquivalence_of_hasUnit hc hC (s := y) (by
      rw [HasUnit, hy]
      exact ⟨CategoryTheory.Iso.refl _⟩)
    obtain ⟨x, hx'⟩ := D.exists_unit_object
    have h := vertexIso_objectOperation hC hT (he'.comp he) (s := y) (y := s)
      ⟨(map e (hx x hx')).some ≪≫ (hs x hx').some⟩
    rw [HasUnit, hy]
    exact ⟨h.some.symm⟩

end InfinityCat.PrLTensor
