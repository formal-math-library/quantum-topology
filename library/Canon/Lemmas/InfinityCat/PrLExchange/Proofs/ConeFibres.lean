import Canon.Bridge.Proofs.InfinityCat.CatLimits.ConeComparison
import Canon.Bridge.Proofs.InfinityCat.CatLimits.SectionsComparison
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.InfinityCat.CatTransfer.FunctorTriangles
import Canon.Lemmas.InfinityCat.CoherentFullCoCartesian
import Canon.Lemmas.InfinityCat.PrLExchange.Proofs.LimitCones
import Canon.Lemmas.InfinityCat.RestrictionDescent
import Canon.Lemmas.SSet.DiscreteOfNullSpheres

/-!
# Sections that descend from limits

A map of shapes over a diagram of infinity-categories that is an equivalence on cones with every
apex is an equivalence on coCartesian sections of the elements of the diagram.

See more: Lurie, *Higher topos theory*, Corollary 3.3.3.2.

## Main results

* `InfinityCat.CatLimits.descends_of_isWeakEquivalence_coneFibres`
* `InfinityCat.CatLimits.rlp_coneFibreFunctor_map`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve
open SSet.coneSlice (point)

noncomputable section

namespace InfinityCat

/-- **A functor that is an equivalence on the mapping spaces from both its ends is an
equivalence.** -/
theorem CatObj.isEquivalence_of_postcomp {A B : CatObj.{u}} (g : A ⟶ B)
    (hA : HigherCat.IsWeakEquivalence (CatObj.postcomp A g))
    (hB : HigherCat.IsWeakEquivalence (CatObj.postcomp B g)) :
    IsEquivalence (g : A.carrier ⟶ B.carrier) := by
  have hv : ∀ {T : CatObj.{u}} (f : T ⟶ A),
      (CatObj.postcomp T g).app _ (homEquiv' T A f) = homEquiv' T B (f ≫ g) := fun {T} f =>
    (CatObj.postcomp_app T g _ _).trans (sComp_homEquiv'_constSimplex f g)
  have hk := fun T A : CatObj.{u} => CatObj.kanComplex_sHom T A
  have hinj : ∀ f f' : A ⟶ A,
      AreNaturallyEquivalent (X := A.carrier) (Y := B.carrier) (f ≫ g) (f' ≫ g) →
        AreNaturallyEquivalent (X := A.carrier) (Y := A.carrier) f f' := fun f f' hf => by
    obtain ⟨e, h₁, h₀⟩ := CatTransfer.exists_sHomEdge_of_areNaturallyEquivalent hf
    obtain ⟨a⟩ := exists_edge_of_π₀_eq (hA.bijective_mapπ₀.1
      ((mapπ₀_mk _ _).trans ((congrArg π₀.mk (hv f)).trans ((π₀.sound
        (Edge.mk e h₁ h₀)).trans ((congrArg π₀.mk (hv f')).symm.trans (mapπ₀_mk _ _).symm)))))
    exact CatTransfer.areNaturallyEquivalent_of_edge a.edge a.src_eq a.tgt_eq
  obtain ⟨x, hx⟩ := hB.bijective_mapπ₀.2 (π₀.mk (homEquiv' B B (𝟙 B)))
  obtain ⟨k, rfl⟩ := π₀.mk_surjective x
  obtain ⟨k, rfl⟩ := (homEquiv' B A).surjective k
  obtain ⟨a⟩ := exists_edge_of_π₀_eq ((congrArg π₀.mk (hv k)).symm.trans
    ((mapπ₀_mk _ _).symm.trans hx))
  have hk₁ := CatTransfer.areNaturallyEquivalent_of_edge a.edge a.src_eq a.tgt_eq
  have := A.toQCat.property
  have := B.toQCat.property
  refine ⟨inferInstance, inferInstance, k, AreNaturallyEquivalent.symm (X := A.carrier)
    (hinj (g ≫ k) (𝟙 A) ?_), hk₁⟩
  exact (congrArg₂ (AreNaturallyEquivalent (X := A.carrier) (Y := B.carrier))
    (Category.assoc g k g) ((Category.id_comp g).trans (Category.comp_id g).symm)).mpr
      (hk₁.comp_left (g : A.carrier ⟶ B.carrier))

namespace CatLimits

variable {S : SSet.{u}} (χ : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ CatInfty.{u}) {A B : Over S}
  (g : B ⟶ A)

/-- **Sections descend along a map of shapes that is an equivalence on cones with every apex.** -/
theorem descends_of_isWeakEquivalence_coneFibres
    (h : ∀ T : CatInfty.{u} _⦋0⦌,
      Canon.IsWeakEquivalence ((coneFibreFunctor.{u, u + 1} χ T).map g.op)) :
    MarkedPair.Descends (catElements.proj χ) A.hom g.left := by
  have h₁ : ∀ T : CatInfty.{u} _⦋0⦌,
      HigherCat.IsWeakEquivalence (CatObj.postcomp (point T) (pulledConeMap χ g)) := fun T => by
    have hc := fun C : Over S => (HigherCat.Bridge.isWeakEquivalence_iff _).1
      (isWeakEquivalence_coneComparison χ T C)
    have := (hc B).of_comp_right (((coneComparison χ T).naturality g.op).symm ▸
      (hc A).comp ((HigherCat.Bridge.isWeakEquivalence_iff _).1 (h T)))
    rwa [← Ulift.isWeakEquivalence_iff_higherCat, ← Ulift.isWeakEquivalence_map_iff.{u + 1},
      Ulift.isWeakEquivalence_iff_higherCat]
  have h₂ : IsEquivalence ((coneLimFunctor χ).map g.op) :=
    CatObj.isEquivalence_of_postcomp (pulledConeMap χ g) (h₁ (coneVertex (pullDiagram χ A.hom)))
      (h₁ (coneVertex (pullDiagram χ B.hom)))
  have h₃ : IsEquivalence ((sectionsFunctor (catElements.proj χ)).map g.op) :=
    (isEquivalence_coneSectionsOver χ A).of_comp_left
      ((coneSectionsNatTrans χ).naturality g.op ▸ h₂.comp (isEquivalence_coneSectionsOver χ B))
  have e : g.left ▷ Δ[0] ≫ sectionsBase A = sectionsBase B := by
    rw [whiskerRight_fst_assoc, Over.w]
  have hχ := (isCoCartesianFibration_catElementsProj χ).1
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point.{u}
  have := quasicategory_coCartesianSections_of_innerFibration (catElements.proj χ)
    (g.left ▷ Δ[0] ≫ sectionsBase A)
  refine descends_of_isEquivalence_coCartesianSectionsRestrict hχ A.hom g.left ?_
  let c := Subcomplex.homOfLE (congrArg (coCartesianSections (catElements.proj χ)) e).le
  have : IsIso c := ⟨Subcomplex.homOfLE
    (congrArg (coCartesianSections (catElements.proj χ)) e).ge, rfl, rfl⟩
  exact IsEquivalence.of_comp_right (F' := c) (isEquivalence_of_isIso c) h₃

section Restriction

universe v

variable {K : SSet.{v}} {X : SSet.{max u v}}
  (p : SSet.uliftFunctor.{max u v, v}.obj K ⟶ X) (x : X _⦋0⦌) {L L' : Over K} (g : L' ⟶ L)

/-- Restriction of cones with a given apex along a map of shapes that is orthogonal in the opposite
is a trivial fibration. -/
theorem rlp_coneFibreFunctor_map
    (h : IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm (opObjEquiv.symm x) : Δ[0] ⟶ X.op))
      (opFunctor.map (restrictedDiagram p L))
      (opFunctor.map (SSet.uliftFunctor.{max u v, v}.map g.left))) :
    (MorphismProperty.monomorphisms SSet.{max u v}).rlp ((coneFibreFunctor p x).map g.op) := by
  intro M N j hj
  have : Mono j := hj
  refine ⟨fun {a b} sq => ?_⟩
  have h₀ : ∀ {W : SSet.{max u v}} {L : Over K} (f : W ⟶ (coneFibreFunctor p x).obj (op L)),
      ι₀ ≫ fibreCylinder p x f = SSet.const x := fun {W L} f =>
    ((SSet.ι₀_coneSpaceCylinder _).trans (congrArg (fst _ _ ≫ ·)
      (comp_fibreι_snd (p := p) (x := x) f))).trans (comp_const _ _)
  have h₁ : ∀ {W : SSet.{max u v}} {L : Over K} (f : W ⟶ (coneFibreFunctor p x).obj (op L)),
      ι₁ ≫ fibreCylinder p x f = snd _ _ ≫ restrictedDiagram p L := fun {W L} f =>
    SSet.ι₁_coneSpaceCylinder _
  have hc : ∀ {W W' : SSet.{max u v}} {L : Over K} (i : W' ⟶ W)
      (f : W ⟶ (coneFibreFunctor p x).obj (op L)),
      fibreCylinder p x (i ≫ f) = (i ▷ _) ▷ Δ[1] ≫ fibreCylinder p x f := fun {W W' L} i f =>
    (congrArg SSet.coneSpaceCylinder (Category.assoc i f _)).trans
      (SSet.coneSpaceCylinder_comp i _)
  obtain ⟨H, hH₀, hH₁, hHb, hHa⟩ := h.exists_cone_extension j (fibreCylinder p x b)
    (fibreCylinder p x a) (h₀ b) ((h₁ b).trans (congrArg (_ ≫ ·)
      (uliftMap_comp_restrictedDiagram p g).symm)) (h₀ a) (h₁ a)
    ((hc j b).symm.trans ((congrArg (fibreCylinder p x) sq.w.symm).trans
      (fibreCylinder_comp_map a g)))
  obtain ⟨l, hl⟩ := exists_fibreCylinder_eq (p := p) (x := x) H
    (hH₀.trans (comp_const _ _).symm) hH₁
  exact ⟨⟨l, coneFibre_hom_ext ((hc j l).trans ((congrArg (_ ≫ ·) hl).trans hHa)),
    coneFibre_hom_ext ((fibreCylinder_comp_map l g).trans ((congrArg (_ ≫ ·) hl).trans hHb))⟩⟩

end Restriction

end CatLimits

end InfinityCat

end
