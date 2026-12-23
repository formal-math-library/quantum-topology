import Canon.Lemmas.InfinityCat.DescendsSmallModel
import Canon.Lemmas.LanglandsTheory.LevelFibre.Equivalence
import Canon.Lemmas.SatakeTheory.Tori.Localisation.FibrewiseSections
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.LastVertexLocality
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ReadingValues

/-!
# Sections over a base are the limit of a family on correspondences

Let `g : D ⥤ O` be a functor to a category of operators whose values have one position, and let the
points over the images of operations of `D` map to the replacement of a diagram `P` of discrete left
fibrations over `K`.  If the points of `P` over each vertex of `K` have a universal object, then `K`
is the colimit of `P`, and if sections over the values of `P` descend to the points over identities,
the sections of the coefficients along `K` are the limit over `D` of the family on correspondences.

See more: Lurie, *Higher topos theory*, Theorem 4.1.3.1 and Corollary 3.3.3.2.

## Main results

* `FurtherNotions.descends_desc`: sections descend to the replacement.
* `FurtherNotions.isEquivalence_of_reading`: sections along `K` are the coCartesian sections over `D`.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.replacement LanglandsSpectral SatakeTheory
open InfinityCat.MarkedPair (sectionsOver restriction familyOver)
open Export (RelativeNerveSimplex relativeNerve)

noncomputable section

namespace FurtherNotions

section Descent

variable {J : Type w} [SmallCategory J] {P : Jᵒᵖ ⥤ SSet.{w}} {K X S : SSet.{w}} {q : X ⟶ S}
  {ε : P ⟶ (Functor.const Jᵒᵖ).obj K}

/-- **CoCartesian sections descend to the replacement** of a diagram of discrete left fibrations
whose points over each vertex have a universal object. -/
theorem descends_desc [Quasicategory S] [Quasicategory K] (hq : IsCoCartesianFibration q)
    (hd : ∀ i, IsDiscreteLeftFibration (ε.app i))
    (hI : ∀ y : K _⦋0⦌, ∃ i : (fibrePoints ε y).Elements, Nonempty (IsInitial i)) (v : K ⟶ S) :
    MarkedPair.Descends q v (desc ε) :=
  MarkedPair.descends_of_isLocalAlong hq v (desc ε) fun _ => isLocalAlong_desc ε hd hI v

end Descent

variable {D O : Type w} [Category.{0} D] [Category.{0} O] {π : O ⥤ FinPtd.{w}} {g : D ⥤ O}
  {B E W K : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {ζ : imagePoints g ω ⟶ K} {β : W ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} {P : (ULiftHom.{w} D)ᵒᵖ ⥤ SSet.{w}}
  {ε : P ⟶ (Functor.const _).obj K}

/-- CoCartesian sections along `K` are those over `K` and one point. -/
private theorem exists_isIso_sectionsAlong :
    ∃ c : sectionsAlong p a ⟶ sectionsOver p (lift a (SSet.const (NFin.pt 1))),
      IsIso c ∧ K ◁ c ≫ familyOver p _ = sectionsEvaluation p a := by
  have hb : MarkedPair.baseAt (a ▷ NFin.{w}) (NFin.pt 1) = lift a (SSet.const (NFin.pt.{w} 1)) :=
    (lift_whiskerRight _ _ _).trans (by rw [Category.id_comp])
  obtain ⟨c, hc⟩ := MarkedPair.exists_restrict (q := p)
    (g' := fst _ Δ[0] ≫ lift a (SSet.const (NFin.pt 1))) (t' := stdSimplex.obj₀Equiv.symm 0)
    (g := a ▷ NFin.{w}) (t := NFin.pt 1) (𝟙 K)
    (by rw [Category.id_comp, hb, MarkedPair.baseAt_fst])
  exact ⟨c, MarkedPair.isIso_of_restrict_id (by rw [hb, MarkedPair.baseAt_fst]) hc,
    hc.trans ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _))⟩

/-- The fibre of a relative nerve over an object is the value there. -/
private theorem exists_iso_value {I : Type w} [SmallCategory I] (F : I ⥤ SSet.{w}) (j : I) :
    ∃ e : (fibre (Export.relativeNerve.proj F) (Monadicity.objVertex j) : SSet.{w}) ≅ F.obj j,
      e.hom ≫ Monadicity.valueIncl F j = (fibre _ _).ι := by
  have key : ∀ {q : relativeNerve F ⟶ nerve I} (_ : Export.relativeNerve.proj F ≫ 𝟙 _ = q),
      ∃ e : (fibre q (Monadicity.objVertex j) : SSet.{w}) ≅ F.obj j,
        e.hom ≫ Monadicity.valueIncl F j = (fibre _ _).ι := by
    rintro _ rfl
    let e := Monadicity.fibreValueIso F (𝟙 (nerve I)) j
    have he : e.hom ≫ (fibre _ _).ι = Monadicity.valueIncl F j := rfl
    exact ⟨e.symm, (Iso.inv_comp_eq e).2 he.symm⟩
  exact key (Category.comp_id _)

variable (Λ : LabelledPoints ζ ε) (h : HasOnePosition (g ⋙ π))
  (hζ : ζ ≫ a = pullback.snd _ _ ≫ β) [Quasicategory B] (hp : IsCoCartesianFibration p)

/-- Families of sections over one object are equivalent to the fibre of the family on
correspondences if sections descend to the points of the identity. -/
private theorem exists_fibre_equivalence {d : D}
    (hm : InnerFibration (correspondenceFamily.proj ω β p))
    {ξ : partPoints ω (constantChain (ComposableArrows.mk₀ d ⋙ g) 0) ⟶
      P.obj (op (ULiftHom.objUp d))}
    (hξ : Λ.map (ComposableArrows.mk₀ d) = ξ ≫ inclusion P (ULiftHom.objUp d))
    (hv : ξ ≫ levelBase ε (lift a (SSet.const (NFin.pt 1))) (ULiftHom.objUp d) =
      vertexBase ω β (ComposableArrows.mk₀ d ⋙ g))
    (hr : IsEquivalence (restriction p ξ hv)) :
    ∃ φ : (fibre (Export.relativeNerve.proj (sectionsDiagram p (lift a (SSet.const (NFin.pt 1))) ε))
        (Monadicity.objVertex (ULiftHom.objUp d)) : SSet.{w}) ⟶
        (fibre (correspondenceFamily.proj ω β p) (((lowerNerve D).hom ≫ nerveMap g).app _
          (Monadicity.objVertex (ULiftHom.objUp d))) : SSet.{w}),
      IsEquivalence φ ∧ φ ≫ (fibre _ _).ι = (fibre _ _).ι ≫ Λ.readFamily h hζ hp := by
  let F := sectionsDiagram p (lift a (SSet.const (NFin.pt 1))) ε
  have := quasicategory_tensor_NFin B
  obtain ⟨e, he⟩ := exists_iso_value F (ULiftHom.objUp d)
  have : Quasicategory (tupleFibre ω β p (ComposableArrows.mk₀ d ⋙ g)) := quasicategory_fibre _ _
  refine ⟨e.hom ≫ restriction p ξ hv ≫ toFibre ω β p (ComposableArrows.mk₀ d ⋙ g), ?_, ?_⟩
  · have hF : ∀ i, Quasicategory (F.obj i) := fun _ => MarkedPair.quasicategory_sectionsOver hp.1 _
    have := hF (ULiftHom.objUp d)
    have := Monadicity.innerFibration_proj F hF
    have := quasicategory_fibre (Export.relativeNerve.proj F)
      (Monadicity.objVertex (ULiftHom.objUp.{_, w} d))
    exact (isEquivalence_of_isIso e.hom).comp (hr.comp
      (LanglandsTheory.LevelFibre.isEquivalence_toFibre ω β p _ hp))
  · refine Eq.trans ?_ ((congrArg (e.hom ≫ ·) (Λ.valueIncl_readFamily h hζ hp hξ hv)).symm.trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Λ.readFamily h hζ hp) he)))
    exact (Category.assoc _ _ _).trans (congrArg (e.hom ≫ ·) (Category.assoc _ _ _))

include Λ hp in
/-- **Sections along the colimit of a diagram of points are the limit of the family on
correspondences**, if they are read at the points of the diagram, its values are discrete left
fibrations whose points over each vertex have a universal object, and sections over them descend to
the points over identities. -/
theorem isEquivalence_of_reading [Quasicategory K] (hW : leftFibrations (lift ω β))
    (hO : LiftsAlongOutputs ω β) (hpart : HasPartitionExtensions p)
    (hd : ∀ i, IsDiscreteLeftFibration (ε.app i))
    (hI : ∀ y : K _⦋0⦌, ∃ i : (fibrePoints ε y).Elements, Nonempty (IsInitial i))
    (hξ : ∀ d, ∃ ξ : _ ⟶ P.obj (op (ULiftHom.objUp d)),
      Λ.map (ComposableArrows.mk₀ d) = ξ ≫ inclusion P (ULiftHom.objUp d) ∧ MarkedPair.Descends p
        (levelBase ε (lift a (SSet.const (NFin.pt 1))) (ULiftHom.objUp d)) ξ)
    {R : sectionsAlong p a ⟶ sectionsOver (correspondenceFamily.proj ω β p) (nerveMap g)}
    (hR : nerve D ◁ R ≫ familyOver _ (nerveMap g) =
      (β_ _ _).hom ≫ reading ω β p a h ζ hζ) : IsEquivalence R := by
  have := quasicategory_tensor_NFin B
  have hm : IsCoCartesianFibration (correspondenceFamily.proj ω β p) :=
    isCoCartesianFibration_proj_of_liftsAlongOutputs hW hO hp hpart
  let F := sectionsDiagram p (lift a (SSet.const (NFin.pt 1))) ε
  have hF : ∀ i, Quasicategory (F.obj i) := fun i => MarkedPair.quasicategory_sectionsOver hp.1 _
  have hS : IsCoCartesianFibration (Export.relativeNerve.proj F) := by
    have h := Monadicity.isCoCartesianFibration_proj_comp hF (𝟙 (nerve (ULiftHom.{w} D)))
    rwa [Category.comp_id] at h
  have hf := Λ.readFamily_proj h hζ hp
  have hfc : ∀ x, IsCoCartesianEdge (Export.relativeNerve.proj F) x →
      IsCoCartesianEdge (correspondenceFamily.proj ω β p) ((Λ.readFamily h hζ hp).app _ x) :=
    fun x hx => Λ.isCoCartesianEdge_readFamily h hζ hp hW hO hpart hx
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : sectionsOver (Export.relativeNerve.proj F) (𝟙 _) ⟶
      sectionsOver (correspondenceFamily.proj ω β p) ((lowerNerve D).hom ≫ nerveMap g),
        nerve (ULiftHom.{w} D) ◁ Φ ≫ familyOver _ _ =
          familyOver (Export.relativeNerve.proj F) (𝟙 _) ≫ Λ.readFamily h hζ hp :=
    MarkedPair.exists_hom_sectionsAt _ (by
      rw [Category.assoc, hf, MarkedPair.baseAt_fst, ← Category.assoc,
        MarkedPair.sectionFamily_comp, MarkedPair.baseAt_fst, Category.comp_id])
      fun x y => hfc _ (MarkedPair.isCoCartesianEdge_sectionFamily x y)
  have hE : IsEquivalence Φ := by
    refine isEquivalence_sectionsOver_map_over hS hm hf hfc (fun s => ?_) (Category.id_comp _) hΦ
    obtain ⟨d, rfl⟩ : ∃ d, Monadicity.objVertex (ULiftHom.objUp d) = s :=
      ⟨_, ComposableArrows.ext₀ rfl⟩
    obtain ⟨ξ, h₁, hr⟩ := hξ d
    have hv := Λ.comp_levelBase h hζ h₁
    exact exists_fibre_equivalence Λ h hζ hp hm.1 h₁ hv
      ((MarkedPair.descends_iff_isEquivalence hv).1 hr)
  obtain ⟨c, hc, hc'⟩ := exists_isIso_sectionsAlong (p := p) (a := a)
  have := MarkedPair.quasicategory_sectionsOver hp.1 (desc ε ≫ lift a (SSet.const (NFin.pt 1)))
  have : Quasicategory (sectionsAlong p a) := MarkedPair.quasicategory_sectionsAt hp.1
  have hb : IsEquivalence (restriction p (desc ε) (rfl : _ = desc ε ≫ lift a _) ≫
      (sectionsIso (lift a (SSet.const (NFin.pt 1))) ε hp).hom) :=
    IsEquivalence.comp (descends_desc hp hd hI _) (isEquivalence_of_isIso _)
  have hρ : IsEquivalence (restriction (correspondenceFamily.proj ω β p) (lowerNerve D).hom
      (rfl : _ ≫ nerveMap g = _)) := MarkedPair.descends_of_isIso hm.1 (lowerNerve D).hom
  refine .of_comp_right hρ ?_
  have key : R ≫ restriction (correspondenceFamily.proj ω β p) (lowerNerve D).hom rfl =
      c ≫ (restriction p (desc ε) rfl ≫ (sectionsIso _ ε hp).hom) ≫ Φ := by
    refine MarkedPair.sectionsAt_hom_ext ?_
    have h₁ := Λ.baseFamily_readFamily h hζ hp hc'
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, MarkedPair.restriction_family,
      whisker_exchange_assoc, hR]
    refine h₁.symm.trans ?_
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [hΦ]
  rw [key]
  exact (isEquivalence_of_isIso c).comp (hb.comp hE)

end FurtherNotions

end
