/-
The conditions of the monadicity theorem along an equivalence over the base.
-/
import Canon.InfinityCat.Conservative
import Canon.InfinityCat.PreservedRealization
import Canon.InfinityCat.SplitSimplicialObject
import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.Monadicity.SplitInvariance
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Transfer of the monadicity conditions

Let `e : D ⟶ E` be an equivalence and `e ≫ U` naturally equivalent to `G`.  If `U` is conservative
and every `U`-split simplicial object has a realisation that `U` preserves, the same holds of `G`.

## Main results

* `InfinityCat.IsConservative.of_areNaturallyEquivalent`
* `InfinityCat.hasPreservedRealization_of_isEquivalence`,
  `InfinityCat.monadicity_conditions_of_isEquivalence`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

variable {C D E X Y : SSet.{u}}

/-- Naturally equivalent maps of quasicategories invert the same edges. -/
theorem isInvertibleEdge_map_iff_of_areNaturallyEquivalent [Quasicategory X] [Quasicategory Y]
    {f g : X ⟶ Y} (h : AreNaturallyEquivalent f g) {x y : X _⦋0⦌} (e : Edge x y) :
    IsInvertibleEdge (e.map f) ↔ IsInvertibleEdge (e.map g) := by
  obtain ⟨η⟩ := h.nonempty_iso_hoFunctor
  rw [isInvertibleEdge_iff_edge, isInvertibleEdge_iff_edge,
    SSet.isInvertibleEdge_iff_isIso_homMk, SSet.isInvertibleEdge_iff_isIso_homMk]
  exact (NatIso.isIso_map_iff η (Truncated.HomotopyCategory.homMk e.toTruncated))

/-- A map naturally equivalent to a conservative one is conservative. -/
theorem IsConservative.of_areNaturallyEquivalent [Quasicategory X] [Quasicategory Y]
    {f g : X ⟶ Y} (hf : IsConservative f) (h : AreNaturallyEquivalent f g) : IsConservative g :=
  fun _ _ e he => hf e ((isInvertibleEdge_map_iff_of_areNaturallyEquivalent h e).2 he)

/-- An equivalence has an inverse that is left adjoint to it. -/
theorem exists_leftAdjoint_inverse {A B : SSet.QCat.{u}} {e : A ⟶ B} (he : IsEquivalence e.hom) :
    ∃ g : B ⟶ A, Nonempty (Bicategory.Adjunction g e) ∧
      AreNaturallyEquivalent (e.hom ≫ g.hom) (𝟙 A.obj) ∧
        AreNaturallyEquivalent (g.hom ≫ e.hom) (𝟙 B.obj) := by
  have : Quasicategory A.obj := A.property
  have : Quasicategory B.obj := B.property
  obtain ⟨g, -, hadj, ⟨η⟩, -⟩ := exists_adjoints_of_isEquivalence he
  obtain ⟨-, -, g', h₁, h₂⟩ := id he
  have hη : AreNaturallyEquivalent (e.hom ≫ g.hom) (𝟙 A.obj) :=
    (@areNaturallyEquivalent_of_isIso _ _ _ _ η.hom ⟨η.inv, η.hom_inv_id, η.inv_hom_id⟩).symm
  refine ⟨g, hadj, hη, ((h₂.symm.comp_right (g.hom ≫ e.hom)).trans ?_).trans h₂⟩
  simpa only [Category.assoc, Category.comp_id] using ((hη.comp_left g').comp_right e.hom)

/-- Preserved realisations of split objects pass along an equivalence of the sources over the
target, up to natural equivalence. -/
theorem hasPreservedRealization_of_isEquivalence [Quasicategory C] [Quasicategory D]
    [Quasicategory E] {e : D ⟶ E} (he : IsEquivalence e) {U : E ⟶ C} {G : D ⟶ C}
    (h : AreNaturallyEquivalent (e ≫ U) G)
    (hUsplit : ∀ W : SimplicialObjectIn E, IsGSplit U W → HasPreservedRealization U W)
    (V : SimplicialObjectIn D) (hV : IsGSplit G V) : HasPreservedRealization G V := by
  let e' : (⟨D, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩ := ObjectProperty.homMk e
  obtain ⟨g, hadj, (hη : AreNaturallyEquivalent (e ≫ g.hom) (𝟙 D)),
    (hge : AreNaturallyEquivalent (g.hom ≫ e) (𝟙 E))⟩ := exists_leftAdjoint_inverse (e := e') he
  obtain ⟨adj⟩ := (Adjunction.nonempty_iff_bicategory _ _).2 hadj
  have hW : IsGSplit U (V ≫ e) := by
    refine IsSplitSimplicialObject.of_areNaturallyEquivalent hV ?_
    rw [Category.assoc]
    exact h.comp_left V
  obtain ⟨k, x, hk₀, hk, hkU⟩ := hUsplit _ hW
  have hkg : IsColimitCocone (k ≫ g.hom) (g.hom.app _ x) :=
    Adjunction.isColimitCocone_comp adj hk
  have hp : AreNaturallyEquivalent (ι₀ ≫ k ≫ g.hom) V := by
    rw [← Category.assoc, hk₀]
    simpa only [Category.assoc, Category.comp_id] using hη.comp_left V
  obtain ⟨k', x', hk₀', hk', hmaps⟩ := hkg.exists_of_areNaturallyEquivalent hp
  refine ⟨k', x', hk₀', hk', hmaps C G ?_⟩
  rw [Category.assoc]
  refine (IsColimitCocone.comp_iff_of_areNaturallyEquivalent (g' := g.hom ≫ G) ?_ hk.1).1 hkU
  refine (AreNaturallyEquivalent.trans ?_ (h.comp_left g.hom))
  simpa only [Category.assoc, Category.id_comp] using (hge.comp_right U).symm

/-- The monadicity conditions pass along an equivalence of the sources over the target, up to
natural equivalence. -/
theorem monadicity_conditions_of_isEquivalence [Quasicategory C] [Quasicategory D]
    [Quasicategory E] {e : D ⟶ E} (he : IsEquivalence e) {U : E ⟶ C} {G : D ⟶ C}
    (h : AreNaturallyEquivalent (e ≫ U) G) (hU : IsConservative U)
    (hUsplit : ∀ W : SimplicialObjectIn E, IsGSplit U W → HasPreservedRealization U W) :
    IsConservative G ∧ ∀ V : SimplicialObjectIn D, IsGSplit G V → HasPreservedRealization G V := by
  refine ⟨IsConservative.of_areNaturallyEquivalent (fun x y a ha => ?_) h,
    hasPreservedRealization_of_isEquivalence he h hUsplit⟩
  refine he.isInvertibleEdge_of_map a (hU _ ?_)
  exact isInvertibleEdge_of_edge_eq (f := a.map (e ≫ U)) rfl ha

end InfinityCat
