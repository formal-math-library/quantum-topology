import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DenseTransport
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.ExtensionEquivalence
import Canon.Lemmas.HigherCat.Proofs.ImageChains
import Canon.Lemmas.HigherCat.Proofs.RowColimits

/-!
# Colimits in the rows of a symmetric monoidal higher category

A symmetric monoidal `(∞, 1 + m)`-category `S` is compatible with `K`-indexed colimits if some rows
that present it are: the colimits of the row at `(0, …, 0)` stay colimits in the row of cells of
every shape.  Rows that present `S` have equivalent images of the row at `(0, …, 0)`.  So all rows
whose objects come from that row agree about the colimits.

## Main results

* `HigherCat.isCompatibleWithColimitsGamma_iff`: independence of the rows, for every `m`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits InfinityCat
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace InfinityCat

/-- A functor between equivalent infinity-categories preserves colimits if the other one does. -/
theorem preservesColimitsOfShape_of_equivalences {K X Y X' Y' : SSet.{u}} {F : X ⟶ Y}
    {F' : X' ⟶ Y'} {a : X' ⟶ X} {b : Y' ⟶ Y} (ha : IsEquivalence a) (hb : IsEquivalence b)
    (h : AreNaturallyEquivalent (F' ≫ b) (a ≫ F)) (hF' : PreservesColimitsOfShape K F') :
    PreservesColimitsOfShape K F := by
  obtain ⟨hX', hX, r, h₁, h₂⟩ := id ha
  have := hb.2.1
  have hr : IsEquivalence r := ⟨hX, hX', _, h₂.symm, h₁.symm⟩
  have h₃ := h₂.comp_right F
  rw [Category.assoc, Category.id_comp] at h₃
  refine preservesColimitsOfShape_of_areNaturallyEquivalent ((h.comp_left r).trans h₃)
    fun c x hc => ?_
  have h' := hF' _ _ ((hr.isColimitCocone_comp_iff hc.1).2 hc)
  have h'' := (hb.isColimitCocone_comp_iff h'.1).2 h'
  rwa [Category.assoc, Category.assoc] at h''

end InfinityCat

namespace HigherCat.Bridge

variable {m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}

/-- The images among the objects of the infinity-category underlying a row. -/
def imageToUnderlying (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (l : Fin m → SimplexCategory) :
    (imageFibre π 1 l : SSet.{u}) ⟶ (underlying (π.app (op l)) : SSet.{u}) :=
  Subcomplex.lift (imageFibreIncl π 1 l) (range_le_fibre _ _ _ (by
    rw [Category.assoc]
    exact fibre_ι_comp _ _))

/-- The images form a full part. -/
theorem isFullInclusion_imageToUnderlying (l : Fin m → SimplexCategory) :
    SSet.IsFullInclusion (imageToUnderlying π l) where
  mono := by
    have h : imageToUnderlying π l ≫ (underlying _).ι = imageFibreIncl π 1 l :=
      Subcomplex.lift_ι _ _
    exact mono_of_mono_fac h
  exists_lift {T} f hf := by
    have h₁ : Subcomplex.range (f ≫ (underlying (π.app (op l))).ι) ≤
        InfinityCat.fullSubcomplex _ (imageObjects 𝒱 (op l)) :=
      InfinityCat.range_le_fullSubcomplex _ fun t => by
        obtain ⟨s, hs⟩ := hf t
        exact (congrArg (· ∈ imageObjects 𝒱 (op l)) (congrArg Subtype.val hs)).mp
          ((vertex_mem_fullSubcomplex_iff _).1 s.1.2)
    let f' : T ⟶ (imageRow 𝒱).obj (op l) := Subcomplex.lift _ h₁
    have h₂ : Subcomplex.range f' ≤ imageFibre π 1 l := range_le_fibre _ _ _
      ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (fibre_ι_comp _ _)).trans
        (SSet.comp_const _ _)))
    exact ⟨Subcomplex.lift f' h₂, rfl⟩

/-- If every object of a row comes from the row at `(0, …, 0)`, the images are all of it. -/
theorem isEquivalence_imageToUnderlying (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
    {l : Fin m → SimplexCategory} (hl : ∀ y : (underlying (π.app (op l)) : SSet.{u}) _⦋0⦌,
      ∃ (x : (underlying (π.app (op l)) : SSet.{u}) _⦋0⦌) (e : Edge x y),
        x.1 ∈ imageObjects 𝒱 (op l) ∧ IsInvertibleEdge e) :
    IsEquivalence (imageToUnderlying π l) := by
  have : InnerFibration (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u}) := (hπ (op l)).1.1
  have : Quasicategory (underlying (π.app (op l)) : SSet.{u}) := quasicategory_fibre _ _
  let P : Set ((underlying (π.app (op l)) : SSet.{u}) _⦋0⦌) := {x | x.1 ∈ imageObjects 𝒱 (op l)}
  have hι := isEquivalence_fullSubcomplex_ι (P := P) fun y => by
    obtain ⟨x, e, hx, he⟩ := hl y
    exact ⟨x, hx, e, he⟩
  have hi := isFullInclusion_imageToUnderlying (π := π) l
  have := hi.mono
  obtain ⟨g, hg⟩ := hi.exists_lift (InfinityCat.fullSubcomplex _ P).ι fun x => by
    have hx : x.1.1 ∈ imageObjects 𝒱 (op l) := (vertex_mem_fullSubcomplex_iff (P := P) x.1).1 x.2
    exact ⟨⟨⟨x.1.1, (vertex_mem_fullSubcomplex_iff _).2 hx⟩, x.1.2⟩, rfl⟩
  let h : (imageFibre π 1 l : SSet.{u}) ⟶ InfinityCat.fullSubcomplex _ P :=
    Subcomplex.lift (imageToUnderlying π l) (InfinityCat.range_le_fullSubcomplex _ fun y =>
      (vertex_mem_fullSubcomplex_iff _).1 y.1.2)
  have hh : h ≫ (InfinityCat.fullSubcomplex _ P).ι = imageToUnderlying π l := Subcomplex.lift_ι _ _
  have : IsIso h := ⟨g, (cancel_mono (imageToUnderlying π l)).1 (by
    rw [Category.assoc, hg, hh, Category.id_comp]),
    (cancel_mono (InfinityCat.fullSubcomplex _ P).ι).1 (by
    rw [Category.assoc, hh, hg, Category.id_comp])⟩
  have := quasicategory_imageFibre hπ 1 l
  rw [← hh]
  exact (isEquivalence_of_isIso h).comp hι

/-- All objects of the row at `(0, …, 0)` are images. -/
theorem isEquivalence_imageToUnderlying_zeroIndex
    (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l)) :
    IsEquivalence (imageToUnderlying π (zeroIndex m)) :=
  isEquivalence_imageToUnderlying hπ fun y => ⟨y, Edge.id y, ⟨y.1, by
    have h : toZero (zeroIndex m) = 𝟙 _ :=
      funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _
    rw [h, op_id, CategoryTheory.Functor.map_id]
    rfl⟩, isInvertibleEdge_id y⟩

/-- The functor from the row at `(0, …, 0)` to a row preserves colimits if its values in the images
do, and only then if every object of the row comes from the row at `(0, …, 0)`. -/
theorem preservesColimitsOfShape_iff_imageFibreMap {K : SSet.{u}}
    (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l)) {l : Fin m → SimplexCategory}
    {G : (underlying (π.app (op (zeroIndex m))) : SSet.{u}) ⟶ underlying (π.app (op l))}
    (hG : G ≫ (underlying (π.app (op l))).ι =
      (underlying (π.app (op (zeroIndex m)))).ι ≫ 𝒱.map (toZero l).op) :
    (PreservesColimitsOfShape K G → PreservesColimitsOfShape K (imageFibreMap π 1 (toZero l))) ∧
      (IsEquivalence (imageToUnderlying π l) →
        PreservesColimitsOfShape K (imageFibreMap π 1 (toZero l)) →
          PreservesColimitsOfShape K G) := by
  have e : imageToUnderlying π (zeroIndex m) ≫ G =
      imageFibreMap π 1 (toZero l) ≫ imageToUnderlying π l := by
    refine (cancel_mono (underlying (π.app (op l))).ι).1 ?_
    rw [Category.assoc, hG]
    exact (imageFibreMap_incl 1 (toZero l)).symm
  have h₀ := isEquivalence_imageToUnderlying_zeroIndex hπ
  have := quasicategory_imageFibre hπ 1 l
  have : InnerFibration (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u}) := (hπ (op l)).1.1
  have : Quasicategory (underlying (π.app (op l)) : SSet.{u}) := quasicategory_fibre _ _
  refine ⟨fun h c x hc => ?_, fun hl h => ?_⟩
  · have h' := h _ _ ((h₀.isColimitCocone_comp_iff hc.1).2 hc)
    rw [Category.assoc, e, ← Category.assoc] at h'
    refine .of_fullInclusion (isFullInclusion_imageToUnderlying l) ?_
    exact (congrArg (fun f => (ConcreteCategory.hom (f.app (op ⦋0⦌))) x) e) ▸ h'
  · exact preservesColimitsOfShape_of_equivalences h₀ hl (e ▸ areNaturallyEquivalent_refl _) h

end HigherCat.Bridge

namespace HigherCat

open Bridge

variable {m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
  {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}

/-- **Compatibility with colimits does not depend on the rows.**  Let the rows `π` present `S`, and
let every object of every row be equivalent to one that comes from the row at `(0, …, 0)`.  Then `S`
is compatible with `K`-indexed colimits exactly if the rows `π` are. -/
theorem isCompatibleWithColimitsGamma_iff (h : IsRowPresentation π S)
    (hs : ∀ (l : Fin m → SimplexCategory) (y : (underlying (π.app (op l)) : SSet.{u}) _⦋0⦌),
      ∃ (x : (underlying (π.app (op l)) : SSet.{u}) _⦋0⦌) (e : Edge x y),
        x.1 ∈ Set.range ((𝒱.map (toZero l).op).app (op ⦋0⦌)) ∧ IsInvertibleEdge e) (K : SSet.{u}) :
    IsCompatibleWithColimitsGamma K S ↔ IsCompatibleRows K π := by
  refine ⟨fun ⟨𝒱', π', h', hK, hl⟩ => ?_, fun hK => ⟨𝒱, π, h, hK⟩⟩
  refine ⟨(h.isCompatibleWithColimitsOfShape_iff h' K).2 hK, fun l => ?_⟩
  obtain ⟨G', hG', hKG'⟩ := hl l
  obtain ⟨φ, hφ, nat⟩ := exists_imageFibre_equivalences h' h
  have hF := preservesColimitsOfShape_of_equivalences (hφ (zeroIndex m)) (hφ l) (nat (toZero l))
    ((preservesColimitsOfShape_iff_imageFibreMap h'.1 hG').1 hKG')
  have hw : 𝒱.map (toZero l).op ≫ π.app (op l) = π.app (op (zeroIndex m)) :=
    (π.naturality (toZero l).op).trans (Category.comp_id _)
  let G : (underlying (π.app (op (zeroIndex m))) : SSet.{u}) ⟶ underlying (π.app (op l)) :=
    Subcomplex.lift ((underlying (π.app (op (zeroIndex m)))).ι ≫ 𝒱.map (toZero l).op)
      (range_le_fibre _ _ _ ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hw).trans (fibre_ι_comp _ _))))
  exact ⟨G, rfl, (preservesColimitsOfShape_iff_imageFibreMap h.1 rfl).2
    (isEquivalence_imageToUnderlying h.1 (hs l)) hF⟩

end HigherCat
