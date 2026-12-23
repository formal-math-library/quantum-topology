/-
Double ends of G2 webs.
-/
import Canon.Lemmas.FurtherNotions.G2Spider.Restriction
import Mathlib.CategoryTheory.Retract

/-!
# Double ends of G2 webs

In the G2 spider a double strand that is opened into two single strands and closed again is a
multiple of itself.  So where the multiple and the denominators of the expansion of a double edge
are units, every word of strands is a retract of a word of single strands, and a functor on the
spider is full, or faithful, as soon as it is so on the webs of single strands.

## Main results

* `FurtherNotions.G2Spider.splitDouble_comp_joinDouble`: the multiple.
* `FurtherNotions.G2Spider.nonempty_retract`: the retracts.
* `FurtherNotions.G2Spider.full_of_inclusion`, `FurtherNotions.G2Spider.faithful_of_inclusion`: the
  functors.
-/

universe u

open CategoryTheory MonoidalCategory PresentedBicategory

namespace FurtherNotions.G2Spider

open Skein Skein.G2 Skein.PlanarWebSignature Skein.PlanarWebCategory
open FurtherTheory.G2Spider (splitWeb mergeWeb splitWeb_mem mergeWeb_mem oneDouble singlePair
  diagEq_of_script splitLayers mergeLayers inclusion Inverses inclusion_full toSpider spiderInclusion)

variable {K : Type u} [CommRing K] (v : Kˣ)

/-- A double strand opened into two single ones and closed again is a multiple of itself. -/
theorem splitWeb_mul_mergeWeb : DiagEq (faceRelations v) oneDouble oneDouble
    (splitWeb * mergeWeb : signature.Diagram K) ((power v 2 + 2 + power v (-2)) • 1) := by
  have e₁ := diagEq_of_script (rel := faceRelations v) (w := oneDouble) (t := oneDouble)
    (a := [(0, .vertex (some 0)), (2, .cap Strand.double), (0, .vertex (some 2)),
      (2, .cap Strand.single), (1, .cap Strand.single)])
    (b := [(1, .cup Strand.single), (2, .vertex (some 1)), (1, .cap Strand.single),
      (3, .vertex (some 1)), (2, .cap Strand.single), (3, .cap Strand.single),
      (0, .cap Strand.double)])
    [(0, .twist (some 2)), (2, .fromLeft), (1, .fromLeft), (0, .straightLeft),
      (0, .twist (some 1)), (3, .fromLeft), (4, .fromLeft), (3, .twist (some 1)), (5, .fromLeft),
      (4, .fromLeft), (3, .straightLeft), (5, .fromLeft)]
    (by decide +kernel) rfl
  have hf : (layerProd K (faceLayers [Strand.double, Strand.double]) : signature.Diagram K) ∈
      webSpan K [] [Strand.double, Strand.double] := prod_mem_cells (faceLayers_isWeb _)
  have hc : (layerProd K [([], .cup Strand.double, [])] : signature.Diagram K) ∈
      webSpan K [] [Strand.double, Strand.double] := prod_mem_cells (by repeat' constructor)
  have hd : (layer K [] (.cap Strand.double) oneDouble : signature.Diagram K) ∈
      webSpan K [Strand.double, Strand.double, Strand.double] oneDouble :=
    ι_mem_cells ⟨rfl, rfl, rfl, isDiag_nil_iff.2 rfl⟩
  have e₂ := ((diagEq_of_rel (rel := faceRelations v) FaceRelation.doubleBigon hf
    (Submodule.smul_mem _ _ hc)).whisk oneDouble []).mul (DiagEq.refl (rel := faceRelations v) hd)
  have e₃ := (diagEq_of_script (rel := faceRelations v) (w := oneDouble) (t := oneDouble)
    (a := [(1, .cup Strand.double), (0, .cap Strand.double)]) (b := [])
    [(0, .straightRight)] (by decide +kernel) rfl).smul (power v 2 + 2 + power v (-2))
  simp only [map_smul, smul_mul_assoc] at e₂
  refine (?_ : DiagEq _ _ _ _ _).trans ((e₂.cast rfl rfl).trans ?_)
  · simpa [layerProd, layersOf, splitWeb, mergeWeb, splitLayers, mergeLayers, faceLayers,
      cornerLayers, layer, whisk_ι, mul_assoc, Piece.dom, Piece.cod] using e₁
  · simpa [layerProd, layersOf, layer, whisk_ι, mul_assoc, Piece.dom, Piece.cod] using e₃

/-- The web from two single strands to a double one. -/
def joinDouble :
    (⟨singleWord (strands 2)⟩ : PlanarWebCategory signature (relations v)) ⟶ ⟨[Strand.double]⟩ :=
  homMk mergeWeb mergeWeb_mem

/-- The web from a double strand to two single ones. -/
def splitDouble :
    (⟨[Strand.double]⟩ : PlanarWebCategory signature (relations v)) ⟶ ⟨singleWord (strands 2)⟩ :=
  homMk splitWeb splitWeb_mem

/-- A double strand opened into two single ones and closed again is a multiple of itself. -/
theorem splitDouble_comp_joinDouble :
    (toSpider v).map (splitDouble v) ≫ (toSpider v).map (joinDouble v) =
      (power v 2 + 2 + power v (-2)) • 𝟙 _ :=
  (splitWeb_mul_mergeWeb v).mk_eq.trans (Hom₂.mk_smul _ (one_mem_cells () _))

variable {v} {a b k : K}

/-- A double strand is a retract of two single ones. -/
def retractDouble (h : Inverses v a b k) : Retract ((toSpider v).obj ⟨[Strand.double]⟩)
    ((toSpider v).obj ⟨singleWord (strands 2)⟩) where
  i := (toSpider v).map (splitDouble v)
  r := k • (toSpider v).map (joinDouble v)
  retract := by rw [Linear.comp_smul, splitDouble_comp_joinDouble, smul_smul, h.norm, one_smul]

/-- Every word of strands is a retract of a word of single strands. -/
theorem nonempty_retract (h : Inverses v a b k) (w : List Strand) : ∃ s : Spider v,
    Nonempty (Retract (⟨w⟩ : G2.Spider v) ((spiderInclusion v).obj s)) := by
  induction w with
  | nil => exact ⟨⟨[]⟩, ⟨.refl _⟩⟩
  | cons c w ih =>
    obtain ⟨s, ⟨r⟩⟩ : ∃ s : Spider v,
        Nonempty (Retract (⟨[c]⟩ : G2.Spider v) ((spiderInclusion v).obj s)) := by
      cases c
      · exact ⟨⟨strands 1⟩, ⟨.refl _⟩⟩
      · exact ⟨⟨strands 2⟩, ⟨retractDouble h⟩⟩
    obtain ⟨t, ⟨r'⟩⟩ := ih
    refine ⟨s ⊗ t, ⟨⟨(r.i ⊗ₘ r'.i) ≫
      (Functor.Monoidal.μIso (spiderInclusion v) s t).hom,
      (Functor.Monoidal.μIso (spiderInclusion v) s t).inv ≫ (r.r ⊗ₘ r'.r), ?_⟩⟩⟩
    rw [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom, r.retract, r'.retract]
    exact id_tensorHom_id _ _

variable {D : Type*} [Category* D] (F : G2.Spider v ⥤ D)

/-- A functor on the G2 spider is faithful when it is on the webs of single strands. -/
theorem faithful_of_inclusion (h : Inverses v a b k) (hF : (spiderInclusion v ⋙ F).Faithful) :
    F.Faithful where
  map_injective {x y f g} e := by
    have := inclusion_full v h.left h.right
    obtain ⟨s, ⟨r⟩⟩ := nonempty_retract h x.word
    obtain ⟨t, ⟨r'⟩⟩ := nonempty_retract h y.word
    obtain ⟨f', hf⟩ := (spiderInclusion v).map_surjective (r.r ≫ f ≫ r'.i)
    obtain ⟨g', hg⟩ := (spiderInclusion v).map_surjective (r.r ≫ g ≫ r'.i)
    have e' : f' = g' := (spiderInclusion v ⋙ F).map_injective <| (congrArg F.map hf).trans <|
      (show F.map (r.r ≫ f ≫ r'.i) = F.map (r.r ≫ g ≫ r'.i) by simp [e]).trans
        (congrArg F.map hg).symm
    subst e'
    simpa using congrArg (fun z => r.i ≫ z ≫ r'.r) (hf.symm.trans hg)

/-- A functor on the G2 spider is full when it is on the webs of single strands. -/
theorem full_of_inclusion (h : Inverses v a b k) (hF : (spiderInclusion v ⋙ F).Full) : F.Full where
  map_surjective {x y} f := by
    obtain ⟨s, ⟨r⟩⟩ := nonempty_retract h x.word
    obtain ⟨t, ⟨r'⟩⟩ := nonempty_retract h y.word
    obtain ⟨g, hg⟩ := (spiderInclusion v ⋙ F).map_surjective (F.map r.r ≫ f ≫ F.map r'.i)
    refine ⟨r.i ≫ (spiderInclusion v).map g ≫ r'.r, ?_⟩
    have hg' : F.map ((spiderInclusion v).map g) = F.map r.r ≫ f ≫ F.map r'.i := hg
    rw [F.map_comp, F.map_comp, hg', Category.assoc, Category.assoc, ← F.map_comp r'.i,
      ← F.map_comp_assoc]
    simp

end FurtherNotions.G2Spider
