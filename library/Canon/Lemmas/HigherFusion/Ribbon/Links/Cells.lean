import Canon.Lemmas.HigherCat.WideLevels
import Canon.Lemmas.HigherFusion.Ribbon.Cells.FatChains
import Canon.Lemmas.HigherFusion.Ribbon.Links.Collapse

/-!
# Chains of framed maps that are fibre bundles over the walls

The framed maps of stratified spaces that are fibre bundles over the walls contain identities and
composites.  Collapse the slabs after a framed map: the composite is a fibre bundle over the walls.
So the chains of framed maps of strand regions whose restrictions to the stratified spaces are such
are, up to homotopy, all chains of framed maps with a restriction.

## Main definitions

* `HigherFusion.cleanMaps`: the framed maps of stratified spaces that are fibre bundles over the
  walls.
* `HigherFusion.cleanPairs`: the simplicial category of the framed maps of strand regions whose
  restrictions to the stratified spaces are such.

## Main results

* `HigherFusion.isWeakEquivalence_cleanPairsι`: it has the same chains as that of all framed maps of
  strand regions with a restriction.
-/

open CategoryTheory Filter HigherBord HigherCat Opposite Simplicial
open scoped Matrix

noncomputable section

namespace HigherFusion

open Region

open ParameterSpace (simplex)

namespace Region.Map

variable {P Q : ParameterSpace} {R K N : Region P}

/-- The framed map is, for every parameter, a fibre bundle over the walls. -/
def IsClean (f : Map R K) : Prop := ∀ x ∈ f.U,
  Region.IsClean {y ∈ f.U | y.2 ∈ ({x.2} : Set P.Point)} R.wall f.ψ (f.frame x 0) x

/-- Identities are fibre bundles over the walls. -/
theorem isClean_id (R : Region P) : (Map.id R).IsClean := by
  intro x hx
  by_cases hw : x ∈ R.wall
  · refine ⟨fun y => y.1 2 - x.1 2, _root_.id, eventually_nhdsWithin_of_forall fun y hy => ?_,
      .inl ⟨hw, fun _ => rfl⟩⟩
    rw [id_ψ hx, id_ψ hy.1]
    rfl
  · exact (Map.id R).isFramedMap.isClean_of_det_ne_zero _ hx hw (by simp [id_frame hx])

/-- Composites of fibre bundles over the walls are such. -/
theorem IsClean.comp {f : Map R K} {g : Map K N} (hf : f.IsClean) (hg : g.IsClean) :
    (f.comp g).IsClean := fun x hx =>
  (Region.IsClean.comp (S := {x.2}) f.isFramedMap g.isFramedMap hx.1 hx.2 (hf x hx.1)
    (hg _ hx.2)).congr
    ⟨hx, rfl⟩ rfl Iff.rfl
      (eventually_nhdsWithin_of_forall fun y hy => congrFun (comp_ψ f g hy.1) 2) fun v => by
        rw [comp_frame f g hx]
        exact ⟨rfl, rfl⟩

/-- Fibre bundles over the walls pull back along maps of the parameters. -/
theorem IsClean.pull {R K : Region Q} {f : Map R K} (hf : f.IsClean) {g : P.Point → Q.Point}
    (hg : ParameterSpace.IsSmooth g) : (f.pull g hg).IsClean := fun x hx =>
  Region.IsClean.pull (X := {y ∈ f.U | y.2 ∈ ({g x.2} : Set Q.Point)}) hg
    (fun _ hy => ⟨hy.1, congrArg g hy.2⟩) (hf (x.1, g x.2) hx)

variable {J : Cell} {R : Region (simplex J.dim)} (g : Map R J.region)

variable {g} in
/-- On the way to the collapse of the slabs fibre bundles over the walls remain such. -/
theorem IsClean.comp_thinSlide (hg : g.IsClean) (β : (Δ[1] : SSet.{0}) _⦋J.dim⦌) :
    (g.comp (J.thinSlide β)).IsClean :=
  fun x hx => J.isClean_thinSlide g β hx.1 (hg x hx.1)

/-- After the collapse of the slabs every framed map is a fibre bundle over the walls. -/
theorem isClean_comp_thinSlide_one :
    (g.comp (J.thinSlide (SSet.stdSimplex.const 1 1 (op ⦋J.dim⦌)))).IsClean :=
  fun _ hx => J.isClean_collapse g _ hx.1 (clock_const_one _)

end Region.Map

variable {p q n : ℕ}

/-- The framed maps of stratified spaces that are fibre bundles over the walls. -/
def cleanMaps (q : ℕ) : MorphismProperty (RegionCell Cell.region q) := fun J K f =>
  Map.IsClean (R := Cell.region (RegionCell.cell K)) (K := Cell.region (RegionCell.cell J)) f

instance : (cleanMaps q).IsMultiplicative where
  id_mem _ := Map.isClean_id _
  comp_mem _ _ hf hg := Map.IsClean.comp hg hf

/-- The slide of the stratified space of a cell. -/
def slideArrow (J : RegionCell Cell.region q) (β : (Δ[1] : SSet.{0}) _⦋q⦌) : J ⟶ J :=
  J.cell.thinSlide β

/-- Slides are natural in the parameters. -/
theorem restrict_slideArrow (J : RegionCell Cell.region q) (β : (Δ[1] : SSet.{0}) _⦋q⦌)
    (α : Fin (p + 1) →o Fin (q + 1)) :
    (RegionCell.restrict (V := Cell.region) (fun _ _ _ => rfl) α).map (slideArrow J β) =
      slideArrow _ ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β) :=
  (J.cell.thinSlide_restrictParam β α).symm

/-- Slides are constant at the start. -/
theorem slideArrow_zero (J : RegionCell Cell.region q) :
    slideArrow J (SSet.stdSimplex.const 1 0 (op ⦋q⦌)) = 𝟙 J :=
  Cell.thinSlide_zero _

/-- The slides after the framed maps of stratified spaces. -/
def slidesAfter (β : (Δ[1] : SSet.{0}) _⦋q⦌) :
    RegionCell Cell.region q ⥤q RegionCell Cell.region q where
  obj J := J
  map {J _} f := slideArrow J β ≫ f

/-- The framed maps of strand regions whose restrictions to the stratified spaces are fibre bundles
over the walls. -/
def cleanPairMaps (L : SimplexCategoryᵒᵖ) : MorphismProperty (pairCells.obj L) := fun _ _ f =>
  cleanMaps L.unop.len ((pairToThin.app L).toFunctor.map f)

instance (L : SimplexCategoryᵒᵖ) : (cleanPairMaps L).IsMultiplicative where
  id_mem J := (cleanMaps L.unop.len).id_mem ((pairToThin.app L).toFunctor.obj J)
  comp_mem f g := (cleanMaps L.unop.len).comp_mem ((pairToThin.app L).toFunctor.map f)
    ((pairToThin.app L).toFunctor.map g)

/-- Operators on the parameters keep fibre bundles over the walls. -/
theorem cleanPairMaps_map {L L' : SimplexCategoryᵒᵖ} (α : L ⟶ L') {J K : pairCells.obj L}
    (f : J ⟶ K) (hf : cleanPairMaps L f) : cleanPairMaps L' ((pairCells.map α).toFunctor.map f) :=
  Map.IsClean.pull hf (isSmooth_operator α.unop.toOrderHom)

/-- The simplicial category of cells and framed maps of their strand regions whose restrictions to
the stratified spaces are fibre bundles over the walls. -/
def cleanPairs : SimplexCategoryᵒᵖ ⥤ Cat.{0, 0} :=
  wideLevels pairCells cleanPairMaps cleanPairMaps_map

/-- The inclusion in the framed maps of strand regions with any restriction. -/
def cleanPairsι : cleanPairs ⟶ pairCells :=
  wideLevelsι pairCells cleanPairMaps cleanPairMaps_map

/-- **The framed maps of strand regions with a restriction to the stratified spaces have the same
chains as those whose restrictions are fibre bundles over the walls**, up to weak equivalence. -/
theorem isWeakEquivalence_cleanPairsι (N : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((levelNerveMap cleanPairsι).app N) :=
  isWeakEquivalence_wideLevelsι (𝒞 := pairCells) (W := cleanPairMaps) cleanPairMaps_map
    (s := fun L => PairCell.slide (q := L.unop.len))
    (fun α => PairCell.slide_restrict α.unop.toOrderHom) (fun _ => PairCell.slide_zero)
    (fun _ β J => (congrArg Map.IsClean (Map.id_comp _)).mp
      (Map.IsClean.comp_thinSlide (J := PairCell.cell J) (Map.isClean_id _) β))
    (fun _ J _ f => Map.isClean_comp_thinSlide_one (J := PairCell.cell J) f.1.2) N

end HigherFusion

end
