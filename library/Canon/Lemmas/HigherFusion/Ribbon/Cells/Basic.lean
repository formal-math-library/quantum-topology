import Canon.Lemmas.HigherCat.LevelNerve
import Canon.Lemmas.HigherFusion.Ribbon.ParameterRestriction
import Canon.Lemmas.HigherFusion.Ribbon.Regions.Slides

/-!
# The simplicial categories of cells

The cells over the simplices are the objects of three simplicial categories.  The arrows are the
framed maps of their strand regions, those of the stratified spaces that they stand for, or the maps
of the first kind that restrict to maps of the second.  An arrow from `J` to `K` is a framed map
from the region of `K` to that of `J`: the link map of a bundle over the 1-simplex with the special
fibre `J` and the generic fibre `K`.

## Main definitions

* `HigherFusion.SimplexCell q`: the cells over the simplex of dimension `q`.
* `HigherFusion.fatCells`, `HigherFusion.thinCells`, `HigherFusion.pairCells`: the three simplicial
  categories.
* `HigherFusion.pairToFat`, `HigherFusion.pairToThin`: the functors between them.
-/

open CategoryTheory HigherBord Opposite

noncomputable section

namespace HigherFusion

open Region

open ParameterSpace (simplex IsSmooth)

variable {p q r : ℕ}

/-- The cells over the simplex of dimension `q`. -/
def SimplexCell (q : ℕ) : Type :=
  Σ len : Fin 3 → ℕ,
    {I : ∀ i, IntSimplex (len i) q // ∀ i, ∀ j j', j < j' → ∀ s, (I i).b j s < (I i).a j' s}

namespace SimplexCell

/-- The cell. -/
abbrev cell (J : SimplexCell q) : Cell := ⟨q, J⟩

/-- The restriction along an operator on the parameters. -/
def restrict (α : Fin (p + 1) →o Fin (q + 1)) (J : SimplexCell q) : SimplexCell p :=
  (J.cell.restrictParam α).2

/-- Restriction along the identity changes nothing. -/
theorem restrict_id (J : SimplexCell q) : J.restrict OrderHom.id = J :=
  Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i => IntSimplex.spatial_id (J.2.1 i))))

/-- Restriction in two steps is restriction along the composite. -/
theorem restrict_comp (α : Fin (p + 1) →o Fin (q + 1)) (β : Fin (r + 1) →o Fin (p + 1))
    (J : SimplexCell q) : J.restrict (α.comp β) = (J.restrict α).restrict β :=
  Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i => IntSimplex.spatial_comp β α (J.2.1 i))))

end SimplexCell

/-- Operators are smooth maps of the parameters. -/
theorem isSmooth_operator (α : Fin (p + 1) →o Fin (q + 1)) :
    IsSmooth (P := simplex p) (Q := simplex q) (ExtSimplex.map α) :=
  (ExtSimplex.pushforward α).contDiff.comp (contDiff_retractToSimplex p)

namespace Region.Map

/-- The framed map over the simplex `p` that an operator gives for one over the simplex `q`. -/
abbrev alongOperator {R K : Region (simplex q)} (f : Map R K) (α : Fin (p + 1) →o Fin (q + 1)) :
    Map (P := simplex p) (R.pull (ExtSimplex.map α)) (K.pull (ExtSimplex.map α)) :=
  f.pull (P := simplex p) (ExtSimplex.map α) (isSmooth_operator α)

/-- Commutative squares of framed maps restrict along operators. -/
theorem square_alongOperator {R R' K K' : Region (simplex q)} {i : Map R R'} {f : Map R' K'}
    {g : Map R K} {j : Map K K'} (h : i.comp f = g.comp j) (α : Fin (p + 1) →o Fin (q + 1)) :
    (i.alongOperator α).comp (f.alongOperator α) = (g.alongOperator α).comp (j.alongOperator α) :=
  congrArg (alongOperator · α) h

end Region.Map

/-- The cells over a simplex as the objects of a category, for a region `V` of every cell: the
arrows from `J` to `K` are the framed maps from the region of `K` to that of `J`. -/
def RegionCell (_V : ∀ J : Cell, Region (simplex J.dim)) (q : ℕ) : Type := SimplexCell q

namespace RegionCell

variable {V : ∀ J : Cell, Region (simplex J.dim)}

/-- The cell. -/
abbrev cell (J : RegionCell V q) : Cell := SimplexCell.cell J

instance category : SmallCategory (RegionCell V q) where
  Hom J K := Map (V K.cell) (V J.cell)
  id J := Map.id (V J.cell)
  comp f g := Map.comp g f
  id_comp := Map.comp_id
  comp_id := Map.id_comp
  assoc f g h := (Map.comp_assoc h g f).symm

/-- Arrows between equal cells with the same set, map and frames are equal. -/
theorem heq_of_eq {J J' K K' : RegionCell V q} (hJ : J = J') (hK : K = K') {f : J ⟶ K}
    {f' : J' ⟶ K'} (hU : Map.U f = Map.U f') (hψ : Map.ψ f = Map.ψ f')
    (hF : Map.frame f = Map.frame f') : HEq f f' := by
  subst hJ hK
  exact _root_.heq_of_eq (Map.ext hU hψ hF)

/-- The restriction of cells and framed maps along an operator on the parameters. -/
def restrict (hV : ∀ (J : Cell) {m : ℕ} (α : Fin (m + 1) →o Fin (J.dim + 1)),
    V (J.restrictParam α) = (V J).pull (ExtSimplex.map α)) (α : Fin (p + 1) →o Fin (q + 1)) :
    RegionCell V q ⥤ RegionCell V p where
  obj J := SimplexCell.restrict α J
  map {J K} f :=
    { U := {x | (x.1, ExtSimplex.map α x.2) ∈ Map.U f}
      ψ := fun x => Map.ψ f (x.1, ExtSimplex.map α x.2)
      frame := fun x => Map.frame f (x.1, ExtSimplex.map α x.2)
      isFramedMap :=
        have h := Map.isFramedMap_pull f (isSmooth_operator α)
        have hJ := hV J.cell α
        have hK := hV K.cell α
        hK ▸ hJ ▸ h }
  map_id J :=
    have h := congrArg Region.space (hV J.cell α)
    Map.ext_of_mem h.symm (fun _ hx => (Map.id_ψ hx).trans (Map.id_ψ (h.ge hx)).symm)
      fun _ hx t => (Map.id_frame hx t).trans (Map.id_frame (h.ge hx) t).symm
  map_comp _ _ := Map.ext rfl rfl rfl

end RegionCell

/-- The simplicial category of cells and framed maps, for a region of every cell that is natural in
the parameters. -/
def regionCells (V : ∀ J : Cell, Region (simplex J.dim))
    (hV : ∀ (J : Cell) {m : ℕ} (α : Fin (m + 1) →o Fin (J.dim + 1)),
      V (J.restrictParam α) = (V J).pull (ExtSimplex.map α)) :
    SimplexCategoryᵒᵖ ⥤ Cat.{0, 0} where
  obj L := Cat.of (RegionCell V L.unop.len)
  map f := (RegionCell.restrict hV f.unop.toOrderHom).toCatHom
  map_id L := by
    refine Cat.ext (Functor.hext (fun J => SimplexCell.restrict_id J) fun J K f => ?_)
    have h : ∀ x : SpacePoint L.unop.len,
        (x.1, ExtSimplex.map (OrderHom.id : _ →o Fin (L.unop.len + 1)) x.2) = x := fun x =>
      Prod.ext rfl (ExtSimplex.map_id x.2)
    exact RegionCell.heq_of_eq (SimplexCell.restrict_id J) (SimplexCell.restrict_id K)
      (Set.ext fun x => iff_of_eq (congrArg (· ∈ Map.U f) (h x)))
      (funext fun x => congrArg (Map.ψ f) (h x)) (funext fun x => congrArg (Map.frame f) (h x))
  map_comp {L L' L''} f g := by
    let α := f.unop.toOrderHom
    let β := g.unop.toOrderHom
    refine Cat.ext (Functor.hext (fun J => SimplexCell.restrict_comp α β J) fun J K a => ?_)
    have h : ∀ x : SpacePoint L''.unop.len, (x.1, ExtSimplex.map (α.comp β) x.2) =
        (x.1, ExtSimplex.map α (ExtSimplex.map β x.2)) := fun x =>
      Prod.ext rfl (ExtSimplex.map_comp β α x.2)
    exact RegionCell.heq_of_eq (SimplexCell.restrict_comp α β J) (SimplexCell.restrict_comp α β K)
      (Set.ext fun x => iff_of_eq (congrArg (· ∈ Map.U a) (h x)))
      (funext fun x => congrArg (Map.ψ a) (h x)) (funext fun x => congrArg (Map.frame a) (h x))

/-- The simplicial category of cells and framed maps of their strand regions. -/
abbrev fatCells : SimplexCategoryᵒᵖ ⥤ Cat.{0, 0} := regionCells Cell.fatRegion fun _ _ _ => rfl

/-- The simplicial category of cells and framed maps of their stratified spaces. -/
abbrev thinCells : SimplexCategoryᵒᵖ ⥤ Cat.{0, 0} := regionCells Cell.region fun _ _ _ => rfl

/-- The cells over a simplex as the objects of a category whose arrows are framed maps of strand
regions with a restriction to the stratified spaces. -/
def PairCell (q : ℕ) : Type := SimplexCell q

namespace PairCell

/-- The cell. -/
abbrev cell (J : PairCell q) : Cell := SimplexCell.cell J

instance category : SmallCategory (PairCell q) where
  Hom J K := {f : Map K.cell.fatRegion J.cell.fatRegion × Map K.cell.region J.cell.region //
    K.cell.inclusionMap.comp f.1 = f.2.comp J.cell.inclusionMap}
  id J := ⟨(Map.id _, Map.id _), (Map.comp_id _).trans (Map.id_comp _).symm⟩
  comp f g := ⟨(g.1.1.comp f.1.1, g.1.2.comp f.1.2), by
    rw [← Map.comp_assoc, g.2, Map.comp_assoc, f.2, Map.comp_assoc]⟩
  id_comp _ := Subtype.ext (Prod.ext (Map.comp_id _) (Map.comp_id _))
  comp_id _ := Subtype.ext (Prod.ext (Map.id_comp _) (Map.id_comp _))
  assoc _ _ _ := Subtype.ext (Prod.ext (Map.comp_assoc _ _ _).symm (Map.comp_assoc _ _ _).symm)

/-- Arrows between equal cells with the same two maps are equal. -/
theorem heq_of_heq {J J' K K' : PairCell q} (hJ : J = J') (hK : K = K') {f : J ⟶ K}
    {f' : J' ⟶ K'} (h : HEq f.1.1 f'.1.1) (h' : HEq f.1.2 f'.1.2) : HEq f f' := by
  subst hJ hK
  exact heq_of_eq (Subtype.ext (Prod.ext (eq_of_heq h) (eq_of_heq h')))

/-- The restriction of cells and their framed maps along an operator on the parameters. -/
def restrict (α : Fin (p + 1) →o Fin (q + 1)) : PairCell q ⥤ PairCell p where
  obj J := SimplexCell.restrict α J
  map {J K} f :=
    ⟨((fatCells.map (SimplexCategory.mkHom α).op).toFunctor.map (X := J) (Y := K) f.1.1,
      (thinCells.map (SimplexCategory.mkHom α).op).toFunctor.map (X := J) (Y := K) f.1.2), by
        have h := Map.square_alongOperator f.2 α
        exact h⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end PairCell

/-- The simplicial category of cells and framed maps of their strand regions with a restriction to
the stratified spaces. -/
def pairCells : SimplexCategoryᵒᵖ ⥤ Cat.{0, 0} where
  obj L := Cat.of (PairCell L.unop.len)
  map f := (PairCell.restrict f.unop.toOrderHom).toCatHom
  map_id L := Cat.ext <| Functor.hext (fun J => SimplexCell.restrict_id J) fun J K f =>
    PairCell.heq_of_heq (SimplexCell.restrict_id J) (SimplexCell.restrict_id K)
      (Functor.hcongr_hom (congrArg Cat.Hom.toFunctor (fatCells.map_id L)) (X := J) (Y := K) f.1.1)
      (Functor.hcongr_hom (congrArg Cat.Hom.toFunctor (thinCells.map_id L)) (X := J) (Y := K) f.1.2)
  map_comp α β := Cat.ext <| Functor.hext (fun J => SimplexCell.restrict_comp _ _ J) fun J K f =>
    PairCell.heq_of_heq (SimplexCell.restrict_comp _ _ J) (SimplexCell.restrict_comp _ _ K)
      (Functor.hcongr_hom (congrArg Cat.Hom.toFunctor (fatCells.map_comp α β))
        (X := J) (Y := K) f.1.1)
      (Functor.hcongr_hom (congrArg Cat.Hom.toFunctor (thinCells.map_comp α β))
        (X := J) (Y := K) f.1.2)

/-- The framed maps of strand regions. -/
def pairToFat : pairCells ⟶ fatCells where
  app _ := Functor.toCatHom
    { obj J := J
      map f := f.1.1 }
  naturality _ _ _ := rfl

/-- The framed maps of stratified spaces. -/
def pairToThin : pairCells ⟶ thinCells where
  app _ := Functor.toCatHom
    { obj J := J
      map f := f.1.2 }
  naturality _ _ _ := rfl

end HigherFusion

end
