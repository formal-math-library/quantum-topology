/-
Ribbon graphs with coupons in space are the morphisms of the category of ribbon graphs.
-/
import Canon.Lemmas.FurtherNotions.CouponGraphs.Kinds
import Canon.Lemmas.FurtherNotions.RibbonMoves
import Canon.Lemmas.RibbonDiagram.CouponRows
import Canon.Lemmas.RibbonGraph.Pushdown.Drawn

/-!
# Ribbon graphs with coupons in space

Consider the ribbon graphs in the cube whose coupons are of the kinds `i : ι`, with the rows of
signs `dom i` and `cod i` at their two sides. Each of them is exactly one morphism of the category
of ribbon graphs `TensorCat.WithCoupons dom cod`, every morphism is such a ribbon graph, and two
ribbon graphs are the same morphism exactly when they can be deformed into each other. Stacks are
composites, juxtapositions are tensor products, and the coupons, crossings, full turns, cups and
caps are those of the category.

## Main definitions and results

* `FurtherNotions.CouponGraphs.HasKinds`: the ribbon graphs with coupons of the given kinds.
* `FurtherNotions.CouponGraphs.IsGraphOf`: a ribbon graph in the cube is a morphism.
* `FurtherNotions.CouponGraphs.existsUnique_isGraphOf`, `FurtherNotions.CouponGraphs.exists_isGraphOf`:
  every ribbon graph is one morphism, and every morphism comes from ribbon graphs.
* `FurtherNotions.CouponGraphs.IsGraphOf.isDeformableTo_iff`: they are the same morphism exactly when
  they can be deformed into each other.
* `FurtherNotions.CouponGraphs.IsGraphOf.comp`, `FurtherNotions.CouponGraphs.IsGraphOf.tensor`: stacks and
  juxtapositions.
-/

open CategoryTheory MonoidalCategory TangleB RibbonDiagramB RibbonGraphB TensorCat
open TensorCat.WithCoupons

noncomputable section

universe w

namespace FurtherNotions.CouponGraphs

variable {ι : Type w} {dom cod : ι → FT} {X Y Z X' Y' : FreeMonoidalCategory (Plain ι × Bool)}

variable (dom cod) in
/-- Every coupon of the ribbon graph `G` in the cube is of some kind `i`: its colour is `{i}`, and
the ribbons at its bottom and its top have the signs `dom i` and `cod i`. -/
def HasKinds {A B : Boundary (Plain ι)} (G : Diagram A B) : Prop :=
  ∀ c, ∃ i, IsKind dom cod (G.couponRow c) i

/-- A deformation keeps the kinds of coupons. -/
theorem hasKinds_iff_of_isDeformableTo {A B : Boundary (Plain ι)} {G G' : Diagram A B}
    (h : G.IsDeformableTo G') : HasKinds dom cod G ↔ HasKinds dom cod G' :=
  (Set.forall_mem_range (p := fun x => ∃ i, IsKind dom cod x i)).symm.trans
    (h.range_couponRow ▸ Set.forall_mem_range)

variable (dom cod) in
/-- The row of signs of a row of ends, as an object of the category of ribbon graphs. -/
abbrev rowSigns (X : FreeMonoidalCategory (Plain ι × Bool)) : WithCoupons dom cod :=
  inclusion.obj (ends (signs (Multiset ι) X))

variable (dom cod) in
/-- The ribbon graph `G` in the cube is the morphism `f`: it can be deformed into a drawing of a
diagram whose graph is `f`. -/
def IsGraphOf (G : Diagram (boundary X) (boundary Y))
    (f : rowSigns dom cod X ⟶ rowSigns dom cod Y) : Prop :=
  ∃ (T : RibbonDiagramB (Plain ι) X Y) (E : Diagram (boundary X) (boundary Y)),
    part dom cod ((Plain.labelling ι).graphOf T) = some f ∧ E.figure = T.figure ∧
      G.IsDeformableTo E

/-- **Two ribbon graphs are the same morphism exactly when they can be deformed into each
other.** -/
theorem IsGraphOf.isDeformableTo_iff {G G' : Diagram (boundary X) (boundary Y)}
    {f f' : rowSigns dom cod X ⟶ rowSigns dom cod Y} (h : IsGraphOf dom cod G f)
    (h' : IsGraphOf dom cod G' f') : G.IsDeformableTo G' ↔ f = f' := by
  obtain ⟨T, E, hf, hE, hG⟩ := h
  obtain ⟨T', E', hf', hE', hG'⟩ := h'
  calc G.IsDeformableTo G' ↔ E.IsDeformableTo E' :=
        ⟨fun h => (hG.symm.trans h).trans hG', fun h => (hG.trans h).trans hG'.symm⟩
    _ ↔ IsotopicB T T' := (RibbonPresentation.isotopicB_iff_isDeformableTo hE hE').symm
    _ ↔ (Plain.labelling ι).graphOf T = (Plain.labelling ι).graphOf T' :=
        (Labelling.graphOf_eq_iff Plain.labelling_bijective).symm
    _ ↔ f = f' := ⟨fun h => Option.some_injective _
        (hf.symm.trans ((congrArg (part dom cod) h).trans hf')), fun h =>
          (withLabels_map_eq hf).symm.trans ((congrArg _ h).trans (withLabels_map_eq hf'))⟩

/-- Ribbon graphs that can be deformed into each other are the same morphism. -/
theorem isGraphOf_iff_of_isDeformableTo {G G' : Diagram (boundary X) (boundary Y)}
    (h : G.IsDeformableTo G') {f} : IsGraphOf dom cod G f ↔ IsGraphOf dom cod G' f :=
  exists₂_congr fun _ _ => and_congr_right' (and_congr_right' ⟨h.symm.trans, h.trans⟩)

/-- **A ribbon graph in the cube with coupons of the given kinds is exactly one morphism.** -/
theorem existsUnique_isGraphOf {G : Diagram (boundary X) (boundary Y)} (hG : HasKinds dom cod G) :
    ∃! f, IsGraphOf dom cod G f := by
  obtain ⟨T, E, hE, h⟩ := G.exists_isDeformableTo_drawn
  obtain ⟨f, hf⟩ := (exists_part_graphOf_eq_iff (dom := dom) (cod := cod) T).2 fun x hx => by
    obtain ⟨c, rfl⟩ := exists_couponRow_eq_of_mem_couponRows T hE hx
    exact (hasKinds_iff_of_isDeformableTo h).1 hG c
  exact ⟨f, ⟨T, E, hf, hE, h⟩, fun f' h' =>
    (h'.isDeformableTo_iff ⟨T, E, hf, hE, h⟩).1 (.refl _)⟩

/-- **Every morphism is a ribbon graph in the cube.** -/
theorem exists_isGraphOf (f : rowSigns dom cod X ⟶ rowSigns dom cod Y) :
    ∃ G : Diagram (boundary X) (boundary Y), HasKinds dom cod G ∧ IsGraphOf dom cod G f := by
  obtain ⟨T, hT⟩ := Labelling.exists_graphOf_eq Plain.labelling_bijective
    ((withLabels dom cod).map f : signs (Multiset ι) X ⟶ signs (Multiset ι) Y)
  have hf : part dom cod ((Plain.labelling ι).graphOf T) = some f :=
    (congrArg (part dom cod) hT).trans (part_withLabels f)
  obtain ⟨G, hG⟩ := isDrawn T
  exact ⟨G, fun c => (exists_part_graphOf_eq_iff T).1 ⟨f, hf⟩ _ (couponRow_mem_couponRows T hG c),
    T, G, hf, hG, .refl _⟩

/-! ### Composites and tensor products -/

/-- **Stacks are composites.** -/
theorem IsGraphOf.comp {G : Diagram (boundary X) (boundary Y)}
    {G' : Diagram (boundary Y) (boundary Z)} {S : Diagram (boundary X) (boundary Z)}
    {f : rowSigns dom cod X ⟶ rowSigns dom cod Y} {g : rowSigns dom cod Y ⟶ rowSigns dom cod Z}
    (h : IsGraphOf dom cod G f) (h' : IsGraphOf dom cod G' g) (hS : G.IsStack G' S) :
    IsGraphOf dom cod S (f ≫ g) := by
  obtain ⟨T, E, hf, hE, hG⟩ := h
  obtain ⟨T', E', hg, hE', hG'⟩ := h'
  obtain ⟨F, hF⟩ := isDrawn (T.comp T')
  refine ⟨T.comp T', F, (part_comp _ _).trans (congrArg₂ (Option.map₂ _) hf hg), hF,
    Export.isDeformableTo_of_isStack hG hG' hS ?_⟩
  constructor <;> rw [hF, hE, hE'] <;> rfl

/-- **Juxtapositions are tensor products.** -/
theorem IsGraphOf.tensor {G : Diagram (boundary X) (boundary Y)}
    {G' : Diagram (boundary X') (boundary Y')}
    {S : Diagram (boundary (X.tensor X')) (boundary (Y.tensor Y'))}
    {f : rowSigns dom cod X ⟶ rowSigns dom cod Y} {g : rowSigns dom cod X' ⟶ rowSigns dom cod Y'}
    (h : IsGraphOf dom cod G f) (h' : IsGraphOf dom cod G' g) (hS : G.IsTensor G' S) :
    IsGraphOf dom cod S (f ⊗ₘ g) := by
  obtain ⟨T, E, hf, hE, hG⟩ := h
  obtain ⟨T', E', hg, hE', hG'⟩ := h'
  obtain ⟨F, hF⟩ := isDrawn (T.tensor T')
  refine ⟨T.tensor T', F, (part_tensor _ _).trans (congrArg₂ (Option.map₂ _) hf hg), hF,
    Export.isDeformableTo_of_isTensor hG hG' hS ?_⟩
  show F.figure = _
  rw [hF, hE, hE']
  rfl

/-! ### Elementary ribbon graphs -/

/-- Vertical ribbons are the identity. -/
theorem isGraphOf_of_isVertical {G : Diagram (boundary X) (boundary X)} (hG : G.IsVertical) :
    IsGraphOf dom cod G (𝟙 (rowSigns dom cod X)) :=
  ⟨.id X, G, rfl, hG, .refl _⟩

/-- Crossings are braidings. -/
theorem isGraphOf_crossing {G : Diagram (boundary (X.tensor Y)) (boundary (Y.tensor X))}
    (hG : G.figure = (RibbonDiagramB.crossing X Y).figure) :
    IsGraphOf dom cod G (β_ (rowSigns dom cod X) (rowSigns dom cod Y)).hom :=
  ⟨_, G, rfl, hG, .refl _⟩

/-- Full turns are twists. -/
theorem isGraphOf_twist {G : Diagram (boundary X) (boundary X)}
    (hG : G.figure = (RibbonDiagramB.twist X).figure) :
    IsGraphOf dom cod G (WithCoupons.twist.hom.app (rowSigns dom cod X)) :=
  ⟨_, G, rfl, hG, .refl _⟩

/-- A cup is the cup of framed tangles. -/
theorem isGraphOf_cup (V : Plain ι) {G : Diagram (boundary .unit)
    (boundary (.tensor (.of (V, true)) (.of (V, false))))}
    (hG : G.figure = (RibbonDiagramB.cup V).figure) :
    IsGraphOf dom cod G (inclusion.map (FramedHom.cup false)) :=
  ⟨_, G, rfl, hG, .refl _⟩

/-- A cap is the cap of framed tangles. -/
theorem isGraphOf_cap (V : Plain ι) {G : Diagram
    (boundary (.tensor (.of (V, false)) (.of (V, true)))) (boundary .unit)}
    (hG : G.figure = (RibbonDiagramB.cap V).figure) :
    IsGraphOf dom cod G (inclusion.map (FramedHom.cap false)) :=
  ⟨_, G, rfl, hG, .refl _⟩

/-- A coupon of the kind `i` between the rows of signs `dom i` and `cod i` is the coupon `i` of the
category. -/
theorem isGraphOf_coupon {i : ι} {c : obj X ⟶ obj Y} (hc : Plain.kinds c = {i})
    (hX : rowSigns dom cod X = inclusion.obj (dom i))
    (hY : inclusion.obj (cod i) = rowSigns dom cod Y) {G : Diagram (boundary X) (boundary Y)}
    (hG : G.figure = (RibbonDiagramB.coupon X Y c).figure) :
    IsGraphOf dom cod G (eqToHom hX ≫ coupon i ≫ eqToHom hY) := by
  refine ⟨_, G, ?_, hG, .refl _⟩
  have key : ∀ (a b : FT) (m : Multiset ι) (_ : m = {i}) (ha : a = dom i) (hb : cod i = b),
      couponPart (dom := dom) (cod := cod) (a, b, m) = some (eqToHom (congrArg _ ha) ≫ coupon i ≫
        eqToHom (congrArg _ hb)) := by
    rintro _ _ _ rfl rfl rfl
    exact (couponPart_kindOf i).trans (congrArg some
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  exact key _ _ _ hc hX hY

end FurtherNotions.CouponGraphs
