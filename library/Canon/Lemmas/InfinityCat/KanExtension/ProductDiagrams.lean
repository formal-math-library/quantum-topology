import Canon.InfinityCat.CartesianOperad
import Canon.Lemmas.ComplementaryLemmas.Spectral.ProductPowers
import Canon.Lemmas.FurtherTheory.AugmentedCechNerve.PowerFunctorExistence
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.InfinityCat.Multilinear.Basic
import Canon.Lemmas.FurtherNotions.SelfModule.ChangeOfAlgebra
import Canon.Lemmas.SSet.NerveRightKanExtension

/-!
# Diagrams whose values are products of the values at cells

Let `Q` be a thin category with a family of objects, the cells, between which there are no arrows
but identities.  A diagram on `Q` in a quasicategory is a *product diagram* when its value at every
object `b` is the product of its values at the cells that receive an arrow from `b`.  Such a diagram
is right Kan extended from the cells, so it is determined by its values there: families of product
diagrams are families of values at the cells (Lurie, *Higher topos theory*, Proposition 4.3.2.15).

## Main definitions and results

* `InfinityCat.IsProductDiagram`: the product diagrams.
* `InfinityCat.isFullyFaithful_valuesAtCells`: evaluation at the cells is fully faithful on them.
* `InfinityCat.isEquivalence_valuesAtCells`: it is an equivalence if the products exist.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.KanExtension InfinityCat.NerveCone ComplementaryLemmas FurtherTheory.AugmentedCechNerve

noncomputable section

namespace InfinityCat

/-- The objects that are cells, in the opposite category. -/
abbrev ProductDiagram.IsCell {Q : Type w} {ι : Type} (cell : ι → Q) (a : Qᵒᵖ) : Prop :=
  ∃ i, op (cell i) = a

section Ends

variable {A X : SSet.{w}} (h : A ⊗ Δ[1] ⟶ X)

/-- The start of a homotopy read in the opposite. -/
theorem ι₀_opCylinder_comp : ι₀ ≫ opCylinder A ≫ opFunctor.map h = opFunctor.map (ι₁ ≫ h) := by
  rw [← Category.assoc, ι₀_opCylinder, ← Functor.map_comp]

/-- The end of a homotopy read in the opposite. -/
theorem ι₁_opCylinder_comp : ι₁ ≫ opCylinder A ≫ opFunctor.map h = opFunctor.map (ι₀ ≫ h) := by
  rw [← Category.assoc, ι₁_opCylinder, ← Functor.map_comp]

end Ends

/-- Products of finite families exist as soon as those of the families on `Fin n` do. -/
theorem exists_isProductCone_of_finite {X : SSet.{w}} {I : Type} [Finite I]
    (hX : ∀ (n : ℕ) (a : Fin n → X _⦋0⦌),
      ∃ (x : X _⦋0⦌) (e : ∀ i, Edge x (a i)), IsProductCone (edgeFan e)) (a : I → X _⦋0⦌) :
    ∃ (x : X _⦋0⦌) (e : ∀ i, Edge x (a i)), IsProductCone (edgeFan e) := by
  obtain ⟨n, ⟨φ⟩⟩ := Finite.exists_equiv_fin I
  obtain ⟨a, rfl⟩ : ∃ b : Fin n → X _⦋0⦌, a = fun i => b (φ i) :=
    ⟨fun k => a (φ.symm k), funext fun i => (congrArg a (φ.symm_apply_apply i)).symm⟩
  obtain ⟨x, e, he⟩ := hX n a
  exact ⟨x, fun i => e (φ i), (isProductCone_iff_bijective _).2 fun K z =>
    (Equiv.piCongrLeft' _ φ.symm).bijective.comp ((isProductCone_iff_bijective _).1 he K z)⟩

variable {Q : Type (max u v)} [Category.{v} Q] {ι : Type} (cell : ι → Q) {X : SSet.{max u v}}

/-- The cells that receive an arrow from `b`. -/
abbrev CellUnder (b : Q) : Type := {i // Nonempty (b ⟶ cell i)}

/-- The diagram `F` is a **product diagram**: for every object `b` the edges from its value at `b`
to its values at the cells that receive an arrow from `b` form a product cone. -/
def IsProductDiagram (F : nerve Q ⟶ X) : Prop :=
  ∀ b, IsProductCone (edgeFan fun i : CellUnder cell b => (nerve.edgeMk i.2.some).map F)

namespace ProductDiagram


/-- The cells over an object of the opposite category. -/
abbrev BelowCell (b : Qᵒᵖ) : Type (max u v) := Below (IsCell cell) b

/-- A cell that receives an arrow from `b`, as a cell over `b` in the opposite category. -/
def cellObj (b : Qᵒᵖ) (i : CellUnder cell b.unop) : BelowCell cell b :=
  CostructuredArrow.mk (Y := (⟨op (cell i.1), _, rfl⟩ : ObjectProperty.FullSubcategory _))
    (show (ObjectProperty.ι (IsCell cell)).obj ⟨op (cell i.1), _, rfl⟩ ⟶ b from i.2.some.op)

/-- The cell given by a cell over an object. -/
def cellLabel {b : Qᵒᵖ} (k : BelowCell cell b) : CellUnder cell b.unop :=
  ⟨k.left.property.choose,
    ⟨k.hom.unop ≫ eqToHom (congrArg unop k.left.property.choose_spec).symm⟩⟩

variable [Quiver.IsThin Q]

instance (b : Qᵒᵖ) : Quiver.IsThin (BelowCell cell b) := fun _ _ => ⟨fun _ _ =>
  CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (Quiver.Hom.unop_inj
    (Subsingleton.elim _ _)))⟩

variable {cell} in
/-- Cells over an object are given by their underlying objects. -/
theorem belowCell_ext {b : Qᵒᵖ} {k k' : BelowCell cell b} (h : k.left.obj = k'.left.obj) :
    k = k' := by
  obtain ⟨⟨a, ha⟩, ⟨⟨⟩⟩, p⟩ := k
  obtain ⟨⟨a', ha'⟩, ⟨⟨⟩⟩, p'⟩ := k'
  obtain rfl : a = a' := h
  exact congrArg (fun z => CostructuredArrow.mk (S := ObjectProperty.ι (IsCell cell))
    (Y := ⟨a, ha⟩) z) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- The cell of a cell over an object. -/
theorem cellObj_cellLabel {b : Qᵒᵖ} (k : BelowCell cell b) :
    cellObj cell b (cellLabel cell k) = k :=
  belowCell_ext k.left.property.choose_spec

variable {cell} (hcell : ∀ i j, (cell i ⟶ cell j) → i = j)

include hcell

/-- Between the cells over an object there are no arrows but identities. -/
theorem belowCell_eq_of_hom {b : Qᵒᵖ} {k k' : BelowCell cell b} (f : k ⟶ k') : k = k' := by
  obtain ⟨i, hi⟩ := k.left.property
  obtain ⟨j, hj⟩ := k'.left.property
  refine belowCell_ext (hi.symm.trans (Eq.trans ?_ hj))
  exact congrArg (fun i => op (cell i)) (hcell _ _
    (eqToHom (congrArg unop hj) ≫ f.left.hom.unop ≫ eqToHom (congrArg unop hi).symm)).symm

omit [Quiver.IsThin Q] in
/-- The label of a cell is the cell. -/
theorem cellLabel_cellObj {b : Qᵒᵖ} (i : CellUnder cell b.unop) :
    cellLabel cell (cellObj cell b i) = i :=
  Subtype.ext (hcell _ _ (eqToHom (congrArg unop (cellObj cell b i).left.property.choose_spec)))

/-- The nerve of the cells over an object is a discrete simplicial set. -/
def cellsNerveIso (b : Qᵒᵖ) : DiscreteDiagram.sset (ULift.{max u v} (CellUnder cell b.unop)) ≅
    nerve (BelowCell cell b) :=
  NatIso.ofComponents (fun d => Equiv.toIso
    { toFun := fun s => ((Functor.const (Fin (d.unop.len + 1))).obj (cellObj cell b s.down) :
        ComposableArrows (BelowCell cell b) d.unop.len)
      invFun := fun x => ULift.up
        (cellLabel cell ((x : ComposableArrows (BelowCell cell b) d.unop.len).obj 0))
      left_inv := fun s => ULift.ext _ _ (cellLabel_cellObj hcell s.down)
      right_inv := fun x => by
        let y : ComposableArrows (BelowCell cell b) d.unop.len := x
        have e (i) : cellObj cell b (cellLabel cell (y.obj 0)) = y.obj i :=
          (cellObj_cellLabel cell _).trans
            (belowCell_eq_of_hom hcell (y.map (homOfLE (Fin.zero_le i))))
        exact Functor.hext (F := (Functor.const _).obj _) (G := y) e fun i j f =>
          Subsingleton.helim (congrArg₂ (· ⟶ ·) (e i) (e j)) _ _ })
    fun _ => rfl

/-- The edges of a diagram at the cells under `b`, read backwards, are the legs of the cone of the
cells over `b` in the opposite category. -/
theorem whiskerRight_legs_outsideCone (F : nerve Q ⟶ X) (b : Qᵒᵖ)
    {h : DiscreteDiagram.sset (ULift.{max u v} (CellUnder cell b.unop)) ⊗ Δ[1] ⟶ X}
    (hh : ∀ s, SSet.yonedaEquiv (lift (SSet.const s) (𝟙 Δ[1]) ≫ h) =
      ((nerve.edgeMk s.down.2.some).map F).edge) :
    (cellsNerveIso hcell b).hom ▷ Δ[1] ≫ legs (belowCell_eq_of_hom hcell) 0 ≫
      nerveMap (outsideCone (IsCell cell) b) ≫ dual (𝟭 _) F =
        opCylinder (DiscreteDiagram.sset (ULift.{max u v} (CellUnder cell b.unop))) ≫
          opFunctor.map h := by
  refine DiscreteDiagram.cylinder_ext fun s => SSet.yonedaEquiv.injective
    (Eq.trans ?_ (ProductPowers.yonedaEquiv_opCylinder h s).symm)
  refine Eq.trans ?_ (congrArg opObjEquiv.symm (hh s)).symm
  refine congrArg (fun z => (opFunctor.map F).app _ z) (opObjEquiv.injective ?_)
  refine ComposableArrows.ext₁ ?_ ?_ ?_
  · rfl
  · rfl
  · exact Subsingleton.elim _ _

/-- The cone of the cells over an object ends at its apex. -/
theorem ι₁_legs_outsideCone (F : nerve Q ⟶ X) (b : Qᵒᵖ) :
    ι₁ ≫ legs (belowCell_eq_of_hom hcell) 0 ≫ nerveMap (outsideCone (IsCell cell) b) ≫
      dual (𝟭 _) F = SSet.const ((nerveMap (outsideCone (IsCell cell) b) ≫
        dual (𝟭 _) F).app _ apex) := by
  have hx : ι₁ ≫ legs (K := BelowCell cell b) (belowCell_eq_of_hom hcell) 0 = SSet.const apex := by
    ext d x
    refine join_chain_ext fun i => ?_
    rfl
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hx).trans (const_comp _ _))

/-- The diagram `F` has a product at `b` exactly when the cone of the cells over `b` is a colimit
cocone in the opposite. -/
theorem isProductCone_iff_isColimitCocone [Quasicategory X] (F : nerve Q ⟶ X) (b : Qᵒᵖ) :
    IsProductCone (edgeFan fun i : CellUnder cell b.unop => (nerve.edgeMk i.2.some).map F) ↔
      IsColimitCocone (legs (belowCell_eq_of_hom hcell) 0 ≫ nerveMap (outsideCone (IsCell cell) b) ≫
        dual (𝟭 _) F) ((nerveMap (outsideCone (IsCell cell) b) ≫ dual (𝟭 _) F).app _ apex) := by
  obtain ⟨h, h₀, h₁, hh⟩ := DiscreteDiagram.exists_cone
    fun s : ULift.{max u v} (CellUnder cell b.unop) => (nerve.edgeMk s.down.2.some).map F
  have : Quasicategory X.op := JoyalHorn.quasicategory_op
  have hv : (nerveMap (outsideCone (IsCell cell) b) ≫ dual (𝟭 _) F).app _ apex =
      opObjEquiv.symm (F.app (op ⦋0⦌) (nerveEquiv.symm b.unop)) :=
    congrArg (fun z => opObjEquiv.symm (F.app _ z)) (ComposableArrows.ext₀ rfl)
  refine ((isProductCone_edgeFan_iff_isFinalCone h₀ h₁ hh).trans
    (isFinalCone_iff_opCylinder h₀)).trans (Iff.trans ?_ (isColimitCocone_whiskerRight_iff
      (cellsNerveIso hcell b) _ _ (ι₁_legs_outsideCone hcell F b)))
  rw [whiskerRight_legs_outsideCone hcell F b hh, hv]
  exact Iff.rfl

/-- **A product diagram is right Kan extended from the cells.** -/
theorem isColimitOver_outsideCone [Quasicategory X] {F : nerve Q ⟶ X} (hF : IsProductDiagram cell F)
    (b : Qᵒᵖ) : IsColimitOver (opFunctor.map (terminal.from X))
      (nerveMap (outsideCone (IsCell cell) b) ≫ dual (𝟭 _) F) := by
  have : Quasicategory X.op := JoyalHorn.quasicategory_op
  exact isColimitOver_of_isColimitCocone_legs (belowCell_eq_of_hom hcell)
    (IsTerminal.isTerminalObj SSet.opFunctor _ terminalIsTerminal) _
    ((isProductCone_iff_isColimitCocone hcell F b).1 (hF b.unop))

omit [Quiver.IsThin Q] hcell in
/-- The cell of a chain of cells. -/
def chainLabel {d : SimplexCategoryᵒᵖ} (x : (chainsIn (IsCell cell) : SSet.{max u v}).obj d) : ι :=
  (x.2 0).choose

omit [Quiver.IsThin Q] in
/-- A chain of cells is constant. -/
theorem chainLabel_eq {d : SimplexCategoryᵒᵖ} (x : (chainsIn (IsCell cell) : SSet.{max u v}).obj d)
    {i : ι} {j : Fin (d.unop.len + 1)} (h : (x.1 : ComposableArrows Q d.unop.len).obj j = cell i) :
    chainLabel x = i :=
  hcell _ _ (eqToHom (congrArg unop (x.2 0).choose_spec) ≫
    (x.1 : ComposableArrows Q d.unop.len).map (homOfLE (Fin.zero_le j)) ≫ eqToHom h)

/-- A chain of cells is the constant chain at its cell. -/
theorem eq_map_const {d : SimplexCategoryᵒᵖ}
    (x : (chainsIn (IsCell cell) : SSet.{max u v}).obj d) :
    x.1 = (nerve Q).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
      (nerveEquiv.symm (cell (chainLabel x))) := by
  refine CategoryTheory.Functor.ext (fun j => ?_) fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨i, hi⟩ := x.2 j
  exact (congrArg unop hi).symm.trans
    (congrArg cell (chainLabel_eq hcell x (congrArg unop hi).symm).symm)

/-- A family of maps, as a map on the chains of cells. -/
def cellFamily {K : SSet.{max u v}} (f : ι → (K ⟶ X)) :
    (chainsIn (IsCell cell) : SSet.{max u v}) ⊗ K ⟶ X where
  app d := ↾fun x => (f (chainLabel x.1)).app d x.2
  naturality d d' φ := ConcreteCategory.hom_ext _ _ fun x => by
    have e : chainLabel ((chainsIn (IsCell cell) : SSet.{max u v}).map φ x.1) = chainLabel x.1 := by
      refine chainLabel_eq hcell _ (j := 0) ?_
      exact congrArg (fun y : (nerve Q).obj d =>
        (y : ComposableArrows Q d.unop.len).obj (φ.unop.toOrderHom 0)) (eq_map_const hcell x.1)
    refine (congrArg (fun i => (f i).app d' (K.map φ x.2)) e).trans ?_
    exact NatTrans.naturality_apply (f (chainLabel x.1)) φ x.2

/-- A map on the chains of cells is given by its values at the cells. -/
theorem ι_whiskerRight_comp_eq_cellFamily_iff {K : SSet.{max u v}} {f : ι → (K ⟶ X)}
    {G : nerve Q ⊗ K ⟶ X} : (chainsIn (IsCell cell)).ι ▷ K ≫ G = cellFamily hcell f ↔
      ∀ i, lift (SSet.const (nerveEquiv.symm (cell i))) (𝟙 K) ≫ G = f i := by
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · ext d s
    let x : (chainsIn (IsCell cell) : SSet.{max u v}).obj d :=
      ⟨(nerve Q).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (nerveEquiv.symm (cell i)),
        fun _ => ⟨i, rfl⟩⟩
    refine (congrArg (fun φ => φ.app d (x, s)) h).trans ?_
    exact congrArg (fun i => (f i).app d s) (chainLabel_eq hcell x (j := 0) rfl)
  · ext d ⟨x, s⟩
    refine Eq.trans ?_ (congrArg (fun φ => φ.app d s) (h (chainLabel x)))
    exact congrArg (fun y => G.app d (y, s)) (eq_map_const hcell x)

/-- At a vertex, a family on the chains of cells is given by its values at the cells. -/
theorem lift_const_comp_cellFamily_eq_iff {K : SSet.{max u v}} {f : ι → (K ⟶ X)} {t : K _⦋0⦌}
    {F : nerve Q ⟶ X} : (chainsIn (IsCell cell)).ι ≫ F = lift (𝟙 _) (SSet.const t) ≫
      cellFamily hcell f ↔ ∀ i, F.app (op ⦋0⦌) (nerveEquiv.symm (cell i)) = (f i).app _ t := by
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · let x : (chainsIn (IsCell cell) : SSet.{max u v}) _⦋0⦌ :=
      ⟨nerveEquiv.symm (cell i), fun _ => ⟨i, rfl⟩⟩
    refine (congrArg (fun φ => φ.app (op ⦋0⦌) x) h).trans ?_
    refine (congrArg (fun i => (f i).app (op ⦋0⦌) ((SSet.const t : _ ⟶ K).app _ x))
      (chainLabel_eq hcell x (j := 0) rfl)).trans ?_
    exact congrArg ((f i).app _) (SSet.const_app_vertex _ _)
  · ext d x
    refine (congrArg (F.app d) (eq_map_const hcell x)).trans ?_
    refine (NatTrans.naturality_apply F _ _).trans ?_
    refine (congrArg (X.map _) (h (chainLabel x))).trans ?_
    exact (NatTrans.naturality_apply (f (chainLabel x)) _ t).symm

/-- **Families of product diagrams extend** as soon as their values at the cells do, if the new
members have product diagrams. -/
theorem exists_family_extension_of_mono [Quasicategory X] {K₀ K : SSet.{max u v}} (i₀ : K₀ ⟶ K)
    [Mono i₀] (f : ι → (K ⟶ X))
    (hf : ∀ t : K _⦋0⦌, ∃ F, IsProductDiagram cell F ∧
      ∀ i, F.app (op ⦋0⦌) (nerveEquiv.symm (cell i)) = (f i).app _ t)
    (G₀ : nerve Q ⊗ K₀ ⟶ X)
    (hG₀ : ∀ t : K₀ _⦋0⦌, IsProductDiagram cell (lift (𝟙 _) (SSet.const t) ≫ G₀))
    (h : ∀ i, lift (SSet.const (nerveEquiv.symm (cell i))) (𝟙 K₀) ≫ G₀ = i₀ ≫ f i) :
    ∃ G : nerve Q ⊗ K ⟶ X, nerve Q ◁ i₀ ≫ G = G₀ ∧
      (∀ t : K _⦋0⦌, IsProductDiagram cell (lift (𝟙 _) (SSet.const t) ≫ G)) ∧
        ∀ i, lift (SSet.const (nerveEquiv.symm (cell i))) (𝟙 K) ≫ G = f i := by
  obtain ⟨G, h₁, -, h₂, h₃⟩ := KanExtension.exists_family_extension_of_mono (Y := IsCell cell)
    (q := terminal.from X) (v := terminal.from _) (Good := {F | IsProductDiagram cell F})
    {g | ∃ F, IsProductDiagram cell F ∧ (chainsIn (IsCell cell)).ι ≫ F = g}
    (fun F hF _ b _ => isColimitOver_outsideCone hcell hF b)
    (fun g _ ⟨F, hF, hg⟩ => ⟨F, hg, terminal.hom_ext _ _, hF⟩) i₀ (cellFamily hcell f)
    (terminal.hom_ext _ _)
    (fun t => (hf t).imp fun F hF => ⟨hF.1, (lift_const_comp_cellFamily_eq_iff hcell).2 hF.2⟩) G₀
    (by
      refine ((ι_whiskerRight_comp_eq_cellFamily_iff hcell).2 h).trans ?_
      rfl)
    (terminal.hom_ext _ _) hG₀
  exact ⟨G, h₃, h₂, (ι_whiskerRight_comp_eq_cellFamily_iff hcell).1 h₁⟩

section Existence

variable [Quasicategory X] {a : ι → X _⦋0⦌}

/-- A product of the values at the cells over an object gives a colimit cone in the opposite. -/
theorem exists_cone_of_isProductCone (b : Qᵒᵖ) {x : X _⦋0⦌}
    {e : ∀ i : CellUnder cell b.unop, Edge x (a i.1)} (he : IsProductCone (edgeFan e)) :
    ∃ P : nerve (Join (BelowCell cell b) (Fin 1)) ⟶ X.op,
      nerveMap (Join.inclLeft (BelowCell cell b) (Fin 1)) ≫ P = (cellsNerveIso hcell b).inv ≫
        opFunctor.map (DiscreteDiagram.hom fun s => a s.down.1) ∧
      IsColimitCocone (legs (belowCell_eq_of_hom hcell) 0 ≫ P) (P.app _ apex) := by
  obtain ⟨h, h₀, h₁, hh⟩ := DiscreteDiagram.exists_cone
    fun s : ULift.{max u v} (CellUnder cell b.unop) => e s.down
  have : Quasicategory X.op := JoyalHorn.quasicategory_op
  have hf := (isFinalCone_iff_opCylinder h₀).1
    ((isProductCone_edgeFan_iff_isFinalCone h₀ h₁ hh).1 he)
  let h' := (cellsNerveIso hcell b).inv ▷ Δ[1] ≫
    opCylinder (DiscreteDiagram.sset (ULift.{max u v} (CellUnder cell b.unop))) ≫ opFunctor.map h
  have hh' : (cellsNerveIso hcell b).hom ▷ Δ[1] ≫ h' =
      opCylinder (DiscreteDiagram.sset (ULift.{max u v} (CellUnder cell b.unop))) ≫
        opFunctor.map h := by
    rw [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
    rfl
  have hx : ι₁ ≫ h' = SSet.const (opObjEquiv.symm x) := by
    refine (ι₁_comp_assoc _ _).trans ((congrArg ((cellsNerveIso hcell b).inv ≫ ·)
      ((ι₁_opCylinder_comp h).trans (congrArg opFunctor.map h₀))).trans ?_)
    rfl
  obtain ⟨P, hP, hPx⟩ := exists_comp_eq_cocone (belowCell_eq_of_hom hcell) hx
  refine ⟨P, ?_, ?_⟩
  · rw [nerveMap_inclLeft_eq (belowCell_eq_of_hom hcell), Category.assoc, hP]
    exact (ι₀_comp_assoc _ _).trans (congrArg ((cellsNerveIso hcell b).inv ≫ ·)
      ((ι₀_opCylinder_comp h).trans (congrArg opFunctor.map h₁)))
  · rw [hP, hPx, ← isColimitCocone_whiskerRight_iff (cellsNerveIso hcell b) _ _ hx, hh']
    exact hf

/-- **Product diagrams exist where the products do**, with any values at the cells. -/
theorem exists_isProductDiagram (hX : ∀ b : Q, ∃ (x : X _⦋0⦌)
    (e : ∀ i : CellUnder cell b, Edge x (a i.1)), IsProductCone (edgeFan e)) :
    ∃ F : nerve Q ⟶ X, IsProductDiagram cell F ∧
      ∀ i, F.app (op ⦋0⦌) (nerveEquiv.symm (cell i)) = a i := by
  have : Quasicategory X.op := JoyalHorn.quasicategory_op
  have hT : IsTerminal (opFunctor.obj (⊤_ SSet.{max u v})) :=
    IsTerminal.isTerminalObj SSet.opFunctor _ terminalIsTerminal
  choose x e he using hX
  choose P hP hPc using fun b : Qᵒᵖ => exists_cone_of_isProductCone hcell b (he b.unop)
  let t : (Δ[0] : SSet.{max u v}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)
  let g : (chainsIn (IsCell cell) : SSet.{max u v}) ⟶ X :=
    lift (𝟙 _) (SSet.const t) ≫ cellFamily hcell fun i => (SSet.const (a i) : Δ[0] ⟶ X)
  obtain ⟨F, hF, -, hFP⟩ := exists_chainsIn_extension (q := terminal.from X) (Y := IsCell cell) g
    (terminal.from _) (terminal.hom_ext _ _) (fun b _ => P b)
    (fun _ _ => hT.hom_ext _ _)
    (fun b _ => isColimitOver_of_isColimitCocone_legs (belowCell_eq_of_hom hcell) hT _ (hPc b))
    (fun b _ => by
      refine (hP b).trans ?_
      ext d z
      let y : ComposableArrows (BelowCell cell b) d.unop.len := z
      refine congrArg (fun i => opObjEquiv.symm (X.map _ (a i)))
        (chainLabel_eq hcell _ (j := 0) ?_).symm
      exact congrArg unop ((congrArg (fun k : BelowCell cell b => k.left.obj)
        (belowCell_eq_of_hom hcell (y.map (homOfLE (Fin.zero_le (Fin.rev 0)))))).symm.trans
          (y.obj 0).left.property.choose_spec.symm))
  have hFa := (lift_const_comp_cellFamily_eq_iff hcell).1 hF
  refine ⟨F, fun b => ?_, fun i => (hFa i).trans (SSet.const_app_vertex _ _)⟩
  by_cases hb : IsCell cell (op b)
  · obtain ⟨i, hi⟩ := hb
    obtain rfl : cell i = b := congrArg unop hi
    let j₀ : CellUnder cell (cell i) := ⟨i, ⟨𝟙 _⟩⟩
    have hj (j) : j₀ = j := Subtype.ext (hcell _ _ j.2.some)
    have hi₀ : IsIso ((edgeFan fun j : CellUnder cell (cell i) =>
        (nerve.edgeMk j.2.some).map F).π.app ⟨j₀⟩) := by
      refine (isInvertibleEdge_iff_isIso_class _).1 ?_
      refine isInvertibleEdge_of_edge_eq (f := SSet.Edge.id (F.app (op ⦋0⦌)
        (nerveEquiv.symm (cell i)))) ?_ (isInvertibleEdge_id _)
      refine Eq.trans ?_ (congrArg (fun f : cell i ⟶ cell i => ((nerve.edgeMk f).map F).edge)
        (Subsingleton.elim (𝟙 _) _))
      rw [nerve.edgeMk_id]
      exact (congrArg SSet.Edge.edge (SSet.Edge.map_id _ F)).symm
    refine (isProductCone_iff_bijective _).2 fun K z => ?_
    let p := (hoFunctor.map (constFunctor K X)).toFunctor.map
      ((edgeFan fun j : CellUnder cell (cell i) => (nerve.edgeMk j.2.some).map F).π.app ⟨j₀⟩)
    have hp : IsIso p := @Functor.map_isIso _ _ _ _ _ _ _ _ hi₀
    refine ⟨fun f f' h => (cancel_mono p).1 (congrFun h j₀), fun m => ⟨m j₀ ≫ inv p,
      funext fun j => ?_⟩⟩
    obtain rfl := hj j
    exact (Category.assoc _ _ _).trans ((congrArg (m j₀ ≫ ·) (IsIso.inv_hom_id p)).trans
      (Category.comp_id _))
  · refine (isProductCone_iff_isColimitCocone hcell F (op b)).2 ?_
    rw [hFP _ hb]
    exact hPc _

end Existence

end ProductDiagram

variable (X) in
/-- The product diagrams, as a part of the functor category. -/
abbrev productDiagrams : ((ihom (nerve Q)).obj X).Subcomplex :=
  fullSubcomplex _ {F | IsProductDiagram cell (SSet.homOfVertex F)}

variable (X) in
/-- The values of a diagram at the cells. -/
def valuesAtCells : (ihom (nerve Q)).obj X ⟶ piSSet fun _ : ι => X :=
  piSSetLift fun i => SSet.evalAt X (nerveEquiv.symm (cell i))

variable {cell}

/-- A family of diagrams has product diagrams as members when it lands in the product diagrams. -/
theorem isProductDiagram_lift_uncurry {K : SSet.{max u v}} (l : K ⟶ productDiagrams cell X)
    (t : K _⦋0⦌) : IsProductDiagram cell (lift (𝟙 _) (SSet.const t) ≫
      MonoidalClosed.uncurry (l ≫ (productDiagrams cell X).ι)) := by
  rw [← SSet.homOfVertex_curry_app, MonoidalClosed.curry_uncurry]
  exact (vertex_mem_fullSubcomplex_iff _).1 (l.app _ t).2

variable [Quiver.IsThin Q] [Quasicategory X] (hcell : ∀ i j, (cell i ⟶ cell j) → i = j)

include hcell in
/-- A family of values at the cells lifts to a family of product diagrams, with given members, as
soon as its members do. -/
theorem exists_lift_valuesAtCells {K₀ K : SSet.{max u v}} {i₀ : K₀ ⟶ K} [Mono i₀]
    {t : K₀ ⟶ productDiagrams cell X} {b : K ⟶ piSSet fun _ : ι => X}
    (w : t ≫ (productDiagrams cell X).ι ≫ valuesAtCells cell X = i₀ ≫ b)
    (hb : ∀ s : K _⦋0⦌, ∃ F, IsProductDiagram cell F ∧
      ∀ i, F.app (op ⦋0⦌) (nerveEquiv.symm (cell i)) = b.app _ s i) :
    ∃ l : K ⟶ productDiagrams cell X,
      i₀ ≫ l = t ∧ l ≫ (productDiagrams cell X).ι ≫ valuesAtCells cell X = b := by
  obtain ⟨G, hG₀, hG, hGf⟩ := ProductDiagram.exists_family_extension_of_mono hcell i₀
    (fun i => b ≫ piSSetProj i) hb (MonoidalClosed.uncurry (t ≫ (productDiagrams cell X).ι))
    (isProductDiagram_lift_uncurry t) fun i => (comp_evalAt _ _).symm.trans
      ((Category.assoc _ _ _).trans (congrArg (· ≫ piSSetProj i) w))
  have hl : Subcomplex.range (MonoidalClosed.curry G) ≤ productDiagrams cell X :=
    range_le_fullSubcomplex _ fun s => by
      change IsProductDiagram cell _
      rw [SSet.homOfVertex_curry_app]
      exact hG s
  refine ⟨Subcomplex.lift _ hl, ?_, ?_⟩
  · rw [← cancel_mono (productDiagrams cell X).ι]
    apply MonoidalClosed.uncurry_injective
    rw [Category.assoc, Subcomplex.lift_ι, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, hG₀]
  · refine piSSet_hom_ext fun i => Eq.trans ?_ (hGf i)
    have e : MonoidalClosed.curry G ≫ SSet.evalAt X (nerveEquiv.symm (cell i)) =
        lift (SSet.const (nerveEquiv.symm (cell i))) (𝟙 K) ≫ G :=
      (comp_evalAt _ _).trans (by rw [MonoidalClosed.uncurry_curry])
    exact e

include hcell in
/-- **Product diagrams are determined by their values at the cells**: evaluation there is fully
faithful on the product diagrams. -/
theorem isFullyFaithful_valuesAtCells :
    IsFullyFaithful ((productDiagrams cell X).ι ≫ valuesAtCells cell X) := by
  let T : Set ((piSSet fun _ : ι => X) _⦋0⦌) := {a | ∃ F, IsProductDiagram cell F ∧
    ∀ i, F.app (op ⦋0⦌) (nerveEquiv.symm (cell i)) = a i}
  have h : Subcomplex.range ((productDiagrams cell X).ι ≫ valuesAtCells cell X) ≤
      fullSubcomplex _ T := range_le_fullSubcomplex _ fun w =>
    ⟨SSet.homOfVertex w.1, (vertex_mem_fullSubcomplex_iff _).1 w.2,
      fun i => (SSet.evalAt_app_eq_homOfVertex_app w.1 _).symm⟩
  have e : IsEquivalence (Subcomplex.lift _ h) := FurtherNotions.isEquivalence_of_rlp
    fun K₀ K i₀ (_ : Mono i₀) => ⟨fun {t b} sq => by
      obtain ⟨l, hl, hl'⟩ := exists_lift_valuesAtCells hcell (i₀ := i₀) (t := t)
        (b := b ≫ (fullSubcomplex _ T).ι) (by
          have e := congrArg (· ≫ (fullSubcomplex _ T).ι) sq.w
          simpa only [Category.assoc, Subcomplex.lift_ι] using e)
        fun s => (vertex_mem_fullSubcomplex_iff _).1 (b.app _ s).2
      refine ⟨⟨⟨l, hl, ?_⟩⟩⟩
      rw [← cancel_mono (fullSubcomplex _ T).ι, Category.assoc, Subcomplex.lift_ι, hl']⟩
  have key := isFullyFaithful_comp_of_quasicategory e.isFullyFaithful_mapSpace
    (isFullyFaithful_fullSubcomplex_ι T)
  rwa [Subcomplex.lift_ι] at key

include hcell in
/-- **Where the products exist, product diagrams are families of values at the cells.** -/
theorem isEquivalence_valuesAtCells
    (hX : ∀ (b : Q) (a : CellUnder cell b → X _⦋0⦌),
      ∃ (x : X _⦋0⦌) (e : ∀ i, Edge x (a i)), IsProductCone (edgeFan e)) :
    IsEquivalence ((productDiagrams cell X).ι ≫ valuesAtCells cell X) :=
  FurtherNotions.isEquivalence_of_rlp fun K₀ K i₀ (_ : Mono i₀) => ⟨fun {t b} sq => by
    obtain ⟨l, hl, hl'⟩ := exists_lift_valuesAtCells hcell sq.w fun s =>
      ProductDiagram.exists_isProductDiagram hcell fun b' => hX b' fun i => b.app _ s i.1
    exact ⟨⟨⟨l, hl, hl'⟩⟩⟩⟩

end InfinityCat
