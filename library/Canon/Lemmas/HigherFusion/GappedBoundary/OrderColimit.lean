import Canon.HigherCat.DwyerKan
import Canon.Lemmas.HigherCat.CoherentReindex
import Canon.Lemmas.HigherCat.ConstantPathsFibre
import Canon.Lemmas.HigherCat.EvaluationInvertible
import Canon.Lemmas.HigherCat.PointCompletion
import Canon.Lemmas.HigherFusion.GappedBoundary.CoherentDiscreteValues

/-!
# Diagrams on the point in the nerve of a category

Diagrams on the point in the 1-uple simplicial space of a category: from one with value `x` to one
with value `q` there is a transformation for each arrow `x ⟶ q`, and when there is exactly one
arrow the transformations form a point, as the colimit of the empty diagram requires of an initial
object. In the ordered set `false ≤ true` none goes from `true` to `false`.

## Main results

* `HigherFusion.BoolOrder.nonempty_isTerminal_homSpace_of_unique`: one arrow gives a point.
* `HigherFusion.BoolOrder.exists_transformation`, `HigherFusion.BoolOrder.nonempty_hom_of_homSpace`:
  each arrow gives a transformation, and each transformation an arrow.
* `HigherFusion.BoolOrder.isEmpty_homSpace_of_lt`: nothing goes from `true` to `false`.
-/

noncomputable section

namespace HigherFusion.BoolOrder

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace Limits

/-- The nerve of a category, as the cells of a 1-uple simplicial space. -/
abbrev catCells (C : Type) [SmallCategory C] : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ Type :=
  (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve C

/-- A category as a 1-uple simplicial space with discrete levels. -/
abbrev catSpace (C : Type) [SmallCategory C] : NUpleSimplicialSpace.{0} 1 :=
  catCells C ⋙ discrete

/-- The nerve of `false ≤ true`, a category with initial object `false`. -/
abbrev orderCells : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ Type :=
  catCells Bool

/-- `false ≤ true` as a 1-uple simplicial space with discrete levels. -/
abbrev orderSpace : NUpleSimplicialSpace.{0} 1 := orderCells ⋙ discrete

/-- The point, the shape of the cocones on the empty diagram. -/
abbrev pointShape : NUpleSimplicialSpace.{0} 1 :=
  NUpleSimplicialSpace.const 1 (discrete.obj PUnit)

/-- The empty shape in the point. -/
abbrev emptyToPoint : NUpleSimplicialSpace.const 1 (discrete.obj PEmpty) ⟶ pointShape :=
  (Functor.const _).map (discrete.map (↾PEmpty.elim))

variable {C : Type} [SmallCategory C]

/-- The diagrams on the point in a category. -/
abbrev pointDiagrams (C : Type) [SmallCategory C] : NUpleSimplicialSpace.{0} 1 :=
  coherentHom (𝟭 _) pointShape (catSpace C)

/-- The value of a diagram on the point at the top cell. -/
def topValue (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    (pointDiagrams C).obj K ⟶ (catSpace C).obj K :=
  coherentNat.evalAt (F := pointShape ⊗ (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} 1).obj K.unop))
    (G := catSpace C) K ((PUnit.unit, ULift.up (Quot.mk _ (𝟙 K.unop))))

/-- A diagram on the point is determined by its value at the top cell. -/
theorem topValue_injective (K : (Fin 1 → SimplexCategory)ᵒᵖ) (Δ : SimplexCategoryᵒᵖ) :
    Function.Injective ((topValue (C := C) K).app Δ) := by
  refine evalAt_injective_of_discrete
    (F := pointShape ⊗ (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} 1).obj K.unop))
    (Q := catCells C) _ (fun d x => ?_) Δ
  obtain ⟨u, ⟨f⟩⟩ := x
  induction f using Quot.ind with | _ f
  exact ⟨f.op, Prod.ext rfl (congrArg ULift.up (congrArg (Quot.mk _) (Category.comp_id f)))⟩

/-- The value at the top cell is natural. -/
theorem map_topValue {K K' : (Fin 1 → SimplexCategory)ᵒᵖ} (v : K ⟶ K') :
    (pointDiagrams C).map v ≫ topValue K' = topValue K ≫ (catSpace C).map v := by
  refine Eq.trans ?_ (coherentNat.evalAt_map
    (F := pointShape ⊗ (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} 1).obj K.unop)) (G := catSpace C)
    v (hasConstantPaths_discrete _) ((PUnit.unit, ULift.up (Quot.mk _ (𝟙 K.unop)))))
  change coherentNat.precomp _ _ ≫ coherentNat.evalAt _ _ = _
  refine (coherentNat.precomp_evalAt _ K' _).trans (congrArg (coherentNat.evalAt K') ?_)
  exact Prod.ext rfl (congrArg ULift.up (congrArg (Quot.mk _)
    ((Category.id_comp v.unop).trans (Category.comp_id v.unop).symm)))

/-- The spaces of diagrams on the point have only constant paths. -/
theorem hasConstantPaths_pointDiagrams (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    HasConstantPaths ((pointDiagrams C).obj K) := by
  intro W Φ
  have e := hasConstantPaths_discrete _ W (Φ ≫ topValue (C := C) K)
  ext Δ w
  exact topValue_injective K Δ (congrArg (fun θ => θ.app Δ w) e)

/-- An arrow is determined by its ends when no other has the same. -/
theorem arrow_ext (a b : (catCells C).obj (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))))
    [Subsingleton (ComposableArrows.left (a : ComposableArrows C 1) ⟶
      ComposableArrows.right (a : ComposableArrows C 1))]
    (h : ∀ i : Fin 2, (catCells C).map (((consFunctor 0).map
      ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 _) : (⦋0⦌, zeroIndex 0) ⟶ (⦋1⦌, zeroIndex 0))).op) a =
      (catCells C).map (((consFunctor 0).map
      ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 _) : (⦋0⦌, zeroIndex 0) ⟶ (⦋1⦌, zeroIndex 0))).op) b) :
    a = b := by
  refine ComposableArrows.ext₁ (F := (a : ComposableArrows C 1))
    (congrArg (fun t : ComposableArrows C 0 => t.obj 0) (h 0))
    (congrArg (fun t : ComposableArrows C 0 => t.obj 0) (h 1)) ?_
  exact @Subsingleton.elim _ ‹_› _ _

/-- The index of arrows. -/
abbrev oneIndex : Fin 1 → SimplexCategory := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)

/-- The transformation to a category classified by an arrow. -/
def arrowTrans (e : (catCells C).obj (op oneIndex)) :
    pointShape ⊗ (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} 1).obj oneIndex) ⟶ catSpace C where
  app d := snd _ _ ≫ (discrete.map
    (↾fun c : ULift.{0} (Quot (CellRel (l := d.unop) (k := oneIndex))) =>
      Quot.lift (fun f => (catCells C).map f.op e) (fun f g h => by
        obtain ⟨i, hi, -⟩ := h
        have : f = g := funext fun j => hi j (by omega)
        rw [this]) c.down) :
      ((NUpleSimplicialSpace.cell.{0} 1).obj oneIndex).obj d ⟶ (catSpace C).obj d)
  naturality d d' v := by
    ext Δ ⟨u, ⟨c⟩⟩
    induction c using Quot.ind with | _ f
    exact congrArg (fun t => t e) ((catCells C).map_comp f.op v)

/-- The value at the top of the diagram of an arrow is that arrow. -/
theorem topValue_arrowTrans (e : (catCells C).obj (op oneIndex)) :
    (topValue (op oneIndex)).app (op ⦋0⦌) (coherentNat.ofNatTrans (arrowTrans e)) = e := by
  refine (coherentNat.evalAt_ofNatTrans (arrowTrans e) _ _).trans ?_
  exact congrArg (fun t => t e) ((catCells C).map_id _)

/-- The value of an object of diagrams with value `b`, degenerated. -/
theorem topValue_objPoint (c : (pointDiagrams C).Obj) (b : C)
    (hc : (topValue (op (zeroIndex 1))).app (op ⦋0⦌) c = ComposableArrows.mk₀ b) :
    (topValue (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))).app (op ⦋0⦌)
      ((((pointDiagrams C).objPoint c).app (op (zeroIndex 0))).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 0)) =
      (catCells C).map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op
        (ComposableArrows.mk₀ b) := by
  let v := (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op
  have h₁ : (((pointDiagrams C).objPoint c).app (op (zeroIndex 0))).app (op ⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm 0) = ((pointDiagrams C).map v).app (op ⦋0⦌) c :=
    const_app_zero_eq _ _
  have h₂ := congrArg (fun θ => θ.app (op ⦋0⦌) c) (map_topValue v)
  exact (congrArg ((topValue _).app (op ⦋0⦌)) h₁).trans
      (h₂.trans (congrArg ((catCells C).map v) hc))

/-- The value of an end of an arrow of diagrams. -/
theorem topValue_end (y : (pointDiagrams C).obj (op oneIndex) _⦋0⦌) (i : Fin 2) :
    (topValue (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))).app (op ⦋0⦌)
      ((((pointDiagrams C).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app
        (op (zeroIndex 0))).app (op ⦋0⦌) y) =
    (catCells C).map (((consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 _) :
      (⦋0⦌, zeroIndex 0) ⟶ (⦋1⦌, zeroIndex 0))).op)
        ((topValue (op oneIndex)).app (op ⦋0⦌) y) :=
  congrArg (fun θ => θ.app (op ⦋0⦌) y) (map_topValue
    (K := op oneIndex) (K' := op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))
    (((consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 _) :
      (⦋0⦌, zeroIndex 0) ⟶ (⦋1⦌, zeroIndex 0))).op))

/-- The two ends of the transformation of an arrow `u : x ⟶ q` are the diagrams at `x` and `q`. -/
theorem end_arrowTrans (c c' : (pointDiagrams C).Obj) {x q : C} (u : x ⟶ q)
    (hc : (topValue (op (zeroIndex 1))).app (op ⦋0⦌) c = ComposableArrows.mk₀ x)
    (hc' : (topValue (op (zeroIndex 1))).app (op ⦋0⦌) c' = ComposableArrows.mk₀ q) (i : Fin 2) :
    (((pointDiagrams C).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app
        (op (zeroIndex 0))).app (op ⦋0⦌)
          (coherentNat.ofNatTrans (arrowTrans (ComposableArrows.mk₁ u))) =
      (((pointDiagrams C).objPoint (if i = 0 then c else c')).app (op (zeroIndex 0))).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  refine topValue_injective _ _ ((topValue_end _ i).trans
    ((congrArg _ (topValue_arrowTrans (ComposableArrows.mk₁ u))).trans ?_))
  fin_cases i
  · exact Eq.trans (ComposableArrows.ext₀ rfl) (topValue_objPoint c x hc).symm
  · exact Eq.trans (ComposableArrows.ext₀ rfl) (topValue_objPoint c' q hc').symm

/-- An arrow of diagrams between the diagrams at `x` and `q` has an arrow from `x` to `q` as
value. -/
theorem topValue_ends (c c' : (pointDiagrams C).Obj) {x q : C}
    (hc : (topValue (op (zeroIndex 1))).app (op ⦋0⦌) c = ComposableArrows.mk₀ x)
    (hc' : (topValue (op (zeroIndex 1))).app (op ⦋0⦌) c' = ComposableArrows.mk₀ q)
    (y : (pointDiagrams C).obj (op oneIndex) _⦋0⦌)
    (hy : ∀ i : Fin 2, (((pointDiagrams C).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app
        (op (zeroIndex 0))).app (op ⦋0⦌) y =
      (((pointDiagrams C).objPoint (if i = 0 then c else c')).app (op (zeroIndex 0))).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 0)) :
    ComposableArrows.left ((topValue (op oneIndex)).app (op ⦋0⦌) y : ComposableArrows C 1) = x ∧
      ComposableArrows.right ((topValue (op oneIndex)).app (op ⦋0⦌) y : ComposableArrows C 1) = q :=
  have h : ∀ i, _ := fun i => ((topValue_end y i).symm.trans (congrArg _ (hy i)))
  ⟨congrArg (fun u : ComposableArrows C 0 => u.obj 0) ((h 0).trans (topValue_objPoint c x hc)),
    congrArg (fun u : ComposableArrows C 0 => u.obj 0) ((h 1).trans (topValue_objPoint c' q hc'))⟩

/-- Each arrow from `x` to `q` gives a transformation with that value. -/
theorem exists_transformation (c c' : (pointDiagrams C).Obj) {x q : C} (u : x ⟶ q)
    (hc : (topValue (op (zeroIndex 1))).app (op ⦋0⦌) c = ComposableArrows.mk₀ x)
    (hc' : (topValue (op (zeroIndex 1))).app (op ⦋0⦌) c' = ComposableArrows.mk₀ q) :
    ∃ t : ((pointDiagrams C).homSpace c c').Obj, (topValue (op oneIndex)).app (op ⦋0⦌)
      ((NUpleSimplicialSpace.homSpaceFst (pointDiagrams C) c c' (zeroIndex 0)).app (op ⦋0⦌) t) =
        ComposableArrows.mk₁ u := by
  obtain ⟨t, ht⟩ := hoPullback.exists_fst_app_eq
    ((lift ((pointDiagrams C).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      ((pointDiagrams C).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex 0)))
    ((lift ((pointDiagrams C).objPoint c) ((pointDiagrams C).objPoint c')).app (op (zeroIndex 0)))
    (coherentNat.ofNatTrans (arrowTrans (ComposableArrows.mk₁ u)))
    (Prod.ext (end_arrowTrans c c' u hc hc' 0) (end_arrowTrans c c' u hc hc' 1))
  exact ⟨t, (congrArg _ ht).trans (topValue_arrowTrans _)⟩

/-- When there is exactly one arrow from `x` to `q`, the transformations from a diagram with value
`x` to one with value `q` form a point. -/
theorem nonempty_isTerminal_homSpace_of_unique (c c' : (pointDiagrams C).Obj) (x q : C)
    [Unique (x ⟶ q)]
    (hc : (topValue (op (zeroIndex 1))).app (op ⦋0⦌) c = ComposableArrows.mk₀ x)
    (hc' : (topValue (op (zeroIndex 1))).app (op ⦋0⦌) c' = ComposableArrows.mk₀ q) :
    Nonempty (IsTerminal (((pointDiagrams C).homSpace c c').obj (op (zeroIndex 0)))) := by
  let Y := pointDiagrams C
  let f := (lift (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex 0))
  let g := (lift (Y.objPoint c) (Y.objPoint c')).app (op (zeroIndex 0))
  have hZ := (hasConstantPaths_pointDiagrams (C := C)
    (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))).tensor
    (hasConstantPaths_pointDiagrams (C := C) (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))
  let a : Y.obj (op oneIndex) _⦋0⦌ :=
    coherentNat.ofNatTrans (arrowTrans (ComposableArrows.mk₁ (default : x ⟶ q)))
  let s₀ := SSet.stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 1)
  have ha : SSet.const a ≫ f = (g : Δ[0] ⟶ _) := by
    apply SSet.yonedaEquiv.injective
    change ((SSet.const a ≫ f : Δ[0] ⟶ _).app (op ⦋0⦌) s₀) = g.app (op ⦋0⦌) s₀
    have hx := end_arrowTrans c c' (default : x ⟶ q) hc hc'
    refine (congrArg (f.app (op ⦋0⦌)) (const_app_zero_eq a s₀)).trans ?_
    exact Prod.ext (hx 0) (hx 1)
  refine ⟨IsTerminal.ofUniqueHom
    (fun W => SSet.stdSimplex.isTerminalObj₀.from W ≫ hoPullback.lift (f := f) (g := g)
      (a := SSet.const a) (b := 𝟙 _) (ha.trans (Category.id_comp g).symm)) fun W m => ?_⟩
  have key : ∀ m' : W ⟶ hoPullback f g,
      (m' ≫ hoPullback.fst f g) ≫ f = SSet.stdSimplex.isTerminalObj₀.from W ≫ g := fun m' => by
    refine (Category.assoc _ _ _).trans ((congrArg (m' ≫ ·)
      (HasConstantPaths.hoPullback_condition hZ f g)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ g) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  let m₀ : W ⟶ hoPullback f g := SSet.stdSimplex.isTerminalObj₀.from W ≫
    hoPullback.lift (a := SSet.const a) (b := 𝟙 _) (ha.trans (Category.id_comp g).symm)
  have hfst : m ≫ hoPullback.fst f g = m₀ ≫ hoPullback.fst f g := by
    ext Δ w
    refine topValue_injective (op oneIndex) Δ ?_
    refine congrArg (fun θ : W ⟶ discrete.obj _ => θ.app Δ w) (discrete_hom_ext (φ :=
      (m ≫ hoPullback.fst f g) ≫ topValue (op oneIndex)) (ψ := (m₀ ≫
          hoPullback.fst f g) ≫ topValue (op oneIndex)) fun v => ?_)
    have h₂ := congrArg (fun θ => θ.app (op ⦋0⦌) v) (key m)
    have hs : (SSet.stdSimplex.isTerminalObj₀.from W).app (op ⦋0⦌) v = s₀ :=
      SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    have h₃ := h₂.trans (congrArg (g.app (op ⦋0⦌)) hs)
    obtain ⟨e₀, e₁⟩ := topValue_ends c c' hc hc' ((m ≫ hoPullback.fst f g).app (op ⦋0⦌) v)
      (fun i => by fin_cases i; exacts [congrArg Prod.fst h₃, congrArg Prod.snd h₃])
    refine @arrow_ext C _ _ _ ?_ fun i => ?_
    · exact e₀.symm ▸ e₁.symm ▸ (inferInstance : Subsingleton (x ⟶ q))
    refine (topValue_end _ i).symm.trans
      (Eq.trans (congrArg ((topValue _).app (op ⦋0⦌)) ?_) (topValue_end _ i))
    have h₁ := congrArg (fun θ => θ.app (op ⦋0⦌) v) ((key m).trans (key m₀).symm)
    fin_cases i
    · exact congrArg Prod.fst h₁
    · exact congrArg Prod.snd h₁
  refine hoPullback.hom_ext hfst (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  have hp : ∀ m' : W ⟶ hoPullback f g, m' ≫ hoPullback.path f g =
      ((m' ≫ hoPullback.fst f g) ≫ f) ≫ pathSpace.const _ := fun m' => by
    refine ((congrArg (m' ≫ ·) ((Category.comp_id (hoPullback.path f g)).symm.trans
      (congrArg (hoPullback.path f g ≫ ·) (HasConstantPaths.ev_comp_const hZ 0).symm))).trans ?_)
    refine (congrArg (m' ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ pathSpace.const _) (hoPullback.condition₀ f g).symm))).trans ?_
    simp only [Category.assoc]
  exact (hp m).trans ((congrArg (fun t => (t ≫ f) ≫ pathSpace.const _) hfst).trans (hp _).symm)

/-- The transformations from a diagram with value `false` to any diagram form a point. -/
theorem nonempty_isTerminal_homSpace_initial (c c' : (pointDiagrams Bool).Obj) (q : Bool)
    (hc : (topValue (op (zeroIndex 1))).app (op ⦋0⦌) c = ComposableArrows.mk₀ false)
    (hc' : (topValue (op (zeroIndex 1))).app (op ⦋0⦌) c' = ComposableArrows.mk₀ q) :
    Nonempty (IsTerminal (((pointDiagrams Bool).homSpace c c').obj (op (zeroIndex 0)))) :=
  have : Unique (false ⟶ q) := ⟨⟨homOfLE (Bool.false_le q)⟩, fun _ => Subsingleton.elim _ _⟩
  nonempty_isTerminal_homSpace_of_unique c c' false q hc hc'

/-- Diagrams on the empty shape form a point. -/
theorem nonempty_isTerminal_emptyDiagrams {X : NUpleSimplicialSpace.{0} 1}
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    Nonempty (IsTerminal ((coherentHom (𝟭 _)
      (NUpleSimplicialSpace.const 1 (discrete.obj PEmpty)) X).obj K)) := by
  refine ⟨IsTerminal.ofUniqueHom (fun W =>
    { app := fun Δ => ↾fun _ => ⟨fun n σ =>
        { app := fun Δ' => ↾fun p => (p.1.1 : PEmpty).elim
          naturality := fun _ _ _ => by ext p; exact (p.1.1 : PEmpty).elim }, fun _ _ _ _ => by
        ext Δ' p; exact (p.1.1 : PEmpty).elim⟩
      naturality := fun _ _ _ => by
        ext; exact Subtype.ext (funext fun n => funext fun σ => by
          ext Δ' p; exact (p.1.1 : PEmpty).elim) }) fun W m => ?_⟩
  ext Δ w
  exact Subtype.ext (funext fun n => funext fun σ => by
    ext Δ' p; exact (p.1.1 : PEmpty).elim)

/-- The transformations from a diagram with value `x` to one with value `q` have arrows from `x`
to `q` as values. -/
theorem nonempty_hom_of_homSpace (c c' : (pointDiagrams C).Obj) {x q : C}
    (hc : (topValue (op (zeroIndex 1))).app (op ⦋0⦌) c = ComposableArrows.mk₀ x)
    (hc' : (topValue (op (zeroIndex 1))).app (op ⦋0⦌) c' = ComposableArrows.mk₀ q)
    (t : ((pointDiagrams C).homSpace c c').Obj) : Nonempty (x ⟶ q) := by
  let Y := pointDiagrams C
  let f := (lift (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex 0))
  let g := (lift (Y.objPoint c) (Y.objPoint c')).app (op (zeroIndex 0))
  have hZ := (hasConstantPaths_pointDiagrams (C := C)
    (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))).tensor
    (hasConstantPaths_pointDiagrams (C := C) (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))
  have ht := congrArg (fun θ => θ.app (op ⦋0⦌) t)
    (HasConstantPaths.hoPullback_condition hZ f g)
  have hs : (hoPullback.snd f g).app (op ⦋0⦌) t = SSet.stdSimplex.obj₀Equiv.symm 0 :=
    SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  have h₁ := ht.trans (congrArg (g.app (op ⦋0⦌)) hs)
  obtain ⟨e₀, e₁⟩ := topValue_ends c c' hc hc' ((hoPullback.fst f g).app (op ⦋0⦌) t)
    (fun i => by fin_cases i; exacts [congrArg Prod.fst h₁, congrArg Prod.snd h₁])
  exact ⟨eqToHom e₀.symm ≫ (((topValue (op oneIndex)).app (op ⦋0⦌)
    ((hoPullback.fst f g).app (op ⦋0⦌) t) : ComposableArrows C 1)).hom ≫ eqToHom e₁⟩

/-- There is no transformation from a diagram with value `true` to one with value `false`. -/
theorem isEmpty_homSpace_of_lt (c c' : (pointDiagrams Bool).Obj)
    (hc : (topValue (op (zeroIndex 1))).app (op ⦋0⦌) c = ComposableArrows.mk₀ true)
    (hc' : (topValue (op (zeroIndex 1))).app (op ⦋0⦌) c' = ComposableArrows.mk₀ false) :
    IsEmpty (((pointDiagrams Bool).homSpace c c').Obj) :=
  ⟨fun t => (nonempty_hom_of_homSpace c c' hc hc' t).elim fun f => absurd (leOfHom f) (by decide)⟩

end HigherFusion.BoolOrder
