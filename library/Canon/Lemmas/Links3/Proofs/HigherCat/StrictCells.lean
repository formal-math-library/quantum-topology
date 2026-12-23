import Canon.Bridge.Proofs.HigherCat.Duals.StrictAdjoint
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins
import Canon.CobordismLurie.HomotopyBicategory.Proofs.FibreToPinned
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointComposite.Horizontal

/-!
# 2-morphisms with exact faces as cells of the pinned space

The 2-morphisms of `Canon.MultiSimplicialSpace` are simplices whose faces are the given morphisms
exactly. In an injectively fibrant n-fold Segal space, up to paths, they are the cells between the
same morphisms in the pinned bisimplicial space of the first two directions, where the vertices are
pinned by constant paths; composites and horizontal composites correspond.

## Main definitions

* `Published3.Links.StrictCells.pin`: simplices with constant vertices, in the pinned space.
* `Published3.Links.StrictCells.cellArrow`: the cell of a 2-morphism.

## Main results

* `Published3.Links.StrictCells.π₀_mk_eq_of_cellArrow_eq`, `exists_cellArrow_eq`: 2-morphisms up to
  paths are the cells.
* `Published3.Links.StrictCells.isComposite_cellArrow`, `cellArrow_identity`
* `Published3.Links.StrictCells.exists_arrow_of_isHComp`: horizontal composites.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open HigherCat.Bridge CobordismLurie
open CobordismLow.DimensionTwo.DualPart (pinAt pinPoint mapPoint_pinnedι_pinAt levelMap_const_pinAt)
open Canon.MultiSimplicialSpace
open Canon (MultiSimplex MultiSimplicialSpace)

namespace Published3.Links.StrictCells

section Pins

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {L L' : SimplicialObject SSet.{u}}
  {a c : ℕ}

/-- The map from a simplicial space to the point. -/
noncomputable def toPoint (L : SimplicialObject SSet.{u}) :
    L ⟶ (Functor.const SimplexCategoryᵒᵖ).obj Δ[0] where
  app _ := SSet.stdSimplex.isTerminalObj₀.from _
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A map into the simplices of a level all of whose values have the given vertices. -/
def HasVertices (ι : L ⟶ Y _⦋a⦌) (v : Fin (a + 1) → levelPoint Y 0) : Prop :=
  ι ≫ (vertexLeg Y).app (op ⦋a⦌) = (toPoint L ≫ marksPoint Y v) ≫ (markLeg Y).app (op ⦋a⦌)

/-- The vertices can be compared value by value. -/
theorem hasVertices_of_forall {ι : L ⟶ Y _⦋a⦌} {v : Fin (a + 1) → levelPoint Y 0}
    (h : ∀ b i d z, ((Y.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ i).op).app b).app d
      ((ι.app b).app d z) = ((Y _⦋0⦌).obj b).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (((Y _⦋0⦌).map (SimplexCategory.const b.unop ⦋0⦌ 0).op).app (op ⦋0⦌) (v i))) :
    HasVertices ι v := by
  refine NatTrans.ext (funext fun b => vertexPower.hom_ext fun i => ?_)
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
  refine (h b i d z).trans ?_
  exact (NatTrans.naturality_apply ((Y _⦋0⦌).map (SimplexCategory.const b.unop ⦋0⦌ 0).op)
    (SimplexCategory.const d.unop ⦋0⦌ 0).op (v i)).symm

variable {ι ι' : L ⟶ Y _⦋a⦌} {v v' : Fin (a + 1) → levelPoint Y 0} (h : HasVertices ι v)

/-- Simplices with constant vertices, in the pinned space by constant paths. -/
noncomputable def pin : L ⟶ (pinned Y) _⦋a⦌ :=
  hoPullbackFunctor.lift h

/-- Forgetting the constant paths gives the simplices back. -/
theorem pin_comp_ι : pin h ≫ (pinnedι Y).app (op ⦋a⦌) = ι :=
  NatTrans.ext (funext fun b => hoPullback.lift_fst (congrArg (fun t => t.app b) h))

/-- Equal maps with the same vertices are the same in the pinned space. -/
theorem pin_congr (h' : HasVertices ι' v') (hι : ι = ι') (hv : v = v') : pin h = pin h' := by
  subst hι hv
  rfl

include h in
/-- The vertices of the simplices at the values of a map. -/
theorem HasVertices.comp (φ : L' ⟶ L) : HasVertices (φ ≫ ι) v :=
  (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) h).trans (Category.assoc _ _ _).symm)

include h in
/-- The vertices of the faces. -/
theorem HasVertices.map (θ : ⦋c⦌ ⟶ ⦋a⦌) : HasVertices (ι ≫ Y.map θ.op) (v ∘ θ.toOrderHom) :=
  (Category.assoc _ _ _).trans ((congrArg (ι ≫ ·) ((vertexLeg Y).naturality θ.op)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (vertexRows (Y _⦋0⦌)).map θ.op) h)))

/-- Pinning is natural in the source. -/
theorem comp_pin (φ : L' ⟶ L) : φ ≫ pin h = pin (h.comp φ) :=
  NatTrans.ext (funext fun b => hoPullback.comp_lift (congrArg (fun t => t.app b) h) (φ.app b))

/-- Pinning is natural in the simplicial operators. -/
theorem pin_comp_map (θ : ⦋c⦌ ⟶ ⦋a⦌) : pin h ≫ (pinned Y).map θ.op = pin (h.map θ) :=
  NatTrans.ext (funext fun b => hoPullback.lift_map (congrArg (fun t => t.app b) h) _ _ _
    (congrArg (fun t => t.app b) ((vertexLeg Y).naturality θ.op).symm)
    (congrArg (fun t => t.app b) ((markLeg Y).naturality θ.op).symm))

/-- Simplices with given vertices, in the homotopy fibre over these. -/
noncomputable def toMarkFibre : L ⟶ markFibre Y v :=
  hoPullbackFunctor.lift (h.trans (Category.assoc _ _ _))

/-- The homotopy fibre is part of the pinned space. -/
theorem toMarkFibre_comp_ι : toMarkFibre h ≫ markFibreι Y v = pin h :=
  NatTrans.ext (funext fun b => (hoPullback.lift_map
    (congrArg (fun t => t.app b) (h.trans (Category.assoc _ _ _))) _ _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)).trans
      (hoPullback.lift_congr _ (Category.comp_id _) rfl))

/-- The pin of a simplex of dimension zero with its own vertex. -/
theorem pin_app_zero {ι : L ⟶ Y _⦋0⦌} {v : Fin 1 → levelPoint Y 0} (h : HasVertices ι v)
    (z : (L _⦋0⦌) _⦋0⦌) : ((pin h).app (op ⦋0⦌)).app (op ⦋0⦌) z =
      pinPoint ((ι.app (op ⦋0⦌)).app (op ⦋0⦌) z) := by
  refine (congrArg (((pin h).app (op ⦋0⦌)).app (op ⦋0⦌)) (SSet.yonedaEquiv_const z).symm).trans
      ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_))
  refine (hoPullback.comp_lift (congrArg (fun t => t.app (op ⦋0⦌)) h) _).trans
    (hoPullback.lift_congr _ (SSet.const_comp _ _) (vertexPower.hom_ext fun i => ?_))
  have e : levelMap (SimplexCategory.const ⦋0⦌ ⦋0⦌ i) ((ι.app (op ⦋0⦌)).app (op ⦋0⦌) z) = v i :=
    (congrFun (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌) z) h) i).trans
      (pointsMap_app_zero (Y _⦋0⦌) (v i))
  rw [levelMap_zero] at e
  rw [e]
  rfl

/-- The pin of a simplex is the one with constant paths at its vertices. -/
theorem pin_app_point (z : (L _⦋0⦌) _⦋0⦌) : ((pin h).app (op ⦋0⦌)).app (op ⦋0⦌) z =
    pinAt ((ι.app (op ⦋0⦌)).app (op ⦋0⦌) z) := by
  refine pinned_point_ext ?_ fun i => ?_
  · rw [mapPoint_pinnedι_pinAt]
    exact congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌) z) (pin_comp_ι h)
  · rw [levelMap_const_pinAt]
    have e := congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌) z)
      (pin_comp_map h (SimplexCategory.const ⦋0⦌ ⦋a⦌ i))
    exact e.trans (pin_app_zero _ z)

end Pins

section Line

variable {n : ℕ} {X : MultiSimplicialSpace.{0} (n + 2)}

/-- The map of the first lines of two spaces of simplices. -/
def lineMap {m : ℕ} {H H' : MultiSimplicialSpace.{0} (m + 1)} (F : H ⟶ H') :
    firstLine H ⟶ firstLine H' where
  app b := F.app (op ((MultiSimplex.cons m).obj (b.unop, MultiSimplex.zero m)))
  naturality _ _ _ := F.naturality _

/-- The line of the morphisms between two objects, in the edges. -/
def lineι (x y : X.Object) : firstLine (Hom x y) ⟶ (firstTwo X) _⦋1⦌ :=
  lineMap (homι x y)

/-- The line of the chains through given objects, in the simplices. -/
def lineChainι {a : ℕ} (x : Fin (a + 1) → X.Object) :
    firstLine (chainSpace (a := ⦋a⦌) x) ⟶ (firstTwo X) _⦋a⦌ :=
  lineMap (chainι (a := ⦋a⦌) x)

/-- The edges of the chains. -/
theorem lineMap_chainArrow {a : ℕ} (e : (⦋1⦌ : SimplexCategory) ⟶ ⦋a⦌)
    (x : Fin (a + 1) → X.Object) :
    lineMap (chainArrow (a := ⦋a⦌) e x) ≫ lineι (x (e.toOrderHom 0)) (x (e.toOrderHom 1)) =
      lineChainι x ≫ (firstTwo X).map e.op :=
  NatTrans.ext (funext fun b => (congrArg (_ ≫ ·) (firstTwo_map (X := X) e b.unop)).symm)

/-- An object as a vertex of the bisimplicial space of the first two directions. -/
def mark (x : X.Object) : levelPoint (firstTwo X) 0 :=
  objectSimplex x ((MultiSimplex.cons n).obj (⦋0⦌, MultiSimplex.zero n))

/-- The degenerate simplices on the vertex are those on the object. -/
theorem map_mark (x : X.Object) (b d : SimplexCategoryᵒᵖ) :
    (((firstTwo X) _⦋0⦌).obj b).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        ((((firstTwo X) _⦋0⦌).map (SimplexCategory.const b.unop ⦋0⦌ 0).op).app (op ⦋0⦌) (mark x)) =
      ((X.slice.obj (op ⦋0⦌)).obj
        (op ((MultiSimplex.cons n).obj (b.unop, MultiSimplex.zero n)))).map
          (SimplexCategory.const d.unop ⦋0⦌ 0).op (objectSimplex x _) :=
  congrArg _ (objectSimplex_map x ((MultiSimplex.cons n).map
    ((SimplexCategory.const b.unop ⦋0⦌ 0, 𝟙 _) :
      (b.unop, MultiSimplex.zero n) ⟶ (⦋0⦌, MultiSimplex.zero n))))

/-- The chains through given objects have these as vertices. -/
theorem hasVertices_lineChainι {a : ℕ} (x : Fin (a + 1) → X.Object) :
    HasVertices (lineChainι x) fun i => mark (x i) :=
  hasVertices_of_forall fun b i d z => (congrArg (fun φ => φ.app d z.1) (firstTwo_map (X := X)
    (SimplexCategory.const ⦋0⦌ ⦋a⦌ i) b.unop)).trans
      (((mem_chainSubcomplex_iff _ _ _).1 z.2 i).trans (map_mark _ b d).symm)

/-- A simplex is one of the morphisms between two objects when these are its vertices. -/
theorem mem_homSubcomplex_iff {x y : X.Object} {k : MultiSimplex (n + 1)} {d : SimplexCategoryᵒᵖ}
    (σ : ((X.slice.obj (op ⦋1⦌)).obj (op k)).obj d) :
    σ ∈ (homSubcomplex x y k).obj d ↔ ∀ i : Fin 2,
      ((X.slice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op k)).app d σ =
        ((X.slice.obj (op ⦋0⦌)).obj (op k)).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
          (objectSimplex (![x, y] i) k) := by
  have key : ∀ (z : X.Object) (τ : ((X.slice.obj (op ⦋0⦌)).obj (op k)).obj d),
      τ ∈ (SSet.Subcomplex.ofSimplex (objectSimplex z k)).obj d ↔
        τ = ((X.slice.obj (op ⦋0⦌)).obj (op k)).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
          (objectSimplex z k) := fun z τ => by
    rw [SSet.Subcomplex.mem_ofSimplex_obj_iff]
    refine ⟨?_, fun h => ⟨_, h.symm⟩⟩
    rintro ⟨f, rfl⟩
    exact congrArg (fun g : d.unop ⟶ ⦋0⦌ => ((X.slice.obj (op ⦋0⦌)).obj (op k)).map g.op _)
      (Subsingleton.elim _ _)
  refine Iff.trans ?_ (Fin.forall_fin_two (p := fun i : Fin 2 =>
      ((X.slice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op k)).app d σ =
        ((X.slice.obj (op ⦋0⦌)).obj (op k)).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
          (objectSimplex (![x, y] i) k))).symm
  rw [← SimplexCategory.δ_one_eq_const, ← SimplexCategory.δ_zero_eq_const]
  exact and_congr (key x _) (key y _)

/-- The morphisms between two objects have these as vertices. -/
theorem hasVertices_lineι (x y : X.Object) :
    HasVertices (lineι x y) fun i => mark (![x, y] i) :=
  hasVertices_of_forall fun b i d z => (congrArg (fun φ => φ.app d z.1) (firstTwo_map (X := X)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) b.unop)).trans
      (((mem_homSubcomplex_iff z.1).1 z.2 i).trans (map_mark _ b d).symm)

/-- The morphisms between two objects are the fibre over these, at each level. -/
theorem isPullback_lineι (x y : X.Object) (b : SimplexCategoryᵒᵖ) :
    IsPullback ((lineι x y).app b) ((toPoint _).app b)
      (((vertexLeg (firstTwo X)).app (op ⦋1⦌)).app b)
      ((marksPoint (firstTwo X) fun i => mark (![x, y] i)).app b ≫
        ((markLeg (firstTwo X)).app (op ⦋1⦌)).app b) := by
  refine isPullback_of_forall_app (congrArg (fun t => t.app b) (hasVertices_lineι x y))
    (fun d s t h _ => Subtype.ext h) fun d σ t h => ?_
  refine ⟨⟨σ, (mem_homSubcomplex_iff σ).2 fun i => ?_⟩, rfl, point_obj_ext _ _⟩
  refine (congrArg (fun φ => φ.app d σ) (firstTwo_map (X := X)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) b.unop)).symm.trans ((congrFun h i).trans ?_)
  refine Eq.trans ?_ (map_mark _ b d)
  exact (NatTrans.naturality_apply
    (((firstTwo X) _⦋0⦌).map (SimplexCategory.const b.unop ⦋0⦌ 0).op)
    (SimplexCategory.const d.unop ⦋0⦌ 0).op (mark (![x, y] i)))

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- Two maps that form a fibration to the product form one to the power. -/
theorem fibration_vertexPower_lift {E A : SSet.{u}} (g : Fin 2 → (E ⟶ A))
    (h : Fibration (lift (g 0) (g 1))) : Fibration (vertexPower.lift (op ⦋1⦌) g) := by
  let e : A ⊗ A ≅ (vertexPower.obj (op ⦋1⦌)).obj A :=
    { hom := vertexPower.lift (op ⦋1⦌) ![fst A A, snd A A]
      inv := lift (vertexPower.π (op ⦋1⦌) A (0 : Fin 2)) (vertexPower.π (op ⦋1⦌) A (1 : Fin 2))
      hom_inv_id := by ext : 1 <;> simp <;> rfl
      inv_hom_id := vertexPower.hom_ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) }
  have h' : vertexPower.lift (op ⦋1⦌) g = lift (g 0) (g 1) ≫ e.hom :=
    vertexPower.hom_ext (Fin.forall_fin_two.2 ⟨(lift_fst _ _).symm, (lift_snd _ _).symm⟩)
  rw [h', HomotopicalAlgebra.fibration_iff]
  exact (@MorphismProperty.cancel_right_of_respectsIso _ _ (fibrations SSet) _ _ _ _ _ e.hom
    e.isIso_hom).2 ((HomotopicalAlgebra.fibration_iff _).1 h)

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- Taking the vertices of edges is a fibration at each level. -/
theorem fibration_vertexLeg (hX : Canon.IsInjectivelyFibrant X) (b : SimplexCategoryᵒᵖ) :
    Fibration (((vertexLeg (firstTwo X)).app (op ⦋1⦌)).app b) := by
  have h := fibration_source_target hX ((MultiSimplex.cons n).obj (b.unop, MultiSimplex.zero n))
  refine fibration_vertexPower_lift
    (fun v : Fin 2 => ((firstTwo X).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app b) ?_
  rw [← SimplexCategory.δ_one_eq_const, ← SimplexCategory.δ_zero_eq_const]
  exact (congrArg₂ (fun s t => Fibration (lift s t))
    (firstTwo_map (X := X) (SimplexCategory.δ 1) b.unop)
    (firstTwo_map (X := X) (SimplexCategory.δ 0) b.unop)).mpr h

/-- The morphisms between two objects are the homotopy fibre over these. -/
theorem isWeakEquivalence_toMarkFibre (hX : Canon.IsInjectivelyFibrant X) (x y : X.Object)
    (b : SimplexCategoryᵒᵖ) : IsWeakEquivalence ((toMarkFibre (hasVertices_lineι x y)).app b) :=
  have := fibration_vertexLeg hX b
  isWeakEquivalence_hoPullback_lift_of_fibration_fst (isPullback_lineι x y b)

/-- The levels of the homotopy fibre are Kan complexes. -/
theorem kanComplex_markFibre (hX : Canon.IsInjectivelyFibrant X) {a : ℕ}
    (v : Fin (a + 1) → levelPoint (firstTwo X) 0) (b : SimplexCategoryᵒᵖ) :
    SSet.KanComplex ((markFibre (firstTwo X) v).obj b) := by
  have : SSet.KanComplex (((firstTwo X) _⦋a⦌).obj b) := hX.kanComplex_obj _
  have : SSet.KanComplex (((firstTwo X) _⦋0⦌).obj b) := hX.kanComplex_obj _
  have : SSet.KanComplex (((Functor.const SimplexCategoryᵒᵖ).obj (Δ[0] : SSet.{0})).obj b) :=
    kanComplex_stdSimplex_zero
  have : SSet.KanComplex (((vertexRows ((firstTwo X) _⦋0⦌)).obj (op ⦋a⦌)).obj b) :=
    kanComplex_vertexPower (op ⦋a⦌) (((firstTwo X) _⦋0⦌).obj b)
  exact kanComplex_hoPullback _ _

/-- Between two morphisms, the arrows of their line are the cells of the pinned space. -/
theorem bijective_mapπ₀_pin (hX : Canon.IsInjectivelyFibrant X)
    (hrows : ∀ a, IsSegalSpace ((firstTwo X).obj a)) {x y : X.Object}
    (p q : ((firstLine (Hom x y)) _⦋0⦌) _⦋0⦌) :
    Function.Bijective (SSet.mapπ₀ (mapSpace.map (pin (hasVertices_lineι x y)) p q)) := by
  rw [← toMarkFibre_comp_ι, ← mapSpace.map_comp]
  have h := (isWeakEquivalence_mapSpace_map (toMarkFibre (hasVertices_lineι x y))
    (fun m => isWeakEquivalence_toMarkFibre hX x y _)
    (fun m => (isInjectivelyFibrant_hom x y hX).kanComplex_obj _)
    (fun m => kanComplex_markFibre hX _ _) p q).bijective_mapπ₀
  have e : SSet.mapπ₀ (mapSpace.map (toMarkFibre (hasVertices_lineι x y)) p q ≫
      mapSpace.map (markFibreι (firstTwo X) _) _ _) =
      fun c => SSet.mapπ₀ (mapSpace.map (markFibreι (firstTwo X) _) _ _)
        (SSet.mapπ₀ (mapSpace.map (toMarkFibre (hasVertices_lineι x y)) p q) c) := by
    refine funext fun c => ?_
    obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
    simp only [SSet.mapπ₀_mk, NatTrans.comp_app_apply]
  exact (congrArg Function.Bijective e).mpr
    ((bijective_mapπ₀_markFibreι hrows _ _ _).comp h)

section Arrows

variable {m : ℕ} {H : MultiSimplicialSpace.{0} (m + 1)} {p q : H.Object}

/-- The morphisms between two objects are the fibre of source and target. -/
theorem isPullback_arrows (p q : H.Object) :
    IsPullback ((homι p q).app (op (MultiSimplex.zero m))) (SSet.stdSimplex.isTerminalObj₀.from _)
      (lift ((firstLine H).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((firstLine H).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
      (lift (SSet.const (lineObject p)) (SSet.const (lineObject q))) := by
  rw [← SimplexCategory.δ_one_eq_const, ← SimplexCategory.δ_zero_eq_const]
  exact isPullback_homι p q (MultiSimplex.zero m)

/-- Morphisms as arrows of the line, by constant paths. -/
noncomputable def toArrows (p q : H.Object) : (Hom p q).obj (op (MultiSimplex.zero m)) ⟶
    mapSpace (firstLine H) (lineObject p) (lineObject q) :=
  hoPullback.lift (isPullback_arrows p q).w

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- Morphisms are the arrows of the line up to paths. -/
theorem isWeakEquivalence_toArrows (hH : Canon.IsInjectivelyFibrant H) (p q : H.Object) :
    IsWeakEquivalence (toArrows p q) := by
  have : Fibration (lift ((firstLine H).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((firstLine H).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)) := by
    rw [← SimplexCategory.δ_one_eq_const, ← SimplexCategory.δ_zero_eq_const]
    exact fibration_source_target hH (MultiSimplex.zero m)
  exact @isWeakEquivalence_hoPullback_lift_of_fibration_fst _ _ _ _ _ _ _ _ this
    (isPullback_arrows p q)

/-- The arrow of a morphism is that of its edge. -/
theorem toArrows_app (φ : (Hom p q).Object) : (⟨lineObject p, lineObject q,
    SSet.π₀.mk ((toArrows p q).app (op ⦋0⦌) φ)⟩ : HoArrow (firstLine H)) =
      HoArrow.ofEdge (X := firstLine H) φ.1 := by
  refine Eq.trans ?_ (HoArrow.mk_point_eq_ofEdge (X := firstLine H) φ.1 (vertexMap_hom φ 0).symm
    (vertexMap_hom φ 1).symm)
  refine congrArg (fun c => (⟨_, _, SSet.π₀.mk c⟩ : HoArrow (firstLine H))) ?_
  refine (congrArg ((toArrows p q).app (op ⦋0⦌)) (SSet.yonedaEquiv_const φ).symm).trans
      ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_))
  exact (hoPullback.comp_lift (isPullback_arrows p q).w _).trans (hoPullback.lift_congr _
      (SSet.const_comp _ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

end Arrows

section Cells

variable {x y : X.Object} {p q : (Hom x y).Object}

/-- The cell of a 2-morphism in the pinned space. -/
noncomputable def cellArrow (φ : (Hom p q).Object) : HoArrow ((pinned (firstTwo X)) _⦋1⦌) :=
  (HoArrow.ofEdge (X := firstLine (Hom x y)) φ.1).map (pin (hasVertices_lineι x y))

/-- The ends of the cells are the morphisms, pinned by constant paths. -/
theorem pin_lineObject (p : (Hom x y).Object) :
    ((pin (hasVertices_lineι x y)).app (op ⦋0⦌)).app (op ⦋0⦌) (lineObject p) =
      pinAt (cellVertex p.1) :=
  (pin_app_point _ _).trans (congrArg pinAt (map_degenerate (homι x y) p _))

/-- 2-morphisms with the same cell lie in one component. -/
theorem π₀_mk_eq_of_cellArrow_eq (hX : Canon.IsInjectivelyFibrant X)
    (hrows : ∀ a, IsSegalSpace ((firstTwo X).obj a)) {φ ψ : (Hom p q).Object}
    (h : cellArrow φ = cellArrow ψ) : SSet.π₀.mk φ = SSet.π₀.mk ψ := by
  rw [cellArrow, cellArrow, ← toArrows_app, ← toArrows_app] at h
  refine (isWeakEquivalence_toArrows (isInjectivelyFibrant_hom x y hX) p q).bijective_mapπ₀.1 ?_
  refine (SSet.mapπ₀_mk (toArrows p q) φ).trans
    (Eq.trans ?_ (SSet.mapπ₀_mk (toArrows p q) ψ).symm)
  exact (bijective_mapπ₀_pin hX hrows _ _).1
    (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2)

/-- Every cell between two morphisms is that of a 2-morphism. -/
theorem exists_cellArrow_eq (hX : Canon.IsInjectivelyFibrant X)
    (hrows : ∀ a, IsSegalSpace ((firstTwo X).obj a)) (u : HoArrow ((pinned (firstTwo X)) _⦋1⦌))
    (hs : u.src = pinAt (cellVertex p.1)) (ht : u.tgt = pinAt (cellVertex q.1)) :
    ∃ φ : (Hom p q).Object, cellArrow φ = u := by
  obtain ⟨s, t, c⟩ := u
  obtain rfl : s = _ := hs.trans (pin_lineObject p).symm
  obtain rfl : t = _ := ht.trans (pin_lineObject q).symm
  obtain ⟨c, rfl⟩ := (bijective_mapπ₀_pin hX hrows _ _).2 c
  obtain ⟨c, rfl⟩ :=
    (isWeakEquivalence_toArrows (isInjectivelyFibrant_hom x y hX) p q).bijective_mapπ₀.2 c
  obtain ⟨φ, rfl⟩ := c.mk_surjective
  refine ⟨φ, (congrArg (HoArrow.map _) (toArrows_app φ).symm).trans ?_⟩
  exact congrArg (fun c =>
    (⟨_, _, SSet.mapπ₀ (mapSpace.map (pin (hasVertices_lineι x y)) _ _) c⟩ :
      HoArrow ((pinned (firstTwo X)) _⦋1⦌))) (SSet.mapπ₀_mk (toArrows p q) φ).symm

/-- Composites of 2-morphisms are composites of cells. -/
theorem isComposite_cellArrow {r : (Hom x y).Object} {f : (Hom p q).Object} {g : (Hom q r).Object}
    {k : (Hom p r).Object} {P : (Hom x y).Simplices 2} (h : IsComposite f g k P) :
    HoArrow.IsComposite (cellArrow f) (cellArrow g) (cellArrow k) := by
  have t := (HoArrow.isComposite_of_triangle (X := firstLine (Hom x y)) P).map
    (pin (hasVertices_lineι x y))
  rw [cellArrow, cellArrow, cellArrow, ← h.1, ← h.2.1, ← h.2.2]
  exact t

/-- The identity 2-morphism is the identity cell. -/
theorem cellArrow_identity (p : (Hom x y).Object) :
    cellArrow (identity p) = HoArrow.id (pinAt (cellVertex p.1)) := by
  have e : HoArrow.ofEdge (X := firstLine (Hom x y)) (identity p).1 = HoArrow.id (lineObject p) :=
    (congrArg HoArrow.ofEdge (map_degenerate_self p _).symm).trans
      (HoArrow.id_eq_ofEdge (X := firstLine (Hom x y)) (lineObject p)).symm
  rw [cellArrow, e, HoArrow.map_id_arrow, pin_lineObject]

/-- The edges of a cell between chains. -/
theorem map_ofEdge_chain {a : ℕ} (v : Fin (a + 1) → X.Object) (e : (⦋1⦌ : SimplexCategory) ⟶ ⦋a⦌)
    (W : Simplices (chainSpace (a := ⦋a⦌) v) 1) :
    ((HoArrow.ofEdge (X := firstLine (chainSpace (a := ⦋a⦌) v)) W).map
        (pin (hasVertices_lineChainι v))).map ((pinned (firstTwo X)).map e.op) =
      (HoArrow.ofEdge (X := firstLine (Hom (v (e.toOrderHom 0)) (v (e.toOrderHom 1))))
        (Object.map (sliceMap (chainArrow (a := ⦋a⦌) e v) _) W)).map
          (pin (hasVertices_lineι _ _)) := by
  have h := HoArrow.map_ofEdge (lineMap (chainArrow (a := ⦋a⦌) e v)) W
  refine Eq.trans ?_ (congrArg (HoArrow.map _) h)
  rw [HoArrow.map_map, HoArrow.map_map, pin_comp_map, comp_pin]
  refine congrArg (fun t => HoArrow.map t _) (pin_congr _ _ (lineMap_chainArrow e v).symm ?_)
  exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- A horizontal composite of 2-morphisms is one of their cells. -/
theorem exists_arrow_of_isHComp {x y z : X.Object} {p p' : (Hom x y).Object}
    {q q' : (Hom y z).Object} {r r' : (Hom x z).Object} {σ σ' : X.Simplices 2}
    {hσ : IsComposite p q r σ} {hσ' : IsComposite p' q' r' σ'} {f : (Hom p p').Object}
    {g : (Hom q q').Object} {k : (Hom r r').Object} (H : IsHComp hσ hσ' f g k) :
    ∃ T : HoArrow ((pinned (firstTwo X)) _⦋2⦌), T.src = pinAt (cellVertex σ) ∧
      T.tgt = pinAt (cellVertex σ') ∧ T.map ((pinned (firstTwo X)).δ 2) = cellArrow f ∧
      T.map ((pinned (firstTwo X)).δ 0) = cellArrow g ∧
      T.map ((pinned (firstTwo X)).δ 1) = cellArrow k := by
  obtain ⟨W, h₀, h₁, hf, hg, hk⟩ := H
  let v : Fin 3 → X.Object := ![x, y, z]
  have hv : ∀ {t : Simplices (chainSpace (a := ⦋2⦌) v) 0} {τ : X.Simplices 2}
      (hτ : τ ∈ (chainSubcomplex (a := ⦋2⦌) v (MultiSimplex.zero (n + 1))).obj _),
      t = objectSimplex (show (chainSpace (a := ⦋2⦌) v).Object from ⟨τ, hτ⟩) (MultiSimplex.zero n) →
      ((pin (hasVertices_lineChainι v)).app (op ⦋0⦌)).app (op ⦋0⦌) t = pinAt (cellVertex τ) := by
    rintro _ τ hτ rfl
    exact (pin_app_point _ _).trans (congrArg pinAt (map_degenerate (chainι (a := ⦋2⦌) v) _ _))
  refine ⟨(HoArrow.ofEdge (X := firstLine (chainSpace (a := ⦋2⦌) v)) W).map
    (pin (hasVertices_lineChainι v)), hv _ h₀, hv _ h₁, ?_, ?_, ?_⟩
  · exact (map_ofEdge_chain v (SimplexCategory.δ (2 : Fin 3)) W).trans
      (congrArg (fun t => (HoArrow.ofEdge (X := firstLine (Hom x y)) t).map _) hf)
  · exact (map_ofEdge_chain v (SimplexCategory.δ (0 : Fin 3)) W).trans
      (congrArg (fun t => (HoArrow.ofEdge (X := firstLine (Hom y z)) t).map _) hg)
  · exact (map_ofEdge_chain v (SimplexCategory.δ (1 : Fin 3)) W).trans
      (congrArg (fun t => (HoArrow.ofEdge (X := firstLine (Hom x z)) t).map _) hk)

end Cells

end Line

end Published3.Links.StrictCells
