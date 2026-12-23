import Canon.Lemmas.HigherCat.ClosedCellsStrict

/-!
# Cells with the faces of a contracted source are cells of iterated loopings

Let `u : U ⟶ X` be a map of multi-simplicial spaces, `e` an object of `U` and `x` its image. A
contraction of `U` to `e` is a homotopy, natural in the level, from the identity of every level
to the constant map at the degenerate image of `e`, constant at that image. It gives every cell
`p` of `X` that has in the first `k` directions the faces of the image of a cell of `U` paths
from its faces to those of `x`, compatibly, so `p` is the cell under a point of the `k`-fold
looping of `X` at `x`. No level has to be a Kan complex.

## Main definitions and results

* `HigherCat.NUpleSimplicialSpace.Contraction U e`: the contractions of `U` to `e`.
* `HigherCat.NUpleSimplicialSpace.exists_toCell_eq_of_haveSameFaces`: a cell with the faces of
  the image of a cell of a contracted source is a cell of the iterated looping.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

namespace NUpleSimplicialSpace

/-- The degenerate image of an object `e` in a level. -/
def degenerate {n : ℕ} (U : NUpleSimplicialSpace.{u} n) (e : U.Obj)
    (M : (Fin n → SimplexCategory)ᵒᵖ) : (U.obj M) _⦋0⦌ :=
  (U.map (toZero M.unop).op).app (op ⦋0⦌) e

/-- A contraction of an n-uple simplicial space `U` to an object `e`: homotopies, natural in the
level, from the identity of each level to the constant map at the degenerate image of `e`,
which stay constant at that image. -/
structure Contraction {n : ℕ} (U : NUpleSimplicialSpace.{u} n) (e : U.Obj) where
  /-- The homotopy at a level. -/
  homotopy (M : (Fin n → SimplexCategory)ᵒᵖ) : Δ[1] ⊗ U.obj M ⟶ U.obj M
  /-- The homotopies commute with the structure maps. -/
  naturality {M M' : (Fin n → SimplexCategory)ᵒᵖ} (φ : M ⟶ M') :
    (Δ[1] ◁ U.map φ) ≫ homotopy M' = homotopy M ≫ U.map φ
  /-- Each homotopy starts at the identity. -/
  incl_zero (M : (Fin n → SimplexCategory)ᵒᵖ) : pathSpace.incl (U.obj M) 0 ≫ homotopy M = 𝟙 _
  /-- Each homotopy ends at the degenerate image of the object. -/
  incl_one (M : (Fin n → SimplexCategory)ᵒᵖ) :
    pathSpace.incl (U.obj M) 1 ≫ homotopy M = SSet.const (degenerate U e M)
  /-- Each homotopy is constant at the degenerate image of the object. -/
  base (M : (Fin n → SimplexCategory)ᵒᵖ) :
    (Δ[1] ◁ (SSet.const (degenerate U e M) : Δ[0] ⟶ U.obj M)) ≫ homotopy M =
      snd _ _ ≫ SSet.const (degenerate U e M)

/-- The inclusion of an end of the cylinder is natural. -/
theorem incl_comp_whiskerLeft {K L : SSet.{u}} (f : K ⟶ L) (i : Fin 2) :
    pathSpace.incl K i ≫ (Δ[1] ◁ f) = f ≫ pathSpace.incl L i := by
  ext : 1 <;> simp [pathSpace.incl, SSet.comp_const]

/-- An end of the paths along a homotopy into a product. -/
theorem curry_lift_ev {A Z Z' : SSet.{u}} (H : Δ[1] ⊗ A ⟶ Z) (H' : Δ[1] ⊗ A ⟶ Z') (i : Fin 2) :
    MonoidalClosed.curry (lift H H') ≫ pathSpace.ev (Z ⊗ Z') i =
      lift (pathSpace.incl A i ≫ H) (pathSpace.incl A i ≫ H') := by
  rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, comp_lift]

/-- Paths along homotopies into a product restrict along maps of the parameter. -/
theorem comp_curry_lift {A B Z Z' : SSet.{u}} (a : B ⟶ A) (H : Δ[1] ⊗ A ⟶ Z)
    (H' : Δ[1] ⊗ A ⟶ Z') :
    a ≫ MonoidalClosed.curry (lift H H') =
      MonoidalClosed.curry (lift ((Δ[1] ◁ a) ≫ H) ((Δ[1] ◁ a) ≫ H')) := by
  rw [← MonoidalClosed.curry_natural_left, comp_lift]

/-- The paths along constant homotopies are constant. -/
theorem curry_lift_snd {A Z Z' : SSet.{u}} (c : A ⟶ Z) (c' : A ⟶ Z') :
    MonoidalClosed.curry (lift (snd Δ[1] A ≫ c) (snd Δ[1] A ≫ c')) =
      lift c c' ≫ pathSpace.const (Z ⊗ Z') := by
  rw [pathSpace.const, ← MonoidalClosed.curry_natural_left, whiskerLeft_snd, comp_lift]

variable {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + 1)}

/-- The degenerate images of the identity arrow of `e` are those of `e`. -/
theorem degenerate_idArrow (U : NUpleSimplicialSpace.{u} (n + 1)) (e : U.Obj)
    (L : (Fin n → SimplexCategory)ᵒᵖ) :
    degenerate (U.curry _⦋1⦌) (U.idArrow e) L =
      degenerate U e (op ((consFunctor n).obj (⦋1⦌, L.unop))) := by
  let d : ((⦋1⦌, L.unop) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋1⦌, zeroIndex n) :=
    (𝟙 ⦋1⦌, toZero L.unop)
  let s : ((⦋1⦌, zeroIndex n) : SimplexCategory × (Fin n → SimplexCategory)) ⟶
      (⦋0⦌, zeroIndex n) :=
    (SimplexCategory.σ 0, 𝟙 (zeroIndex n))
  have h : (consFunctor n).map d ≫ (consFunctor n).map s ≫
      toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n)) =
      toZero ((consFunctor n).obj (⦋1⦌, L.unop)) :=
    hom_zeroIndex_ext _ _
  have hi : U.idArrow e = (U.map ((consFunctor n).map s).op).app (op ⦋0⦌)
      (degenerate U e (op ((consFunctor n).obj (⦋0⦌, zeroIndex n)))) := by
    unfold idArrow
    refine (congrArg SSet.yonedaEquiv (SSet.const_comp _ _)).trans ?_
    exact SSet.yonedaEquiv_const _
  unfold degenerate at hi ⊢
  rw [hi]
  refine Eq.trans ?_ (congrArg (fun t => (U.map t.op).app (op ⦋0⦌) e) h)
  rw [op_comp, op_comp, U.map_comp, U.map_comp]
  rfl

/-- A contraction to an object restricts to one of the arrows to its identity arrow. -/
noncomputable def Contraction.arrows {e : U.Obj} (P : Contraction U e) :
    Contraction (U.curry _⦋1⦌) (U.idArrow e) where
  homotopy L := P.homotopy (op ((consFunctor n).obj (⦋1⦌, L.unop)))
  naturality _ := P.naturality _
  incl_zero L := P.incl_zero (op ((consFunctor n).obj (⦋1⦌, L.unop)))
  incl_one L := by
    rw [degenerate_idArrow]
    exact P.incl_one _
  base L := by
    rw [degenerate_idArrow]
    exact P.base _

/-- The arrow under a point of a space of arrows is natural in the level. -/
theorem homSpace_map_fst (x y : X.Obj) {L L' : (Fin n → SimplexCategory)ᵒᵖ} (φ : L ⟶ L') :
    (X.homSpace x y).map φ ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ (X.curry _⦋1⦌).map φ :=
  hoPullback.map_fst _ _ _ (NatTrans.naturality _ φ).symm (NatTrans.naturality _ φ).symm

/-- The paths of a point of a space of arrows are natural in the level. -/
theorem homSpace_map_path (x y : X.Obj) {L L' : (Fin n → SimplexCategory)ᵒᵖ} (φ : L ⟶ L') :
    (X.homSpace x y).map φ ≫ hoPullback.path _ _ =
      hoPullback.path _ _ ≫ (ihom Δ[1]).map ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).map φ) :=
  hoPullback.map_path _ _ _ (NatTrans.naturality _ φ).symm (NatTrans.naturality _ φ).symm

variable (u : U ⟶ X) {e : U.Obj} (P : Contraction U e)

/-- The path of one end: the end `j` of an arrow of `U` moved along the contraction and sent
to `X`. -/
noncomputable def endPath (j : Fin 2) (L : (Fin n → SimplexCategory)ᵒᵖ) :
    Δ[1] ⊗ (U.curry _⦋1⦌).obj L ⟶ (X.curry _⦋0⦌).obj L :=
  (Δ[1] ◁ (U.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app L) ≫
    P.homotopy (op ((consFunctor n).obj (⦋0⦌, L.unop))) ≫ ((curryMap u).app (op ⦋0⦌)).app L

/-- The paths of both ends, as a family of paths in the pairs of objects of `X`. -/
noncomputable def endsPath (L : (Fin n → SimplexCategory)ᵒᵖ) :
    (U.curry _⦋1⦌).obj L ⟶ pathSpace ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj L) :=
  MonoidalClosed.curry (lift (endPath u P 0 L) (endPath u P 1 L))

/-- The path of an end starts at the image of the end. -/
theorem incl_zero_endPath (j : Fin 2) (L : (Fin n → SimplexCategory)ᵒᵖ) :
    pathSpace.incl _ 0 ≫ endPath u P j L =
      ((curryMap u).app (op ⦋1⦌)).app L ≫
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app L := by
  unfold endPath
  rw [reassoc_of% incl_comp_whiskerLeft]
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (P.incl_zero _)).trans (Category.id_comp _)))).trans ?_
  exact congrArg (fun t => t.app L) (curryMap_naturality u _)

/-- The path of an end stops at the degenerate image of the object. -/
theorem incl_one_endPath (j : Fin 2) (L : (Fin n → SimplexCategory)ᵒᵖ) :
    pathSpace.incl _ 1 ≫ endPath u P j L =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ (X.objPoint (objMap u e)).app L := by
  have h := congrArg (fun t => t.app L) (objPoint_comp_curryMap u e)
  unfold endPath
  rw [reassoc_of% incl_comp_whiskerLeft]
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (P.incl_one _)))).trans ?_
  rw [← h]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (SSet.comp_const _ _))).trans
    ((congrArg (· ≫ _) (SSet.comp_const _ _)).symm.trans (Category.assoc _ _ _))

/-- The path of an end is natural in the level. -/
theorem endPath_naturality (j : Fin 2) {L L' : (Fin n → SimplexCategory)ᵒᵖ} (φ : L ⟶ L') :
    (Δ[1] ◁ (U.curry _⦋1⦌).map φ) ≫ endPath u P j L' =
      endPath u P j L ≫ (X.curry _⦋0⦌).map φ := by
  have h₁ := (U.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).naturality φ
  have h₂ : (Δ[1] ◁ (U.curry _⦋0⦌).map φ) ≫
      P.homotopy (op ((consFunctor n).obj (⦋0⦌, L'.unop))) =
      P.homotopy (op ((consFunctor n).obj (⦋0⦌, L.unop))) ≫ (U.curry _⦋0⦌).map φ :=
    P.naturality _
  have h₃ := ((curryMap u).app (op ⦋0⦌)).naturality φ
  unfold endPath
  refine (whiskerLeft_comp_assoc _ _ _ _).symm.trans ?_
  refine (congrArg (fun t => (Δ[1] ◁ t) ≫ _) h₁).trans ?_
  refine (whiskerLeft_comp_assoc _ _ _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₃).trans (Category.assoc _ _ _).symm)

/-- The paths of the ends start at the ends of the image. -/
theorem endsPath_ev_zero (L : (Fin n → SimplexCategory)ᵒᵖ) :
    endsPath u P L ≫ pathSpace.ev _ 0 = ((curryMap u).app (op ⦋1⦌)).app L ≫ X.ends.app L :=
  (curry_lift_ev (endPath u P 0 L) (endPath u P 1 L) 0).trans
    ((congrArg₂ lift (incl_zero_endPath u P 0 L) (incl_zero_endPath u P 1 L)).trans
      (comp_lift _ _ _).symm)

/-- The paths of the ends stop at the degenerate image of the object. -/
theorem endsPath_ev_one (L : (Fin n → SimplexCategory)ᵒᵖ) :
    endsPath u P L ≫ pathSpace.ev _ 1 = SSet.stdSimplex.isTerminalObj₀.from _ ≫
      (lift (X.objPoint (objMap u e)) (X.objPoint (objMap u e))).app L :=
  (curry_lift_ev (endPath u P 0 L) (endPath u P 1 L) 1).trans
    ((congrArg₂ lift (incl_one_endPath u P 0 L) (incl_one_endPath u P 1 L)).trans
      (comp_lift _ _ _).symm)

/-- The arrows of `U` as arrows of `X` from the image of `e` to itself: an arrow goes to its
image, with the paths of its ends along the contraction. -/
noncomputable def contractedArrow :
    U.curry _⦋1⦌ ⟶ X.homSpace (objMap u e) (objMap u e) where
  app L := hoPullback.mk (((curryMap u).app (op ⦋1⦌)).app L)
    (SSet.stdSimplex.isTerminalObj₀.from _) (endsPath u P L)
    (endsPath_ev_zero u P L).symm (endsPath_ev_one u P L).symm
  naturality L L' φ := by
    refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · refine ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (hoPullback.mk_fst _ _ _ _ _))).trans ?_
      refine (((curryMap u).app (op ⦋1⦌)).naturality φ).trans ?_
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (homSpace_map_fst _ _ φ)).trans
        (hoPullback.mk_fst_assoc _ _ _ _ _ _))).symm
    · refine ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (hoPullback.mk_path _ _ _ _ _))).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (homSpace_map_path _ _ φ)).trans (hoPullback.mk_path_assoc _ _ _ _ _ _))).symm
      apply MonoidalClosed.uncurry_injective
      refine (MonoidalClosed.uncurry_natural_left _ _).trans ?_
      refine Eq.trans ?_ (MonoidalClosed.uncurry_natural_right _ _).symm
      refine (congrArg (_ ≫ ·) (MonoidalClosed.uncurry_curry _)).trans ?_
      refine Eq.trans ?_ (congrArg (· ≫ _) (MonoidalClosed.uncurry_curry _)).symm
      refine (comp_lift _ _ _).trans ?_
      refine Eq.trans ?_ (lift_map _ _ _ _).symm
      exact congrArg₂ lift (endPath_naturality u P 0 φ) (endPath_naturality u P 1 φ)

/-- The arrow under the image of an arrow of `U` is its image. -/
theorem contractedArrow_fst (L : (Fin n → SimplexCategory)ᵒᵖ) :
    (contractedArrow u P).app L ≫ hoPullback.fst _ _ = ((curryMap u).app (op ⦋1⦌)).app L :=
  hoPullback.mk_fst _ _ _ (endsPath_ev_zero u P L).symm (endsPath_ev_one u P L).symm

/-- The paths of the image of an arrow of `U` are those along the contraction. -/
theorem contractedArrow_path (L : (Fin n → SimplexCategory)ᵒᵖ) :
    (contractedArrow u P).app L ≫ hoPullback.path _ _ = endsPath u P L :=
  hoPullback.mk_path _ _ _ (endsPath_ev_zero u P L).symm (endsPath_ev_one u P L).symm

/-- The degenerate arrow on an object has that object as both ends. -/
theorem objPoint_comp_degeneracy_comp (Y : NUpleSimplicialSpace.{u} (n + 1)) (y : Y.Obj)
    (j : Fin 2) (L : (Fin n → SimplexCategory)ᵒᵖ) :
    ((Y.objPoint y).app L ≫ (Y.curry.σ 0).app L) ≫
        (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app L =
      (Y.objPoint y).app L := by
  have h : Y.curry.σ 0 ≫ Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op = 𝟙 _ := by
    rw [SimplicialObject.σ, ← Functor.map_comp, ← op_comp,
      show SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ SimplexCategory.σ 0 = 𝟙 ⦋0⦌ from
        Subsingleton.elim _ _]
    simp
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (congrArg (fun t => t.app L) h)).trans (Category.comp_id _))

/-- The path of an end of the identity arrow of `e` is constant. -/
theorem endPath_idArrow (j : Fin 2) :
    (Δ[1] ◁ ((U.objPoint e).app (op (zeroIndex n)) ≫ (U.curry.σ 0).app (op (zeroIndex n)))) ≫
        endPath u P j (op (zeroIndex n)) =
      snd _ _ ≫ (X.objPoint (objMap u e)).app (op (zeroIndex n)) := by
  have h₁ := objPoint_comp_degeneracy_comp U e j (op (zeroIndex n))
  have h₂ := congrArg (fun t => t.app (op (zeroIndex n))) (objPoint_comp_curryMap u e)
  unfold endPath
  refine (whiskerLeft_comp_assoc _ _ _ _).symm.trans ?_
  refine (congrArg (fun t => (Δ[1] ◁ t) ≫ _) h₁).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (P.base _)).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (snd _ _ ≫ ·) h₂)

/-- The identity arrow of `e` goes to the identity arrow of its image. -/
theorem objMap_contractedArrow_idArrow :
    objMap (contractedArrow u P) (U.idArrow e) = X.idHom (objMap u e) := by
  unfold idHom idArrow
  refine (SSet.yonedaEquiv_comp _ ((contractedArrow u P).app (op (zeroIndex n)))).symm.trans ?_
  congr 1
  have h₁' := congrArg (fun t => t.app (op (zeroIndex n)))
    (curryMap_naturality u (SimplexCategory.σ (n := 0) 0).op)
  have h₂ := congrArg (fun t => t.app (op (zeroIndex n))) (objPoint_comp_curryMap u e)
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · refine ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (contractedArrow_fst u P _))).trans ?_
    refine Eq.trans ?_ (hoPullback.lift_fst _).symm
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₁')).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₂))
  · refine ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (contractedArrow_path u P _))).trans ?_
    refine Eq.trans ?_ (hoPullback.lift_path _).symm
    refine (comp_curry_lift _ _ _).trans ?_
    refine (congrArg₂ (fun a b => MonoidalClosed.curry (lift a b))
      (endPath_idArrow u P 0) (endPath_idArrow u P 1)).trans ?_
    refine (curry_lift_snd _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg (· ≫ _) ((congrArg₂ lift
      (objPoint_comp_degeneracy_comp X (objMap u e) 0 (op (zeroIndex n))).symm
      (objPoint_comp_degeneracy_comp X (objMap u e) 1 (op (zeroIndex n))).symm).trans
        (comp_lift _ _ _).symm)

omit u P in
/-- A cell of `X` of multi-index `(1, …, 1, K)` with `k` entries `1` that has in the first `k`
directions the faces of the image of a cell of a contracted `U` is the cell under a point of
the `k`-fold looping of `X` at the image of the object to which `U` is contracted. -/
theorem exists_toCell_eq_of_haveSameFaces :
    ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X) {e : U.Obj}
      (_ : Contraction U e) {x : X.Obj} (_ : objMap u e = x) (K : Fin n → SimplexCategory)
      (p : (X.obj (op (loopIndex k K))) _⦋0⦌) (ε : (U.obj (op (loopIndex k K))) _⦋0⦌),
      HaveSameFaces k X K p ((u.app (op (loopIndex k K))).app (op ⦋0⦌) ε) →
      ∃ y : ((iteratedLooping k X x).obj (op K)) _⦋0⦌,
        (iteratedLooping.toCell k X x K).app (op ⦋0⦌) y = p
  | 0, _, _, _, _, _, _, _, _, _, p, _, _ => ⟨p, rfl⟩
  | k + 1, n, U, X, u, e, P, x, hx, K, p, ε, h => by
    subst hx
    let L : (Fin (n + k) → SimplexCategory)ᵒᵖ := op (loopIndex k K)
    let v : Δ[0] ⟶ (X.homSpace (objMap u e) (objMap u e)).obj L :=
      hoPullback.mk (SSet.const p) (𝟙 _) (SSet.const ε ≫ endsPath u P L)
        ((SSet.const_comp p _).trans ((congrArg SSet.const h.ends_app_eq).trans
          ((SSet.const_comp _ _).symm.trans ((congrArg (· ≫ _) (SSet.const_comp ε _).symm).trans
            ((Category.assoc _ _ _).trans
              ((congrArg (SSet.const ε ≫ ·) (endsPath_ev_zero u P L).symm).trans
                (Category.assoc _ _ _).symm))))))
        (((congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext (𝟙 _)
          ((SSet.const ε : Δ[0] ⟶ (U.curry _⦋1⦌).obj L) ≫
            SSet.stdSimplex.isTerminalObj₀.from _))).trans
          (Category.assoc _ _ _)).trans
          ((congrArg (SSet.const ε ≫ ·) (endsPath_ev_one u P L).symm).trans
            (Category.assoc _ _ _).symm))
    have hfaces : HaveSameFaces k (X.homSpace (objMap u e) (objMap u e)) K (SSet.yonedaEquiv v)
        (((contractedArrow u P).app L).app (op ⦋0⦌) ε) := by
      intro M φ i hi hφ
      let σ : Δ[0] ⟶ (X.homSpace (objMap u e) (objMap u e)).obj L :=
        (SSet.const ε : Δ[0] ⟶ (U.curry _⦋1⦌).obj L) ≫ (contractedArrow u P).app L
      have hσ : SSet.yonedaEquiv σ = ((contractedArrow u P).app L).app (op ⦋0⦌) ε :=
        (congrArg SSet.yonedaEquiv (SSet.const_comp _ _)).trans (SSet.yonedaEquiv_const _)
      have hp : (SSet.const p : Δ[0] ⟶ (X.curry _⦋1⦌).obj L) ≫ (X.curry _⦋1⦌).map φ.op =
          ((SSet.const ε : Δ[0] ⟶ (U.curry _⦋1⦌).obj L) ≫ ((curryMap u).app (op ⦋1⦌)).app L) ≫
            (X.curry _⦋1⦌).map φ.op :=
        (SSet.const_comp _ _).trans ((congrArg SSet.const (h _ ((consFunctor (n + k)).map
          ((𝟙 ⦋1⦌, φ) : ((⦋1⦌, M) : SimplexCategory × (Fin (n + k) → SimplexCategory)) ⟶
            (⦋1⦌, loopIndex k K))) i.succ (Nat.succ_lt_succ hi) hφ)).trans
          ((SSet.const_comp _ _).symm.trans (congrArg (· ≫ _) (SSet.const_comp _ _).symm)))
      refine Eq.trans ?_ (congrArg (((X.homSpace (objMap u e) (objMap u e)).map φ.op).app
        (op ⦋0⦌)) hσ)
      refine (SSet.yonedaEquiv_comp v _).symm.trans (Eq.trans ?_ (SSet.yonedaEquiv_comp σ _))
      refine congrArg _ (hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
      · refine ((Category.assoc _ _ _).trans
          ((congrArg (v ≫ ·) (homSpace_map_fst _ _ _)).trans
            (hoPullback.mk_fst_assoc _ _ _ _ _ _))).trans (hp.trans ?_)
        refine Eq.trans ?_ ((Category.assoc σ _ _).trans
          ((congrArg (σ ≫ ·) (homSpace_map_fst _ _ _)).trans (Category.assoc σ _ _).symm)).symm
        exact congrArg (· ≫ _) (((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (contractedArrow_fst u P L))).symm)
      · refine ((Category.assoc _ _ _).trans
          ((congrArg (v ≫ ·) (homSpace_map_path _ _ _)).trans
            (hoPullback.mk_path_assoc _ _ _ _ _ _))).trans ?_
        refine Eq.trans ?_ ((Category.assoc σ _ _).trans
          ((congrArg (σ ≫ ·) (homSpace_map_path _ _ _)).trans (Category.assoc σ _ _).symm)).symm
        exact congrArg (· ≫ _) (((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (contractedArrow_path u P L))).symm)
    obtain ⟨y, hy⟩ := exists_toCell_eq_of_haveSameFaces k (contractedArrow u P) P.arrows
      (objMap_contractedArrow_idArrow u P) K (SSet.yonedaEquiv v) ε hfaces
    refine ⟨y, ?_⟩
    refine (congrArg ((hoPullback.fst _ _).app (op ⦋0⦌)) hy).trans ?_
    refine (SSet.yonedaEquiv_comp v (hoPullback.fst _ _)).symm.trans ?_
    exact (congrArg SSet.yonedaEquiv (hoPullback.mk_fst _ _ _ _ _)).trans
      (SSet.yonedaEquiv_const p)

end NUpleSimplicialSpace

end HigherCat
