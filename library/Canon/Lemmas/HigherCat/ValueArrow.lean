import Canon.HigherCat.HomSpace
import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.HigherCat.ArrowVertex
import Canon.Lemmas.HigherCat.CoherentEdge
import Canon.Lemmas.HigherCat.EvaluationArrows
import Canon.Lemmas.HigherCat.ParallelPairsDiagonal
import Canon.Lemmas.HigherCat.PathHom

/-!
# The value of a symmetric monoidal functor at an arrow

A homotopy coherent map `Z` of `Γ`-objects sends an arrow `p` of `A⟨1⟩` to a vertex of the space
of arrows of `B⟨1⟩`.  The source and the target of this vertex are not the values of `Z` at the
source and the target of `p`, but `Z` joins them to these values by paths.  With these paths the
vertex is an arrow from the value at the source to the value at the target.

## Main definitions

* `HigherCat.symmMonoidalFun.endPath Z p v`: the path of `Z` at the end `v` of the arrow `p`.
* `HigherCat.symmMonoidalFun.IsArrowValue Z p e`: the arrow `e` of `B⟨1⟩` is the value of `Z` at
  the arrow `p`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ} {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}

/-- The path of the homotopy coherent map `Z` from `A` to `B` at an end of an arrow `p` of `A⟨1⟩`,
the source for `v = 0` and the target for `v = 1`.  It runs from that end of the value of `Z` at
`p` to the value of `Z` at that end of `p`. -/
noncomputable def symmMonoidalFun.endPath (Z : (symmMonoidalFun A B).Obj)
    (p : (((A.obj (1 : ℕ)).curry _⦋1⦌).obj (op (zeroIndex n))) _⦋0⦌) (v : Fin 2) :
    Δ[1] ⟶ ((B.obj (1 : ℕ)).curry _⦋0⦌).obj (op (zeroIndex n)) :=
  coherentNat.edge
    (F := Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin (n + 1) → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} (n + 1)).obj (zeroIndex (n + 1))))
    (G := Functor.uncurry.obj B) Z
    ((Prod.sectR (C := SegalGamma) (1 : ℕ) (Fin (n + 1) → SimplexCategory)ᵒᵖ).map
      ((consFunctor n).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ v, 𝟙 (zeroIndex n)) :
        ((⦋0⦌, zeroIndex n) : SimplexCategory × (Fin n → SimplexCategory)) ⟶
          (⦋1⦌, zeroIndex n))).op)
    ⟨p, ULift.up (Quot.mk _ (toZero _))⟩

/-- The arrow `e` of `B⟨1⟩`, from an object `x` to an object `y`, is the value of the homotopy
coherent map `Z` from `A` to `B` at the arrow `p` of `A⟨1⟩`.  It lies over the vertex that `Z`
assigns to `p`, and its paths to `x` and `y` are those of `Z`, so that `x` and `y` are the values
of `Z` at the source and at the target of `p`. -/
def symmMonoidalFun.IsArrowValue (Z : (symmMonoidalFun A B).Obj)
    (p : (((A.obj (1 : ℕ)).curry _⦋1⦌).obj (op (zeroIndex n))) _⦋0⦌) {x y : (B.obj (1 : ℕ)).Obj}
    (e : ((B.obj (1 : ℕ)).homSpace x y).Obj) : Prop :=
  (hoPullback.fst _ _).app (op ⦋0⦌) e = (symmMonoidalFun.evalAt B _ p).app (op ⦋0⦌) Z ∧
    (hoPullback.path _ _).app (op ⦋0⦌) e =
      SSet.yonedaEquiv (pathSpace.pair (pathSpace.ofHom (symmMonoidalFun.endPath Z p 0))
        (pathSpace.ofHom (symmMonoidalFun.endPath Z p 1)))

/-- The path at an end of an arrow starts at that end of the value. -/
theorem symmMonoidalFun.const_zero_comp_endPath (Z : (symmMonoidalFun A B).Obj)
    (p : (((A.obj (1 : ℕ)).curry _⦋1⦌).obj (op (zeroIndex n))) _⦋0⦌) (v : Fin 2) :
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ symmMonoidalFun.endPath Z p v =
      (SSet.const ((((B.obj (1 : ℕ)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app
        (op (zeroIndex n))).app (op ⦋0⦌) ((symmMonoidalFun.evalAt B _ p).app (op ⦋0⦌) Z)) :
          Δ[0] ⟶ _) := by
  refine (coherentNat.const_zero_comp_edge _ _ _).trans (SSet.yonedaEquiv.injective ?_)
  rw [symmMonoidalFun.uncurry_map_sectR]
  exact (SSet.yonedaEquiv_comp _ _).trans (SSet.yonedaEquiv_const _).symm

/-- The path at an end of an arrow ends at the value at that end. -/
theorem symmMonoidalFun.const_one_comp_endPath (Z : (symmMonoidalFun A B).Obj)
    (p : (((A.obj (1 : ℕ)).curry _⦋1⦌).obj (op (zeroIndex n))) _⦋0⦌) (v : Fin 2) :
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ symmMonoidalFun.endPath Z p v =
      (SSet.const ((symmMonoidalFun.evalAt B (op ((consFunctor n).obj (⦋0⦌, zeroIndex n)))
        ((((A.obj (1 : ℕ)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app
          (op (zeroIndex n))).app (op ⦋0⦌) p)).app (op ⦋0⦌) Z) : Δ[0] ⟶ _) := by
  refine (coherentNat.const_one_comp_edge _ _ _).trans (SSet.yonedaEquiv.injective
    (Eq.trans ?_ (SSet.yonedaEquiv_const _).symm))
  refine congrArg (fun q => (coherentNat.evalAt
    (F := Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin (n + 1) → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} (n + 1)).obj (zeroIndex (n + 1))))
    (G := Functor.uncurry.obj B)
    (((1 : ℕ), op ((consFunctor n).obj (⦋0⦌, zeroIndex n))) : SegalGamma × _) q).app (op ⦋0⦌) Z)
      (Prod.ext ?_ ?_)
  · exact congrArg (fun t : (A.obj (1 : ℕ)).obj (op ((consFunctor n).obj (⦋1⦌, zeroIndex n))) ⟶
        (A.obj (1 : ℕ)).obj (op ((consFunctor n).obj (⦋0⦌, zeroIndex n))) => t.app (op ⦋0⦌) p)
      (symmMonoidalFun.uncurry_map_sectR A _)
  · exact congrArg (fun t => ULift.up (Quot.mk _ t)) (hom_zeroIndex_ext _ _)

/-- The map from the multi-index `(0, …, 0)` to the same multi-index, written with its first entry
apart. -/
def toConsZero (n : ℕ) : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋0⦌, zeroIndex n) :=
  fun _ => SimplexCategory.const ⦋0⦌ _ 0

/-- An object is recovered from its image in the level `(0; 0, …, 0)`. -/
theorem NUpleSimplicialSpace.map_toConsZero_objPoint (X : NUpleSimplicialSpace.{u} (n + 1))
    (x : X.Obj) :
    (X.map (toConsZero n).op).app (op ⦋0⦌)
      (SSet.yonedaEquiv ((X.objPoint x).app (op (zeroIndex n)))) = x := by
  have h : X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op ≫
      X.map (toConsZero n).op = 𝟙 _ :=
    (X.map_comp _ _).symm.trans ((congrArg X.map (congrArg Quiver.Hom.op
      (hom_zeroIndex_ext (toConsZero n ≫ toZero _) (𝟙 _)))).trans (X.map_id _))
  exact (congrArg ((X.map (toConsZero n).op).app (op ⦋0⦌)) (SSet.yonedaEquiv_const _)).trans
    (congrArg (fun t => t.app (op ⦋0⦌) x) h)

/-- Every vertex of the level `(0; 0, …, 0)` is the image of an object. -/
theorem NUpleSimplicialSpace.exists_objPoint_eq (X : NUpleSimplicialSpace.{u} (n + 1))
    (q : ((X.curry _⦋0⦌).obj (op (zeroIndex n))) _⦋0⦌) :
    ∃ x : X.Obj, (X.objPoint x).app (op (zeroIndex n)) = SSet.const q := by
  refine ⟨(X.map (toConsZero n).op).app (op ⦋0⦌) q, congrArg SSet.const ?_⟩
  have hid : toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n)) ≫ toConsZero n = 𝟙 _ := by
    funext i
    cases i using Fin.cases with
    | zero => exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton (⦋0⦌ ⟶ ⦋0⦌))) _ _
    | succ j => exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton (⦋0⦌ ⟶ ⦋0⦌))) _ _
  have h : X.map (toConsZero n).op ≫ X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op =
      𝟙 _ :=
    (X.map_comp _ _).symm.trans
      ((congrArg X.map (congrArg Quiver.Hom.op hid)).trans (X.map_id _))
  exact congrArg (fun t => t.app (op ⦋0⦌) q) h

/-- A homotopy coherent map has a value at every arrow. -/
theorem symmMonoidalFun.exists_isArrowValue (Z : (symmMonoidalFun A B).Obj)
    (p : (((A.obj (1 : ℕ)).curry _⦋1⦌).obj (op (zeroIndex n))) _⦋0⦌) :
    ∃ (x y : (B.obj (1 : ℕ)).Obj) (e : ((B.obj (1 : ℕ)).homSpace x y).Obj),
      symmMonoidalFun.IsArrowValue Z p e := by
  let q : Fin 2 → (((B.obj (1 : ℕ)).curry _⦋0⦌).obj (op (zeroIndex n))) _⦋0⦌ := fun v =>
    (symmMonoidalFun.evalAt B (op ((consFunctor n).obj (⦋0⦌, zeroIndex n)))
      ((((A.obj (1 : ℕ)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app
        (op (zeroIndex n))).app (op ⦋0⦌) p)).app (op ⦋0⦌) Z
  obtain ⟨x, hx⟩ := (B.obj (1 : ℕ)).exists_objPoint_eq (q 0)
  obtain ⟨y, hy⟩ := (B.obj (1 : ℕ)).exists_objPoint_eq (q 1)
  refine ⟨x, y, SSet.yonedaEquiv (hoPullback.mk
    (SSet.const ((symmMonoidalFun.evalAt B _ p).app (op ⦋0⦌) Z)) (𝟙 Δ[0])
    (pathSpace.pair (pathSpace.ofHom (symmMonoidalFun.endPath Z p 0))
      (pathSpace.ofHom (symmMonoidalFun.endPath Z p 1))) ?_ ?_), ?_, ?_⟩
  · refine Eq.trans ?_ (pathSpace.pair_ev _ _ _).symm
    rw [pathSpace.ofHom_ev, pathSpace.ofHom_ev, symmMonoidalFun.const_zero_comp_endPath,
      symmMonoidalFun.const_zero_comp_endPath]
    exact CartesianMonoidalCategory.hom_ext _ _
      (SSet.const_comp _ (((B.obj (1 : ℕ)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app _))
      (SSet.const_comp _ (((B.obj (1 : ℕ)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app _))
  · refine Eq.trans ?_ (pathSpace.pair_ev _ _ _).symm
    rw [pathSpace.ofHom_ev, pathSpace.ofHom_ev, symmMonoidalFun.const_one_comp_endPath,
      symmMonoidalFun.const_one_comp_endPath]
    exact (Category.id_comp _).trans (CartesianMonoidalCategory.hom_ext _ _ hx hy)
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      (hoPullback.mk_fst _ _ _ _ _)).trans (SSet.yonedaEquiv_const _))
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      (hoPullback.mk_path _ _ _ _ _))

/-- An object is determined by its image in the level `(0; 0, …, 0)`. -/
theorem NUpleSimplicialSpace.eq_of_objPoint_eq {X : NUpleSimplicialSpace.{u} (n + 1)} {x y : X.Obj}
    (h : (X.objPoint x).app (op (zeroIndex n)) = (X.objPoint y).app (op (zeroIndex n))) :
    x = y :=
  (X.map_toConsZero_objPoint x).symm.trans ((congrArg (fun t => (X.map (toConsZero n).op).app
    (op ⦋0⦌) (SSet.yonedaEquiv t)) h).trans (X.map_toConsZero_objPoint y))

/-- The ends of the value at an arrow are the ends of the paths of the homotopy coherent map. -/
theorem symmMonoidalFun.IsArrowValue.objPoint_eq {Z : (symmMonoidalFun A B).Obj}
    {p : (((A.obj (1 : ℕ)).curry _⦋1⦌).obj (op (zeroIndex n))) _⦋0⦌}
    {x y : (B.obj (1 : ℕ)).Obj} {e : ((B.obj (1 : ℕ)).homSpace x y).Obj}
    (h : symmMonoidalFun.IsArrowValue Z p e) :
    (lift ((B.obj (1 : ℕ)).objPoint x) ((B.obj (1 : ℕ)).objPoint y)).app (op (zeroIndex n)) =
      pathSpace.pair (pathSpace.ofHom (symmMonoidalFun.endPath Z p 0))
        (pathSpace.ofHom (symmMonoidalFun.endPath Z p 1)) ≫ pathSpace.ev _ 1 := by
  let ε : Δ[0] ⟶ ((B.obj (1 : ℕ)).homSpace x y).obj (op (zeroIndex n)) := SSet.yonedaEquiv.symm e
  have h₁ : ε ≫ hoPullback.path _ _ = pathSpace.pair
      (pathSpace.ofHom (symmMonoidalFun.endPath Z p 0))
        (pathSpace.ofHom (symmMonoidalFun.endPath Z p 1)) :=
    (SSet.yonedaEquiv_symm_comp _ _).trans ((congrArg SSet.yonedaEquiv.symm h.2).trans
      (SSet.yonedaEquiv.symm_apply_apply _))
  have h₂ : ε ≫ hoPullback.snd _ _ = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have h₃ := congrArg (ε ≫ ·) (hoPullback.condition₁
    ((lift ((B.obj (1 : ℕ)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      ((B.obj (1 : ℕ)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex n)))
    ((lift ((B.obj (1 : ℕ)).objPoint x) ((B.obj (1 : ℕ)).objPoint y)).app (op (zeroIndex n))))
  exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _) h₂).symm.trans
    ((Category.assoc _ _ _).trans (h₃.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ pathSpace.ev _ 1) h₁)))))

/-- The value at an arrow runs from the value at the source to the value at the target. -/
theorem symmMonoidalFun.IsArrowValue.objPoint_ends {Z : (symmMonoidalFun A B).Obj}
    {p : (((A.obj (1 : ℕ)).curry _⦋1⦌).obj (op (zeroIndex n))) _⦋0⦌}
    {x y : (B.obj (1 : ℕ)).Obj} {e : ((B.obj (1 : ℕ)).homSpace x y).Obj}
    (h : symmMonoidalFun.IsArrowValue Z p e) (v : Fin 2) :
    ((B.obj (1 : ℕ)).objPoint (![x, y] v)).app (op (zeroIndex n)) =
      SSet.const ((symmMonoidalFun.evalAt B (op ((consFunctor n).obj (⦋0⦌, zeroIndex n)))
        ((((A.obj (1 : ℕ)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app
          (op (zeroIndex n))).app (op ⦋0⦌) p)).app (op ⦋0⦌) Z) := by
  have h₀ := h.objPoint_eq.trans (pathSpace.pair_ev _ _ _)
  rw [pathSpace.ofHom_ev, pathSpace.ofHom_ev, symmMonoidalFun.const_one_comp_endPath,
    symmMonoidalFun.const_one_comp_endPath] at h₀
  fin_cases v
  · exact (congrArg (· ≫ fst _ _) h₀).trans (lift_fst _ _)
  · exact (congrArg (· ≫ snd _ _) h₀).trans (lift_snd _ _)

/-- The ends of the value at an arrow are determined. -/
theorem symmMonoidalFun.IsArrowValue.ends_eq {Z : (symmMonoidalFun A B).Obj}
    {p : (((A.obj (1 : ℕ)).curry _⦋1⦌).obj (op (zeroIndex n))) _⦋0⦌}
    {x y x' y' : (B.obj (1 : ℕ)).Obj} {e : ((B.obj (1 : ℕ)).homSpace x y).Obj}
    {e' : ((B.obj (1 : ℕ)).homSpace x' y').Obj} (h : symmMonoidalFun.IsArrowValue Z p e)
    (h' : symmMonoidalFun.IsArrowValue Z p e') : x = x' ∧ y = y' := by
  have h₀ := h.objPoint_eq.trans h'.objPoint_eq.symm
  exact ⟨NUpleSimplicialSpace.eq_of_objPoint_eq (congrArg (· ≫ fst _ _) h₀),
    NUpleSimplicialSpace.eq_of_objPoint_eq (congrArg (· ≫ snd _ _) h₀)⟩

/-- The value at an arrow is determined. -/
theorem symmMonoidalFun.IsArrowValue.unique {Z : (symmMonoidalFun A B).Obj}
    {p : (((A.obj (1 : ℕ)).curry _⦋1⦌).obj (op (zeroIndex n))) _⦋0⦌}
    {x y : (B.obj (1 : ℕ)).Obj} {e e' : ((B.obj (1 : ℕ)).homSpace x y).Obj}
    (h : symmMonoidalFun.IsArrowValue Z p e) (h' : symmMonoidalFun.IsArrowValue Z p e') :
    e = e' := by
  refine SSet.yonedaEquiv.symm.injective (hoPullback.hom_ext ?_
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
  · exact (SSet.yonedaEquiv_symm_comp _ _).trans ((congrArg SSet.yonedaEquiv.symm
      (h.1.trans h'.1.symm)).trans (SSet.yonedaEquiv_symm_comp _ _).symm)
  · exact (SSet.yonedaEquiv_symm_comp _ _).trans ((congrArg SSet.yonedaEquiv.symm
      (h.2.trans h'.2.symm)).trans (SSet.yonedaEquiv_symm_comp _ _).symm)

/-- The path of a composite with a natural transformation is the image of the path. -/
theorem symmMonoidalFun.endPath_postcompObj {B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (g : B ⟶ B') (Z : (symmMonoidalFun A B).Obj)
    (p : (((A.obj (1 : ℕ)).curry _⦋1⦌).obj (op (zeroIndex n))) _⦋0⦌) (v : Fin 2) :
    symmMonoidalFun.endPath (symmMonoidalFun.postcompObj g Z) p v =
      symmMonoidalFun.endPath Z p v ≫
        ((curryMap (g.app (1 : ℕ))).app (op ⦋0⦌)).app (op (zeroIndex n)) :=
  (Category.assoc _ _ _).symm

/-- The image of a pair of paths under a product of maps is the pair of their images. -/
theorem pathSpace.pair_map {P X Y X' Y' : SSet.{u}} (p : P ⟶ pathSpace X) (q : P ⟶ pathSpace Y)
    (a : X ⟶ X') (b : Y ⟶ Y') :
    pathSpace.pair p q ≫ (ihom Δ[1]).map (a ⊗ₘ b) =
      pathSpace.pair (p ≫ (ihom Δ[1]).map a) (q ≫ (ihom Δ[1]).map b) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, pathSpace.pair, pathSpace.pair,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_right]
  ext : 1 <;> simp

/-- The map induced on spaces of arrows acts on the paths by the map of the levels `(0, •)`. -/
theorem homSpaceMap_app_comp_path {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y)
    (x y : X.Obj) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (homSpaceMap f x y).app k ≫ hoPullback.path _ _ =
      hoPullback.path _ _ ≫ (ihom Δ[1]).map
        (((curryMap f).app (op ⦋0⦌)).app k ⊗ₘ ((curryMap f).app (op ⦋0⦌)).app k) := by
  dsimp only [homSpaceMap, hoPullbackFunctor.map]
  exact hoPullback.map_path _ _ _ _ _

/-- The value of a composite with a natural transformation is the image of the value. -/
theorem symmMonoidalFun.IsArrowValue.map {B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (g : B ⟶ B') {Z : (symmMonoidalFun A B).Obj}
    {p : (((A.obj (1 : ℕ)).curry _⦋1⦌).obj (op (zeroIndex n))) _⦋0⦌}
    {x y : (B.obj (1 : ℕ)).Obj} {e : ((B.obj (1 : ℕ)).homSpace x y).Obj}
    (h : symmMonoidalFun.IsArrowValue Z p e) :
    symmMonoidalFun.IsArrowValue (symmMonoidalFun.postcompObj g Z) p
      (objMap (homSpaceMap (g.app (1 : ℕ)) x y) e) := by
  constructor
  · exact (congrArg (fun t => t.app (op ⦋0⦌) e) (homSpaceMap_app_comp_fst (g.app (1 : ℕ)) x y
      (op (zeroIndex n)))).trans ((congrArg _ h.1).trans
        (symmMonoidalFun.evalAt_postcompObj B g Z _ p).symm)
  · refine (congrArg (fun t => t.app (op ⦋0⦌) e) (homSpaceMap_app_comp_path (g.app (1 : ℕ)) x y
      (op (zeroIndex n)))).trans ((congrArg (((ihom Δ[1]).map
        (((curryMap (g.app (1 : ℕ))).app (op ⦋0⦌)).app (op (zeroIndex n)) ⊗ₘ
          ((curryMap (g.app (1 : ℕ))).app (op ⦋0⦌)).app (op (zeroIndex n)))).app (op ⦋0⦌))
        h.2).trans ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)))
    refine (pathSpace.pair_map _ _ _ _).trans ?_
    rw [pathSpace.ofHom_map, pathSpace.ofHom_map, symmMonoidalFun.endPath_postcompObj,
      symmMonoidalFun.endPath_postcompObj]

/-- The edges of a natural transformation are constant. -/
theorem coherentNat.edge_ofNatTrans {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{u}} (α : F ⟶ G)
    {d d' : D} (f : d ⟶ d') (x : F.obj d _⦋0⦌) :
    coherentNat.edge (coherentNat.ofNatTrans α) f x =
      SSet.const ((G.map f).app (op ⦋0⦌) ((α.app d).app (op ⦋0⦌) x)) :=
  (congrArg (· ≫ F.map f ≫ α.app d') (lift_fst (SSet.const x) (lift (𝟙 Δ[1]) (SSet.const
    (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌))))).trans
      ((congrArg (SSet.const x ≫ ·) (α.naturality f)).trans (SSet.const_comp _ _))

/-- The value of a natural transformation at an arrow has constant paths. -/
theorem symmMonoidalFun.isArrowValue_ofNatTrans_iff (F : A ⟶ B)
    {p : (((A.obj (1 : ℕ)).curry _⦋1⦌).obj (op (zeroIndex n))) _⦋0⦌}
    {x y : (B.obj (1 : ℕ)).Obj} {e : ((B.obj (1 : ℕ)).homSpace x y).Obj} :
    symmMonoidalFun.IsArrowValue (symmMonoidalFun.ofNatTrans F) p e ↔
      (hoPullback.fst _ _).app (op ⦋0⦌) e = ((F.app (1 : ℕ)).app _).app (op ⦋0⦌) p ∧
        (hoPullback.path _ _).app (op ⦋0⦌) e = (pathSpace.const _).app (op ⦋0⦌)
          (((lift ((B.obj (1 : ℕ)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
            ((B.obj (1 : ℕ)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app
              (op (zeroIndex n))).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) e)) := by
  have hp : ∀ v : Fin 2, pathSpace.ofHom
      (symmMonoidalFun.endPath (symmMonoidalFun.ofNatTrans F) p v) =
      SSet.const ((((B.obj (1 : ℕ)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app
        (op (zeroIndex n))).app (op ⦋0⦌) (((F.app (1 : ℕ)).app _).app (op ⦋0⦌) p)) ≫
          pathSpace.const _ := fun v => by
    refine (congrArg pathSpace.ofHom ((coherentNat.edge_ofNatTrans _ _ _).trans
      (congrArg SSet.const ?_))).trans (pathSpace.const_comp_const _).symm
    rw [symmMonoidalFun.uncurry_map_sectR]
    rfl
  have hv : (symmMonoidalFun.evalAt B _ p).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F) =
      ((F.app (1 : ℕ)).app _).app (op ⦋0⦌) p := coherentNat.evalAt_ofNatTrans _ _ _
  unfold symmMonoidalFun.IsArrowValue
  rw [hv]
  refine and_congr_right fun h => ?_
  rw [h, hp 0, hp 1, pathSpace.pair_const]
  refine iff_of_eq (congrArg _ ((SSet.yonedaEquiv_comp _ _).trans
    (congrArg ((pathSpace.const _).app (op ⦋0⦌)) ((yonedaEquiv_lift _ _).trans ?_))))
  exact Prod.ext (SSet.yonedaEquiv_const _) (SSet.yonedaEquiv_const _)

/-- The point of a homotopy fibre product given by a commuting square has a constant path. -/
theorem hoPullback.path_app_lift {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {a : Δ[0] ⟶ X}
    {b : Δ[0] ⟶ Y} (w : a ≫ f = b ≫ g) :
    (hoPullback.path f g).app (op ⦋0⦌) (SSet.yonedaEquiv (hoPullback.lift w)) =
      (pathSpace.const Z).app (op ⦋0⦌) (f.app (op ⦋0⦌)
        ((hoPullback.fst f g).app (op ⦋0⦌) (SSet.yonedaEquiv (hoPullback.lift w)))) := by
  have h : hoPullback.lift w ≫ hoPullback.path f g =
      (hoPullback.lift w ≫ hoPullback.fst f g) ≫ f ≫ pathSpace.const Z :=
    (Limits.pullback.lift_snd _ _ _).trans
      (congrArg (· ≫ f ≫ pathSpace.const Z) (hoPullback.lift_fst w).symm)
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv h).trans ?_)
  refine (SSet.yonedaEquiv_comp _ _).trans ?_
  exact congrArg ((f ≫ pathSpace.const Z).app (op ⦋0⦌)) (SSet.yonedaEquiv_comp _ _)

/-- Where a natural transformation takes an arrow to a degenerate one, its value is the identity
arrow. -/
theorem symmMonoidalFun.isArrowValue_ofNatTrans_idHom (F : A ⟶ B)
    {p : (((A.obj (1 : ℕ)).curry _⦋1⦌).obj (op (zeroIndex n))) _⦋0⦌} {z : (B.obj (1 : ℕ)).Obj}
    (h : ((F.app (1 : ℕ)).app _).app (op ⦋0⦌) p = arrowVertex ((B.obj (1 : ℕ)).idHom z)) :
    symmMonoidalFun.IsArrowValue (symmMonoidalFun.ofNatTrans F) p ((B.obj (1 : ℕ)).idHom z) :=
  (symmMonoidalFun.isArrowValue_ofNatTrans_iff F).2 ⟨h.symm, hoPullback.path_app_lift _⟩

end HigherCat
