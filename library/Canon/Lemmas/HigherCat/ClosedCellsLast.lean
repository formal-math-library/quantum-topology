/-
The closed cells of dimension `k + 1` as the arrows of those of dimension `k`.
-/
import Canon.Lemmas.HigherCat.ClosedCellsUnitSource
import Canon.Lemmas.HigherCat.EdgeClass
import Canon.Lemmas.HigherCat.HomSpaceProduct
import Canon.Lemmas.HigherCat.LoopToRelNatural

/-!
# The last step of an iterated looping

The iterated loopings of multisimplicial spaces take the first direction first.  This file reads
them from the other end: the closed cells of dimension `k + 1` are the arrows, with both ends in the
source, of the closed cells of dimension `k`, and likewise for the loops at an object, for the maps
between these spaces and for the closed cell on a given cell.

The dimensions `n + (k + 1)` and `n + 1 + k` are equal but not by definition, so the statements take
two copies of the data and compare them by heterogeneous equalities.

## Main results

* `HigherCat.NUpleSimplicialSpace.LastStep.relLooping_succ_eq_relHom`,
  `HigherCat.NUpleSimplicialSpace.LastStep.relLoopingMap_succ_heq`: the closed cells and their maps.
* `HigherCat.NUpleSimplicialSpace.LastStep.iteratedLooping_succ_eq_homSpace`,
  `HigherCat.NUpleSimplicialSpace.LastStep.loopToRel_succ_heq`: the loops, and the loops as closed
  cells.
* `HigherCat.NUpleSimplicialSpace.LastStep.ofParallel_succ_heq`: the closed cell on a cell.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat.NUpleSimplicialSpace

namespace LastStep

section Congr

variable {m m' : ℕ} (hm : m = m') {U X V Y : NUpleSimplicialSpace.{w} (m + 1)}
  {U' X' V' Y' : NUpleSimplicialSpace.{w} (m' + 1)}

include hm in
/-- Equal spaces have equal spaces of arrows. -/
theorem curry_heq (hU : U ≍ U') : U.curry _⦋1⦌ ≍ U'.curry _⦋1⦌ := by
  subst hm hU
  rfl

include hm in
/-- Equal maps have equal maps of arrows. -/
theorem curryMap_heq (hU : U ≍ U') (hV : V ≍ V') {a : U ⟶ V} {a' : U' ⟶ V'} (ha : a ≍ a') :
    (curryMap a).app (op ⦋1⦌) ≍ (curryMap a').app (op ⦋1⦌) := by
  subst hm hU hV ha
  rfl

include hm in
/-- Equal maps have equal spaces of arrows with both ends in the source. -/
theorem relHom_heq (hU : U ≍ U') (hX : X ≍ X') {u : U ⟶ X} {u' : U' ⟶ X'} (hu : u ≍ u') :
    relHom u ≍ relHom u' := by
  subst hm hU hX hu
  rfl

include hm in
/-- Equal maps have equal maps of arrows of the source. -/
theorem relUnit_heq (hU : U ≍ U') (hX : X ≍ X') {u : U ⟶ X} {u' : U' ⟶ X'} (hu : u ≍ u') :
    relUnit u ≍ relUnit u' := by
  subst hm hU hX hu
  rfl

include hm in
/-- Equal squares induce equal maps. -/
theorem relHomMap_heq (hU : U ≍ U') (hX : X ≍ X') (hV : V ≍ V') (hY : Y ≍ Y') {u : U ⟶ X}
    {u' : U' ⟶ X'} (hu : u ≍ u') {v : V ⟶ Y} {v' : V' ⟶ Y'} (hv : v ≍ v') {a : U ⟶ V}
    {a' : U' ⟶ V'} (ha : a ≍ a') {b : X ⟶ Y} {b' : X' ⟶ Y'} (hb : b ≍ b') (h : u ≫ b = a ≫ v)
    (h' : u' ≫ b' = a' ≫ v') : relHomMap a b h ≍ relHomMap a' b' h' := by
  subst hm hU hX hV hY hu hv ha hb
  rfl

include hm in
/-- Equal objects have equal spaces of arrows. -/
theorem homSpace_heq (hX : X ≍ X') {x : X.Obj} {x' : X'.Obj} (hx : x ≍ x') :
    X.homSpace x x ≍ X'.homSpace x' x' := by
  subst hm hX hx
  rfl

include hm in
/-- Equal objects have equal identity arrows. -/
theorem idHom_heq (hX : X ≍ X') {x : X.Obj} {x' : X'.Obj} (hx : x ≍ x') :
    X.idHom x ≍ X'.idHom x' := by
  subst hm hX hx
  rfl

include hm in
/-- Equal objects have equal identity arrows in the space of all arrows. -/
theorem idArrow_heq (hX : X ≍ X') {x : X.Obj} {x' : X'.Obj} (hx : x ≍ x') :
    X.idArrow x ≍ X'.idArrow x' := by
  subst hm hX hx
  rfl

include hm in
/-- Equal maps induce equal maps of arrows. -/
theorem homSpaceMapOfEq_heq (hX : X ≍ X') (hY : Y ≍ Y') {f : X ⟶ Y} {f' : X' ⟶ Y'} (hf : f ≍ f')
    {x : X.Obj} {x' : X'.Obj} (hx : x ≍ x') {y : Y.Obj} {y' : Y'.Obj} (hy : y ≍ y')
    (h : objMap f x = y) (h' : objMap f' x' = y') :
    homSpaceMapOfEq f h h ≍ homSpaceMapOfEq f' h' h' := by
  subst hm hX hY hf hx hy
  rfl

include hm in
/-- Equal maps give equal comparisons with arrows with both ends in the source. -/
theorem homSpaceToRelHom_heq (hU : U ≍ U') (hX : X ≍ X') {u : U ⟶ X} {u' : U' ⟶ X'} (hu : u ≍ u')
    {e : U.Obj} {e' : U'.Obj} (he : e ≍ e') :
    homSpaceToRelHom u e e ≍ homSpaceToRelHom u' e' e' := by
  subst hm hU hX hu he
  rfl

include hm in
/-- Equal maps have equal values at equal objects. -/
theorem objMap_heq (hU : U ≍ U') (hX : X ≍ X') {u : U ⟶ X} {u' : U' ⟶ X'} (hu : u ≍ u')
    {e : U.Obj} {e' : U'.Obj} (he : e ≍ e') : objMap u e ≍ objMap u' e' := by
  subst hm hU hX hu he
  rfl

/-- Equal maps have equal values at equal objects. -/
theorem objMap_heq' {m m' : ℕ} (hm : m = m') {U X : NUpleSimplicialSpace.{w} m}
    {U' X' : NUpleSimplicialSpace.{w} m'} (hU : U ≍ U') (hX : X ≍ X') {u : U ⟶ X} {u' : U' ⟶ X'}
    (hu : u ≍ u') {e : U.Obj} {e' : U'.Obj} (he : e ≍ e') : objMap u e ≍ objMap u' e' := by
  subst hm hU hX hu he
  rfl

end Congr

/-- Composites of equal maps are equal. -/
theorem comp_heq {n : ℕ} {A B C A' B' C' : NUpleSimplicialSpace.{w} n} (hA : A = A') (hB : B = B')
    (hC : C = C') {f : A ⟶ B} {f' : A' ⟶ B'} (hf : f ≍ f') {g : B ⟶ C} {g' : B' ⟶ C'}
    (hg : g ≍ g') : f ≫ g ≍ f' ≫ g' := by
  subst hA hB hC hf hg
  rfl

/-- The closed cells of dimension `k + 1` are the arrows of those of dimension `k` with both ends in
the source. -/
theorem relLooping_succ_eq_relHom : ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{w} (n + (k + 1))}
    {U' X' : NUpleSimplicialSpace.{w} (n + 1 + k)} (_ : U ≍ U') (_ : X ≍ X') {u : U ⟶ X}
    {u' : U' ⟶ X'} (_ : u ≍ u'),
    relLooping (k + 1) u = relHom (relLooping.ofSource k u')
  | 0, _, _, _, _, _, hU, hX, _, _, hu => by
    cases hU
    cases hX
    cases hu
    rfl
  | k + 1, n, _, _, _, _, hU, hX, _, _, hu =>
    have hm : n + (k + 1) = n + 1 + k := by omega
    relLooping_succ_eq_relHom k (curry_heq hm hU) (relHom_heq hm hU hX hu)
      (relUnit_heq hm hU hX hu)

/-- The map induced on closed cells of dimension `k + 1` is induced from that on those of
dimension `k`. -/
theorem relLoopingMap_succ_heq : ∀ (k : ℕ) {n : ℕ}
    {U X V Y : NUpleSimplicialSpace.{w} (n + (k + 1))}
    {U' X' V' Y' : NUpleSimplicialSpace.{w} (n + 1 + k)} (_ : U ≍ U') (_ : X ≍ X') (_ : V ≍ V')
    (_ : Y ≍ Y') {u : U ⟶ X} {u' : U' ⟶ X'} (_ : u ≍ u') {v : V ⟶ Y} {v' : V' ⟶ Y'} (_ : v ≍ v')
    {a : U ⟶ V} {a' : U' ⟶ V'} (_ : a ≍ a') {b : X ⟶ Y} {b' : X' ⟶ Y'} (_ : b ≍ b')
    (h : u ≫ b = a ≫ v) (h' : u' ≫ b' = a' ≫ v'),
    relLoopingMap (k + 1) a b h ≍ relHomMap (onesCellsMap k a') (relLoopingMap k a' b' h')
      (relLooping.ofSource_comp_relLoopingMap k a' b' h')
  | 0, _, _, _, _, _, _, _, _, _, hU, hX, hV, hY, _, _, hu, _, _, hv, _, _, ha, _, _, hb, _, _ => by
    cases hU
    cases hX
    cases hV
    cases hY
    cases hu
    cases hv
    cases ha
    cases hb
    rfl
  | k + 1, n, _, _, _, _, _, _, _, _, hU, hX, hV, hY, _, _, hu, _, _, hv, _, _, ha, _, _, hb, h,
      h' =>
    have hm : n + (k + 1) = n + 1 + k := by omega
    relLoopingMap_succ_heq k (curry_heq hm hU) (relHom_heq hm hU hX hu) (curry_heq hm hV)
      (relHom_heq hm hV hY hv) (relUnit_heq hm hU hX hu) (relUnit_heq hm hV hY hv)
      (curryMap_heq hm hU hV ha) (relHomMap_heq hm hU hX hV hY hu hv ha hb h h')
      (relUnit_comp_relHomMap _ _ h) (relUnit_comp_relHomMap _ _ h')

/-- The `(k + 1)`-fold loopings are the arrows of the `k`-fold ones. -/
theorem iteratedLooping_succ_eq_homSpace : ∀ (k : ℕ) {n : ℕ}
    {X : NUpleSimplicialSpace.{w} (n + (k + 1))} {X' : NUpleSimplicialSpace.{w} (n + 1 + k)}
    (_ : X ≍ X') {x : X.Obj} {x' : X'.Obj} (_ : x ≍ x'),
    iteratedLooping (k + 1) X x = (iteratedLooping k X' x').homSpace (iteratedLooping.base k X' x')
      (iteratedLooping.base k X' x')
  | 0, _, _, _, hX, _, _, hx => by
    cases hX
    cases hx
    rfl
  | k + 1, n, _, _, hX, _, _, hx =>
    have hm : n + (k + 1) = n + 1 + k := by omega
    iteratedLooping_succ_eq_homSpace k (homSpace_heq hm hX hx) (idHom_heq hm hX hx)

/-- The map induced on `(k + 1)`-fold loopings is that of the arrows of the `k`-fold ones. -/
theorem iteratedLoopingMap_succ_heq : ∀ (k : ℕ) {n : ℕ}
    {X Y : NUpleSimplicialSpace.{w} (n + (k + 1))} {X' Y' : NUpleSimplicialSpace.{w} (n + 1 + k)}
    (_ : X ≍ X') (_ : Y ≍ Y') {f : X ⟶ Y} {f' : X' ⟶ Y'} (_ : f ≍ f') {x : X.Obj} {x' : X'.Obj}
    (_ : x ≍ x') {y : Y.Obj} {y' : Y'.Obj} (_ : y ≍ y') (h : objMap f x = y)
    (h' : objMap f' x' = y'),
    iteratedLoopingMap (k + 1) f h ≍ homSpaceMapOfEq (iteratedLoopingMap k f' h')
      (objMap_iteratedLoopingMap_base k f' h') (objMap_iteratedLoopingMap_base k f' h')
  | 0, _, _, _, _, _, hX, hY, _, _, hf, _, _, hx, _, _, hy, _, _ => by
    cases hX
    cases hY
    cases hf
    cases hx
    cases hy
    rfl
  | k + 1, n, _, _, _, _, hX, hY, _, _, hf, _, _, hx, _, _, hy, h, h' =>
    have hm : n + (k + 1) = n + 1 + k := by omega
    iteratedLoopingMap_succ_heq k (homSpace_heq hm hX hx) (homSpace_heq hm hY hy)
      (homSpaceMapOfEq_heq hm hX hY hf hx hy h h') (idHom_heq hm hX hx) (idHom_heq hm hY hy)
      (objMap_homSpaceMapOfEq_idHom _ h) (objMap_homSpaceMapOfEq_idHom _ h')

/-- The `(k + 1)`-fold loops as closed cells are the arrows of the `k`-fold loops as closed cells,
with both ends in the source. -/
theorem loopToRel_succ_heq : ∀ (k : ℕ) {n : ℕ}
    {U X : NUpleSimplicialSpace.{w} (n + (k + 1))} {U' X' : NUpleSimplicialSpace.{w} (n + 1 + k)}
    (_ : U ≍ U') (_ : X ≍ X') {u : U ⟶ X} {u' : U' ⟶ X'} (_ : u ≍ u') {e : U.Obj} {e' : U'.Obj}
    (_ : e ≍ e'),
    loopToRel (k + 1) u e ≍
      homSpaceMapOfEq (loopToRel k u' e') (objMap_loopToRel_base k u' e')
          (objMap_loopToRel_base k u' e') ≫
        homSpaceToRelHom (relLooping.ofSource k u') (degenerateCell k U' e')
          (degenerateCell k U' e')
  | 0, _, _, _, _, _, hU, hX, _, _, hu, _, _, he => by
    cases hU
    cases hX
    cases hu
    cases he
    exact heq_of_eq ((Category.comp_id _).trans ((congrArg (· ≫ _) (homSpaceMap_id _ _ _)).trans
      (Category.id_comp _)).symm)
  | k + 1, n, U, X, U', X', hU, hX, u, u', hu, e, e', he => by
    have hm : n + (k + 1) = n + 1 + k := by omega
    have h₁ := objMap_homSpaceToRelHom_idHom u e
    have h₁' := objMap_homSpaceToRelHom_idHom u' e'
    have hx := objMap_heq hm hU hX hu he
    have hR := relHom_heq hm hU hX hu
    have hU₁ := curry_heq hm hU
    have hi := idArrow_heq hm hU he
    have hy := objMap_heq' hm hU₁ hR (relUnit_heq hm hU hX hu) hi
    refine (comp_heq (iteratedLooping_succ_eq_homSpace k (homSpace_heq hm hX hx)
        (idHom_heq hm hX hx)) (iteratedLooping_succ_eq_homSpace k hR hy)
      (relLooping_succ_eq_relHom k hU₁ hR (relUnit_heq hm hU hX hu))
      (iteratedLoopingMap_succ_heq k (homSpace_heq hm hX hx) hR
        (homSpaceToRelHom_heq hm hU hX hu he) (idHom_heq hm hX hx) hy h₁ h₁')
      (loopToRel_succ_heq k hU₁ hR (relUnit_heq hm hU hX hu) hi)).trans (heq_of_eq ?_)
    rw [← Category.assoc]
    exact congrArg (· ≫ _) (homSpaceMapOfEq_comp _ _ _ _ _ _ _ _).symm

/-- The multi-index `(1, …, 1, K)` with `k + 1` entries `1` is that of `(1, K)` with `k`. -/
theorem loopIndex_succ_heq : ∀ (k : ℕ) {n : ℕ} (K : Fin n → SimplexCategory),
    loopIndex (k + 1) K ≍ loopIndex k ((consFunctor n).obj (⦋1⦌, K))
  | 0, _, _ => HEq.rfl
  | k + 1, n, K => by
    have key : ∀ {m m' : ℕ} (_ : m = m') {L : Fin m → SimplexCategory}
        {L' : Fin m' → SimplexCategory}, L ≍ L' →
          (consFunctor m).obj (⦋1⦌, L) ≍ (consFunctor m').obj (⦋1⦌, L') := by
      intro m m' hm L L' hL
      subst hm hL
      rfl
    exact key (show n + (k + 1) = n + 1 + k by omega) (loopIndex_succ_heq k K)

/-- An arrow with the ends of an arrow of the source and constant paths, as an arrow with both ends
in the source. -/
noncomputable def sourceArrow {m : ℕ} {U X : NUpleSimplicialSpace.{w} (m + 1)} (u : U ⟶ X)
    (L : Fin m → SimplexCategory) (p : ((X.curry _⦋1⦌).obj (op L)) _⦋0⦌)
    (e : ((U.curry _⦋1⦌).obj (op L)) _⦋0⦌)
    (h : (X.ends.app (op L)).app (op ⦋0⦌) p =
      (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app (op L)).app (op ⦋0⦌)
        ((U.ends.app (op L)).app (op ⦋0⦌) e)) :
    ((relHom u).obj (op L)) _⦋0⦌ :=
  hoPullback.vertex p ((U.ends.app (op L)).app (op ⦋0⦌) e) h

/-- Such arrows on equal data are equal. -/
theorem sourceArrow_heq {m m' : ℕ} (hm : m = m') {U X : NUpleSimplicialSpace.{w} (m + 1)}
    {U' X' : NUpleSimplicialSpace.{w} (m' + 1)} (hU : U ≍ U') (hX : X ≍ X') {u : U ⟶ X}
    {u' : U' ⟶ X'} (hu : u ≍ u') {L : Fin m → SimplexCategory} {L' : Fin m' → SimplexCategory}
    (hL : L ≍ L') {p : ((X.curry _⦋1⦌).obj (op L)) _⦋0⦌} {p' : ((X'.curry _⦋1⦌).obj (op L')) _⦋0⦌}
    (hp : p ≍ p') {e : ((U.curry _⦋1⦌).obj (op L)) _⦋0⦌} {e' : ((U'.curry _⦋1⦌).obj (op L')) _⦋0⦌}
    (he : e ≍ e') (h h') : sourceArrow u L p e h ≍ sourceArrow u' L' p' e' h' := by
  subst hm hU hX hu hL hp he
  rfl

/-- The closed cell of dimension `k + 1` on a cell is that of dimension `k` on it, as an arrow, with
the ends of the cell of the source. -/
theorem ofParallel_succ_heq : ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{w} (n + (k + 1))}
    {U' X' : NUpleSimplicialSpace.{w} (n + 1 + k)} (_ : U ≍ U') (_ : X ≍ X') {u : U ⟶ X}
    {u' : U' ⟶ X'} (_ : u ≍ u') (K : Fin n → SimplexCategory)
    {p : (X.obj (op (loopIndex (k + 1) K))) _⦋0⦌}
    {p' : (X'.obj (op (loopIndex k ((consFunctor n).obj (⦋1⦌, K))))) _⦋0⦌} (_ : p ≍ p')
    {e : (U.obj (op (loopIndex (k + 1) K))) _⦋0⦌}
    {e' : (U'.obj (op (loopIndex k ((consFunctor n).obj (⦋1⦌, K))))) _⦋0⦌} (_ : e ≍ e')
    (h : HaveSameFaces (k + 1) X K p ((u.app (op (loopIndex (k + 1) K))).app (op ⦋0⦌) e))
    (h₁ : HaveSameFaces k X' ((consFunctor n).obj (⦋1⦌, K)) p' ((u'.app (op _)).app (op ⦋0⦌) e'))
    (h₂ : ((relLooping k u').ends.app (op K)).app (op ⦋0⦌)
        (relLooping.ofParallel k u' ((consFunctor n).obj (⦋1⦌, K)) p' e' h₁) =
      (((curryMap (relLooping.ofSource k u')).app (op ⦋0⦌) ⊗ₘ
          (curryMap (relLooping.ofSource k u')).app (op ⦋0⦌)).app (op K)).app (op ⦋0⦌)
        (((onesCells k U').ends.app (op K)).app (op ⦋0⦌)
          ((onesCells.ofCell k U' ((consFunctor n).obj (⦋1⦌, K))).app (op ⦋0⦌) e'))),
    relLooping.ofParallel (k + 1) u K p e h ≍
      sourceArrow (relLooping.ofSource k u') K
        (relLooping.ofParallel k u' ((consFunctor n).obj (⦋1⦌, K)) p' e' h₁)
        ((onesCells.ofCell k U' ((consFunctor n).obj (⦋1⦌, K))).app (op ⦋0⦌) e') h₂
  | 0, _, _, _, _, _, hU, hX, _, _, hu, _, _, _, hp, _, _, he, _, _, _ => by
    cases hU
    cases hX
    cases hu
    cases hp
    cases he
    rfl
  | k + 1, n, U, X, U', X', hU, hX, u, u', hu, K, p, p', hp, e, e', he, h, h₁, h₂ => by
    have hm : n + (k + 1) = n + 1 + k := by omega
    exact ofParallel_succ_heq k (curry_heq hm hU) (relHom_heq hm hU hX hu)
      (relUnit_heq hm hU hX hu) K (sourceArrow_heq hm hU hX hu (loopIndex_succ_heq k K) hp he
        (h.ends_app_eq_tensorHom u) (h₁.ends_app_eq_tensorHom u')) he (h.relHom u) (h₁.relHom u') h₂

end LastStep

end HigherCat.NUpleSimplicialSpace
