/-
Cells of a multi-simplicial space that are closed relative to a map, and the closed cells of a
functor out of Segal's category.
-/
import Canon.Lemmas.HigherCat.LoopingCell
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.Suspension

/-!
# Closed cells

For a map `u : U ⟶ X` of (n+1)-uple simplicial spaces, the arrows of `X` with both ends in `U`
form an n-uple simplicial space `relHom u`: level by level the homotopy fibre product of the
source and target map `X_{1, •} ⟶ X_{0, •} × X_{0, •}` with the map
`U_{0, •} × U_{0, •} ⟶ X_{0, •} × X_{0, •}`. The arrows of `U` map to it, and the construction
can be repeated on that map: after `k` steps one has the `k`-dimensional cells of `X` all of
whose faces lie in `U`, compatibly. No base point is chosen, so the construction is functorial
for all commuting squares, and it preserves levelwise weak homotopy equivalences of spaces
with Kan levels. When `U` is a point this is the iterated looping of `X` at an object, and in
general the iterated looping at an object that comes from `U` maps to it.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat

namespace NUpleSimplicialSpace

variable {n : ℕ}

section RelHom

variable {U X U' X' U'' X'' : NUpleSimplicialSpace.{u} (n + 1)}

/-- The source and target map of an (n+1)-uple simplicial space `X`: the map from the arrows
`X_{1, •}` to the pairs of objects `X_{0, •} × X_{0, •}`. -/
noncomputable def ends (X : NUpleSimplicialSpace.{u} (n + 1)) :
    X.curry _⦋1⦌ ⟶ X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌ :=
  lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)

/-- A map of (n+1)-uple simplicial spaces commutes with the source and target maps. -/
theorem ends_comp_tensorHom (f : U ⟶ X) :
    U.ends ≫ ((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)) =
      (curryMap f).app (op ⦋1⦌) ≫ X.ends := by
  unfold ends
  ext : 1 <;> simp

/-- The arrows of `X` with both ends in `U`, for a map `u : U ⟶ X` of (n+1)-uple simplicial
spaces: the n-uple simplicial space whose level `k` is the homotopy fibre product of the
source and target map `X_{1, k} ⟶ X_{0, k} × X_{0, k}` and the map
`U_{0, k} × U_{0, k} ⟶ X_{0, k} × X_{0, k}` given by `u`. A point of it is an arrow of `X`,
two objects of `U`, and paths from the source and the target of the arrow to their images. -/
noncomputable def relHom (u : U ⟶ X) : NUpleSimplicialSpace.{u} n :=
  hoPullbackFunctor X.ends ((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌))

/-- The arrows of `U`, as arrows of `X` with both ends in `U`: an arrow of `U` goes to its
image under `u`, with its own source and target and constant paths. -/
noncomputable def relUnit (u : U ⟶ X) : U.curry _⦋1⦌ ⟶ relHom u :=
  hoPullbackFunctor.lift (a := (curryMap u).app (op ⦋1⦌)) (b := U.ends)
    (ends_comp_tensorHom u).symm

/-- The map induced on arrows with ends in the source by a commuting square
`u ≫ b = a ≫ u'` of maps of (n+1)-uple simplicial spaces. -/
noncomputable def relHomMap {u : U ⟶ X} {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X')
    (h : u ≫ b = a ≫ u') : relHom u ⟶ relHom u' :=
  hoPullbackFunctor.map ((curryMap b).app (op ⦋1⦌))
    ((curryMap a).app (op ⦋0⦌) ⊗ₘ (curryMap a).app (op ⦋0⦌))
    ((curryMap b).app (op ⦋0⦌) ⊗ₘ (curryMap b).app (op ⦋0⦌))
    (ends_comp_tensorHom b)
    (by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ← NatTrans.comp_app,
        ← NatTrans.comp_app, ← curryMap_comp, ← curryMap_comp, h])

/-- The induced map depends only on the two maps of the square. -/
theorem relHomMap_congr {u : U ⟶ X} {u' : U' ⟶ X'} {a a' : U ⟶ U'} {b b' : X ⟶ X'}
    (h : u ≫ b = a ≫ u') (ha : a = a') (hb : b = b') :
    relHomMap a b h = relHomMap a' b' (by rw [← ha, ← hb, h]) := by
  subst ha hb
  rfl

/-- The identity square induces the identity map. -/
theorem relHomMap_id (u : U ⟶ X) :
    relHomMap (𝟙 U) (𝟙 X) (by rw [Category.comp_id, Category.id_comp]) = 𝟙 (relHom u) := by
  ext k : 2
  dsimp only [relHomMap, hoPullbackFunctor.map]
  have h := hoPullback.map_id (f := (X.ends).app k)
    (g := ((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app k)
  refine Eq.trans ?_ h
  congr 1

/-- The maps induced by composable squares compose. -/
theorem relHomMap_comp {u : U ⟶ X} {u' : U' ⟶ X'} {u'' : U'' ⟶ X''} (a : U ⟶ U') (b : X ⟶ X')
    (h : u ≫ b = a ≫ u') (a' : U' ⟶ U'') (b' : X' ⟶ X'') (h' : u' ≫ b' = a' ≫ u'') :
    relHomMap (a ≫ a') (b ≫ b')
        (by rw [← Category.assoc, h, Category.assoc, h', Category.assoc]) =
      relHomMap a b h ≫ relHomMap a' b' h' := by
  refine Eq.trans ?_ (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm
  apply hoPullbackFunctor.map_congr
  · rw [curryMap_comp]; rfl
  · rw [curryMap_comp]
    ext : 1 <;> simp
  · rw [curryMap_comp]
    ext : 1 <;> simp

/-- The arrows of the source go to the arrows of the source under the map induced by a
commuting square. -/
theorem relUnit_comp_relHomMap {u : U ⟶ X} {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X')
    (h : u ≫ b = a ≫ u') :
    relUnit u ≫ relHomMap a b h = (curryMap a).app (op ⦋1⦌) ≫ relUnit u' := by
  ext k : 2
  rw [NatTrans.comp_app, NatTrans.comp_app]
  dsimp only [relUnit, relHomMap, hoPullbackFunctor.map, hoPullbackFunctor.lift]
  erw [hoPullback.lift_map, hoPullback.comp_lift]
  apply hoPullback.lift_congr
  · rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← NatTrans.comp_app, ← NatTrans.comp_app,
      ← curryMap_comp, ← curryMap_comp, h]
  · exact congrArg (fun t => t.app k) (ends_comp_tensorHom a)

/-- The levels of the arrows with ends in the source are Kan complexes when the levels of the
source and of the target are. -/
theorem kanComplex_relHom_obj (u : U ⟶ X) (kU : ∀ M, SSet.KanComplex (U.obj M))
    (kX : ∀ M, SSet.KanComplex (X.obj M)) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((relHom u).obj K) := by
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj K) := kX _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kX _
  have : SSet.KanComplex ((U.curry _⦋0⦌).obj K) := kU _
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K)
  have : SSet.KanComplex ((U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((U.curry _⦋0⦌).obj K) ((U.curry _⦋0⦌).obj K)
  exact kanComplex_hoPullback _ _

/-- A commuting square of levelwise weak homotopy equivalences of (n+1)-uple simplicial spaces
with Kan levels induces a levelwise weak homotopy equivalence of the arrows with ends in the
source. -/
theorem isWeakEquivalence_relHomMap_app {u : U ⟶ X} {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X')
    (h : u ≫ b = a ≫ u') (kU : ∀ M, SSet.KanComplex (U.obj M))
    (kX : ∀ M, SSet.KanComplex (X.obj M)) (kU' : ∀ M, SSet.KanComplex (U'.obj M))
    (kX' : ∀ M, SSet.KanComplex (X'.obj M)) (ha : ∀ M, IsWeakEquivalence (a.app M))
    (hb : ∀ M, IsWeakEquivalence (b.app M)) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((relHomMap a b h).app K) := by
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj K) := kX _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kX _
  have : SSet.KanComplex ((U.curry _⦋0⦌).obj K) := kU _
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K)
  have : SSet.KanComplex ((U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((U.curry _⦋0⦌).obj K) ((U.curry _⦋0⦌).obj K)
  have : SSet.KanComplex ((X'.curry _⦋1⦌).obj K) := kX' _
  have : SSet.KanComplex ((X'.curry _⦋0⦌).obj K) := kX' _
  have : SSet.KanComplex ((U'.curry _⦋0⦌).obj K) := kU' _
  have : SSet.KanComplex ((X'.curry _⦋0⦌ ⊗ X'.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((X'.curry _⦋0⦌).obj K) ((X'.curry _⦋0⦌).obj K)
  have : SSet.KanComplex ((U'.curry _⦋0⦌ ⊗ U'.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((U'.curry _⦋0⦌).obj K) ((U'.curry _⦋0⦌).obj K)
  have h₁ : IsWeakEquivalence (((curryMap b).app (op ⦋1⦌)).app K) :=
    hb (op ((consFunctor n).obj (⦋1⦌, K.unop)))
  have hb₀ : IsWeakEquivalence (((curryMap b).app (op ⦋0⦌)).app K) :=
    hb (op ((consFunctor n).obj (⦋0⦌, K.unop)))
  have ha₀ : IsWeakEquivalence (((curryMap a).app (op ⦋0⦌)).app K) :=
    ha (op ((consFunctor n).obj (⦋0⦌, K.unop)))
  have h₂ : IsWeakEquivalence
      (((curryMap b).app (op ⦋0⦌) ⊗ₘ (curryMap b).app (op ⦋0⦌)).app K) :=
    isWeakEquivalence_tensorHom_of_kanComplex hb₀ hb₀
  have h₃ : IsWeakEquivalence
      (((curryMap a).app (op ⦋0⦌) ⊗ₘ (curryMap a).app (op ⦋0⦌)).app K) :=
    isWeakEquivalence_tensorHom_of_kanComplex ha₀ ha₀
  dsimp only [relHomMap, hoPullbackFunctor.map]
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence h₁ h₃ h₂ _ _

end RelHom

/-! ### Iteration -/

/-- One step of the iteration, as a functor on maps: a map `u : U ⟶ X` of (n+1)-uple
simplicial spaces goes to the map from the arrows of `U` to the arrows of `X` with both ends
in `U`, and a commuting square of maps to the induced square. -/
noncomputable def relStep (n : ℕ) :
    Arrow (NUpleSimplicialSpace.{u} (n + 1)) ⥤ Arrow (NUpleSimplicialSpace.{u} n) where
  obj u := Arrow.mk (relUnit u.hom)
  map φ := Arrow.homMk ((curryMap φ.left).app (op ⦋1⦌)) (relHomMap φ.left φ.right φ.w.symm)
    (relUnit_comp_relHomMap φ.left φ.right φ.w.symm).symm
  map_id u := by
    ext : 1
    · exact (congrArg (fun t => t.app (op ⦋1⦌)) (curryMap_id u.left)).trans rfl
    · exact relHomMap_id u.hom
  map_comp φ ψ := by
    ext : 1
    · exact (congrArg (fun t => t.app (op ⦋1⦌)) (curryMap_comp φ.left ψ.left)).trans rfl
    · exact relHomMap_comp φ.left φ.right φ.w.symm ψ.left ψ.right ψ.w.symm

/-- The closed cells of dimension `k`, as a functor on maps of (n+k)-uple simplicial spaces
and their commuting squares: for `k = 0` the target of the map; for `k + 1`, one step
followed by the closed cells of dimension `k`. -/
noncomputable def relLoopingFunctor (k : ℕ) {n : ℕ} :
    Arrow (NUpleSimplicialSpace.{u} (n + k)) ⥤ NUpleSimplicialSpace.{u} n :=
  k.rec (motive := fun k => ∀ n, Arrow (NUpleSimplicialSpace.{u} (n + k)) ⥤ NUpleSimplicialSpace n)
    (fun _ => Arrow.rightFunc) (fun k F n => relStep (n + k) ⋙ F n) n

/-- The cells of dimension `k` of `X` that are closed relative to a map `u : U ⟶ X` of
(n+k)-uple simplicial spaces, as an n-uple simplicial space: for `k = 0` it is `X`; for
`k + 1` one first takes the arrows of `X` with both ends in `U`, to which the arrows of `U`
map, and then the cells of dimension `k` of these that are closed relative to that map. A
point of it is a cell of `X` of multi-index `(1, …, 1, K)` with cells of `U` on all its
faces in the first `k` directions and paths from the faces to their images, compatible on
the faces of faces. -/
noncomputable def relLooping (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)}
    (u : U ⟶ X) : NUpleSimplicialSpace.{u} n :=
  (relLoopingFunctor k).obj (Arrow.mk u)

/-- The map induced on closed cells of dimension `k` by a commuting square `u ≫ b = a ≫ u'`
of maps of (n+k)-uple simplicial spaces. -/
noncomputable def relLoopingMap (k : ℕ) {n : ℕ} {U X U' X' : NUpleSimplicialSpace.{u} (n + k)}
    {u : U ⟶ X} {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u') :
    relLooping k u ⟶ relLooping k u' :=
  (relLoopingFunctor k).map (Arrow.homMk a b h.symm)

/-- The induced map on closed cells depends only on the two maps of the square. -/
theorem relLoopingMap_congr (k : ℕ) {U X U' X' : NUpleSimplicialSpace.{u} (n + k)}
    {u : U ⟶ X} {u' : U' ⟶ X'} {a a' : U ⟶ U'} {b b' : X ⟶ X'} (h : u ≫ b = a ≫ u')
    (ha : a = a') (hb : b = b') :
    relLoopingMap k a b h = relLoopingMap k a' b' (by rw [← ha, ← hb, h]) := by
  subst ha hb
  rfl

/-- The identity square induces the identity map on closed cells. -/
theorem relLoopingMap_id (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X)
    (h : u ≫ 𝟙 X = 𝟙 U ≫ u) : relLoopingMap k (𝟙 U) (𝟙 X) h = 𝟙 (relLooping k u) :=
  (relLoopingFunctor k).map_id (Arrow.mk u)

/-- The maps induced on closed cells by composable squares compose. -/
theorem relLoopingMap_comp (k : ℕ) {n : ℕ}
    {U X U' X' U'' X'' : NUpleSimplicialSpace.{u} (n + k)} {u : U ⟶ X} {u' : U' ⟶ X'}
    {u'' : U'' ⟶ X''} (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u') (a' : U' ⟶ U'')
    (b' : X' ⟶ X'') (h' : u' ≫ b' = a' ≫ u'') (h'' : u ≫ b ≫ b' = (a ≫ a') ≫ u'') :
    relLoopingMap k (a ≫ a') (b ≫ b') h'' = relLoopingMap k a b h ≫ relLoopingMap k a' b' h' :=
  (relLoopingFunctor k).map_comp (Arrow.homMk (f := Arrow.mk u) (g := Arrow.mk u') a b h.symm)
    (Arrow.homMk (f := Arrow.mk u') (g := Arrow.mk u'') a' b' h'.symm)

/-- The cell under a closed cell: the map from the level `K` of the closed cells of dimension
`k` to the level `(1, …, 1, K)` of `X`, with `k` entries `1`, that forgets the cells of `U`
and the paths. -/
noncomputable def relLooping.toCell :
    (k : ℕ) → {n : ℕ} → {U X : NUpleSimplicialSpace.{u} (n + k)} → (u : U ⟶ X) →
      (K : Fin n → SimplexCategory) →
      ((relLooping k u).obj (op K) ⟶ X.obj (op (loopIndex k K)))
  | 0, _, _, _, _, _ => 𝟙 _
  | k + 1, _, _, _, u, K => relLooping.toCell k (relUnit u) K ≫ hoPullback.fst _ _

/-- With no entries after them, the multi-index of `k` entries `1` is constant. -/
theorem loopIndex_zeroIndex :
    ∀ k : ℕ, loopIndex k (zeroIndex 0) = fun _ => ⦋1⦌
  | 0 => funext fun i => i.elim0
  | k + 1 => funext fun i => by
      induction i using Fin.cases with
      | zero => rfl
      | succ j => exact congrFun (loopIndex_zeroIndex k) j

/-- The levels of the closed cells are Kan complexes when the levels of the source and of the
target are. -/
theorem kanComplex_relLooping_obj :
    ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X),
      (∀ M, SSet.KanComplex (U.obj M)) → (∀ M, SSet.KanComplex (X.obj M)) →
      ∀ K : (Fin n → SimplexCategory)ᵒᵖ, SSet.KanComplex ((relLooping k u).obj K)
  | 0, _, _, _, _, _, kX, K => kX K
  | k + 1, _, _, _, u, kU, kX, K =>
      kanComplex_relLooping_obj k (relUnit u) (fun _ => kU _)
        (fun M => kanComplex_relHom_obj u kU kX M) K

/-- A commuting square of levelwise weak homotopy equivalences of (n+k)-uple simplicial spaces
with Kan levels induces a levelwise weak homotopy equivalence of the closed cells of
dimension `k`. -/
theorem isWeakEquivalence_relLoopingMap_app :
    ∀ (k : ℕ) {n : ℕ} {U X U' X' : NUpleSimplicialSpace.{u} (n + k)} {u : U ⟶ X}
      {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u'),
      (∀ M, SSet.KanComplex (U.obj M)) → (∀ M, SSet.KanComplex (X.obj M)) →
      (∀ M, SSet.KanComplex (U'.obj M)) → (∀ M, SSet.KanComplex (X'.obj M)) →
      (∀ M, IsWeakEquivalence (a.app M)) → (∀ M, IsWeakEquivalence (b.app M)) →
      ∀ K : (Fin n → SimplexCategory)ᵒᵖ, IsWeakEquivalence ((relLoopingMap k a b h).app K)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hb, K => hb K
  | k + 1, _, _, _, _, _, u, u', a, b, h, kU, kX, kU', kX', ha, hb, K =>
      isWeakEquivalence_relLoopingMap_app k ((curryMap a).app (op ⦋1⦌)) (relHomMap a b h)
        (relUnit_comp_relHomMap a b h) (fun _ => kU _)
        (fun M => kanComplex_relHom_obj u kU kX M) (fun _ => kU' _)
        (fun M => kanComplex_relHom_obj u' kU' kX' M) (fun _ => ha _)
        (fun M => isWeakEquivalence_relHomMap_app a b h kU kX kU' kX' ha hb M) K

/-! ### Loopings at an object that comes from the source -/

section Based

variable {U X : NUpleSimplicialSpace.{u} (n + 1)}

/-- The arrows of `X` between the images of two objects `e`, `e'` of `U`, as arrows of `X` with
both ends in `U`: the ends are the degenerate images of `e` and `e'`. -/
noncomputable def homSpaceToRelHom (u : U ⟶ X) (e e' : U.Obj) :
    X.homSpace (objMap u e) (objMap u e') ⟶ relHom u :=
  hoPullbackFunctor.map (𝟙 _) (lift (U.objPoint e) (U.objPoint e')) (𝟙 _)
    (by rw [Category.comp_id, Category.id_comp]; rfl)
    (by rw [Category.comp_id]; ext : 1 <;> simp [objPoint_comp_curryMap])

/-- The identity arrow of an object `e` of an (n+1)-uple simplicial space `U`, as an object
of its n-uple simplicial space of arrows `U_{1, •}`: the degenerate point on `e`. -/
noncomputable def idArrow (U : NUpleSimplicialSpace.{u} (n + 1)) (e : U.Obj) :
    (U.curry _⦋1⦌).Obj :=
  SSet.yonedaEquiv
    ((U.objPoint e).app (op (zeroIndex n)) ≫ (U.curry.σ 0).app (op (zeroIndex n)))

/-- The identity arrow of the image of an object `e` of `U`, as an arrow with both ends in
`U`, is the image of the identity arrow of `e`. -/
theorem objMap_homSpaceToRelHom_idHom (u : U ⟶ X) (e : U.Obj) :
    objMap (homSpaceToRelHom u e e) (X.idHom (objMap u e)) =
      objMap (relUnit u) (U.idArrow e) := by
  unfold idHom idArrow
  refine (SSet.yonedaEquiv_comp (hoPullback.lift _)
    ((homSpaceToRelHom u e e).app (op (zeroIndex n)))).symm.trans ?_
  refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ ((relUnit u).app (op (zeroIndex n))))
  congr 1
  dsimp only [homSpaceToRelHom, relUnit, hoPullbackFunctor.map, hoPullbackFunctor.lift]
  erw [hoPullback.lift_map, hoPullback.comp_lift]
  apply hoPullback.lift_congr
  · have h₁ : U.curry.σ 0 ≫ (curryMap u).app (op ⦋1⦌) =
        (curryMap u).app (op ⦋0⦌) ≫ X.curry.σ 0 := curryMap_naturality u _
    have h₂ := objPoint_comp_curryMap u e
    have h₃ := congrArg (fun t => t.app (op (zeroIndex n))) h₂
    have h₄ := congrArg (fun t => t.app (op (zeroIndex n))) h₁
    exact (Category.comp_id _).trans
      (((congrArg (· ≫ (X.curry.σ 0).app (op (zeroIndex n))) h₃.symm).trans
        (Category.assoc _ _ _)).trans
        ((congrArg ((U.objPoint e).app (op (zeroIndex n)) ≫ ·) h₄.symm).trans
          (Category.assoc _ _ _).symm))
  · have h : ∀ j : Fin 2, SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ SimplexCategory.σ 0 = 𝟙 ⦋0⦌ :=
      fun j => Subsingleton.elim _ _
    have h' : U.objPoint e ≫ U.curry.σ 0 ≫ U.ends = lift (U.objPoint e) (U.objPoint e) := by
      unfold ends
      ext : 1 <;> simp [SimplicialObject.σ, ← Functor.map_comp, ← op_comp, h]
    rw [Category.id_comp, Category.assoc, ← NatTrans.comp_app, ← NatTrans.comp_app, h']

end Based

/-- The iterated looping of `X` at the image of an object `e` of `U`, as closed cells relative
to `u : U ⟶ X`: for `k = 0` the identity; for `k + 1`, the arrows from the image of `e` to
itself are arrows with both ends in `U`, the identity arrow of the image is the image of the
identity arrow of `e`, and one continues with the `k`-fold looping at it. -/
noncomputable def loopToRel (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)}
    (u : U ⟶ X) (e : U.Obj) : iteratedLooping k X (objMap u e) ⟶ relLooping k u :=
  k.rec (motive := fun k => ∀ (n : ℕ) (U X : NUpleSimplicialSpace.{u} (n + k)) (u : U ⟶ X)
      (e : U.Obj), iteratedLooping k X (objMap u e) ⟶ relLooping k u)
    (fun _ _ _ _ _ => 𝟙 _)
    (fun k ih n U _ u e =>
      iteratedLoopingMap k (homSpaceToRelHom u e e) (objMap_homSpaceToRelHom_idHom u e) ≫
        ih n _ _ (relUnit u) (U.idArrow e))
    n U X u e

/-- If the levels of `U` and `X` are Kan complexes and the levels of `U` are weakly
contractible, the arrows of `X` between the images of two objects of `U` are, level by level,
weakly homotopy equivalent to the arrows of `X` with both ends in `U`. -/
theorem isWeakEquivalence_homSpaceToRelHom_app {U X : NUpleSimplicialSpace.{u} (n + 1)}
    (u : U ⟶ X) (e e' : U.Obj) (kU : ∀ M, SSet.KanComplex (U.obj M))
    (kX : ∀ M, SSet.KanComplex (X.obj M)) (cU : ∀ M, IsWeakEquivalence (toUnit (U.obj M)))
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((homSpaceToRelHom u e e').app K) := by
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj K) := kX _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kX _
  have : SSet.KanComplex ((U.curry _⦋0⦌).obj K) := kU _
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K)
  have : SSet.KanComplex ((U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((U.curry _⦋0⦌).obj K) ((U.curry _⦋0⦌).obj K)
  have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
      (Δ[0] : SSet.{u})).obj K) := kanComplex_stdSimplex_zero
  have c₀ : IsWeakEquivalence (toUnit ((U.curry _⦋0⦌).obj K)) := cU _
  have h₁ : IsWeakEquivalence (NatTrans.app (𝟙 (X.curry _⦋1⦌)) K) := isWeakEquivalence_id _
  have h₂ : IsWeakEquivalence (NatTrans.app (𝟙 (X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌)) K) :=
    isWeakEquivalence_id _
  have h₃ : IsWeakEquivalence ((lift (U.objPoint e) (U.objPoint e')).app K) :=
    isWeakEquivalence_lift_of_isWeakEquivalence_toUnit ((U.objPoint e).app K)
      ((U.objPoint e').app K) c₀ c₀
  dsimp only [homSpaceToRelHom, hoPullbackFunctor.map]
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence h₁ h₃ h₂ _ _

/-- If the levels of `U` and `X` are Kan complexes and the levels of `U` are weakly
contractible, the `k`-fold looping of `X` at the image of an object of `U` is, level by level,
weakly homotopy equivalent to the closed cells of dimension `k` relative to `u : U ⟶ X`. -/
theorem isWeakEquivalence_loopToRel_app :
    ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X) (e : U.Obj),
      (∀ M, SSet.KanComplex (U.obj M)) → (∀ M, SSet.KanComplex (X.obj M)) →
      (∀ M, IsWeakEquivalence (toUnit (U.obj M))) →
      ∀ K : (Fin n → SimplexCategory)ᵒᵖ, IsWeakEquivalence ((loopToRel k u e).app K)
  | 0, _, _, _, _, _, _, _, _, _ => isWeakEquivalence_id _
  | k + 1, _, U, _, u, e, kU, kX, cU, K =>
      (isWeakEquivalence_iteratedLoopingMap_app k (homSpaceToRelHom u e e)
        (objMap_homSpaceToRelHom_idHom u e) (fun M => kanComplex_homSpace_obj kX _ _ M)
        (fun M => kanComplex_relHom_obj u kU kX M)
        (fun M => isWeakEquivalence_homSpaceToRelHom_app u e e kU kX cU M) K).comp
        (isWeakEquivalence_loopToRel_app k (relUnit u) (U.idArrow e) (fun _ => kU _)
          (fun M => kanComplex_relHom_obj u kU kX M) (fun _ => cU _) K)

end NUpleSimplicialSpace

open NUpleSimplicialSpace

/-! ### Closed cells of a functor out of Segal's category -/

variable {n : ℕ}

/-- The closed cells of dimension `k` of a functor `A` from Segal's category `Γ` to
(n+k)-uple simplicial spaces: the cells of dimension `k` of `A⟨1⟩` that are closed relative
to the map `A⟨0⟩ ⟶ A⟨1⟩` of the morphism `⟨0⟩ ⟶ ⟨1⟩` of `Γ`, as an n-uple simplicial space.
For a symmetric monoidal `A` the cells of `A⟨0⟩` are the identities of the unit, and these
are the `k`-dimensional endomorphisms of the unit, with no unit object chosen. -/
noncomputable def closedCells (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) :
    NUpleSimplicialSpace.{u} n :=
  relLooping k (A.map (SegalGamma.unitHom (1 : ℕ)))

/-- The map of closed cells induced by a map of functors out of `Γ`. -/
noncomputable def closedCellsMap (k : ℕ) {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)}
    (α : A ⟶ A') : closedCells k A ⟶ closedCells k A' :=
  relLoopingMap k (α.app (0 : ℕ)) (α.app (1 : ℕ)) (α.naturality _)

/-- The cell of `A⟨1⟩` under a closed cell of a functor `A` out of Segal's category `Γ`: the
map from the level `K` of the closed cells of dimension `k` to the level `(1, …, 1, K)` of
`A⟨1⟩`, with `k` entries `1`, that forgets the cells of `A⟨0⟩` and the paths. -/
noncomputable def closedCells.toCell (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (K : Fin n → SimplexCategory) :
    (closedCells k A).obj (op K) ⟶ (A.obj (1 : ℕ)).obj (op (loopIndex k K)) :=
  relLooping.toCell k (A.map (SegalGamma.unitHom (1 : ℕ))) K

/-- The identity map induces the identity map of closed cells. -/
theorem closedCellsMap_id (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) :
    closedCellsMap k (𝟙 A) = 𝟙 (closedCells k A) :=
  relLoopingMap_id k _ _

/-- The map of closed cells induced by a composite is the composite of the induced maps. -/
theorem closedCellsMap_comp (k : ℕ) {A A' A'' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)}
    (α : A ⟶ A') (β : A' ⟶ A'') :
    closedCellsMap k (α ≫ β) = closedCellsMap k α ≫ closedCellsMap k β :=
  relLoopingMap_comp k _ _ _ _ _ _ _

/-- The levels of the closed cells of a functor out of `Γ` with Kan levels are Kan
complexes. -/
theorem kanComplex_closedCells_obj (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (K : (Fin n → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((closedCells k A).obj K) :=
  kanComplex_relLooping_obj k _ (kA _) (kA _) K

/-- A map of functors out of `Γ` with Kan levels that is a weak homotopy equivalence in every
level of the values at `⟨0⟩` and `⟨1⟩` induces a levelwise weak homotopy equivalence of closed
cells. -/
theorem isWeakEquivalence_closedCellsMap_app (k : ℕ)
    {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} (α : A ⟶ A')
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (kA' : ∀ (m : SegalGamma) M, SSet.KanComplex ((A'.obj m).obj M))
    (hα : ∀ (m : SegalGamma) M, IsWeakEquivalence ((α.app m).app M))
    (K : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((closedCellsMap k α).app K) :=
  isWeakEquivalence_relLoopingMap_app k _ _ _ (kA _) (kA _) (kA' _) (kA' _) (hα _) (hα _) K

/-- The `k`-fold looping of `A⟨1⟩` at the image of an object `e` of `A⟨0⟩`, as closed cells of
dimension `k` of `A`. -/
noncomputable def closedCells.ofLoop (k : ℕ)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) (e : (A.obj (0 : ℕ)).Obj) :
    iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)) ⟶ closedCells k A :=
  loopToRel k (A.map (SegalGamma.unitHom (1 : ℕ))) e

/-- For a functor `A` out of `Γ` with Kan levels and weakly contractible levels of `A⟨0⟩`, the
`k`-fold looping of `A⟨1⟩` at the image of an object of `A⟨0⟩` is, level by level, weakly
homotopy equivalent to the closed cells of dimension `k` of `A`. -/
theorem closedCells.isWeakEquivalence_ofLoop_app (k : ℕ)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) (e : (A.obj (0 : ℕ)).Obj)
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)))
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((closedCells.ofLoop k A e).app K) :=
  isWeakEquivalence_loopToRel_app k _ e (kA _) (kA _) cA K

end HigherCat
