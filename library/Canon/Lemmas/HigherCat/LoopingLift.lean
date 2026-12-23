import Canon.Lemmas.HigherCat.LoopingSlice

/-!
# Lifts of cells to iterated loopings

Let `u : U ⟶ X` be a map of multi-simplicial spaces and `P` a contraction of `U` to an object
that goes to `x`. A map `g` into the `k`-fold slice of `X` that has, in the first `k` directions,
the faces of the image of a map `ε` into the slice of `U` lifts to the `k`-fold looping of `X` at
`x`: the paths of the ends are those along the contraction. The lift is natural in the source and
in maps of the target.

## Main definitions and results

* `HigherCat.NUpleSimplicialSpace.loopLift`: the lift, with `loopLift_comp_cells`.
* `HigherCat.NUpleSimplicialSpace.comp_loopLift`, `loopLift_comp_iteratedLoopingMap`:
  naturality.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

namespace NUpleSimplicialSpace

section Point

variable {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + 1)} (u : U ⟶ X) {e : U.Obj}
  (P : Contraction U e) {x : X.Obj} (hx : objMap u e = x) {L : (Fin n → SimplexCategory)ᵒᵖ}
  {W : SSet.{u}}

/-- A family of arrows of `X` with the ends of the images of a family of arrows of `U`, as a
family of points of the space of arrows at `x`, with the paths along the contraction. -/
noncomputable def liftPoint (a : W ⟶ (X.curry _⦋1⦌).obj L) (b : W ⟶ (U.curry _⦋1⦌).obj L)
    (h : a ≫ X.ends.app L = b ≫ ((curryMap u).app (op ⦋1⦌)).app L ≫ X.ends.app L) :
    W ⟶ (X.homSpace x x).obj L :=
  hoPullback.mk a (SSet.stdSimplex.isTerminalObj₀.from _) (b ≫ endsPath u P L)
    (h.trans ((congrArg (b ≫ ·) (endsPath_ev_zero u P L).symm).trans
      (Category.assoc _ _ _).symm))
    (by
      subst hx
      refine Eq.symm ?_
      refine ((Category.assoc _ _ _).trans (congrArg (b ≫ ·) (endsPath_ev_one u P L))).trans ?_
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))

/-- The arrow under a lifted point. -/
theorem liftPoint_fst (a : W ⟶ (X.curry _⦋1⦌).obj L) (b : W ⟶ (U.curry _⦋1⦌).obj L)
    (h : a ≫ X.ends.app L = b ≫ ((curryMap u).app (op ⦋1⦌)).app L ≫ X.ends.app L) :
    liftPoint u P hx a b h ≫ hoPullback.fst _ _ = a :=
  hoPullback.mk_fst _ _ _ _ _

/-- The paths of a lifted point. -/
theorem liftPoint_path (a : W ⟶ (X.curry _⦋1⦌).obj L) (b : W ⟶ (U.curry _⦋1⦌).obj L)
    (h : a ≫ X.ends.app L = b ≫ ((curryMap u).app (op ⦋1⦌)).app L ≫ X.ends.app L) :
    liftPoint u P hx a b h ≫ hoPullback.path _ _ = b ≫ endsPath u P L :=
  hoPullback.mk_path _ _ _ _ _

/-- A map into the space of arrows with the arrow and the paths of a lifted point is that
point. -/
theorem eq_liftPoint {f : W ⟶ (X.homSpace x x).obj L} {a : W ⟶ (X.curry _⦋1⦌).obj L}
    {b : W ⟶ (U.curry _⦋1⦌).obj L}
    (h : a ≫ X.ends.app L = b ≫ ((curryMap u).app (op ⦋1⦌)).app L ≫ X.ends.app L)
    (hf : f ≫ hoPullback.fst _ _ = a) (hp : f ≫ hoPullback.path _ _ = b ≫ endsPath u P L) :
    f = liftPoint u P hx a b h :=
  hoPullback.hom_ext (hf.trans (liftPoint_fst u P hx a b h).symm)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (hp.trans (liftPoint_path u P hx a b h).symm)

/-- Lifted points restrict along maps of the parameter. -/
theorem comp_liftPoint {W' : SSet.{u}} (w : W' ⟶ W) (a : W ⟶ (X.curry _⦋1⦌).obj L)
    (b : W ⟶ (U.curry _⦋1⦌).obj L)
    (h : a ≫ X.ends.app L = b ≫ ((curryMap u).app (op ⦋1⦌)).app L ≫ X.ends.app L)
    (h' : (w ≫ a) ≫ X.ends.app L =
      (w ≫ b) ≫ ((curryMap u).app (op ⦋1⦌)).app L ≫ X.ends.app L) :
    w ≫ liftPoint u P hx a b h = liftPoint u P hx (w ≫ a) (w ≫ b) h' :=
  eq_liftPoint u P hx h'
    ((Category.assoc _ _ _).trans (congrArg (w ≫ ·) (liftPoint_fst u P hx a b h)))
    ((Category.assoc _ _ _).trans ((congrArg (w ≫ ·) (liftPoint_path u P hx a b h)).trans
      (Category.assoc _ _ _).symm))

/-- The paths of the ends are natural in the level. -/
theorem endsPath_naturality {L' : (Fin n → SimplexCategory)ᵒᵖ} (φ : L ⟶ L') :
    (U.curry _⦋1⦌).map φ ≫ endsPath u P L' =
      endsPath u P L ≫ (ihom Δ[1]).map ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).map φ) := by
  apply MonoidalClosed.uncurry_injective
  refine (MonoidalClosed.uncurry_natural_left _ _).trans ?_
  refine Eq.trans ?_ (MonoidalClosed.uncurry_natural_right _ _).symm
  refine (congrArg (_ ≫ ·) (MonoidalClosed.uncurry_curry _)).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ _) (MonoidalClosed.uncurry_curry _)).symm
  refine (comp_lift _ _ _).trans ?_
  refine Eq.trans ?_ (lift_map _ _ _ _).symm
  exact congrArg₂ lift (endPath_naturality u P 0 φ) (endPath_naturality u P 1 φ)

/-- Lifted points are natural in the level. -/
theorem liftPoint_comp_map {L' : (Fin n → SimplexCategory)ᵒᵖ} (φ : L ⟶ L')
    (a : W ⟶ (X.curry _⦋1⦌).obj L) (b : W ⟶ (U.curry _⦋1⦌).obj L)
    (h : a ≫ X.ends.app L = b ≫ ((curryMap u).app (op ⦋1⦌)).app L ≫ X.ends.app L)
    (h' : (a ≫ (X.curry _⦋1⦌).map φ) ≫ X.ends.app L' =
      (b ≫ (U.curry _⦋1⦌).map φ) ≫ ((curryMap u).app (op ⦋1⦌)).app L' ≫ X.ends.app L') :
    liftPoint u P hx a b h ≫ (X.homSpace x x).map φ =
      liftPoint u P hx (a ≫ (X.curry _⦋1⦌).map φ) (b ≫ (U.curry _⦋1⦌).map φ) h' := by
  refine eq_liftPoint u P hx h' ?_ ?_
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (homSpace_map_fst x x φ))).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (liftPoint_fst u P hx a b h))
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (homSpace_map_path x x φ))).trans ?_
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (liftPoint_path u P hx a b h))).trans ?_
    exact ((Category.assoc _ _ _).trans
      (congrArg (b ≫ ·) (endsPath_naturality u P φ).symm)).trans (Category.assoc _ _ _).symm

/-- Lifted points are natural in maps of the target. -/
theorem liftPoint_comp_homSpaceMapOfEq {Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y)
    (v : U ⟶ Y) (hv : u ≫ f = v) {y : Y.Obj} (hf : objMap f x = y) (hy : objMap v e = y)
    (a : W ⟶ (X.curry _⦋1⦌).obj L) (b : W ⟶ (U.curry _⦋1⦌).obj L)
    (h : a ≫ X.ends.app L = b ≫ ((curryMap u).app (op ⦋1⦌)).app L ≫ X.ends.app L)
    (h' : (a ≫ ((curryMap f).app (op ⦋1⦌)).app L) ≫ Y.ends.app L =
      b ≫ ((curryMap v).app (op ⦋1⦌)).app L ≫ Y.ends.app L) :
    liftPoint u P hx a b h ≫ (homSpaceMapOfEq f hf hf).app L =
      liftPoint v P hy (a ≫ ((curryMap f).app (op ⦋1⦌)).app L) b h' := by
  refine eq_liftPoint v P hy h' ?_ ?_
  · refine ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (homSpaceMapOfEq_app_fst f hf L))).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (liftPoint_fst u P hx a b h))
  · refine ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (homSpaceMapOfEq_app_path f hf L))).trans ?_
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (liftPoint_path u P hx a b h))).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (b ≫ ·) ?_)
    subst hv
    apply MonoidalClosed.uncurry_injective
    refine (MonoidalClosed.uncurry_natural_right _ _).trans ?_
    refine (congrArg (· ≫ _) (MonoidalClosed.uncurry_curry _)).trans ?_
    refine Eq.trans ?_ (MonoidalClosed.uncurry_curry _).symm
    refine (lift_map _ _ _ _).trans ?_
    exact congrArg₂ lift ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))

end Point

section Step

variable {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + 1)} (u : U ⟶ X) {e : U.Obj}
  (P : Contraction U e) {x : X.Obj} (hx : objMap u e = x)

/-- The arrows of the contracted source, as arrows of `X` at `x`. -/
noncomputable def liftArrows : U.curry _⦋1⦌ ⟶ X.homSpace x x where
  app L := liftPoint u P hx (((curryMap u).app (op ⦋1⦌)).app L) (𝟙 _)
    (Category.id_comp _).symm
  naturality L L' φ := by
    have h := ((curryMap u).app (op ⦋1⦌)).naturality φ
    refine (comp_liftPoint u P hx _ _ _ _
      ((Category.assoc _ _ _).trans
        (congrArg (· ≫ _) (Category.comp_id ((U.curry _⦋1⦌).map φ))).symm)).trans ?_
    refine Eq.trans ?_ (liftPoint_comp_map u P hx φ _ _ _
      ((congrArg (· ≫ _) h.symm).trans ((Category.assoc _ _ _).trans
        (congrArg (· ≫ _) (Category.id_comp ((U.curry _⦋1⦌).map φ))).symm))).symm
    congr 1

/-- Where the arrows of a family are the images of those of the source, the lifted points are
those of the source. -/
theorem liftPoint_comp_map_eq {W : SSet.{u}} {L L' : (Fin n → SimplexCategory)ᵒᵖ} (φ : L ⟶ L')
    (a : W ⟶ (X.curry _⦋1⦌).obj L) (b : W ⟶ (U.curry _⦋1⦌).obj L)
    (h : a ≫ X.ends.app L = b ≫ ((curryMap u).app (op ⦋1⦌)).app L ≫ X.ends.app L)
    (hφ : a ≫ (X.curry _⦋1⦌).map φ =
      b ≫ ((curryMap u).app (op ⦋1⦌)).app L ≫ (X.curry _⦋1⦌).map φ) :
    liftPoint u P hx a b h ≫ (X.homSpace x x).map φ =
      b ≫ (liftArrows u P hx).app L ≫ (X.homSpace x x).map φ := by
  have hu := ((curryMap u).app (op ⦋1⦌)).naturality φ
  have ha : a ≫ (X.curry _⦋1⦌).map φ =
      (b ≫ (U.curry _⦋1⦌).map φ) ≫ ((curryMap u).app (op ⦋1⦌)).app L' :=
    hφ.trans ((congrArg (b ≫ ·) hu.symm).trans (Category.assoc _ _ _).symm)
  have he : (a ≫ (X.curry _⦋1⦌).map φ) ≫ X.ends.app L' =
      (b ≫ (U.curry _⦋1⦌).map φ) ≫ ((curryMap u).app (op ⦋1⦌)).app L' ≫ X.ends.app L' :=
    (congrArg (· ≫ _) ha).trans (Category.assoc _ _ _)
  refine (liftPoint_comp_map u P hx φ a b h he).trans ?_
  refine Eq.trans ?_ (congrArg (b ≫ ·) ((liftArrows u P hx).naturality φ))
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (comp_liftPoint u P hx _ _ _ (Category.id_comp _).symm
    ((Category.assoc _ _ _).trans (congrArg (· ≫ _) (Category.comp_id _).symm))).symm
  congr 1

/-- The identity arrow of `e` goes to that of `x`. -/
theorem objMap_liftArrows : objMap (liftArrows u P hx) (U.idArrow e) = X.idHom x := by
  subst hx
  have h : liftArrows u P rfl = contractedArrow u P := by
    refine NatTrans.ext (funext fun L => ?_)
    refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · exact (liftPoint_fst u P rfl _ _ (Category.id_comp _).symm).trans
        (contractedArrow_fst u P L).symm
    · exact ((liftPoint_path u P rfl (((curryMap u).app (op ⦋1⦌)).app L) _
        (Category.id_comp _).symm).trans (Category.id_comp _)).trans
        (contractedArrow_path u P L).symm
  rw [h]
  exact objMap_contractedArrow_idArrow u P

end Step

section Lift

variable {n : ℕ}

/-- The family `g` has, in the first `k` directions, the faces of the image of `ε`. -/
def SameFaces (k : ℕ) {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X)
    {S : NUpleSimplicialSpace.{u} n} (g : S ⟶ loopSlice k X) (ε : S ⟶ loopSlice k U) : Prop :=
  ∀ (K : Fin n → SimplexCategory) (M : Fin (n + k) → SimplexCategory) (φ : M ⟶ loopIndex k K)
    (i : Fin (n + k)), (i : ℕ) < k → (∀ a b, (φ i).toOrderHom a = (φ i).toOrderHom b) →
      g.app (op K) ≫ X.map φ.op = ε.app (op K) ≫ u.app (op (loopIndex k K)) ≫ X.map φ.op

variable {k : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k + 1)} {u : U ⟶ X}
  {S : NUpleSimplicialSpace.{u} n} {g : S ⟶ loopSlice (k + 1) X} {ε : S ⟶ loopSlice (k + 1) U}

/-- A family with the faces of an image has the ends of that image in the first direction. -/
theorem SameFaces.ends (h : SameFaces (k + 1) u g ε) (K : Fin n → SimplexCategory)
    (a : S.obj (op K) ⟶ (X.curry _⦋1⦌).obj (op (loopIndex k K))) (ha : g.app (op K) = a)
    (b : S.obj (op K) ⟶ (U.curry _⦋1⦌).obj (op (loopIndex k K))) (hb : ε.app (op K) = b) :
    a ≫ X.ends.app (op (loopIndex k K)) =
      b ≫ ((curryMap u).app (op ⦋1⦌)).app (op (loopIndex k K)) ≫
        X.ends.app (op (loopIndex k K)) := by
  have key (j : Fin 2) :
      a ≫ (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op (loopIndex k K)) =
        b ≫ ((curryMap u).app (op ⦋1⦌)).app (op (loopIndex k K)) ≫
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op (loopIndex k K)) := by
    subst ha hb
    exact h K _ ((consFunctor (n + k)).map
      ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 (loopIndex k K)) :
        ((⦋0⦌, loopIndex k K) : SimplexCategory × (Fin (n + k) → SimplexCategory)) ⟶
          (⦋1⦌, loopIndex k K))) 0 (Nat.succ_pos k) (fun _ _ => rfl)
  have hc : ∀ {A : SSet.{u}} (c : A ⟶ (X.curry _⦋1⦌).obj (op (loopIndex k K))),
      c ≫ X.ends.app (op (loopIndex k K)) =
        lift (c ≫ (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op (loopIndex k K)))
          (c ≫ (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op (loopIndex k K))) :=
    fun c => comp_lift c _ _
  refine (hc a).trans ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (hc _)).symm
  exact congrArg₂ lift ((key 0).trans (Category.assoc _ _ _).symm)
    ((key 1).trans (Category.assoc _ _ _).symm)

end Lift

section Next

variable {n k : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k + 1)} (u : U ⟶ X) {e : U.Obj}
  (P : Contraction U e) {x : X.Obj} (hx : objMap u e = x) {S : NUpleSimplicialSpace.{u} n}
  (g : S ⟶ loopSlice (k + 1) X) (ε : S ⟶ loopSlice (k + 1) U) (h : SameFaces (k + 1) u g ε)

/-- One step of the lift: into the slice of the space of arrows at `x`. -/
noncomputable def liftNext : S ⟶ loopSlice k (X.homSpace x x) where
  app K := liftPoint u P hx (g.app K) (ε.app K) (h.ends K.unop _ rfl _ rfl)
  naturality K K' φ := by
    have hg : S.map φ ≫ g.app K' =
        g.app K ≫ (X.curry _⦋1⦌).map (loopIndexMap k φ.unop).op := g.naturality φ
    have hε : S.map φ ≫ ε.app K' =
        ε.app K ≫ (U.curry _⦋1⦌).map (loopIndexMap k φ.unop).op := ε.naturality φ
    have he := (Category.assoc (S.map φ) _ _).trans
      ((congrArg (S.map φ ≫ ·) (h.ends K'.unop _ rfl _ rfl)).trans (Category.assoc _ _ _).symm)
    refine (comp_liftPoint u P hx _ _ _ _ he).trans ?_
    refine Eq.trans ?_ (liftPoint_comp_map u P hx (L' := op (loopIndex k K'.unop))
      (loopIndexMap k φ.unop).op _ _ _
      ((congrArg (· ≫ _) hg.symm).trans (he.trans (congrArg (· ≫ _) hε)))).symm
    congr 1

/-- The step keeps the faces in the remaining directions. -/
theorem sameFaces_liftNext :
    SameFaces k (U := U.curry _⦋1⦌) (X := X.homSpace x x) (liftArrows u P hx)
      (liftNext u P hx g ε h) ε := by
  intro K M φ i hi hφ
  exact liftPoint_comp_map_eq u P hx φ.op (g.app (op K)) (ε.app (op K)) (h.ends K _ rfl _ rfl)
    (h K _ ((consFunctor (n + k)).map
      ((𝟙 ⦋1⦌, φ) : ((⦋1⦌, M) : SimplexCategory × (Fin (n + k) → SimplexCategory)) ⟶
        (⦋1⦌, loopIndex k K))) i.succ (Nat.succ_lt_succ hi) hφ)

end Next

/-- The lift of a family of cells to the `k`-fold looping at `x`. -/
noncomputable def loopLift :
    (k : ℕ) → {n : ℕ} → {U X : NUpleSimplicialSpace.{u} (n + k)} → (u : U ⟶ X) → {e : U.Obj} →
      (P : Contraction U e) → {x : X.Obj} → (hx : objMap u e = x) →
      {S : NUpleSimplicialSpace.{u} n} → (g : S ⟶ loopSlice k X) → (ε : S ⟶ loopSlice k U) →
      SameFaces k u g ε → (S ⟶ iteratedLooping k X x)
  | 0, _, _, _, _, _, _, _, _, _, g, _, _ => g
  | k + 1, _, _, _, u, _, P, _, hx, _, g, ε, h =>
      loopLift k (liftArrows u P hx) P.arrows (objMap_liftArrows u P hx)
        (liftNext u P hx g ε h) ε (sameFaces_liftNext u P hx g ε h)

/-- The lift depends only on the maps. -/
theorem loopLift_congr (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)} {u u' : U ⟶ X}
    (hu : u = u') {e : U.Obj} (P : Contraction U e) {x : X.Obj} (hx : objMap u e = x)
    (hx' : objMap u' e = x) {S : NUpleSimplicialSpace.{u} n} {g g' : S ⟶ loopSlice k X}
    (hg : g = g') {ε ε' : S ⟶ loopSlice k U} (hε : ε = ε') (h : SameFaces k u g ε)
    (h' : SameFaces k u' g' ε') :
    loopLift k u P hx g ε h = loopLift k u' P hx' g' ε' h' := by
  subst hu hg hε
  rfl

/-- The cells under a lift are the family that was lifted. -/
theorem loopLift_comp_cells : ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)}
    (u : U ⟶ X) {e : U.Obj} (P : Contraction U e) {x : X.Obj} (hx : objMap u e = x)
    {S : NUpleSimplicialSpace.{u} n} (g : S ⟶ loopSlice k X) (ε : S ⟶ loopSlice k U)
    (h : SameFaces k u g ε), loopLift k u P hx g ε h ≫ loopCells k X x = g
  | 0, _, _, _, _, _, _, _, _, _, g, _, _ => Category.comp_id g
  | k + 1, _, U, X, u, _, P, x, hx, S, g, ε, h => by
      refine NatTrans.ext (funext fun K => ?_)
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) (congrArg (fun t => t.app K)
        (loopLift_comp_cells k (liftArrows u P hx) P.arrows (objMap_liftArrows u P hx)
          (liftNext u P hx g ε h) ε (sameFaces_liftNext u P hx g ε h)))).trans ?_
      exact liftPoint_fst u P hx _ _ (h.ends K.unop _ rfl _ rfl)

/-- Faces along a map of the source. -/
theorem SameFaces.comp {n k : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)} {u : U ⟶ X}
    {S S' : NUpleSimplicialSpace.{u} n} {g : S ⟶ loopSlice k X} {ε : S ⟶ loopSlice k U}
    (h : SameFaces k u g ε) (s : S' ⟶ S) : SameFaces k u (s ≫ g) (s ≫ ε) := by
  intro K M φ i hi hφ
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (h K M φ i hi hφ))).trans ?_
  exact (Category.assoc _ _ _).symm

/-- The lift is natural in the source. -/
theorem comp_loopLift : ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)}
    (u : U ⟶ X) {e : U.Obj} (P : Contraction U e) {x : X.Obj} (hx : objMap u e = x)
    {S S' : NUpleSimplicialSpace.{u} n} (s : S' ⟶ S) (g : S ⟶ loopSlice k X)
    (ε : S ⟶ loopSlice k U) (h : SameFaces k u g ε),
    s ≫ loopLift k u P hx g ε h = loopLift k u P hx (s ≫ g) (s ≫ ε) (h.comp s)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | k + 1, _, U, X, u, _, P, x, hx, S, S', s, g, ε, h => by
      refine (comp_loopLift k (liftArrows u P hx) P.arrows (objMap_liftArrows u P hx) s
        (liftNext u P hx g ε h) ε (sameFaces_liftNext u P hx g ε h)).trans ?_
      exact loopLift_congr k rfl P.arrows _ _
        (NatTrans.ext (funext fun K => comp_liftPoint u P hx _ _ _ (h.ends K.unop _ rfl _ rfl)
          ((h.comp s).ends K.unop _ rfl _ rfl))) rfl _ _

/-- Faces along a map of the target. -/
theorem SameFaces.comp_map {n k : ℕ} {U X Y : NUpleSimplicialSpace.{u} (n + k)} {u : U ⟶ X}
    {S : NUpleSimplicialSpace.{u} n} {g : S ⟶ loopSlice k X} {ε : S ⟶ loopSlice k U}
    (h : SameFaces k u g ε) (f : X ⟶ Y) {v : U ⟶ Y} (hv : u ≫ f = v) :
    SameFaces k v (g ≫ loopSliceMap k f) ε := by
  subst hv
  intro K M φ i hi hφ
  have hn := f.naturality φ.op
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (g.app (op K) ≫ ·) hn.symm).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (h K M φ i hi hφ))).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (ε.app (op K) ≫ ·) ?_)
  exact (Category.assoc _ _ _).trans
    ((congrArg (u.app (op (loopIndex k K)) ≫ ·) hn).trans (Category.assoc _ _ _).symm)

/-- The lift is natural in maps of the target. -/
theorem loopLift_comp_iteratedLoopingMap : ∀ (k : ℕ) {n : ℕ}
    {U X Y : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X) {e : U.Obj} (P : Contraction U e)
    {x : X.Obj} (hx : objMap u e = x) (f : X ⟶ Y) {v : U ⟶ Y} (hv : u ≫ f = v) {y : Y.Obj}
    (hf : objMap f x = y) (hy : objMap v e = y) {S : NUpleSimplicialSpace.{u} n}
    (g : S ⟶ loopSlice k X) (ε : S ⟶ loopSlice k U) (h : SameFaces k u g ε),
    loopLift k u P hx g ε h ≫ iteratedLoopingMap k f hf =
      loopLift k v P hy (g ≫ loopSliceMap k f) ε (h.comp_map f hv)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | k + 1, _, U, X, Y, u, e, P, x, hx, f, v, hv, y, hf, hy, S, g, ε, h => by
      have harr : liftArrows u P hx ≫ homSpaceMapOfEq f hf hf = liftArrows v P hy := by
        refine NatTrans.ext (funext fun L => ?_)
        have e₁ : ((curryMap u).app (op ⦋1⦌)).app L ≫ ((curryMap f).app (op ⦋1⦌)).app L =
            ((curryMap v).app (op ⦋1⦌)).app L :=
          congrArg (fun t : U ⟶ Y => t.app _) hv
        refine (liftPoint_comp_homSpaceMapOfEq u P hx f v hv hf hy _ _ (Category.id_comp _).symm
          (by rw [e₁]; exact (Category.id_comp _).symm)).trans ?_
        show liftPoint v P hy _ _ _ =
          liftPoint v P hy (((curryMap v).app (op ⦋1⦌)).app L) (𝟙 _) (Category.id_comp _).symm
        congr 1
      refine (loopLift_comp_iteratedLoopingMap k (liftArrows u P hx) P.arrows
        (objMap_liftArrows u P hx) (homSpaceMapOfEq f hf hf) harr
        (objMap_homSpaceMapOfEq_idHom f hf) (objMap_liftArrows v P hy)
        (liftNext u P hx g ε h) ε (sameFaces_liftNext u P hx g ε h)).trans ?_
      exact loopLift_congr k rfl P.arrows _ _
        (NatTrans.ext (funext fun K => liftPoint_comp_homSpaceMapOfEq u P hx f v hv hf hy
          _ _ (h.ends K.unop _ rfl _ rfl) ((h.comp_map f hv).ends K.unop _ rfl _ rfl))) rfl _ _

end NUpleSimplicialSpace

end HigherCat
