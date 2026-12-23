/-
3-morphisms of a symmetric monoidal 3-fold Segal space that are not factors of one another.
-/
import Canon.Lemmas.HigherCat.ClosedScalarFold
import Canon.Lemmas.HigherFusion.GappedBoundary.CellSeparation

/-!
# 3-morphisms that are not factors of others

In the bar construction of the natural numbers every 3-morphism has a number, and the monoidal
product adds numbers. So for every endomorphism `θ` of a 2-morphism there is another one, of a
larger number, of which `θ` is no multiple.

* `HigherFusion.BarScalar.cellClass`: the path component of the cells under a 3-morphism.
* `HigherFusion.BarScalar.map_ne_of_isNotFactor`: where no cell over `⟨2⟩` has a given second Segal
  image and a given fold, no 3-morphism has.
* `HigherFusion.BarScalar.exists_isNotFactor`: this happens in the bar construction of the natural
  numbers.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion.BarScalar

section Arrow

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{0} (n + 1)}

/-- The cell of `X` under a cell of its space of arrows: the paths at its ends are forgotten. -/
def arrow (a b : X.Obj) (K : Fin n → SimplexCategory) :
    (X.homSpace a b).obj (op K) ⟶ X.obj (op ((consFunctor n).obj (⦋1⦌, K))) :=
  hoPullback.fst _ _

/-- Maps carry the cells under arrows along. -/
theorem homSpaceMapOfEq_app_arrow (r : X ⟶ Y) {a b : X.Obj} {a' b' : Y.Obj} (ha : objMap r a = a')
    (hb : objMap r b = b') (K : Fin n → SimplexCategory) :
    (homSpaceMapOfEq r ha hb).app (op K) ≫ arrow a' b' K =
      arrow a b K ≫ r.app (op ((consFunctor n).obj (⦋1⦌, K))) := by
  dsimp only [homSpaceMapOfEq, hoPullbackFunctor.map, arrow]
  exact hoPullback.map_fst _ _ _ _ _

/-- A multi-simplicial space with only constant paths and one cell wherever a length is zero. -/
structure IsReduced (X : NUpleSimplicialSpace.{0} n) : Prop where
  paths : ∀ M, HasConstantPaths (X.obj M)
  cell_eq : ∀ {M : Fin n → SimplexCategory} {i : Fin n}, (M i).len = 0 →
    ∀ c c' : (X.obj (op M)) _⦋0⦌, c = c'

/-- The spaces of arrows of a reduced multi-simplicial space are reduced. -/
theorem IsReduced.homSpace (hX : IsReduced X) (a b : X.Obj) : IsReduced (X.homSpace a b) where
  paths := hasConstantPaths_homSpace X hX.paths a b
  cell_eq {_ i} h _ _ := hoPullback.fst_app_injective ((hX.paths _).tensor (hX.paths _)) _ _
    (hX.cell_eq (i := i.succ) h _ _)

/-- Every cell of a reduced multi-simplicial space lies under an arrow between any two objects. -/
theorem IsReduced.arrow_surjective (hX : IsReduced X) (a b : X.Obj) (K : Fin n → SimplexCategory) :
    Function.Surjective ((arrow a b K).app (op ⦋0⦌)) :=
  fun c => hoPullback.exists_fst_app_eq _ _ c
    (Prod.ext (hX.cell_eq (i := 0) rfl _ _) (hX.cell_eq (i := 0) rfl _ _))

end Arrow

/-- Three commuting squares in a row. -/
theorem paste {C : Type*} [Category C] {a₃ a₂ a₁ a₀ b₃ b₂ b₁ b₀ : C} {p : a₃ ⟶ a₂} {q : a₂ ⟶ a₁}
    {s : a₁ ⟶ a₀} {p' : b₃ ⟶ b₂} {q' : b₂ ⟶ b₁} {s' : b₁ ⟶ b₀} {u₃ : a₃ ⟶ b₃} {u₂ : a₂ ⟶ b₂}
    {u₁ : a₁ ⟶ b₁} {u₀ : a₀ ⟶ b₀} (h₁ : u₃ ≫ p' = p ≫ u₂) (h₂ : u₂ ≫ q' = q ≫ u₁)
    (h₃ : u₁ ≫ s' = s ≫ u₀) : u₃ ≫ (p' ≫ q') ≫ s' = ((p ≫ q) ≫ s) ≫ u₀ := by
  rw [Category.assoc p', ← Category.assoc, h₁, Category.assoc, ← Category.assoc u₂, h₂,
    Category.assoc, h₃, Category.assoc, Category.assoc]

section Cell

variable {X Y : NUpleSimplicialSpace.{0} 3}

/-- The cell under a 3-morphism: its paths are forgotten. -/
def cell (a b : X.Obj) (f f' : (X.homSpace a b).Obj) (g h : ((X.homSpace a b).homSpace f f').Obj) :
    (((X.homSpace a b).homSpace f f').homSpace g h).obj (op (zeroIndex 0)) ⟶
      X.obj (op (loopIndex 3 (zeroIndex 0))) :=
  (arrow (X := (X.homSpace a b).homSpace f f') g h (loopIndex 0 (zeroIndex 0)) ≫
    arrow (X := X.homSpace a b) f f' (loopIndex 1 (zeroIndex 0))) ≫
      arrow a b (loopIndex 2 (zeroIndex 0))

/-- Maps carry the cells under 3-morphisms along. -/
theorem map_comp_cell (r : X ⟶ Y) {a b : X.Obj} {a' b' : Y.Obj} (ha : objMap r a = a')
    (hb : objMap r b = b') {f f' : (X.homSpace a b).Obj} {k k' : (Y.homSpace a' b').Obj}
    (hf : objMap (homSpaceMapOfEq r ha hb) f = k) (hf' : objMap (homSpaceMapOfEq r ha hb) f' = k')
    {g h : ((X.homSpace a b).homSpace f f').Obj} {l l' : ((Y.homSpace a' b').homSpace k k').Obj}
    (hg : objMap (homSpaceMapOfEq (homSpaceMapOfEq r ha hb) hf hf') g = l)
    (hh : objMap (homSpaceMapOfEq (homSpaceMapOfEq r ha hb) hf hf') h = l') :
    (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq r ha hb) hf hf') hg hh).app
        (op (zeroIndex 0)) ≫ cell a' b' k k' l l' =
      cell a b f f' g h ≫ r.app (op (loopIndex 3 (zeroIndex 0))) :=
  paste (homSpaceMapOfEq_app_arrow (homSpaceMapOfEq (homSpaceMapOfEq r ha hb) hf hf') hg hh
      (loopIndex 0 (zeroIndex 0)))
    (homSpaceMapOfEq_app_arrow (homSpaceMapOfEq r ha hb) hf hf' (loopIndex 1 (zeroIndex 0)))
    (homSpaceMapOfEq_app_arrow r ha hb (loopIndex 2 (zeroIndex 0)))

/-- Every cell of a reduced space lies under a 3-morphism between any two 2-morphisms. -/
theorem IsReduced.cell_surjective (hX : IsReduced X) (a b : X.Obj) (f f' : (X.homSpace a b).Obj)
    (g h : ((X.homSpace a b).homSpace f f').Obj) :
    Function.Surjective ((cell a b f f' g h).app (op ⦋0⦌)) := by
  intro c
  obtain ⟨c₁, hc₁⟩ := hX.arrow_surjective a b (loopIndex 2 (zeroIndex 0)) c
  obtain ⟨c₂, hc₂⟩ := (hX.homSpace a b).arrow_surjective f f' (loopIndex 1 (zeroIndex 0)) c₁
  obtain ⟨c₃, hc₃⟩ := ((hX.homSpace a b).homSpace f f').arrow_surjective g h
    (loopIndex 0 (zeroIndex 0)) c₂
  subst hc₁ hc₂ hc₃
  exact ⟨c₃, rfl⟩

variable (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y) {a b : X.Obj} {f f' : (X.homSpace a b).Obj}

include hX in
/-- Every 3-morphism is the class of a point. -/
theorem exists_homMk {g h : ((X.homSpace a b).homSpace f f').Obj}
    (t : hoCat.mk g ⟶ hoCat.mk h) : ∃ ℓ, hoCat.homMk ℓ = t :=
  hoCat.exists_homMk_eq (CellSeparation.isSegalSpace_zeroSlice ((hX.homSpace a b).homSpace f f')) t

/-- The path component of the cells under a 3-morphism. -/
def cellClass {p q : hoCat ((X.homSpace a b).homSpace f f')} (t : p ⟶ q) :
    SSet.π₀ (X.obj (op (loopIndex 3 (zeroIndex 0)))) :=
  SSet.π₀.mk ((cell a b f f' p.as q.as).app (op ⦋0⦌) (exists_homMk hX t).choose)

/-- The class of a point has the path component of the cell under it. -/
theorem cellClass_homMk {g h : ((X.homSpace a b).homSpace f f').Obj}
    (ℓ : (((X.homSpace a b).homSpace f f').homSpace g h).Obj) :
    cellClass hX (hoCat.homMk ℓ) = SSet.π₀.mk ((cell a b f f' g h).app (op ⦋0⦌) ℓ) := by
  have h₁ := hoCat.π₀_mk_eq_of_homMk_eq (CellSeparation.isSegalSpace_zeroSlice
    ((hX.homSpace a b).homSpace f f')) (exists_homMk hX (hoCat.homMk ℓ)).choose_spec
  exact (SSet.mapπ₀_mk _ _).symm.trans
    ((congrArg (SSet.mapπ₀ (cell a b f f' g h)) h₁).trans (SSet.mapπ₀_mk _ _))

/-- Maps carry the path components along. -/
theorem cellClass_map (r : X ⟶ Y) {a' b' : Y.Obj} (ha : objMap r a = a')
    (hb : objMap r b = b') {k k' : (Y.homSpace a' b').Obj}
    (hf : objMap (homSpaceMapOfEq r ha hb) f = k) (hf' : objMap (homSpaceMapOfEq r ha hb) f' = k')
    {p q : hoCat ((X.homSpace a b).homSpace f f')} (t : p ⟶ q) :
    cellClass hY ((hoCat.map (homSpaceMapOfEq (homSpaceMapOfEq r ha hb) hf hf')).map t) =
      SSet.mapπ₀ (r.app (op (loopIndex 3 (zeroIndex 0)))) (cellClass hX t) := by
  obtain ⟨ℓ, rfl⟩ := exists_homMk (g := p.as) (h := q.as) hX t
  refine (congrArg (cellClass hY) (hoCat.map_map_homMk _ ℓ)).trans ((cellClass_homMk hY _).trans
    (Eq.trans ?_ (congrArg (SSet.mapπ₀ _) (cellClass_homMk hX ℓ)).symm))
  exact (congrArg SSet.π₀.mk (congrArg (fun q => q.app (op ⦋0⦌) ℓ)
    (map_comp_cell r ha hb hf hf' rfl rfl))).trans (SSet.mapπ₀_mk _ _).symm

/-- Equations between the ends do not change the path component. -/
theorem cellClass_conj {p q p' q' : hoCat ((X.homSpace a b).homSpace f f')}
    (ep : p' = p) (eq : q = q') (t : p ⟶ q) :
    cellClass hX (eqToHom ep ≫ t ≫ eqToHom eq) = cellClass hX t := by
  subst ep eq
  simp

/-- In a reduced space every cell lies under a 3-morphism between any two 2-morphisms. -/
theorem IsReduced.exists_cellClass_eq (hX' : IsReduced X)
    (p q : hoCat ((X.homSpace a b).homSpace f f'))
    (c : (X.obj (op (loopIndex 3 (zeroIndex 0)))) _⦋0⦌) :
    ∃ t : p ⟶ q, cellClass hX t = SSet.π₀.mk c := by
  obtain ⟨ℓ, rfl⟩ := hX'.cell_surjective a b f f' p.as q.as c
  exact ⟨hoCat.homMk ℓ, cellClass_homMk hX ℓ⟩

end Cell

section Factor

variable (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)

/-- No cell over `⟨2⟩` has the second Segal image `c₁` and the fold `c₀`: as a cell, `c₀` is no
product with `c₁`. -/
def IsNotFactor (c₁ c₀ : SSet.π₀ ((D.obj (1 : ℕ)).obj (op (loopIndex 3 (zeroIndex 0))))) : Prop :=
  ∀ c : SSet.π₀ ((D.obj (2 : ℕ)).obj (op (loopIndex 3 (zeroIndex 0)))),
    SSet.mapπ₀ ((D.map (SegalGamma.segalMorphism 2 1)).app _) c = c₁ →
      SSet.mapπ₀ ((D.map SegalGamma.fold).app _) c ≠ c₀

variable {D} {x y : (D.obj (1 : ℕ)).Obj} {g g' : ((D.obj (1 : ℕ)).homSpace x y).Obj}
  {v : hoCat (((D.obj (1 : ℕ)).homSpace x y).homSpace g g')}

/-- Where no cell has a second Segal image and a fold, no 3-morphism has. -/
theorem map_ne_of_isNotFactor (hD : ∀ a, IsNFoldSegal (D.obj a)) {η θ : v ⟶ v}
    (h : IsNotFactor D (cellClass (hD _) η) (cellClass (hD _) θ)) {a b : (D.obj (2 : ℕ)).Obj}
    {f f' : ((D.obj (2 : ℕ)).homSpace a b).Obj}
    {p q : hoCat (((D.obj (2 : ℕ)).homSpace a b).homSpace f f')} (t : p ⟶ q)
    (ha : objMap (D.map (SegalGamma.segalMorphism 2 1)) a = x)
    (hb : objMap (D.map (SegalGamma.segalMorphism 2 1)) b = y)
    (hf : objMap (homSpaceMapOfEq (D.map (SegalGamma.segalMorphism 2 1)) ha hb) f = g)
    (hf' : objMap (homSpaceMapOfEq (D.map (SegalGamma.segalMorphism 2 1)) ha hb) f' = g') (hp hq)
    (ht : (hoCat.map (homSpaceMapOfEq (homSpaceMapOfEq
      (D.map (SegalGamma.segalMorphism 2 1)) ha hb) hf hf')).map t =
        eqToHom hp ≫ η ≫ eqToHom hq)
    (ka : objMap (D.map SegalGamma.fold) a = x) (kb : objMap (D.map SegalGamma.fold) b = y)
    (kf : objMap (homSpaceMapOfEq (D.map SegalGamma.fold) ka kb) f = g)
    (kf' : objMap (homSpaceMapOfEq (D.map SegalGamma.fold) ka kb) f' = g') (kp kq) :
    (hoCat.map (homSpaceMapOfEq (homSpaceMapOfEq (D.map SegalGamma.fold) ka kb) kf kf')).map t ≠
      eqToHom kp ≫ θ ≫ eqToHom kq := by
  intro kt
  refine h (cellClass (hD (2 : ℕ)) t) ?_ ?_
  · rw [← cellClass_map (hD _) (hD _) _ ha hb hf hf', ht, cellClass_conj]
  · rw [← cellClass_map (hD _) (hD _) _ ka kb kf kf', kt, cellClass_conj]

end Factor

section Numbers

/-- The bar construction of the natural numbers is reduced. -/
theorem isReduced_barGamma (k : ℕ) :
    IsReduced (((barGamma k).obj (AddCommMonCat.of ℕ)).obj (1 : ℕ)) where
  paths := barGamma.hasConstantPaths_obj ℕ 1
  cell_eq := barGamma.cell_eq_of_len_eq_zero

/-- In the bar construction of the natural numbers every cell is no product with some other one: its
number is smaller. -/
theorem exists_isNotFactor_barGamma
    (c₀ : SSet.π₀ ((((barGamma (0 + 3)).obj (AddCommMonCat.of ℕ)).obj (1 : ℕ)).obj
      (op (loopIndex 3 (zeroIndex 0))))) :
    ∃ c₁, IsNotFactor ((barGamma (0 + 3)).obj (AddCommMonCat.of ℕ)) c₁ c₀ := by
  obtain ⟨c₀, rfl⟩ := SSet.π₀.mk_surjective c₀
  obtain ⟨c₁, h₁⟩ := barGamma.exists_closedScalar_ofCell_eq 3 ℕ (barGamma.closedScalar 3 ℕ
    (closedCells.ofCell 3 ((barGamma (0 + 3)).obj (AddCommMonCat.of ℕ)) (zeroIndex 0) c₀
      (barGamma.hasUnitFaces 3 ℕ c₀)) + 1)
  refine ⟨SSet.π₀.mk c₁, fun c hc hc' => ?_⟩
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc hc'
  have h := barGamma.closedScalar_ofCell_map_fold 3 ℕ c
  rw [barGamma.closedScalar_ofCell_congr 3 ℕ (barGamma.π₀_mk_injective ℕ 1 _ hc), h₁,
    barGamma.closedScalar_ofCell_congr 3 ℕ (barGamma.π₀_mk_injective ℕ 1 _ hc')] at h
  omega

/-- In some symmetric monoidal 3-fold Segal space every endomorphism of a 2-morphism is no product
with some other one. -/
theorem exists_isNotFactor :
    ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (hD : IsSymmetricMonoidal D)
      (_ : (D.obj (0 : ℕ)).Obj),
      ∀ {x y : (D.obj (1 : ℕ)).Obj} {g g' : ((D.obj (1 : ℕ)).homSpace x y).Obj}
        {v : hoCat (((D.obj (1 : ℕ)).homSpace x y).homSpace g g')} (θ : v ⟶ v),
        ∃ η : v ⟶ v, IsNotFactor D (cellClass (hD.1 _) η) (cellClass (hD.1 _) θ) := by
  have hS := isSymmetricMonoidal_barGamma (k := 0 + 3) ℕ
  obtain ⟨p, -⟩ := (hS.isWeakEquivalence_toUnit_obj_zero (op (zeroIndex _))).bijective_mapπ₀.2
    (SSet.π₀.mk (PUnit.unit : (MonoidalCategoryStruct.tensorUnit SSet.{0}) _⦋0⦌))
  obtain ⟨e, -⟩ := SSet.π₀.mk_surjective p
  refine ⟨_, hS, e, fun {_ _ _ _ v} θ => ?_⟩
  obtain ⟨c₁, h₁⟩ := exists_isNotFactor_barGamma (cellClass (hS.1 _) θ)
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c₁
  obtain ⟨η, hη⟩ := (isReduced_barGamma 3).exists_cellClass_eq (hS.1 _) v v c
  exact ⟨η, hη ▸ h₁⟩

end Numbers

end HigherFusion.BarScalar
