/-
Closed cells of dimension two of a truncation, in the closed cells of the diagram.
-/
import Canon.HigherCat.Truncation
import Canon.Lemmas.FusionFieldTheory.ClosedCells.FamilyLift

/-!
# Closed cells of a truncation

For a functor `F` of multi-indices, closed cells of dimension `k` of a diagram restricted along `F`
in the directions after the first `k` are closed cells of dimension `k` of the diagram at the
values of `F`, and a family of cells with the faces of the source goes to the family of the same
cells.  For the constant functor at zero: the closed cells of dimension two of the truncation of
`A` are closed cells of dimension two of `A`, of multi-index zero in the remaining direction.

## Main definitions and results

* `FusionFieldTheory.truncationCells A hB`: the map, on a diagram `B` equal to the truncation.
* `FusionFieldTheory.familyLift_comp_truncationCells`: its values.
* `FusionFieldTheory.hasUnitFaceFamily_of_truncation`: unit faces in the diagram.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FusionFieldTheory

variable {n n' : ℕ} (F : (Fin n' → SimplexCategory) ⥤ (Fin n → SimplexCategory))

/-- A functor of multi-indices with `k` directions added in front. -/
def frontIndex : (k : ℕ) → (Fin (n' + k) → SimplexCategory) ⥤ (Fin (n + k) → SimplexCategory)
  | 0 => F
  | k + 1 =>
    Functor.prod' (Pi.eval (fun _ : Fin (n' + k + 1) => SimplexCategory) 0)
        (Functor.pi' (fun i : Fin (n' + k) =>
          Pi.eval (fun _ : Fin (n' + k + 1) => SimplexCategory) i.succ) ⋙ frontIndex k) ⋙
      consFunctor (n + k)

/-- Restriction along `F` in the directions after the first `k`. -/
abbrev frontRestrict (k : ℕ) :
    NUpleSimplicialSpace.{u} (n + k) ⥤ NUpleSimplicialSpace.{u} (n' + k) :=
  (Functor.whiskeringLeft _ _ _).obj (frontIndex F k).op

/-- A morphism of the first direction is kept. -/
theorem frontIndex_map_cons (k : ℕ) {a b : SimplexCategory} (φ : a ⟶ b)
    (L : Fin (n' + k) → SimplexCategory) :
    (frontIndex F (k + 1)).map ((consFunctor (n' + k)).map
        ((φ, 𝟙 L) : ((a, L) : SimplexCategory × (Fin (n' + k) → SimplexCategory)) ⟶ (b, L))) =
      (consFunctor (n + k)).map ((φ, 𝟙 ((frontIndex F k).obj L)) :
        ((a, (frontIndex F k).obj L) : SimplexCategory × (Fin (n + k) → SimplexCategory)) ⟶
          (b, (frontIndex F k).obj L)) := by
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ j => exact congrFun ((frontIndex F k).map_id L) j

section Step

variable (k : ℕ) {U X : NUpleSimplicialSpace.{u} (n + (k + 1))}

/-- The two ends commute with the restriction. -/
theorem frontRestrict_ends (X : NUpleSimplicialSpace.{u} (n + (k + 1)))
    (L : Fin (n' + k) → SimplexCategory) :
    (ends (n := n' + k) ((frontRestrict F (k + 1)).obj X)).app (op L) ≫ 𝟙 _ =
      𝟙 _ ≫ (ends (n := n + k) X).app (op ((frontIndex F k).obj L)) := by
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  let X' := (frontRestrict F (k + 1)).obj X
  have e₀ : ∀ {m : ℕ} (Y : NUpleSimplicialSpace.{u} (m + 1)), Y.ends ≫
      SemiCartesianMonoidalCategory.fst _ _ =
        Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op :=
    fun Y => CartesianMonoidalCategory.lift_fst _ _
  have e₁ : ∀ {m : ℕ} (Y : NUpleSimplicialSpace.{u} (m + 1)), Y.ends ≫
      SemiCartesianMonoidalCategory.snd _ _ =
        Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op :=
    fun Y => CartesianMonoidalCategory.lift_snd _ _
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · exact (NatTrans.congr_app (e₀ (m := n' + k) X') (op L)).trans
      ((congrArg (fun t => X.map t.op)
        (frontIndex_map_cons F k (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) L)).trans
        (NatTrans.congr_app (e₀ (m := n + k) X) (op ((frontIndex F k).obj L))).symm)
  · exact (NatTrans.congr_app (e₁ (m := n' + k) X') (op L)).trans
      ((congrArg (fun t => X.map t.op)
        (frontIndex_map_cons F k (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) L)).trans
        (NatTrans.congr_app (e₁ (m := n + k) X) (op ((frontIndex F k).obj L))).symm)

/-- Arrows with ends in the source commute with the restriction. -/
def frontArrows (u : U ⟶ X) :
    relHom (n := n' + k) ((frontRestrict F (k + 1)).map u) ⟶
      (frontRestrict F k).obj (relHom (n := n + k) u) where
  app L := hoPullback.map (𝟙 _) (𝟙 _) (𝟙 _) (frontRestrict_ends F k X L.unop)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  naturality L L' φ := by
    dsimp only [relHom, hoPullbackFunctor, Functor.whiskeringLeft_obj_obj, Functor.comp_map]
    erw [hoPullback.map_comp, hoPullback.map_comp]
    exact hoPullback.map_congr _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The arrows of the source commute with the restriction. -/
theorem relUnit_comp_frontArrows (u : U ⟶ X) :
    relUnit (n := n' + k) ((frontRestrict F (k + 1)).map u) ≫ frontArrows F k u =
      𝟙 _ ≫ (frontRestrict F k).map (relUnit (n := n + k) u) := by
  refine Eq.trans ?_ (Category.id_comp _).symm
  refine NatTrans.ext (funext fun L => ?_)
  rw [NatTrans.comp_app]
  dsimp only [relUnit, frontArrows, hoPullbackFunctor.lift]
  erw [hoPullback.lift_map]
  exact hoPullback.lift_congr _ (Category.comp_id _)
    ((frontRestrict_ends F k U L.unop).trans (Category.id_comp _))

end Step

/-- Closed cells of a restriction, as closed cells at a value of the functor of multi-indices. -/
def restrictCells : (k : ℕ) → {U X : NUpleSimplicialSpace.{u} (n + k)} → (u : U ⟶ X) →
    (K : Fin n' → SimplexCategory) →
    ((relLooping k ((frontRestrict F k).map u)).obj (op K) ⟶
      (relLooping k u).obj (op (F.obj K)))
  | 0, _, _, _, _ => 𝟙 _
  | k + 1, _, _, u, K =>
    (relLoopingMap k (𝟙 _) (frontArrows F k u) (relUnit_comp_frontArrows F k u)).app (op K) ≫
      restrictCells k (relUnit (n := n + k) u) K

/-- The index of the cells under closed cells of a restriction. -/
theorem frontIndex_loopIndex : ∀ (k : ℕ) (K : Fin n' → SimplexCategory),
    (frontIndex F k).obj (loopIndex k K) = loopIndex k (F.obj K)
  | 0, _ => rfl
  | k + 1, K => congrArg (fun L => (consFunctor (n + k)).obj (⦋1⦌, L))
      (frontIndex_loopIndex k K)

/-- An equality of the other indices, read in a row. -/
theorem curry_map_eqToHom {m : ℕ} (Y : NUpleSimplicialSpace.{u} (m + 1)) (s : SimplexCategoryᵒᵖ)
    {M M' : Fin m → SimplexCategory} (e : M = M') :
    (Y.curry.obj s).map (eqToHom (congrArg op e)) =
      Y.map (eqToHom (congrArg (fun L => op ((consFunctor m).obj (s.unop, L))) e)) := by
  subst e
  exact ((Y.curry.obj s).map_id _).trans (Y.map_id _).symm

/-- A family of cells with the faces of one of the source is carried by a map of pairs to one. -/
theorem HasFaceFamily.map {W : SSet.{u}} {k n : ℕ} {U X U' X' : NUpleSimplicialSpace.{u} (n + k)}
    {u : U ⟶ X} {u' : U' ⟶ X'} {K : Fin n → SimplexCategory}
    {γ : W ⟶ X.obj (op (loopIndex k K))} {ε : W ⟶ U.obj (op (loopIndex k K))}
    (h : HasFaceFamily k u K γ ε) (α : U ⟶ U') (β : X ⟶ X') (w : u ≫ β = α ≫ u') :
    HasFaceFamily k u' K (γ ≫ β.app _) (ε ≫ α.app _) := fun L φ i hi hφ => by
  have hw := NatTrans.congr_app w (op (loopIndex k K))
  simp only [NatTrans.comp_app] at hw
  rw [Category.assoc, Category.assoc, Category.assoc, ← β.naturality, ← Category.assoc,
    h L φ i hi hφ, ← Category.assoc (α.app _), ← hw, Category.assoc, Category.assoc,
    Category.assoc, β.naturality]

/-- The step of the comparison of lifted families. -/
theorem lift_comp_frontArrows {k : ℕ} {U X : NUpleSimplicialSpace.{u} (n + (k + 1))} (u : U ⟶ X)
    (K : Fin n' → SimplexCategory) {W : SSet.{u}}
    (γ : W ⟶ ((frontRestrict F (k + 1)).obj X).obj (op (loopIndex (k + 1) K)))
    (ε : W ⟶ ((frontRestrict F (k + 1)).obj U).obj (op (loopIndex (k + 1) K)))
    (h : HasFaceFamily (k + 1) ((frontRestrict F (k + 1)).map u) K γ ε)
    (γ' : W ⟶ X.obj (op (loopIndex (k + 1) (F.obj K))))
    (ε' : W ⟶ U.obj (op (loopIndex (k + 1) (F.obj K))))
    (hγ : γ ≫ X.map (eqToHom (congrArg op (frontIndex_loopIndex F (k + 1) K))) = γ')
    (hε : ε ≫ U.map (eqToHom (congrArg op (frontIndex_loopIndex F (k + 1) K))) = ε')
    (h' : HasFaceFamily (k + 1) u (F.obj K) γ' ε') :
    (hoPullback.lift h.comp_ends ≫ (frontArrows F k u).app (op (loopIndex k K))) ≫
        (relHom (n := n + k) u).map (eqToHom (congrArg op (frontIndex_loopIndex F k K))) =
      hoPullback.lift h'.comp_ends := by
  refine (congrArg (· ≫ _) (hoPullback.lift_map _ _ _ _
    (frontRestrict_ends F k X (loopIndex k K))
    ((Category.comp_id _).trans (Category.id_comp _).symm))).trans ?_
  refine (hoPullback.lift_map _ _ _ _ ((ends (n := n + k) X).naturality _).symm
    (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).naturality _).symm).trans
      (hoPullback.lift_congr _ ?_ ?_)
  · exact ((congrArg (· ≫ _) (Category.comp_id γ)).trans
      (congrArg (γ ≫ ·) (curry_map_eqToHom X (op ⦋1⦌) (frontIndex_loopIndex F k K)))).trans hγ
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (ε ≫ ·) (congrArg (· ≫ _)
      (((Category.comp_id _).symm.trans (frontRestrict_ends F k U (loopIndex k K))).trans
        (Category.id_comp _)))).trans ?_
    refine (congrArg (ε ≫ ·) ((ends (n := n + k) U).naturality _).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact (congrArg (ε ≫ ·) (curry_map_eqToHom U (op ⦋1⦌) (frontIndex_loopIndex F k K))).trans hε

/-- **A lifted family goes to the lifted family of the same cells.** -/
theorem relFamilyLift_comp_restrictCells : ∀ (k : ℕ) {U X : NUpleSimplicialSpace.{u} (n + k)}
    (u : U ⟶ X) (K : Fin n' → SimplexCategory) {W : SSet.{u}}
    (γ : W ⟶ ((frontRestrict F k).obj X).obj (op (loopIndex k K)))
    (ε : W ⟶ ((frontRestrict F k).obj U).obj (op (loopIndex k K)))
    (h : HasFaceFamily k ((frontRestrict F k).map u) K γ ε)
    (γ' : W ⟶ X.obj (op (loopIndex k (F.obj K))))
    (ε' : W ⟶ U.obj (op (loopIndex k (F.obj K))))
    (_ : γ ≫ X.map (eqToHom (congrArg op (frontIndex_loopIndex F k K))) = γ')
    (_ : ε ≫ U.map (eqToHom (congrArg op (frontIndex_loopIndex F k K))) = ε')
    (h' : HasFaceFamily k u (F.obj K) γ' ε'),
    relFamilyLift k ((frontRestrict F k).map u) K γ ε h ≫ restrictCells F k u K =
      relFamilyLift k u (F.obj K) γ' ε' h'
  | 0, _, X, _, K, _, γ, _, _, _, _, hγ, _, _ =>
    (congrArg (γ ≫ ·) (X.map_id _).symm).trans hγ
  | k + 1, U, X, u, K, W, γ, ε, h, γ', ε', hγ, hε, h' => by
    have h₂ := h.step.map (𝟙 _) (frontArrows F k u) (relUnit_comp_frontArrows F k u)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (relFamilyLift_comp_map k _ _ (relUnit_comp_frontArrows F k u) K _ ε h.step h₂)).trans ?_)
    refine relFamilyLift_comp_restrictCells k (relUnit (n := n + k) u) K _ _ h₂ _ ε'
      (lift_comp_frontArrows F u K γ ε h γ' ε' hγ hε h') ?_ h'.step
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (ε ≫ ·) ((Category.id_comp _).trans
      (curry_map_eqToHom U (op ⦋1⦌) (frontIndex_loopIndex F k K)))).trans hε

/-- A restriction along a functor equal to a front restriction has the same closed cells. -/
theorem relLooping_frontIndex {k : ℕ}
    {G : (Fin (n' + k) → SimplexCategory) ⥤ (Fin (n + k) → SimplexCategory)}
    (e : frontIndex F k = G) {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X)
    (K : Fin n' → SimplexCategory) :
    (relLooping k (Functor.whiskerLeft G.op u)).obj (op K) =
      (relLooping k ((frontRestrict F k).map u)).obj (op K) := by
  subst e; rfl

/-- Closed cells of a restriction along a functor equal to a front restriction. -/
def restrictCellsOfEq {k : ℕ}
    {G : (Fin (n' + k) → SimplexCategory) ⥤ (Fin (n + k) → SimplexCategory)}
    (e : frontIndex F k = G) {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X)
    (K : Fin n' → SimplexCategory) :
    (relLooping k (Functor.whiskerLeft G.op u)).obj (op K) ⟶
      (relLooping k u).obj (op (F.obj K)) :=
  eqToHom (relLooping_frontIndex F e u K) ≫ restrictCells F k u K

/-- A lifted family of such a restriction goes to the lifted family of the same cells. -/
theorem relFamilyLift_comp_restrictCellsOfEq {k : ℕ}
    {G : (Fin (n' + k) → SimplexCategory) ⥤ (Fin (n + k) → SimplexCategory)}
    (e : frontIndex F k = G) {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X)
    (K : Fin n' → SimplexCategory) (hK : G.obj (loopIndex k K) = loopIndex k (F.obj K))
    {W : SSet.{u}} (γ : W ⟶ (G.op ⋙ X).obj (op (loopIndex k K)))
    (ε : W ⟶ (G.op ⋙ U).obj (op (loopIndex k K)))
    (h : HasFaceFamily k (Functor.whiskerLeft G.op u) K γ ε)
    (γ' : W ⟶ X.obj (op (loopIndex k (F.obj K))))
    (ε' : W ⟶ U.obj (op (loopIndex k (F.obj K))))
    (hγ : γ ≫ X.map (eqToHom (congrArg op hK)) = γ')
    (hε : ε ≫ U.map (eqToHom (congrArg op hK)) = ε')
    (h' : HasFaceFamily k u (F.obj K) γ' ε') :
    relFamilyLift k (Functor.whiskerLeft G.op u) K γ ε h ≫ restrictCellsOfEq F e u K =
      relFamilyLift k u (F.obj K) γ' ε' h' := by
  subst e
  refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans ?_
  exact relFamilyLift_comp_restrictCells F k u K γ ε h γ' ε' hγ hε h'

/-- Closed cells of a diagram `B` that is such a restriction of `A`, as closed cells of `A`. -/
def restrictClosedCells {k : ℕ}
    {G : (Fin (n' + k) → SimplexCategory) ⥤ (Fin (n + k) → SimplexCategory)}
    (e : frontIndex F k = G) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n' + k)}
    (hB : B = A ⋙ (Functor.whiskeringLeft _ _ _).obj G.op) (K : Fin n' → SimplexCategory)
    {K' : Fin n → SimplexCategory} (hK : F.obj K = K') :
    (closedCells k B).obj (op K) ⟶ (closedCells k A).obj (op K') :=
  eqToHom (congrArg (fun B => (closedCells k B).obj (op K)) hB) ≫
    restrictCellsOfEq F e (A.map (SegalGamma.unitHom (1 : ℕ))) K ≫
      eqToHom (congrArg (fun L => (closedCells k A).obj (op L)) hK)

/-- A family of such closed cells goes to the family of the same cells. -/
theorem familyLift_comp_restrictClosedCells {k : ℕ}
    {G : (Fin (n' + k) → SimplexCategory) ⥤ (Fin (n + k) → SimplexCategory)}
    (e : frontIndex F k = G) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n' + k)}
    (hB : B = A ⋙ (Functor.whiskeringLeft _ _ _).obj G.op) (K : Fin n' → SimplexCategory)
    {K' : Fin n → SimplexCategory} (hK : F.obj K = K')
    (hG : G.obj (loopIndex k K) = loopIndex k K')
    {W : SSet.{u}} (γ : W ⟶ (B.obj (1 : ℕ)).obj (op (loopIndex k K)))
    (h : HasUnitFaceFamily k B K γ)
    (γ' : W ⟶ (A.obj (1 : ℕ)).obj (op (loopIndex k K')))
    (hγ : γ ≫ eqToHom (congrArg (fun B => (B.obj (1 : ℕ)).obj (op (loopIndex k K))) hB) ≫
      (A.obj (1 : ℕ)).map (eqToHom (congrArg op hG)) = γ')
    (h' : HasUnitFaceFamily k A K' γ') :
    familyLift k B K γ h ≫ restrictClosedCells F e A hB K hK = familyLift k A K' γ' h' := by
  subst hB hK
  have hγ₁ : γ ≫ (A.obj (1 : ℕ)).map (eqToHom (congrArg op hG)) = γ' :=
    (congrArg (γ ≫ ·) (Category.id_comp _).symm).trans hγ
  refine (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))).trans ?_
  exact relFamilyLift_comp_restrictCellsOfEq F e (A.map (SegalGamma.unitHom (1 : ℕ))) K hG γ _ h
    γ' _ hγ₁ ((Category.assoc _ _ _).trans ((congrArg (γ ≫ ·)
      ((A.map (SegalGamma.zeroHom (1 : ℕ))).naturality _).symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hγ₁)))) h'

/-- Appending a zero puts the zero after the directions in front. -/
theorem frontIndex_appendZero :
    frontIndex ((Functor.const (Fin 0 → SimplexCategory)).obj (zeroIndex 1)) 2 =
      appendZeroFunctor 2 1 :=
  Functor.pi_ext _ _ fun j => by
    match j with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl

/-- The index of the cells of dimension two, a zero appended. -/
theorem appendZero_loopIndex :
    (appendZeroFunctor 2 1).obj (loopIndex 2 (zeroIndex 0)) = loopIndex 2 (zeroIndex 1) :=
  funext fun j => by
    match j with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 2))

/-- The closed cells of dimension two of the truncation `B` of `A`, as closed cells of dimension
two of `A` of multi-index zero. -/
def truncationCells {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 2)}
    (hB : B = A ⋙ NUpleSimplicialSpace.truncation 2 1) :
    (closedCells 2 (n := 0) B).obj (op (zeroIndex 0)) ⟶
      (closedCells 2 (n := 1) A).obj (op (zeroIndex 1)) :=
  restrictClosedCells (n := 1) (n' := 0) (k := 2) (G := appendZeroFunctor 2 1)
    ((Functor.const (Fin 0 → SimplexCategory)).obj (zeroIndex 1)) frontIndex_appendZero A hB
    (zeroIndex 0) (K' := zeroIndex 1) rfl

/-- **A family of cells goes to the family of the same cells.** -/
theorem familyLift_comp_truncationCells {W : SSet.{u}}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 2)}
    (hB : B = A ⋙ NUpleSimplicialSpace.truncation 2 1)
    (γ : W ⟶ (B.obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0))))
    (h : HasUnitFaceFamily 2 (n := 0) B (zeroIndex 0) γ)
    (γ' : W ⟶ (A.obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 1))))
    (hγ : γ ≫ eqToHom (congrArg
        (fun B => (B.obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) hB) ≫
      (A.obj (1 : ℕ)).map (eqToHom (congrArg op appendZero_loopIndex)) = γ')
    (h' : HasUnitFaceFamily 2 (n := 1) A (zeroIndex 1) γ') :
    familyLift 2 (n := 0) B (zeroIndex 0) γ h ≫ truncationCells A hB =
      familyLift 2 (n := 1) A (zeroIndex 1) γ' h' :=
  familyLift_comp_restrictClosedCells (n := 1) (n' := 0) (k := 2) (G := appendZeroFunctor 2 1)
    ((Functor.const (Fin 0 → SimplexCategory)).obj (zeroIndex 1)) frontIndex_appendZero A hB
    (zeroIndex 0) (K' := zeroIndex 1) rfl appendZero_loopIndex γ h γ' hγ h'

/-- **A family with unit faces in the truncation has unit faces in the diagram.** -/
theorem hasUnitFaceFamily_of_truncation {W : SSet.{u}}
    (γ : W ⟶ ((A ⋙ NUpleSimplicialSpace.truncation 2 1).obj (1 : ℕ)).obj
      (op (loopIndex 2 (zeroIndex 0))))
    (h : HasUnitFaceFamily 2 (n := 0) (A ⋙ NUpleSimplicialSpace.truncation 2 1) (zeroIndex 0) γ) :
    HasUnitFaceFamily 2 (n := 1) A (zeroIndex 1)
      (γ ≫ (A.obj (1 : ℕ)).map (eqToHom (congrArg op appendZero_loopIndex))) := by
  intro L φ i hi hφ
  let L' : Fin 2 → SimplexCategory := fun j => L j.castSucc
  let φ' : L' ⟶ loopIndex 2 (zeroIndex 0) := fun j =>
    match j with
    | ⟨0, _⟩ => by exact φ ⟨0, by decide⟩
    | ⟨1, _⟩ => by exact φ ⟨1, by decide⟩
  let ψ : L ⟶ (appendZeroFunctor 2 1).obj L' := fun j =>
    match j with
    | ⟨0, _⟩ => 𝟙 _
    | ⟨1, _⟩ => 𝟙 _
    | ⟨2, _⟩ => by exact (L ⟨2, by decide⟩).const ⦋0⦌ 0
  have heq : ∀ {a b : Fin 3 → SimplexCategory} (e : a = b) (j : Fin 3),
      eqToHom e j = eqToHom (congrFun e j) := by rintro a b rfl j; rfl
  have hfac : φ = ψ ≫ (appendZeroFunctor 2 1).map φ' ≫ eqToHom appendZero_loopIndex := by
    funext j
    match j with
    | ⟨0, _⟩ =>
      refine Eq.trans ?_ (congrArg (fun t => 𝟙 _ ≫ _ ≫ t) (heq appendZero_loopIndex _).symm)
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    | ⟨1, _⟩ =>
      refine Eq.trans ?_ (congrArg (fun t => 𝟙 _ ≫ _ ≫ t) (heq appendZero_loopIndex _).symm)
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    | ⟨2, _⟩ =>
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))
  have hφ' : ∀ a b, (φ' ⟨i, hi⟩).toOrderHom a = (φ' ⟨i, hi⟩).toOrderHom b := by
    match i, hi with
    | ⟨0, _⟩, _ => exact hφ
    | ⟨1, _⟩, _ => exact hφ
  have h' := h L' φ' ⟨i, hi⟩ hi hφ'
  have hmap : (A.obj (1 : ℕ)).map φ.op =
      (A.obj (1 : ℕ)).map (eqToHom (congrArg op appendZero_loopIndex.symm)) ≫
        ((A ⋙ NUpleSimplicialSpace.truncation 2 1).obj (1 : ℕ)).map φ'.op ≫
          (A.obj (1 : ℕ)).map ψ.op := by
    refine (congrArg (fun t => (A.obj (1 : ℕ)).map t.op) hfac).trans ?_
    rw [op_comp, op_comp, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      eqToHom_op, Category.assoc]
    rfl
  have hcancel : (A.obj (1 : ℕ)).map (eqToHom (congrArg op appendZero_loopIndex)) ≫
      (A.obj (1 : ℕ)).map (eqToHom (congrArg op appendZero_loopIndex.symm)) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
      CategoryTheory.Functor.map_id]
  have key : ∀ {T₁ T₂ : SSet.{u}} {e : _ ⟶ T₁} {e' : T₁ ⟶ _} {U₀ U₁ : SSet.{u}}
      {z₀ : _ ⟶ U₀} {u₀ : U₀ ⟶ _} {z : T₁ ⟶ U₁} {v : U₁ ⟶ T₁} {eU : U₀ ⟶ U₁}
      {P : _ ⟶ T₂} {S : SSet.{u}} {Q : T₂ ⟶ S} (_ : e ≫ e' = 𝟙 _) (_ : e ≫ z = z₀ ≫ eU)
      (_ : eU ≫ v = u₀ ≫ e) (_ : γ ≫ P = ((γ ≫ z₀) ≫ u₀) ≫ P),
      (γ ≫ e) ≫ e' ≫ P ≫ Q = (((γ ≫ e) ≫ z) ≫ v) ≫ e' ≫ P ≫ Q := by
    intro T₁ T₂ e e' U₀ U₁ z₀ u₀ z v eU P S Q he hz hv hP
    simp only [Category.assoc, reassoc_of% hz, reassoc_of% hv, reassoc_of% he]
    simpa only [Category.assoc] using congrArg (· ≫ Q) hP
  rw [hmap]
  exact key hcancel ((A.map (SegalGamma.zeroHom (1 : ℕ))).naturality _)
    ((A.map (SegalGamma.unitHom (1 : ℕ))).naturality _) h'

end FusionFieldTheory
