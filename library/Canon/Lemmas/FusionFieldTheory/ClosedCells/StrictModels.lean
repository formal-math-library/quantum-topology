/-
Closed cells under strict models of homotopy coherent maps, up to homotopy.
-/
import Canon.Lemmas.FusionFieldTheory.ClosedCells.ResolutionMaps
import Canon.Lemmas.FusionFieldTheory.ClosedCells.Truncation
import Canon.Lemmas.FusionFieldTheory.ClosedValue.Homotopy
import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# Closed cells under strict models

Homotopy coherent maps in one path component give homotopic maps of closed cells, and the closed
cells of a truncation, read in the diagram, are natural in it.

## Main results

* `FusionFieldTheory.homotopyClass_closedCellsMap_strictify_eq`: homotopic maps of closed cells.
* `FusionFieldTheory.closedCellsMap_comp_truncationCells`: naturality in the diagram.
* `FusionFieldTheory.eq_of_comp_isWeakEquivalence`: cancelling a weak equivalence of Kan
  complexes.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FusionFieldTheory

/-- Homotopy classes are cancelled after a weak equivalence of Kan complexes. -/
theorem eq_of_comp_isWeakEquivalence {W X Y : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y]
    {f : X ⟶ Y} (hf : HigherCat.IsWeakEquivalence f) {a b : W ⟶ X}
    (h : HomotopyClass.mk (a ≫ f) = HomotopyClass.mk (b ≫ f)) :
    HomotopyClass.mk a = HomotopyClass.mk b := by
  obtain ⟨g, hg, -⟩ := hf.exists_homotopyInverse
  have key : ∀ c : W ⟶ X, HomotopyClass.mk ((c ≫ f) ≫ g) = HomotopyClass.mk c := fun c => by
    rw [Category.assoc, HomotopyClass.mk_comp_congr_right c hg, Category.comp_id]
  rw [← key a, ← key b, HomotopyClass.mk_comp_congr_left h g]

section Homotopic

variable {n k : ℕ}

/-- The two ends of the paths of a diagram with Kan levels act homotopically on closed cells. -/
theorem homotopyClass_closedCellsMap_ev_eq (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    HomotopyClass.mk ((closedCellsMap k (pathGamma.ev A 0)).app K) =
      HomotopyClass.mk ((closedCellsMap k (pathGamma.ev A 1)).app K) := by
  let c : A ⟶ pathGamma A :=
    { app := fun m =>
        { app := fun M => pathSpace.const ((A.obj m).obj M)
          naturality := fun _ _ φ => (pathSpace.const_map ((A.obj m).map φ)).symm }
      naturality := fun _ _ f => by
        ext M : 2
        exact (pathSpace.const_map ((A.map f).app M)).symm }
  have hc : ∀ i, (closedCellsMap k c).app K ≫ (closedCellsMap k (pathGamma.ev A i)).app K =
      𝟙 _ := fun i => by
    have : c ≫ pathGamma.ev A i = 𝟙 A := by
      ext m M : 4
      exact pathSpace.const_ev _ i
    rw [← NatTrans.comp_app, ← closedCellsMap_comp, this, closedCellsMap_id, NatTrans.id_app]
  have kP : ∀ (m : SegalGamma) M, SSet.KanComplex (((pathGamma A).obj m).obj M) := fun m M => by
    have := kA m M
    exact kanComplex_pathSpace _
  have := kanComplex_closedCells_obj k A kA K
  refine (isWeakEquivalence_closedCellsMap_app k c kA kP
    (fun m M => isWeakEquivalence_pathSpace_const _) K ((closedCells k A).obj K)).1 ?_
  simp only [HomotopyClass.precomp_mk, hc]

/-- **Homotopy coherent maps in one component give homotopic maps of closed cells.** -/
theorem homotopyClass_closedCellsMap_strictify_eq
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} {Z Z' : (symmMonoidalFun F A).Obj}
    (h : SSet.π₀.mk Z = SSet.π₀.mk Z') (K : (Fin n → SimplexCategory)ᵒᵖ) :
    HomotopyClass.mk ((closedCellsMap k (symmMonoidalFun.strictify Z)).app K) =
      HomotopyClass.mk ((closedCellsMap k (symmMonoidalFun.strictify Z')).app K) := by
  refine congrArg (SSet.π₀.lift (fun X : (symmMonoidalFun F A).Obj =>
    HomotopyClass.mk ((closedCellsMap k (symmMonoidalFun.strictify X)).app K)) ?_) h
  intro X Y γ
  obtain ⟨β, hβ⟩ := exists_strictify_homotopy γ.edge
  have e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by decide
  have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by decide
  have h₀ := hβ 0
  have h₁ := hβ 1
  rw [e₀] at h₀
  rw [e₁] at h₁
  have hX : ((symmMonoidalFun F A).obj (op (zeroIndex (n + k)))).map (SimplexCategory.δ 1).op
      γ.edge = X := γ.src_eq
  have hY : ((symmMonoidalFun F A).obj (op (zeroIndex (n + k)))).map (SimplexCategory.δ 0).op
      γ.edge = Y := γ.tgt_eq
  rw [hX] at h₀
  rw [hY] at h₁
  rw [← h₀, ← h₁, closedCellsMap_comp, closedCellsMap_comp, NatTrans.comp_app,
    NatTrans.comp_app]
  exact HomotopyClass.mk_comp_congr_right _ (homotopyClass_closedCellsMap_ev_eq _
    (fun m M => symmMonoidalFun.kanComplex_resolution_obj_obj A m M) K)

end Homotopic

section Naturality

variable {n n' : ℕ} (F : (Fin n' → SimplexCategory) ⥤ (Fin n → SimplexCategory)) (k : ℕ)

/-- The arrows with ends in the source commute with restriction, naturally in the pair. -/
theorem frontArrows_naturality {U X U' X' : NUpleSimplicialSpace.{u} (n + (k + 1))} {v : U ⟶ X}
    {v' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X') (w : v ≫ b = a ≫ v')
    (w' : (frontRestrict F (k + 1)).map v ≫ (frontRestrict F (k + 1)).map b =
      (frontRestrict F (k + 1)).map a ≫ (frontRestrict F (k + 1)).map v') :
    relHomMap (n := n' + k) ((frontRestrict F (k + 1)).map a)
          ((frontRestrict F (k + 1)).map b) w' ≫ frontArrows F k v' =
      frontArrows F k v ≫ (frontRestrict F k).map (relHomMap (n := n + k) a b w) := by
  refine NatTrans.ext (funext fun L => ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app]
  dsimp only [relHomMap, frontArrows, hoPullbackFunctor.map, Functor.whiskeringLeft_obj_map,
    Functor.whiskerLeft_app]
  erw [hoPullback.map_comp, hoPullback.map_comp]
  · exact hoPullback.map_congr _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  · exact NatTrans.congr_app (ends_comp_tensorHom (n := n + k) b) _
  · exact NatTrans.congr_app (show
      ((curryMap (n := n + k) v).app (op ⦋0⦌) ⊗ₘ (curryMap v).app (op ⦋0⦌)) ≫
        ((curryMap b).app (op ⦋0⦌) ⊗ₘ (curryMap b).app (op ⦋0⦌)) =
      ((curryMap a).app (op ⦋0⦌) ⊗ₘ (curryMap a).app (op ⦋0⦌)) ≫
        ((curryMap v').app (op ⦋0⦌) ⊗ₘ (curryMap v').app (op ⦋0⦌)) by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ← NatTrans.comp_app,
        ← NatTrans.comp_app, ← curryMap_comp, ← curryMap_comp, w]) _

/-- Commuting squares compose. -/
theorem comp_commSquare {C : Type*} [Category C] {U X U' X' U'' X'' : C} {v : U ⟶ X} {v' : U' ⟶ X'}
    {v'' : U'' ⟶ X''} {a : U ⟶ U'} {b : X ⟶ X'} {a' : U' ⟶ U''} {b' : X' ⟶ X''}
    (h : v ≫ b = a ≫ v') (h' : v' ≫ b' = a' ≫ v'') : v ≫ b ≫ b' = (a ≫ a') ≫ v'' := by
  rw [← Category.assoc, h, Category.assoc, h', Category.assoc]

/-- Closed cells of a restriction are natural in the pair. -/
theorem restrictCells_naturality : ∀ (k : ℕ) {U X U' X' : NUpleSimplicialSpace.{u} (n + k)}
    (v : U ⟶ X) (v' : U' ⟶ X') (a : U ⟶ U') (b : X ⟶ X') (w : v ≫ b = a ≫ v')
    (K : Fin n' → SimplexCategory)
    (w' : (frontRestrict F k).map v ≫ (frontRestrict F k).map b =
      (frontRestrict F k).map a ≫ (frontRestrict F k).map v'),
    (relLoopingMap k ((frontRestrict F k).map a) ((frontRestrict F k).map b) w').app (op K) ≫
        restrictCells F k v' K =
      restrictCells F k v K ≫ (relLoopingMap k a b w).app (op (F.obj K))
  | 0, _, _, _, _, _, _, _, _, _, _, _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | k + 1, U, X, U', X', v, v', a, b, w, K, w' => by
    have ih := restrictCells_naturality k (relUnit (n := n + k) v) (relUnit (n := n + k) v')
      ((curryMap a).app (op ⦋1⦌)) (relHomMap (n := n + k) a b w) (relUnit_comp_relHomMap a b w) K
      (((frontRestrict F k).map_comp _ _).symm.trans ((congrArg (frontRestrict F k).map
        (relUnit_comp_relHomMap a b w)).trans ((frontRestrict F k).map_comp _ _)))
    have w₂ : (frontRestrict F k).map (relUnit (n := n + k) v) ≫
        (frontRestrict F k).map (relHomMap (n := n + k) a b w) =
        (frontRestrict F k).map ((curryMap a).app (op ⦋1⦌)) ≫
          (frontRestrict F k).map (relUnit (n := n + k) v') :=
      ((frontRestrict F k).map_comp _ _).symm.trans ((congrArg (frontRestrict F k).map
        (relUnit_comp_relHomMap a b w)).trans ((frontRestrict F k).map_comp _ _))
    have h₁ := (NatTrans.congr_app (relLoopingMap_comp k
      ((curryMap ((frontRestrict F (k + 1)).map a)).app (op ⦋1⦌))
      (relHomMap (n := n' + k) ((frontRestrict F (k + 1)).map a) ((frontRestrict F (k + 1)).map b)
        w')
      (relUnit_comp_relHomMap (n := n' + k) _ _ w') (𝟙 _) (frontArrows F k v')
      (relUnit_comp_frontArrows F k v')
      (comp_commSquare (relUnit_comp_relHomMap (n := n' + k) _ _ w')
        (relUnit_comp_frontArrows F k v'))) (op K)).symm
    have h₂ := (NatTrans.congr_app (relLoopingMap_comp k (𝟙 _) (frontArrows F k v)
      (relUnit_comp_frontArrows F k v) ((frontRestrict F k).map ((curryMap a).app (op ⦋1⦌)))
      ((frontRestrict F k).map (relHomMap (n := n + k) a b w)) w₂
      (comp_commSquare (relUnit_comp_frontArrows F k v) w₂)) (op K)).symm
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (h₁.trans (Eq.trans ?_ h₂.symm))).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) ih).trans (Category.assoc _ _ _).symm)))
    refine congrArg (fun t :
      relLooping k (relUnit (n := n' + k) ((frontRestrict F (k + 1)).map v)) ⟶
        relLooping k ((frontRestrict F k).map (relUnit (n := n + k) v')) => t.app (op K))
      (relLoopingMap_congr k _ ?_ ?_)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact frontArrows_naturality F k a b w _

/-- Closed cells of a restriction along a functor equal to a front restriction are natural. -/
theorem restrictClosedCells_naturality {k : ℕ}
    {G : (Fin (n' + k) → SimplexCategory) ⥤ (Fin (n + k) → SimplexCategory)}
    (e : frontIndex F k = G) {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} (α : A ⟶ A')
    {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n' + k)}
    (hB : B = A ⋙ (Functor.whiskeringLeft _ _ _).obj G.op)
    (hB' : B' = A' ⋙ (Functor.whiskeringLeft _ _ _).obj G.op) {β : B ⟶ B'}
    (hβ : β = eqToHom hB ≫ Functor.whiskerRight α ((Functor.whiskeringLeft _ _ _).obj G.op) ≫
      eqToHom hB'.symm)
    (K : Fin n' → SimplexCategory) {K' : Fin n → SimplexCategory} (hK : F.obj K = K') :
    (closedCellsMap k β).app (op K) ≫ restrictClosedCells F e A' hB' K hK =
      restrictClosedCells F e A hB K hK ≫ (closedCellsMap k α).app (op K') := by
  subst hB hB' hK e
  obtain rfl : β = Functor.whiskerRight α _ :=
    hβ.trans ((Category.id_comp _).trans (Category.comp_id _))
  refine (congrArg (_ ≫ ·) ((Category.id_comp _).trans ((Category.comp_id _).trans
    (Category.id_comp _)))).trans (Eq.trans ?_ (congrArg (· ≫ _) ((Category.id_comp _).trans
      ((Category.comp_id _).trans (Category.id_comp _)))).symm)
  exact restrictCells_naturality F k _ _ _ _ _ K _

end Naturality

/-- **The closed cells of a truncation, read in the diagram, are natural in it.** -/
theorem closedCellsMap_comp_truncationCells {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 2)}
    (α : A ⟶ A') {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 2)}
    (hB : B = A ⋙ truncation 2 1) (hB' : B' = A' ⋙ truncation 2 1) {β : B ⟶ B'}
    (hβ : β = eqToHom hB ≫ Functor.whiskerRight α (truncation 2 1) ≫ eqToHom hB'.symm) :
    (closedCellsMap 2 (n := 0) β).app (op (zeroIndex 0)) ≫ truncationCells A' hB' =
      truncationCells A hB ≫ (closedCellsMap 2 (n := 1) α).app (op (zeroIndex 1)) :=
  restrictClosedCells_naturality (n := 1) (n' := 0) (k := 2) (G := appendZeroFunctor 2 1)
    ((Functor.const (Fin 0 → SimplexCategory)).obj (zeroIndex 1)) frontIndex_appendZero α hB hB'
    hβ (zeroIndex 0) (K' := zeroIndex 1) rfl

end FusionFieldTheory
