/-
Families of closed cells on families of cells with unit faces, natural in maps of diagrams.
-/
import Canon.Lemmas.HigherCat.ClosedCellsLift

/-!
# Families of closed cells on families of cells

A family of cells whose faces are those of a family of cells of the source has a family of closed
cells with constant paths over it.  Unlike a lift known only to exist, it is carried by a map of
diagrams to the lift of the image family, so two families with one image have one image lift.

## Main definitions and results

* `FusionFieldTheory.relFamilyLift`, `FusionFieldTheory.familyLift`: the lift.
* `FusionFieldTheory.familyLift_app_vertex`, `FusionFieldTheory.familyLift_comp_map`: its values
  at the vertices and its naturality.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FusionFieldTheory

variable {W : SSet.{u}}

/-- A family of cells has the faces of a family of cells of the source in the first `k`
directions. -/
def HasFaceFamily (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X)
    (K : Fin n → SimplexCategory) (γ : W ⟶ X.obj (op (loopIndex k K)))
    (ε : W ⟶ U.obj (op (loopIndex k K))) : Prop :=
  ∀ (L : Fin (n + k) → SimplexCategory) (φ : L ⟶ loopIndex k K) (i : Fin (n + k)),
    (i : ℕ) < k → (∀ a b, (φ i).toOrderHom a = (φ i).toOrderHom b) →
      γ ≫ X.map φ.op = (ε ≫ u.app (op (loopIndex k K))) ≫ X.map φ.op

namespace HasFaceFamily

variable {k n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + (k + 1))} {u : U ⟶ X}
  {K : Fin n → SimplexCategory} {γ : W ⟶ X.obj (op (loopIndex (k + 1) K))}
  {ε : W ⟶ U.obj (op (loopIndex (k + 1) K))}

/-- The ends of the cells of the family are the images of the ends of those of the source. -/
theorem comp_ends (h : HasFaceFamily (k + 1) u K γ ε) :
    γ ≫ X.ends.app (op (loopIndex k K)) =
      (ε ≫ U.ends.app (op (loopIndex k K))) ≫
        ((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app (op (loopIndex k K)) := by
  have hu : U.ends.app (op (loopIndex k K)) ≫
      ((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app (op (loopIndex k K)) =
        ((curryMap u).app (op ⦋1⦌)).app (op (loopIndex k K)) ≫ X.ends.app (op (loopIndex k K)) :=
    congrArg (fun t => t.app (op (loopIndex k K))) (ends_comp_tensorHom u)
  have key : ∀ j : Fin 2,
      γ ≫ (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op (loopIndex k K)) =
        (ε ≫ u.app (op (loopIndex (k + 1) K))) ≫
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op (loopIndex k K)) := fun j =>
    h _ ((consFunctor (n + k)).map
      ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 (loopIndex k K)) :
        ((⦋0⦌, loopIndex k K) : SimplexCategory × (Fin (n + k) → SimplexCategory)) ⟶
          (⦋1⦌, loopIndex k K))) 0 (Nat.succ_pos k) (fun _ _ => rfl)
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (ε ≫ ·) hu) |>.symm)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  have e₀ : X.ends ≫ fst _ _ = X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op := lift_fst _ _
  have e₁ : X.ends ≫ snd _ _ = X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op := lift_snd _ _
  exact CartesianMonoidalCategory.hom_ext _ _
    (((Category.assoc _ _ _).trans ((congrArg (γ ≫ ·) (NatTrans.congr_app e₀ _)).trans
      ((key 0).trans (congrArg ((ε ≫ u.app _) ≫ ·) (NatTrans.congr_app e₀ _).symm)))).trans
      (Category.assoc _ _ _).symm)
    (((Category.assoc _ _ _).trans ((congrArg (γ ≫ ·) (NatTrans.congr_app e₁ _)).trans
      ((key 1).trans (congrArg ((ε ≫ u.app _) ≫ ·) (NatTrans.congr_app e₁ _).symm)))).trans
      (Category.assoc _ _ _).symm)

/-- The family with the ends of the source has the faces of the family of the source in the
further directions. -/
theorem step (h : HasFaceFamily (k + 1) u K γ ε) :
    HasFaceFamily k (relUnit u) K (hoPullback.lift h.comp_ends) ε := fun L φ i hi hφ =>
  hoPullback.lift_comp_map_eq h.comp_ends ε
    (congrArg (fun t => t.app (op (loopIndex k K))) (ends_comp_tensorHom u).symm) _ _ _
    (X.ends.naturality φ.op).symm
    (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).naturality φ.op).symm
    (h _ ((consFunctor (n + k)).map
      ((𝟙 ⦋1⦌, φ) : ((⦋1⦌, L) : SimplexCategory × (Fin (n + k) → SimplexCategory)) ⟶
        (⦋1⦌, loopIndex k K))) i.succ (Nat.succ_lt_succ hi) hφ)
    rfl

end HasFaceFamily

/-- The family of closed cells with constant paths on a family of cells. -/
def relFamilyLift :
    (k : ℕ) → {n : ℕ} → {U X : NUpleSimplicialSpace.{u} (n + k)} → (u : U ⟶ X) →
      (K : Fin n → SimplexCategory) → (γ : W ⟶ X.obj (op (loopIndex k K))) →
      (ε : W ⟶ U.obj (op (loopIndex k K))) → HasFaceFamily k u K γ ε →
      (W ⟶ (relLooping k u).obj (op K))
  | 0, _, _, _, _, _, γ, _, _ => γ
  | k + 1, _, _, _, u, K, _, ε, h =>
    relFamilyLift k (relUnit u) K (hoPullback.lift h.comp_ends) ε h.step

/-- The lifts of equal families are equal. -/
theorem relFamilyLift_congr (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X)
    (K : Fin n → SimplexCategory) {γ γ' : W ⟶ X.obj (op (loopIndex k K))}
    {ε ε' : W ⟶ U.obj (op (loopIndex k K))} (hγ : γ = γ') (hε : ε = ε')
    (h : HasFaceFamily k u K γ ε) (h' : HasFaceFamily k u K γ' ε') :
    relFamilyLift k u K γ ε h = relFamilyLift k u K γ' ε' h' := by
  subst hγ hε
  rfl

/-- A map of pairs carries the lift to the lift of the image family. -/
theorem relFamilyLift_comp_map :
    ∀ (k : ℕ) {n : ℕ} {U X U' X' : NUpleSimplicialSpace.{u} (n + k)} {u : U ⟶ X}
      {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X') (w : u ≫ b = a ≫ u')
      (K : Fin n → SimplexCategory) (γ : W ⟶ X.obj (op (loopIndex k K)))
      (ε : W ⟶ U.obj (op (loopIndex k K))) (h : HasFaceFamily k u K γ ε)
      (h' : HasFaceFamily k u' K (γ ≫ b.app _) (ε ≫ a.app _)),
      relFamilyLift k u K γ ε h ≫ (relLoopingMap k a b w).app (op K) =
        relFamilyLift k u' K (γ ≫ b.app _) (ε ≫ a.app _) h'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | k + 1, n, U, X, U', X', u, u', a, b, w, K, γ, ε, h, h' => by
    have e : hoPullback.lift h.comp_ends ≫ (relHomMap a b w).app (op (loopIndex k K)) =
        hoPullback.lift h'.comp_ends := by
      dsimp only [relHomMap, hoPullbackFunctor.map]
      erw [hoPullback.lift_map]
      refine hoPullback.lift_congr _ rfl ?_
      exact (Category.assoc _ _ _).trans ((congrArg (ε ≫ ·)
        (congrArg (fun t => t.app (op (loopIndex k K))) (ends_comp_tensorHom a))).trans
          (Category.assoc _ _ _).symm)
    have hs : HasFaceFamily k (relUnit u') K
        (hoPullback.lift h.comp_ends ≫ (relHomMap a b w).app (op (loopIndex k K)))
        (ε ≫ ((curryMap a).app (op ⦋1⦌)).app (op (loopIndex k K))) := e.symm ▸ h'.step
    exact (relFamilyLift_comp_map k ((curryMap a).app (op ⦋1⦌)) (relHomMap a b w)
      (relUnit_comp_relHomMap a b w) K _ ε h.step hs).trans
      (relFamilyLift_congr k _ K e rfl hs h'.step)

/-- At a vertex the lift is the closed cell with constant paths. -/
theorem relFamilyLift_app_vertex :
    ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X)
      (K : Fin n → SimplexCategory) (γ : W ⟶ X.obj (op (loopIndex k K)))
      (ε : W ⟶ U.obj (op (loopIndex k K))) (h : HasFaceFamily k u K γ ε) (w : W _⦋0⦌)
      (p : (X.obj (op (loopIndex k K))) _⦋0⦌) (e : (U.obj (op (loopIndex k K))) _⦋0⦌)
      (_ : γ.app (op ⦋0⦌) w = p) (_ : ε.app (op ⦋0⦌) w = e)
      (hf : HaveSameFaces k X K p ((u.app (op (loopIndex k K))).app (op ⦋0⦌) e)),
      (relFamilyLift k u K γ ε h).app (op ⦋0⦌) w = relLooping.ofParallel k u K p e hf
  | 0, _, _, _, _, _, _, _, _, _, _, _, hp, _, _ => hp
  | k + 1, _, U, _, u, K, _, ε, h, w, _, e, hp, he, hf =>
    relFamilyLift_app_vertex k (relUnit u) K _ ε h.step w _ e
      (hoPullback.lift_app_eq_vertex h.comp_ends w hp
        (congrArg ((U.ends.app (op (loopIndex k K))).app (op ⦋0⦌)) he) _) he (hf.relHom u)

/-- The lift commutes with a change of parameters. -/
theorem comp_relFamilyLift {W' : SSet.{u}} (f : W' ⟶ W) :
    ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X)
      (K : Fin n → SimplexCategory) (γ : W ⟶ X.obj (op (loopIndex k K)))
      (ε : W ⟶ U.obj (op (loopIndex k K))) (h : HasFaceFamily k u K γ ε)
      (h' : HasFaceFamily k u K (f ≫ γ) (f ≫ ε)),
      f ≫ relFamilyLift k u K γ ε h = relFamilyLift k u K (f ≫ γ) (f ≫ ε) h'
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | k + 1, _, _, _, u, K, γ, ε, h, h' => by
    have e : f ≫ hoPullback.lift h.comp_ends = hoPullback.lift h'.comp_ends :=
      (hoPullback.comp_lift _ _).trans (hoPullback.lift_congr _ rfl (Category.assoc _ _ _).symm)
    exact (comp_relFamilyLift f k (relUnit u) K _ ε h.step (e.symm ▸ h'.step)).trans
      (relFamilyLift_congr k _ K e rfl _ h'.step)

variable {n : ℕ}

/-- A family of cells of a diagram has unit faces: the faces of the family of cells of the unit
part under it. -/
def HasUnitFaceFamily (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (K : Fin n → SimplexCategory) (γ : W ⟶ (A.obj (1 : ℕ)).obj (op (loopIndex k K))) : Prop :=
  HasFaceFamily k (A.map (SegalGamma.unitHom (1 : ℕ))) K γ
    (γ ≫ (A.map (SegalGamma.zeroHom (1 : ℕ))).app (op (loopIndex k K)))

/-- The closed cells on a family of cells with unit faces. -/
def familyLift (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (K : Fin n → SimplexCategory) (γ : W ⟶ (A.obj (1 : ℕ)).obj (op (loopIndex k K)))
    (h : HasUnitFaceFamily k A K γ) : W ⟶ (closedCells k A).obj (op K) :=
  relFamilyLift k (A.map (SegalGamma.unitHom (1 : ℕ))) K γ _ h

/-- At a vertex the family is the closed cell on the cell there. -/
theorem familyLift_app_vertex (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (K : Fin n → SimplexCategory) (γ : W ⟶ (A.obj (1 : ℕ)).obj (op (loopIndex k K)))
    (h : HasUnitFaceFamily k A K γ) (w : W _⦋0⦌)
    (p : ((A.obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌) (hp : γ.app (op ⦋0⦌) w = p)
    (hf : closedCells.HasUnitFaces k A K p) :
    (familyLift k A K γ h).app (op ⦋0⦌) w = closedCells.ofCell k A K p hf :=
  (relFamilyLift_app_vertex k _ K γ _ h w p (closedCells.unitCell A (loopIndex k K) p) hp
    (congrArg _ hp) hf).trans (closedCells.ofCell_eq_ofParallel k A K p hf).symm

/-- The family on one cell has unit faces exactly when the cell has. -/
theorem hasUnitFaceFamily_const_iff (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (K : Fin n → SimplexCategory) (p : ((A.obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌) :
    HasUnitFaceFamily k A K (SSet.const p : Δ[0] ⟶ _) ↔ closedCells.HasUnitFaces k A K p := by
  refine forall₂_congr fun L φ => forall₂_congr fun i hi => forall_congr' fun hφ => ?_
  rw [SSet.const_comp, SSet.const_comp, SSet.const_comp, SSet.const_comp]
  refine ⟨fun h => ?_, fun h => congrArg SSet.const h⟩
  have e := congrArg SSet.yonedaEquiv h
  rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e

/-- A change of parameters of a family with unit faces has unit faces. -/
theorem HasUnitFaceFamily.comp {W' : SSet.{u}} (f : W' ⟶ W) {k : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} {K : Fin n → SimplexCategory}
    {γ : W ⟶ (A.obj (1 : ℕ)).obj (op (loopIndex k K))} (h : HasUnitFaceFamily k A K γ) :
    HasUnitFaceFamily k A K (f ≫ γ) := fun L φ i hi hφ => by
  simp only [Category.assoc]
  exact (congrArg (f ≫ ·) (h L φ i hi hφ)).trans (by simp only [Category.assoc])

/-- The family on one cell is constant at the closed cell on it. -/
theorem familyLift_const (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (K : Fin n → SimplexCategory) (p : ((A.obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌)
    (hf : closedCells.HasUnitFaces k A K p)
    (h : HasUnitFaceFamily k A K (SSet.const p : W ⟶ _)) :
    familyLift k A K (SSet.const p : W ⟶ _) h = SSet.const (closedCells.ofCell k A K p hf) := by
  let f := SSet.stdSimplex.isTerminalObj₀.from W
  have h0 : HasUnitFaceFamily k A K (SSet.const p : Δ[0] ⟶ _) :=
    (hasUnitFaceFamily_const_iff k A K p).2 hf
  have e : f ≫ (SSet.const p : Δ[0] ⟶ _) = SSet.const p := SSet.comp_const _ _
  have h1 : HasFaceFamily k (A.map (SegalGamma.unitHom (1 : ℕ))) K
      (f ≫ (SSet.const p : Δ[0] ⟶ _))
      (f ≫ (SSet.const p : Δ[0] ⟶ _) ≫ (A.map (SegalGamma.zeroHom (1 : ℕ))).app _) := by
    rw [← Category.assoc, e]
    exact h
  refine (relFamilyLift_congr k _ K e.symm
    ((congrArg (· ≫ _) e.symm).trans (Category.assoc _ _ _)) h h1).trans ?_
  refine (comp_relFamilyLift f k _ K _ _ h0 h1).symm.trans ?_
  have e' : familyLift k A K (SSet.const p : Δ[0] ⟶ _) h0 =
      SSet.const (closedCells.ofCell k A K p hf) := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_const]
    exact familyLift_app_vertex k A K _ h0 _ p (const_app_vertex _ _) hf
  exact (congrArg (f ≫ ·) e').trans (SSet.comp_const _ _)

/-- The cells under the lift are the family. -/
theorem relFamilyLift_comp_toCell :
    ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X)
      (K : Fin n → SimplexCategory) (γ : W ⟶ X.obj (op (loopIndex k K)))
      (ε : W ⟶ U.obj (op (loopIndex k K))) (h : HasFaceFamily k u K γ ε),
      relFamilyLift k u K γ ε h ≫ relLooping.toCell k u K = γ
  | 0, _, _, _, _, _, γ, _, _ => Category.comp_id γ
  | k + 1, _, _, _, u, K, _, ε, h =>
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ hoPullback.fst _ _)
      (relFamilyLift_comp_toCell k (relUnit u) K _ ε h.step))).trans (hoPullback.lift_fst _)

/-- The cells under the closed cells on a family are the family. -/
theorem familyLift_comp_toCell (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (K : Fin n → SimplexCategory) (γ : W ⟶ (A.obj (1 : ℕ)).obj (op (loopIndex k K)))
    (h : HasUnitFaceFamily k A K γ) :
    familyLift k A K γ h ≫ closedCells.toCell k A K = γ :=
  relFamilyLift_comp_toCell k (A.map (SegalGamma.unitHom (1 : ℕ))) K γ _ h

/-- Lifts of a family are lifts of an equal family. -/
theorem eq_familyLift_of_eq {k : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)}
    {K : Fin n → SimplexCategory} {σ σ' : W ⟶ (A.obj (1 : ℕ)).obj (op (loopIndex k K))}
    {β : W ⟶ (closedCells k A).obj (op K)} (e : σ = σ')
    (h : ∀ hu, β = familyLift k A K σ hu) (hu : HasUnitFaceFamily k A K σ') :
    β = familyLift k A K σ' hu := by
  subst e
  exact h hu

/-- A map of diagrams carries the family to that of the image cells. -/
theorem familyLift_comp_map (k : ℕ) {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)}
    (α : A ⟶ A') (K : Fin n → SimplexCategory)
    (γ : W ⟶ (A.obj (1 : ℕ)).obj (op (loopIndex k K))) (h : HasUnitFaceFamily k A K γ)
    (γ' : W ⟶ (A'.obj (1 : ℕ)).obj (op (loopIndex k K)))
    (hγ : γ ≫ (α.app (1 : ℕ)).app (op (loopIndex k K)) = γ') (h' : HasUnitFaceFamily k A' K γ') :
    familyLift k A K γ h ≫ (closedCellsMap k α).app (op K) = familyLift k A' K γ' h' := by
  subst hγ
  have hε : (γ ≫ (A.map (SegalGamma.zeroHom (1 : ℕ))).app (op (loopIndex k K))) ≫
      (α.app (0 : ℕ)).app (op (loopIndex k K)) =
      (γ ≫ (α.app (1 : ℕ)).app (op (loopIndex k K))) ≫
        (A'.map (SegalGamma.zeroHom (1 : ℕ))).app (op (loopIndex k K)) :=
    (Category.assoc _ _ _).trans ((congrArg (γ ≫ ·) (congrArg (fun t => t.app (op (loopIndex k K)))
      (α.naturality (SegalGamma.zeroHom (1 : ℕ))))).trans (Category.assoc _ _ _).symm)
  have hs : HasFaceFamily k (A'.map (SegalGamma.unitHom (1 : ℕ))) K
      (γ ≫ (α.app (1 : ℕ)).app (op (loopIndex k K)))
      ((γ ≫ (A.map (SegalGamma.zeroHom (1 : ℕ))).app (op (loopIndex k K))) ≫
        (α.app (0 : ℕ)).app (op (loopIndex k K))) := by
    rw [hε]
    exact h'
  exact (relFamilyLift_comp_map k _ _ (α.naturality _) K γ _ h hs).trans
    (relFamilyLift_congr k _ K rfl hε hs h')

end FusionFieldTheory
