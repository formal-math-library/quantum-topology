/-
Faces of families of closed cells and families on cells of the unit part.
-/
import Canon.Lemmas.FusionFieldTheory.ClosedCells.FamilyLift
import Canon.Lemmas.HigherCat.ClosedCellsSource
import Canon.Lemmas.HigherCat.LoopingSlice

/-!
# Structure maps of families of closed cells

A structure map carries the closed cells on a family of cells to those on its images, and the
closed cells on a family of images of cells of the source are those given by the cells.

## Main results

* `FusionFieldTheory.familyLift_structureMap`: **the faces of a family.**
* `FusionFieldTheory.familyLift_unit`: **a family of the unit part.**
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FusionFieldTheory

variable {W : SSet.{u}}

/-- A structure map carries the lift of a family to the lift of its images. -/
theorem relFamilyLift_structureMap :
    ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X)
      {K K' : Fin n → SimplexCategory} (ψ : K ⟶ K')
      (γ : W ⟶ X.obj (op (loopIndex k K'))) (ε : W ⟶ U.obj (op (loopIndex k K')))
      (h : HasFaceFamily k u K' γ ε)
      (h' : HasFaceFamily k u K (γ ≫ X.map (loopIndexMap k ψ).op)
        (ε ≫ U.map (loopIndexMap k ψ).op)),
      relFamilyLift k u K' γ ε h ≫ (relLooping k u).map ψ.op =
        relFamilyLift k u K (γ ≫ X.map (loopIndexMap k ψ).op) (ε ≫ U.map (loopIndexMap k ψ).op) h'
  | 0, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | k + 1, n, U, X, u, K, K', ψ, γ, ε, h, h' => by
    have e : hoPullback.lift h.comp_ends ≫ (relHom u).map (loopIndexMap k ψ).op =
        hoPullback.lift h'.comp_ends := by
      dsimp only [relHom, hoPullbackFunctor]
      erw [hoPullback.lift_map]
      refine hoPullback.lift_congr _ rfl ?_
      exact (Category.assoc _ _ _).trans
        ((congrArg (ε ≫ ·) (U.ends.naturality (loopIndexMap k ψ).op).symm).trans
          (Category.assoc _ _ _).symm)
    have hs : HasFaceFamily k (relUnit u) K
        (hoPullback.lift h.comp_ends ≫ (relHom u).map (loopIndexMap k ψ).op)
        (ε ≫ (U.curry _⦋1⦌).map (loopIndexMap k ψ).op) := e.symm ▸ h'.step
    exact (relFamilyLift_structureMap k (relUnit u) ψ _ ε h.step hs).trans
      (relFamilyLift_congr k _ K e rfl hs h'.step)

/-- The lift of a family of images of cells of the source is the family of their closed cells. -/
theorem relFamilyLift_source :
    ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X)
      (K : Fin n → SimplexCategory) (ε : W ⟶ U.obj (op (loopIndex k K)))
      (h : HasFaceFamily k u K (ε ≫ u.app (op (loopIndex k K))) ε),
      relFamilyLift k u K (ε ≫ u.app (op (loopIndex k K))) ε h =
        ε ≫ onesCells.ofCell k U K ≫ (relLooping.ofSource k u).app (op K)
  | 0, _, _, _, _, _, _, _ => congrArg (_ ≫ ·) (Category.id_comp _).symm
  | k + 1, n, U, X, u, K, ε, h => by
    have e : hoPullback.lift h.comp_ends = ε ≫ (relUnit u).app (op (loopIndex k K)) := by
      dsimp only [relUnit, hoPullbackFunctor.lift]
      refine Eq.trans ?_ (hoPullback.comp_lift _ _).symm
      exact hoPullback.lift_congr _ rfl rfl
    have hs : HasFaceFamily k (relUnit u) K (ε ≫ (relUnit u).app (op (loopIndex k K))) ε :=
      e ▸ h.step
    exact (relFamilyLift_congr k _ K e rfl h.step hs).trans
      (relFamilyLift_source k (relUnit u) K ε hs)

variable {n k : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)}

/-- The images of a family with unit faces under a structure map have unit faces. -/
theorem HasUnitFaceFamily.structureMap {K K' : Fin n → SimplexCategory} (ψ : K ⟶ K')
    {γ : W ⟶ (A.obj (1 : ℕ)).obj (op (loopIndex k K'))} (h : HasUnitFaceFamily k A K' γ) :
    HasUnitFaceFamily k A K (γ ≫ (A.obj (1 : ℕ)).map (loopIndexMap k ψ).op) := by
  intro L φ i hi hφ
  have hφ' : ∀ a b, ((φ ≫ loopIndexMap k ψ) i).toOrderHom a =
      ((φ ≫ loopIndexMap k ψ) i).toOrderHom b := fun a b =>
    congrArg (loopIndexMap k ψ i).toOrderHom (hφ a b)
  have hz := (A.map (SegalGamma.zeroHom (1 : ℕ))).naturality (loopIndexMap k ψ).op
  have hu := (A.map (SegalGamma.unitHom (1 : ℕ))).naturality (loopIndexMap k ψ).op
  simp only [Category.assoc, reassoc_of% hz, reassoc_of% hu, ← Functor.map_comp, ← op_comp]
  simpa only [Category.assoc, ← Functor.map_comp, ← op_comp] using
    h L (φ ≫ loopIndexMap k ψ) i hi hφ'

/-- **The faces of a family.** A structure map carries the closed cells on a family to those on
the images of the cells. -/
theorem familyLift_structureMap {K K' : Fin n → SimplexCategory} (ψ : K ⟶ K')
    (γ : W ⟶ (A.obj (1 : ℕ)).obj (op (loopIndex k K'))) (h : HasUnitFaceFamily k A K' γ) :
    familyLift k A K' γ h ≫ (closedCells k A).map ψ.op =
      familyLift k A K (γ ≫ (A.obj (1 : ℕ)).map (loopIndexMap k ψ).op) (h.structureMap ψ) := by
  have hε := (congrArg (γ ≫ ·)
    ((A.map (SegalGamma.zeroHom (1 : ℕ))).naturality (loopIndexMap k ψ).op)).symm
  simp only [← Category.assoc] at hε
  have h' : HasFaceFamily k (A.map (SegalGamma.unitHom (1 : ℕ))) K
      (γ ≫ (A.obj (1 : ℕ)).map (loopIndexMap k ψ).op)
      ((γ ≫ (A.map (SegalGamma.zeroHom (1 : ℕ))).app (op (loopIndex k K'))) ≫
        (A.obj (0 : ℕ)).map (loopIndexMap k ψ).op) := hε ▸ h.structureMap ψ
  exact (relFamilyLift_structureMap k _ ψ γ _ h h').trans
    (relFamilyLift_congr k _ K rfl hε h' (h.structureMap ψ))

/-- **A family of the unit part.** A family of images of cells of the unit part is lifted to the
closed cells given by these cells. -/
theorem familyLift_unit (K : Fin n → SimplexCategory)
    (γ : W ⟶ (A.obj (1 : ℕ)).obj (op (loopIndex k K))) (h : HasUnitFaceFamily k A K γ)
    (ε : W ⟶ (A.obj (0 : ℕ)).obj (op (loopIndex k K)))
    (hγ : γ = ε ≫ (A.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k K))) :
    familyLift k A K γ h =
      ε ≫ onesCells.ofCell k (A.obj (0 : ℕ)) K ≫ (closedCells.ofZero k A).app (op K) := by
  subst hγ
  have hu : (A.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k K)) ≫
      (A.map (SegalGamma.zeroHom (1 : ℕ))).app (op (loopIndex k K)) = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← A.map_comp, SegalGamma.unitHom_comp_zeroHom, A.map_id]
    rfl
  have hε := (Category.assoc _ _ _).trans ((congrArg (ε ≫ ·) hu).trans (Category.comp_id ε))
  have h' : HasFaceFamily k (A.map (SegalGamma.unitHom (1 : ℕ))) K
      (ε ≫ (A.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k K))) ε := by
    have h₀ := h
    unfold HasUnitFaceFamily at h₀
    rwa [hε] at h₀
  exact (relFamilyLift_congr k _ K rfl hε h h').trans (relFamilyLift_source k _ K ε h')

end FusionFieldTheory
