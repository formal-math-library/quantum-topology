/-
The central monad of a rigid category is a quasitriangular Hopf monad.
-/
import Canon.CategoryTheory.Monad.HopfMonad
import Canon.Lemmas.CategoryTheory.CentralMonad.Bimonad
import Canon.Lemmas.CategoryTheory.CentralMonad.OfCentralizerRMatrix

/-!
# The central Hopf monad is quasitriangular

Let `Z` be a centralizer of a rigid monoidal category, with structure maps `s`.

* `Published.HopfMonad.isHopfMonad_toMonad`: the monad of `Z` is a Hopf monad.
* `Published.HopfMonad.isRMatrix_rMatrix`: its canonical R-matrix satisfies the axioms of an
  R-matrix.
-/

universe v u

open CategoryTheory MonoidalCategory CentralMonad

namespace Published.HopfMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
variable {Z : Centralizer C} (s : Z.Structure)

/-- The monad of a centralizer of a rigid category is a Hopf monad. -/
theorem isHopfMonad_toMonad : s.toMonad.IsHopfMonad where
  toIsBimonad := s.isBimonad
  isIso_leftFusion X Y := by
    change IsIso (s.δ X (Z.cowedge Y).pt ≫ (Z.cowedge X).pt ◁ s.μ.app Y)
    rw [s.δ_eq, s.μ_app]
    exact isIso_comul_mu_left Z.conjCoend X Y
  isIso_rightFusion X Y := by
    change IsIso (s.δ (Z.cowedge X).pt Y ≫ s.μ.app X ▷ (Z.cowedge Y).pt)
    rw [s.δ_eq, s.μ_app]
    exact isIso_comul_mu_right Z.conjCoend X Y

/-- The canonical R-matrix of a centralizer of a rigid category is an R-matrix of its Hopf
monad. -/
theorem isRMatrix_rMatrix :
    haveI := isHopfMonad_toMonad s
    s.toMonad.IsRMatrix s.rMatrix := by
  have := isHopfMonad_toMonad s
  have hR : s.rMatrix = CentralMonad.rMatrix Z.conjCoend := by
    funext X Y
    exact s.rMatrix_eq X Y
  constructor
  · intro X X' Y Y' f g
    change (f ⊗ₘ g) ≫ s.rMatrix X' Y' = s.rMatrix X Y ≫ (Z.map g ⊗ₘ Z.map f)
    rw [hR, Z.map_eq, Z.map_eq]
    exact rMatrix_naturality Z.conjCoend f g
  · intro X Y
    change Z.map (s.rMatrix X Y) ≫ s.δ _ _ ≫ (s.μ.app Y ⊗ₘ s.μ.app X) =
      s.δ X Y ≫ s.rMatrix _ _ ≫ (s.μ.app Y ⊗ₘ s.μ.app X)
    rw [hR, Z.map_eq, s.δ_eq, s.δ_eq, s.μ_app, s.μ_app]
    exact rMatrix_comul Z.conjCoend X Y
  · intro X Y W
    change s.rMatrix (X ⊗ Y) W ≫ (Z.cowedge W).pt ◁ s.δ X Y =
      (α_ X Y W).hom ≫ X ◁ s.rMatrix Y W ≫ (α_ _ _ _).inv ≫
        s.rMatrix X (Z.cowedge W).pt ▷ (Z.cowedge Y).pt ≫
          (s.μ.app W ▷ (Z.cowedge X).pt) ▷ (Z.cowedge Y).pt ≫ (α_ _ _ _).hom
    rw [hR, s.δ_eq, s.μ_app, ← tensorHom_id (mu Z.conjCoend W)]
    exact rMatrix_tensor_left Z.conjCoend X Y W
  · intro X Y W
    change s.rMatrix X (Y ⊗ W) ≫ s.δ Y W ▷ (Z.cowedge X).pt =
      (α_ X Y W).inv ≫ s.rMatrix X Y ▷ W ≫ (α_ _ _ _).hom ≫
        (Z.cowedge Y).pt ◁ s.rMatrix (Z.cowedge X).pt W ≫
          (Z.cowedge Y).pt ◁ (Z.cowedge W).pt ◁ s.μ.app X ≫ (α_ _ _ _).inv
    rw [hR, s.δ_eq, s.μ_app]
    exact rMatrix_tensor_right Z.conjCoend X Y W
  · intro X
    change s.rMatrix (𝟙_ C) X ≫ (Z.cowedge X).pt ◁ s.ε ≫ (ρ_ _).hom = (λ_ X).hom ≫ s.η.app X
    rw [hR, s.ε_eq, s.η_app, CentralMonad.rMatrix, Category.assoc, ← whisker_exchange_assoc,
      reassoc_of% (u_comulUnit Z.conjCoend X)]
    simp
  · intro X
    change s.rMatrix X (𝟙_ C) ≫ s.ε ▷ (Z.cowedge X).pt ≫ (λ_ _).hom = (ρ_ X).hom ≫ s.η.app X
    rw [hR, s.ε_eq, s.η_app, CentralMonad.rMatrix, Category.assoc, ← comp_whiskerRight_assoc,
      ι_comulUnit]
    simp [ConjCoend.ι]

end Published.HopfMonad
