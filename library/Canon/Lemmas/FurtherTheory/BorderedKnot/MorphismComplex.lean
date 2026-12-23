/-
The complex of morphisms between two type DA bimodules.
-/
import Canon.Lemmas.FurtherTheory.BorderedKnot.BimoduleMorphisms
import Canon.Lemmas.BorderedKnot.Duality.BarWords

/-!
# The complex of morphisms

The differential of morphisms between type DA bimodules squares to zero.

## Main results

* `FurtherTheory.DAMaps.differential_differential`: the differential squares to zero.
-/

namespace FurtherTheory

open BorderedKnot SliceAlgebra DAOperations Coefficients Duality

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} {X Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

namespace DAMaps

/-- The differential of the convolution ring squares to zero. -/
theorem boundary_boundary (f : Convolution (PureElement m₁ k₁ S₁) (SliceAlgebra m₂ k₂ S₂)) :
    Convolution.boundary (Convolution.boundary f) = 0 := funext fun as => by
  have h1 : ∀ v : List (PureElement m₁ k₁ S₁) →₀ ZMod 2,
      Coefficients.extend (Convolution.boundary f) v =
        SliceAlgebra.differential (Coefficients.extend f v) +
          Coefficients.extend f (spread (barD mulCoef diffCoef) v) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [map_add, hv, hw]; abel
    | single l c =>
      have hs : Finsupp.single l c = c • Finsupp.single l (1 : ZMod 2) := by simp
      rw [hs]
      simp only [map_smul, ← smul_add]
      have e : ∀ g : List (PureElement m₁ k₁ S₁) → SliceAlgebra m₂ k₂ S₂,
          Coefficients.extend g (Finsupp.single l 1) = g l := fun g => by simp [Coefficients.extend]
      have e' : spread (barD mulCoef diffCoef) (Finsupp.single l 1) =
          barD mulCoef diffCoef l := by simp [spread]
      exact congrArg (c • ·) ((e _).trans ((congrArg₂ (· + ·)
        (congrArg SliceAlgebra.differential (e f)) (congrArg (Coefficients.extend f) e')).symm))
  rw [Convolution.boundary_apply, h1, spread_barD_barD, map_zero, add_zero,
    Convolution.boundary_apply, map_add, SliceAlgebra.differential_differential, zero_add]
  exact ZModModule.add_self _

/-- The differential of morphisms between type DA bimodules squares to zero. -/
theorem differential_differential (hX : X.IsDABimodule) (hY : Y.IsDABimodule) (f : DAMaps X Y) :
    f.differential.differential = 0 := by
  refine matrix_injective ?_
  have h2 : ∀ M : Matrix X.Gen Y.Gen (Convolution (PureElement m₁ k₁ S₁) (SliceAlgebra m₂ k₂ S₂)),
      M + M = 0 := fun M => Matrix.ext fun x y => funext fun as => ZModModule.add_self _
  have hb : ∀ M : Matrix X.Gen Y.Gen (Convolution (PureElement m₁ k₁ S₁) (SliceAlgebra m₂ k₂ S₂)),
      (M.map Convolution.boundary).map Convolution.boundary = 0 := fun M =>
    Matrix.ext fun x y => boundary_boundary (M x y)
  have hx := congrArg (· * matrix f) (matrix_op hX)
  have hy := congrArg (matrix f * ·) (matrix_op hY)
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.zero_mul, Matrix.mul_zero] at hx hy
  simp only [matrix_differential, Matrix.map_add _ (map_add Convolution.boundary), map_boundary_mul,
    Matrix.mul_add, Matrix.add_mul, hb, zero_add, ← Matrix.mul_assoc] at hx hy ⊢
  have key : ∀ a b c d e g u : Matrix X.Gen Y.Gen (Convolution (PureElement m₁ k₁ S₁)
      (SliceAlgebra m₂ k₂ S₂)), a + e = 0 → d + g = 0 →
        a + b + (c + d) + (b + (e + u) + (c + (u + g))) = 0 := fun a b c d e g u h h' => by
    rw [show a + b + (c + d) + (b + (e + u) + (c + (u + g))) =
      a + e + (d + g) + (b + b) + (c + c) + (u + u) by abel]
    simp only [h, h', h2]
  exact key _ _ _ _ _ _ _ hx hy

end DAMaps

end FurtherTheory
