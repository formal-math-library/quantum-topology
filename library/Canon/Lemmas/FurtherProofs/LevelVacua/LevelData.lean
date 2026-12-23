/-
The integrable modules of one level that are put at the points of a curve.
-/
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Core
import Canon.Lemmas.ConformalBlock.Sewing.Irreducible
import Canon.Lemmas.ConformalBlock.Sugawara.Loops
import Canon.Lemmas.FurtherProofs.AffineModules.Module
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Lie.Semisimple.Defs

/-!
# Integrable modules of one level

For a simple Lie algebra and a natural number `K` the weights of level at most `K` label the
points of a curve, and at a point there is an integrable module of the affine algebra with this
highest weight.  The vacua use one chosen module for each weight.

## Main definitions

* `LevelVacua.LevelData`: the modules, with what the vacua use of them.
* `LevelVacua.LevelData.Label`: the weights, with the dual weight and the weight `0`.
-/

noncomputable section

open scoped TensorProduct
open LieAlgebra LieAlgebra.AffineLaurent

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

/-- An integrable module of level `K` for each weight of level at most `K` of a simple Lie
algebra. -/
structure LevelData where
  /-- The nodes of the Dynkin diagram. -/
  index : Type
  [fintypeIndex : Fintype index]
  [decidableEqIndex : DecidableEq index]
  /-- The Lie algebra. -/
  algebra : Type
  [lieRing : LieRing algebra]
  [lieAlgebra : LieAlgebra ℂ algebra]
  [finiteDimensional : FiniteDimensional ℂ algebra]
  [isSimple : IsSimple ℂ algebra]
  /-- Its Chevalley generators and the invariant form. -/
  datum : AffineDatum index algebra
  form_nondegenerate : datum.form.Nondegenerate
  sum_lie_lie_dualBasis {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ algebra)
    (x : algebra) : ∑ i, ⁅b i, ⁅datum.form.dualBasis form_nondegenerate b i, x⁆⁆ =
      (2 * (datum.coxeter : ℂ)) • x
  /-- Vectors whose loops act locally nilpotently. -/
  nilpotents : Set algebra
  span_nilpotents : Submodule.span ℂ nilpotents = ⊤
  E_mem_nilpotents : datum.E ∈ nilpotents
  /-- The level. -/
  level : ℕ
  [finiteLabel : Finite (datum.Label level)]
  /-- The weight of the dual module. -/
  dual : datum.Label level → datum.Label level
  dual_dual (w : datum.Label level) : dual (dual w) = w
  dual_zero : dual ⟨0, by simp⟩ = ⟨0, by simp⟩
  /-- The module of a weight. -/
  module : datum.Label level → ModuleCat.{0} ℂ
  /-- The action of the affine algebra. -/
  rep (w : datum.Label level) : datum.LevelModule (level : ℂ) (module w)
  /-- The highest weight vector. -/
  highestVector (w : datum.Label level) : module w
  isIntegrable (w : datum.Label level) :
    datum.IsIntegrable (rep w) (fun i => (w.1 i : ℂ)) (highestVector w)
  isSmoothModule_rep (w : datum.Label level) : IsSmoothModule (rep w)
  eq_bot_or_top (w : datum.Label level) (S : Submodule ℂ (module w))
    (hS : ∀ x, ∀ u ∈ S, (rep w).toLieHom x u ∈ S) : S = ⊥ ∨ S = ⊤
  mem_span_highestVector (w : datum.Label level) {u : module w}
    (hu : ∀ o, (rep w).toLieHom (datum.e o) u = 0) : u ∈ Submodule.span ℂ {highestVector w}
  exists_pow_apply_eq_zero (w : datum.Label level) {x : algebra} (hx : x ∈ nilpotents) (m : ℤ)
    (u : module w) : ∃ k, ((rep w).toLieHom (datum.mono m x) ^ k) u = 0
  exists_fg_stable (w : datum.Label level) : ∃ V : Submodule ℂ (module w), V.FG ∧
    highestVector w ∈ V ∧ ∀ c : LaurentSeries ℂ, (∀ k < 0, c.coeff k = 0) → ∀ x, ∀ u ∈ V,
      (rep w).toLieHom (loop _ _ (c ⊗ₜ x)) u ∈ V
  exists_hom (w : datum.Label level) {N : Type} [AddCommGroup N] [Module ℂ N]
    (π : datum.LevelModule (level : ℂ) N) {u : N} (hu : datum.IsHighest π (fun i => (w.1 i : ℂ)) u)
    (hnil : ∀ o, ∃ k, (π.toLieHom (datum.f o) ^ k) u = 0) :
    ∃ F : module w →ₗ[ℂ] N, F (highestVector w) = u ∧
      ∀ x m, F ((rep w).toLieHom x m) = π.toLieHom x (F m)
  exists_pairing (w : datum.Label level) :
    ∃ (G : (currents (rep w) (isSmoothModule_rep w)).Grading)
      (e : module (dual w) ≃ₗ[ℂ] G.boundedDual),
      highestVector w ∈ G.level 0 ∧ (∀ d, (G.level d).FG) ∧
      G.level 0 = (currents (rep w) (isSmoothModule_rep w)).singularVectors ∧
      (∀ d, 0 < d → G.level d ≤
        ⨆ (k : ℤ) (_ : 0 < k), Submodule.map₂ (modeMap (rep w) (-k)) ⊤ (G.level (d - k))) ∧
      ∀ m x u' u, (e (modeMap (rep (dual w)) m x u') : Module.Dual ℂ (module w)) u =
        -(e u' : Module.Dual ℂ (module w)) (modeMap (rep w) (-m) x u)
  /-- The lowest energy of a module. -/
  conformalWeight : datum.Label level → ℝ
  sugawara_zero_highestVector (w : datum.Label level) :
    (currents (rep w) (isSmoothModule_rep w)).sugawara form_nondegenerate
      (Module.finBasis ℂ algebra) datum.form_symm (datum.coxeter : ℂ) 0 (highestVector w) =
        (conformalWeight w : ℂ) • highestVector w

namespace LevelData

variable (D : LevelData)

instance : Fintype D.index := D.fintypeIndex

instance : DecidableEq D.index := D.decidableEqIndex

instance : LieRing D.algebra := D.lieRing

instance : LieAlgebra ℂ D.algebra := D.lieAlgebra

instance : FiniteDimensional ℂ D.algebra := D.finiteDimensional

instance : IsSimple ℂ D.algebra := D.isSimple

instance : Finite (D.datum.Label D.level) := D.finiteLabel

/-- The weights of level at most `K`. -/
abbrev Label : Type := D.datum.Label D.level

/-- The invariant form. -/
abbrev form : LinearMap.BilinForm ℂ D.algebra := D.datum.form

theorem form_inv : D.form.lieInvariant D.algebra := D.datum.form_inv

theorem form_symm : D.form.IsSymm := D.datum.form_symm

/-- The dual Coxeter number. -/
abbrev coxeter : ℕ := D.datum.coxeter

/-- The central charge of the modules. -/
def centralCharge : ℂ :=
  D.level * Module.finrank ℂ D.algebra / (D.level + D.coxeter)

/-- The critical level is not a natural number. -/
theorem level_add_coxeter_ne_zero : (D.level : ℂ) + (D.coxeter : ℂ) ≠ 0 := by
  rw [← Nat.cast_add, Nat.cast_ne_zero, coxeter, AffineDatum.coxeter]
  omega

instance : ModularFunctor.LabelSet D.Label where
  dual := D.dual
  dual_dual := D.dual_dual
  one := ⟨0, by simp⟩
  dual_one := D.dual_zero

end LevelData

end LevelVacua

end
