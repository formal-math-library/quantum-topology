/-
Modules of an affine Lie algebra from the action of its loops.
-/
import Canon.Lemmas.ConformalBlock.Propagation.Loops
import Canon.Lemmas.FurtherProofs.LaszloTheta.Fermions.Action

/-!
# Modules of affine Lie algebras, and the action on forms on frames

An action of the loops of a Lie algebra whose commutators are those of the affine Lie algebra is a
module of the latter. The action of linear maps on the forms on frames is linear in the map.

## Main results

* `LaszloTheta.exists_levelModule`: a module of the affine Lie algebra from the action of loops.
* `LaszloTheta.frameForms_ext`: forms on frames are determined by their values on frames.
* `LaszloTheta.frameAction_add`, `LaszloTheta.frameAction_smul`: the action is linear.
-/

noncomputable section

open Function
open scoped TensorProduct
open CFT LieAlgebra LieAlgebra.AffineLaurent

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloTheta

section LevelModule

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {κ : LinearMap.BilinForm ℂ 𝔤} {ℓ : ℂ}
  {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- **A module of the affine Lie algebra from the action of loops.** -/
theorem exists_levelModule (hκ : κ.lieInvariant 𝔤) (hκs : κ.IsSymm)
    (B : LaurentSeries ℂ →ₗ[ℂ] 𝔤 →ₗ[ℂ] Module.End ℂ M)
    (hB : ∀ f h x y, B f x * B h y - B h y * B f x =
      B (f * h) ⁅x, y⁆ + (LaurentSeries.residuePairing ℂ f h * κ x y * ℓ) • 1) :
    ∃ ρ : LevelModule hκ hκs ℓ M, ∀ f x, ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) = B f x := by
  let φ : AffineLaurent κ hκ hκs →ₗ[ℂ] Module.End ℂ M :=
    TensorProduct.lift B ∘ₗ Propagation.loopCoord hκ hκs +
      (Propagation.centralCoord hκ hκs).smulRight (ℓ • 1)
  have hloop : ∀ l, φ (loop hκ hκs l) = TensorProduct.lift B l := fun l => by
    simp [φ, (Propagation.coord_loop hκ hκs l).1, (Propagation.coord_loop hκ hκs l).2]
  have hcen : φ (center hκ hκs) = ℓ • 1 := by
    simp [φ, (Propagation.coord_center hκ hκs).1, (Propagation.coord_center hκ hκs).2]
  have hc : ∀ T : Module.End ℂ M, ⁅(1 : Module.End ℂ M), T⁆ = 0 := fun T => by
    rw [LieRing.of_associative_ring_bracket, one_mul, mul_one, sub_self]
  have hc' : ∀ T : Module.End ℂ M, ⁅T, (1 : Module.End ℂ M)⁆ = 0 := fun T => by
    rw [LieRing.of_associative_ring_bracket, one_mul, mul_one, sub_self]
  have hlie : ∀ z w, φ ⁅z, w⁆ = ⁅φ z, φ w⁆ := by
    intro z w
    obtain ⟨l, a, rfl⟩ := exists_eq_loop_add z
    obtain ⟨l', a', rfl⟩ := exists_eq_loop_add w
    simp only [add_lie, lie_add, smul_lie, lie_smul, center_lie, lie_center_eq_zero, smul_zero,
      add_zero, map_add, map_smul, hcen, hc, hc']
    induction l with
    | zero => simp
    | add p q hp hq => simp only [map_add, add_lie, hp, hq]
    | tmul f x =>
      induction l' with
      | zero => simp
      | add p q hp hq => simp only [map_add, lie_add, hp, hq]
      | tmul h y =>
        rw [loop_lie_loop, map_add, map_smul, hcen, hloop, hloop, hloop, TensorProduct.lift.tmul,
          TensorProduct.lift.tmul, TensorProduct.lift.tmul, LieRing.of_associative_ring_bracket, hB,
          smul_smul]
  exact ⟨⟨{ φ with map_lie' := fun {z w} => hlie z w }, hcen⟩,
    fun f x => (hloop _).trans (TensorProduct.lift.tmul f x)⟩

end LevelModule

/-- A series vanishes below some power. -/
theorem coeff_eq_zero_of_lt_neg (f : LaurentSeries ℂ) {k : ℤ} (hk : k < -((-f.order).toNat : ℤ)) :
    f.coeff k = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_order (by omega)

variable {b : Type*} [Fintype b] [DecidableEq b] {q p s : ℕ}
  {X Y Z : (b → LaurentSeries ℂ) →ₗ[ℂ] (b → LaurentSeries ℂ)}

/-- Forms on frames are equal if they agree on the frames. -/
theorem frameForms_ext {α β : frameForms b} (h : ∀ n u, IsStandardFrom n u → α.1 u = β.1 u) :
    α = β := by
  refine Subtype.ext (AlternatingMap.ext fun u => ?_)
  by_cases hu : ∃ n, IsStandardFrom n u
  · exact h _ u hu.choose_spec
  · rw [α.2.1 u fun n hn => hu ⟨n, hn⟩, β.2.1 u fun n hn => hu ⟨n, hn⟩]

/-- Actions of equal linear maps are equal. -/
theorem frameAction_congr (h : X = Y) (hX : IsLoopMap p X) (hY : IsLoopMap q Y) :
    frameAction hX = frameAction hY := by
  subst h
  rfl

/-- The action of a sum. -/
theorem frameAction_add (h : Z = X + Y) (hX : IsLoopMap q X) (hY : IsLoopMap p Y)
    (hZ : IsLoopMap s Z) : frameAction hZ = frameAction hX + frameAction hY := by
  refine LinearMap.ext fun α => frameForms_ext fun n u hu => ?_
  rw [frameAction_apply hZ α hu (by omega : n + s ≤ n + q + p + s)]
  refine Eq.trans ?_ (congrArg₂ (· + ·)
    (frameAction_apply hX α hu (by omega : n + q ≤ n + q + p + s)).symm
    (frameAction_apply hY α hu (by omega : n + p ≤ n + q + p + s)).symm)
  rw [h, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => α.1.map_update_add _ _ _ _

/-- The action of a multiple. -/
theorem frameAction_smul {c : ℂ} (h : Z = c • X) (hX : IsLoopMap q X) (hZ : IsLoopMap s Z) :
    frameAction hZ = c • frameAction hX := by
  refine LinearMap.ext fun α => frameForms_ext fun n u hu => ?_
  rw [frameAction_apply hZ α hu (by omega : n + s ≤ n + q + s)]
  refine Eq.trans ?_ (congrArg (c • ·)
    (frameAction_apply hX α hu (by omega : n + q ≤ n + q + s)).symm)
  rw [h, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => α.1.map_update_smul _ _ _ _

end LaszloTheta

end
