/-
The quantum antisymmetriser is the idempotent of the sign character.
-/
import Canon.Lemmas.FurtherTheory.HomflySkein.Symmetriser
import Canon.Lemmas.Homfly.SUNSkein.YoungLink

/-!
# The idempotent of the antisymmetriser

On `n` upward points of the skein category with `z = s - s⁻¹` the quantum antisymmetriser is the
only non-zero idempotent on which every crossing is `-x s⁻¹`, from either side.

## Main result

* `Homfly.eq_antisymmetriser_iff`: **the antisymmetriser is this idempotent.**
-/

open CategoryTheory MonoidalCategory BraidRep FurtherTheory.HomflySkein

noncomputable section

namespace Homfly

variable {k : Type} [Field k] (x V s : kˣ) {z δ : k}

/-- The antisymmetriser as an element of the skein algebra of braids. -/
private theorem antisymmetriser_eq_smul (m : ℕ) :
    antisymmetriser x s (SkeinCategory.obj x V z δ [false]) (m + 1) =
      ((QuantumGroup.qFactorial s (m + 1))⁻¹ * (s : k) ^ (m + 1).choose 2) •
        skeinEnd x z _ (SkeinCategory.crossing_point x V z δ) (m + 1)
          (SkeinAlgebra.braidSum _ z (-((↑x⁻¹ : k) * (s : k)⁻¹))) := by
  rw [antisymmetriser, ← skeinEnd_braidSkeinClass x z _ (SkeinCategory.crossing_point x V z δ),
    map_sum]
  congr 2
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [braidSkeinClass_single, mul_inv, Units.val_mul, Units.val_inv_eq_inv_val s]
  rfl

/-- **The antisymmetriser.**  If `z = s - s⁻¹` is not zero, a circle is `(V⁻¹ - V) / z` and `[n]!`
is not zero, then the antisymmetriser `g_n` of `n` upward points is the only non-zero idempotent
with `σ_i g_n = -x s⁻¹ g_n = g_n σ_i` for all crossings `σ_i` of neighbours. -/
theorem eq_antisymmetriser_iff (hz : z = (s : k) - (↑s⁻¹ : k)) (hz0 : z ≠ 0)
    (hδ : z * δ = (↑V⁻¹ : k) - V) {n : ℕ} (hn : QuantumGroup.qFactorial s n ≠ 0)
    {f : End (tensorPow (SkeinCategory.obj x V z δ [false]) n)} :
    f = antisymmetriser x s (SkeinCategory.obj x V z δ [false]) n ↔
      f ≠ 0 ∧ f * f = f ∧ ∀ i : Fin (n - 1),
        f * braidEnd _ n (Braid.BraidGroup.σ i) = ((x : k) * -(↑s⁻¹ : k)) • f ∧
          braidEnd _ n (Braid.BraidGroup.σ i) * f = ((x : k) * -(↑s⁻¹ : k)) • f := by
  obtain ⟨e, he, hu⟩ := existsUnique_symmetriser x V s hz hz0 hδ n hn (.inr rfl)
  suffices h : ∀ g, g = antisymmetriser x s (SkeinCategory.obj x V z δ [false]) n →
      g ≠ 0 ∧ g * g = g ∧ ∀ i : Fin (n - 1),
        g * braidEnd _ n (Braid.BraidGroup.σ i) = ((x : k) * -(↑s⁻¹ : k)) • g ∧
          braidEnd _ n (Braid.BraidGroup.σ i) * g = ((x : k) * -(↑s⁻¹ : k)) • g from
    ⟨h f, fun h' => (hu f h').trans (hu _ (h _ rfl)).symm⟩
  rintro _ rfl
  cases n with
  | zero =>
    have h1 : antisymmetriser x s (SkeinCategory.obj x V z δ [false]) 0 = 1 := by
      have h2 : braidSumEnd k (SkeinCategory.obj x V z δ [false]) 0
          (MonoidAlgebra.single (Hecke.positivePermBraid 1) 1) = 1 := map_one _
      simpa [antisymmetriser] using (one_smul k _).trans h2
    rw [h1]
    refine ⟨fun h0 => he.1 ?_, one_mul _, fun i => i.elim0⟩
    exact (Category.comp_id e).symm.trans ((congrArg (e ≫ ·) h0).trans Limits.comp_zero)
  | succ m =>
    have hs : (s : k) ≠ 0 := s.ne_zero
    have hx : (↑x⁻¹ : k) ≠ 0 := Units.ne_zero _
    have hr : -((s : k) * (↑x⁻¹ : k))⁻¹ = (x : k) * -(↑s⁻¹ : k) := by
      rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, mul_inv, inv_inv]
      ring
    let φ := skeinEnd x z _ (SkeinCategory.crossing_point x V z δ) (m + 1)
    have hσ (i : Fin m) : φ (SkeinAlgebra.ofBraid _ z (Braid.BraidGroup.σ (n := m + 1) i)) =
        braidEnd _ (m + 1) (Braid.BraidGroup.σ i) := SkeinAlgebra.lift_ofBraid _ _ _ _ _
    rw [antisymmetriser_eq_smul x V s m]
    obtain rfl : z = (s : k) - (s : k)⁻¹ := by rwa [← Units.val_inv_eq_inv_val]
    refine ⟨smul_ne_zero (mul_ne_zero (inv_ne_zero hn) (pow_ne_zero _ hs)) fun h => ?_, ?_,
      fun i => ⟨?_, ?_⟩⟩
    · let ψ := heckeEquiv x V s hz hz0 hδ (m + 1)
      have hT (i : Fin m) : ψ.symm (braidEnd _ (m + 1) (Braid.BraidGroup.σ i)) =
          (x : k) • HeckeAlgebraB.T (n := m + 1) _ 1 i := by
        rw [AlgEquiv.symm_apply_eq, map_smul, heckeEquiv_T, smul_smul, Units.mul_inv, one_smul]
        rfl
      have hq : -(↑s⁻¹ : k) * -(↑s⁻¹ : k) = ((s : k) - (s : k)⁻¹) * -(↑s⁻¹ : k) + 1 := by
        rw [Units.val_inv_eq_inv_val]
        field_simp
        ring
      have h1 := SkeinAlgebra.algHom_braidSum_neg_weight hx hs
        ((character hq (m + 1)).comp ((ψ.symm : _ →ₐ[k] _).comp φ)) fun i => by
          rw [AlgHom.comp_apply, AlgHom.comp_apply, hσ, AlgEquiv.coe_toAlgHom, hT, map_smul,
            character_T, hr, smul_eq_mul]
      rw [AlgHom.comp_apply, AlgHom.comp_apply, h, map_zero, map_zero, Units.mk0_val] at h1
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hs)) hn h1.symm
    · rw [smul_mul_smul_comm, ← map_mul, SkeinAlgebra.braidSum_neg_weight_mul_self hx hs, map_smul,
        smul_smul, Units.mk0_val]
      congr 1
      field_simp
      rw [← mul_pow, mul_one_div_cancel hs, one_pow]
    · rw [← hσ, smul_mul_assoc, ← map_mul, SkeinAlgebra.braidSum_neg_weight_mul_ofBraid_σ hx hs,
        map_smul, hr, smul_comm]
    · rw [← hσ, mul_smul_comm, ← map_mul, SkeinAlgebra.ofBraid_σ_mul_braidSum_neg_weight hx hs,
        map_smul, hr, smul_comm]

end Homfly
