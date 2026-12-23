import Canon.Lemmas.FoundationalLemmas.Isocrystal.Slope

/-!
# The slope decomposition of an isocrystal with two slopes

The plane `L × L` with Frobenius `(a, b) ↦ (σ a, p σ b)` is the sum of its first axis, of slope
`0`, and its second, of slope `1`, and has no part of another slope.

## Main results

* `FoundationalLemmas.Isocrystal.slopeSubspace_mixedSlope`
-/

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open WittVector
open scoped Isocrystal

namespace FoundationalLemmas.Isocrystal

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]

/-- A plane with the Frobenius `(a, b) ↦ (σ a, p σ b)`, of slopes `0` and `1`. -/
def MixedSlope : Type := K(p, k) × K(p, k)

/-- The additive group of the plane. -/
instance : AddCommGroup (MixedSlope p k) := inferInstanceAs (AddCommGroup (K(p, k) × K(p, k)))

/-- The vector space structure of the plane. -/
instance : Module K(p, k) (MixedSlope p k) :=
  inferInstanceAs (Module K(p, k) (K(p, k) × K(p, k)))

/-- The plane of slopes `0` and `1` as an isocrystal. -/
instance : WittVector.Isocrystal p k (MixedSlope p k) :=
  { (inferInstance : Module K(p, k) (MixedSlope p k)) with
    frob :=
      { toFun := fun x => (φ(p, k) x.1, (p : K(p, k)) * φ(p, k) x.2)
        invFun := fun y => ((FractionRing.frobenius p k).symm y.1,
          (FractionRing.frobenius p k).symm ((p : K(p, k))⁻¹ * y.2))
        map_add' := fun x y => Prod.ext (map_add _ x.1 y.1)
          ((congrArg _ (map_add _ x.2 y.2)).trans (mul_add _ _ _))
        map_smul' := fun c x => Prod.ext (map_mul _ c x.1)
          ((congrArg _ (map_mul _ c x.2)).trans (mul_left_comm _ _ _))
        left_inv := fun x => Prod.ext ((FractionRing.frobenius p k).symm_apply_apply x.1)
          ((congrArg _ (inv_mul_cancel_left₀ (FractionRing.p_nonzero p k) _)).trans
            ((FractionRing.frobenius p k).symm_apply_apply x.2))
        right_inv := fun y => Prod.ext ((FractionRing.frobenius p k).apply_symm_apply y.1)
          ((congrArg _ ((FractionRing.frobenius p k).apply_symm_apply _)).trans
            (mul_inv_cancel_left₀ (FractionRing.p_nonzero p k) _)) } }

variable {p k}

/-- A slope subspace other than that of slope `0` lies in the second axis. -/
theorem fst_eq_zero_of_mem_slopeSubspace {q : ℚ} (hq : q ≠ 0) {x : MixedSlope p k}
    (hx : x ∈ WittVector.Isocrystal.slopeSubspace p k (MixedSlope p k) q) : x.1 = 0 := by
  let f : WittVector.IsocrystalHom p k (MixedSlope p k) (StandardOneDimIsocrystal p k 0) :=
    { toLinearMap := LinearMap.fst K(p, k) K(p, k) K(p, k)
      frob_equivariant := fun y => by
        rw [StandardOneDimIsocrystal.frobenius_apply, zpow_zero, one_smul]
        rfl }
  have h := map_mem_slopeSubspace f q hx
  rw [slopeSubspace_standardOneDim_eq_bot p k 0 q (by simpa using hq)] at h
  exact h

/-- A slope subspace other than that of slope `1` lies in the first axis. -/
theorem snd_eq_zero_of_mem_slopeSubspace {q : ℚ} (hq : q ≠ 1) {x : MixedSlope p k}
    (hx : x ∈ WittVector.Isocrystal.slopeSubspace p k (MixedSlope p k) q) : x.2 = 0 := by
  let f : WittVector.IsocrystalHom p k (MixedSlope p k) (StandardOneDimIsocrystal p k 1) :=
    { toLinearMap := LinearMap.snd K(p, k) K(p, k) K(p, k)
      frob_equivariant := fun y => by
        rw [StandardOneDimIsocrystal.frobenius_apply, zpow_one]
        rfl }
  have h := map_mem_slopeSubspace f q hx
  rw [slopeSubspace_standardOneDim_eq_bot p k 1 q (by simpa using hq)] at h
  exact h

/-- The plane of slopes `0` and `1` has its axes as slope subspaces and no other. -/
theorem slopeSubspace_mixedSlope :
    (∀ x : MixedSlope p k,
        x ∈ WittVector.Isocrystal.slopeSubspace p k (MixedSlope p k) 0 ↔ x.2 = 0) ∧
      (∀ x : MixedSlope p k,
        x ∈ WittVector.Isocrystal.slopeSubspace p k (MixedSlope p k) 1 ↔ x.1 = 0) ∧
      ∀ q : ℚ, q ≠ 0 → q ≠ 1 →
        WittVector.Isocrystal.slopeSubspace p k (MixedSlope p k) q = ⊥ := by
  have h₀ : (show MixedSlope p k from ((1 : K(p, k)), 0)) ∈
      WittVector.Isocrystal.slopeSubspace p k (MixedSlope p k) 0 := by
    refine mem_slopeSubspace_of_fixed _ ?_
    rw [slopeOperator_apply, Rat.den_zero, Rat.num_zero, neg_zero, zpow_zero, one_smul,
      Function.iterate_one]
    exact Prod.ext (map_one _) (by change (p : K(p, k)) * φ(p, k) 0 = 0; rw [map_zero, mul_zero])
  have h₁ : (show MixedSlope p k from (0, (1 : K(p, k)))) ∈
      WittVector.Isocrystal.slopeSubspace p k (MixedSlope p k) 1 := by
    refine mem_slopeSubspace_of_fixed _ ?_
    rw [slopeOperator_apply, Rat.den_one, Rat.num_one, Function.iterate_one, zpow_neg_one]
    exact Prod.ext (by change (p : K(p, k))⁻¹ * φ(p, k) 0 = 0; rw [map_zero, mul_zero])
      (by
        change (p : K(p, k))⁻¹ * ((p : K(p, k)) * φ(p, k) 1) = 1
        rw [map_one, mul_one, inv_mul_cancel₀ (FractionRing.p_nonzero p k)])
  refine ⟨fun x => ⟨snd_eq_zero_of_mem_slopeSubspace zero_ne_one, fun h => ?_⟩,
    fun x => ⟨fst_eq_zero_of_mem_slopeSubspace one_ne_zero, fun h => ?_⟩,
    fun q hq₀ hq₁ => (Submodule.eq_bot_iff _).2 fun x hx =>
      Prod.ext (fst_eq_zero_of_mem_slopeSubspace hq₀ hx)
        (snd_eq_zero_of_mem_slopeSubspace hq₁ hx)⟩
  · have hx : x = x.1 • (show MixedSlope p k from ((1 : K(p, k)), 0)) :=
      Prod.ext (mul_one x.1).symm (h.trans (mul_zero x.1).symm)
    exact hx ▸ Submodule.smul_mem _ x.1 h₀
  · have hx : x = x.2 • (show MixedSlope p k from (0, (1 : K(p, k)))) :=
      Prod.ext (h.trans (mul_zero x.2).symm) (mul_one x.2).symm
    exact hx ▸ Submodule.smul_mem _ x.2 h₁

end FoundationalLemmas.Isocrystal

end
