/-
The plus homology of a graded complex and its folded complex.
-/
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.Flavours
import Canon.Lemmas.HeegaardFloer.TowerDuality

/-!
# The plus homology from the folded complex

Over the integers the folded complex of counts that lower the degree by one is exact when `HF⁺` is
finitely generated, and `HF⁺` has no towers when two kills the folded homology.

## Main results

* `FloerAnalysis.GradedTower.mem_range_folded_of_finite`: finite `HF⁺` makes the folded complex
  exact.
* `FloerAnalysis.GradedTower.hasNoTowers_of_folded`: the condition for `HF⁺` to have no towers.
-/

open scoped Polynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis.PolynomialHomology
open FloerAnalysis.FlavourLevels

noncomputable section

namespace FloerAnalysis.GradedTower

section Ring

variable {R : Type*} [CommRing R] {G : Type*} {c : G → G → ℤ → R} {M : G → ℤ}

/-- A coordinate of `U` applied to a chain, when the level above is one of the levels. -/
private theorem lowerLevel_apply_of_mem {L : Set ℤ} (v : G × L →₀ R) (y : G) (i : L)
    (h : (i : ℤ) + 1 ∈ L) : lowerLevel R G L v (y, i) = v (y, ⟨(i : ℤ) + 1, h⟩) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hf, hg]
  | single p r =>
    obtain ⟨x, k⟩ := p
    simp only [lowerLevel, Finsupp.linearCombination_single]
    by_cases hk : (k : ℤ) - 1 ∈ L
    · rw [dif_pos hk, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply,
        Finsupp.single_apply]
      refine if_congr ?_ rfl rfl
      simp only [Prod.mk.injEq, Subtype.ext_iff]
      exact and_congr_right fun _ => by omega
    · have hne : (x, k) ≠ (y, (⟨(i : ℤ) + 1, h⟩ : L)) := fun e => hk (by
        have e' : (k : ℤ) = (i : ℤ) + 1 := congrArg (fun q : G × L => (q.2 : ℤ)) e
        rw [e', add_sub_cancel_right]
        exact i.2)
      rw [dif_neg hk, smul_zero, Finsupp.zero_apply, Finsupp.single_apply, if_neg hne]

/-- The variable commutes with the quotient map. -/
theorem projection_lowerLevel (v : G × Flavour.infinity.levels →₀ R) :
    plusProjection R G (lowerLevel R G _ v) = lowerLevel R G _ (plusProjection R G v) := by
  refine Finsupp.ext fun ⟨y, i⟩ => ?_
  have hi : (0 : ℤ) ≤ i := i.2
  rw [projection_apply]
  refine (lowerLevel_apply_of_mem v y ⟨(i : ℤ), trivial⟩ trivial).trans ?_
  refine Eq.trans ?_ (lowerLevel_apply_of_mem (plusProjection R G v) y i
    (show (0 : ℤ) ≤ (i : ℤ) + 1 by omega)).symm
  exact Eq.symm (projection_apply ..)

variable [Finite G] (H : IsGradedBy c M)
include H

/-- The image in the plus complex of the lift of a folded cycle is a cycle. -/
theorem differential_projection_lift {k : ℤ} {v : G →₀ R}
    (hk : v ∈ Finsupp.supported R R {x | 2 ∣ k - M x}) (hv : foldedDifferential c v = 0) :
    levelDifferential c Flavour.plus.levels (plusProjection R G (liftDegree M k v)) = 0 := by
  rw [← projection_differential H, differential_lift H hk hv, map_zero]

/-- A power of the variable takes the lift of a folded cycle to that of lower degree. -/
theorem X_pow_smul_cycleClass_lift {k : ℤ} {v : G →₀ R} (hv : foldedDifferential c v = 0) (m : ℕ)
    (hk : v ∈ Finsupp.supported R R {x | 2 ∣ k + 2 * m - M x})
    (hk' : v ∈ Finsupp.supported R R {x | 2 ∣ k - M x}) :
    (X : R[X]) ^ m • cycleClass (H.commute Flavour.plus)
        (plusProjection R G (liftDegree M (k + 2 * m) v)) (differential_projection_lift H hk hv) =
      cycleClass (H.commute Flavour.plus) (plusProjection R G (liftDegree M k v))
        (differential_projection_lift H hk' hv) := by
  induction m with
  | zero =>
    rw [pow_zero, one_smul]
    exact cycleClass_eq _ (by simp)
  | succ m ih =>
    rw [pow_succ, mul_smul, X_smul_cycleClass (H.commute Flavour.plus),
      ← ih (mem_of_parity hk' (by simp))]
    congr 1
    refine cycleClass_eq _ ?_
    rw [← projection_lowerLevel, lowerLevel_lift,
      show k + 2 * ((m + 1 : ℕ) : ℤ) - 2 = k + 2 * m by push_cast; ring, sub_self]
    exact zero_mem _

end Ring

variable {G : Type*} [Finite G] {c : G → G → ℤ → ℤ} {M : G → ℤ} (H : IsGradedBy c M)
  (hsq : levelDifferential c Flavour.infinity.levels ∘ₗ
    levelDifferential c Flavour.infinity.levels = 0)

include H

/-- **If `HF⁺` is finitely generated over the integers, the folded complex is exact.** -/
theorem mem_range_folded_of_finite (h : Module.Finite ℤ (levelHomology c Flavour.plus.levels))
    {v : G →₀ ℤ} (hv : foldedDifferential c v = 0) :
    v ∈ LinearMap.range (foldedDifferential c) := by
  classical
  have : Module.Finite ℤ[X] (levelHomology c Flavour.plus.levels) :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  obtain ⟨m, hm⟩ := exists_forall_pow_smul_eq_zero (x := (X : ℤ[X]))
    (V := levelHomology c Flavour.plus.levels) fun v =>
      exists_pow_smul_eq_zero (show BddBelow Flavour.plus.levels from bddBelow_Ici) v
  obtain ⟨B, hB⟩ := (Set.finite_range M).bddAbove
  -- one parity
  have key (p : ℤ) (u : G →₀ ℤ) (hp : u ∈ Finsupp.supported ℤ ℤ {x | 2 ∣ p - M x})
      (hu : foldedDifferential c u = 0) : u ∈ LinearMap.range (foldedDifferential c) := by
    obtain ⟨k, hk, hkB⟩ : ∃ k : ℤ, 2 ∣ k - p ∧ B ≤ k := ⟨p + 2 * |B - p|, by simp, by
      have := le_abs_self (B - p)
      have := abs_nonneg (B - p)
      omega⟩
    have hk' := mem_of_parity hp hk
    have h0 := (hm _).symm.trans
      (X_pow_smul_cycleClass_lift H hu m (mem_of_parity hk' (by simp)) hk')
    have h1 := (projection_mem_range_iff H (lift_mem hk')).1
      ((cycleClass_eq_zero (H.commute Flavour.plus)).1 h0.symm)
    rw [fold_lift] at h1
    obtain ⟨t, z, ht, -, htz⟩ := exists_filter_eq_add H hk' h1
    refine ⟨z, ?_⟩
    suffices t = 0 by rw [← htz, this, zero_add]
    refine Finsupp.ext fun x => (Finsupp.mem_supported' ℤ _).1 ht x ?_
    rintro ⟨hx, hx' : 2 ∣ k - M x⟩
    exact hx ⟨hx', (hB ⟨x, rfl⟩).trans hkB⟩
  rw [← Finsupp.filter_add_filter_not v fun x => (2 : ℤ) ∣ 0 - M x]
  have h1 := folded_filter_cycle H 0 hv
  refine add_mem (key 0 _ ((Finsupp.mem_supported' ℤ _).2 fun x hx =>
    Finsupp.filter_apply_neg _ _ hx) h1) (key 1 _ ((Finsupp.mem_supported' ℤ _).2 fun x hx =>
    Finsupp.filter_apply_neg _ _ fun h => hx (show (2 : ℤ) ∣ 1 - M x by omega)) ?_)
  have h2 := congrArg (foldedDifferential c)
    (Finsupp.filter_add_filter_not v fun x => (2 : ℤ) ∣ 0 - M x)
  rwa [map_add, h1, zero_add, hv] at h2

include hsq

/-- **If two kills the folded homology, `HF⁺` has no towers.** -/
theorem hasNoTowers_of_folded (h : ∀ v : G →₀ ℤ, foldedDifferential c v = 0 →
    2 • v ∈ LinearMap.range (foldedDifferential c)) :
    HasNoTowers (levelHomology c Flavour.plus.levels) := by
  classical
  have key (v : polynomialHomology (lowerLevel ℤ G Flavour.infinity.levels)
      (levelDifferential c Flavour.infinity.levels)) : C (2 : ℤ) • v = 0 := by
    obtain ⟨x, rfl⟩ := (isInternal_piece H Flavour.infinity).2 v
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero, smul_zero]
    | add x y hx hy => rw [map_add, smul_add, hx, hy, add_zero]
    | of k x =>
      obtain ⟨z, hz, hs, hzx⟩ := exists_of_mem_piece (H.commute Flavour.infinity) x.2
      rw [DirectSum.coeAddMonoidHom_of, ← hzx, C_smul_cycleClass (H.commute Flavour.infinity),
        cycleClass_eq_zero]
      obtain ⟨w, hw⟩ := h _
        ((mapDomain_fst_levelDifferential H z).symm.trans (by rw [hz, map_zero]))
      set w' := w.filter fun x => (2 : ℤ) ∣ k + 1 - M x with hw'
      have hw₁ : w' ∈ Finsupp.supported ℤ ℤ {x | 2 ∣ k + 1 - M x} :=
        (Finsupp.mem_supported' ℤ _).2 fun x hx => Finsupp.filter_apply_neg _ _ hx
      refine ⟨liftDegree M (k + 1) w', eq_of_fold_eq (k := k) ?_ (Submodule.smul_mem _ _ hs) ?_⟩
      · have := differential_mem H (lift_mem hw₁)
        rwa [add_sub_cancel_right] at this
      · rw [mapDomain_fst_levelDifferential H, fold_lift, hw', folded_filter H, hw,
          add_sub_cancel_right, map_smul, ofNat_smul_eq_nsmul]
        exact (Finsupp.filter_eq_self_iff _ _).2 fun x hx =>
          Submodule.smul_mem _ 2 (fold_mem hs) (Finsupp.mem_support_iff.2 hx)
  exact hasNoTowers_of_infinity H.finite H.eq_zero_of_neg hsq (N := 1) fun v =>
    (congrArg (· • v) (by simp : (2 ^ 1 : ℤ[X]) = C 2)).trans (key v)

end FloerAnalysis.GradedTower

end
