/-
Normal trivialisations that lie on one side.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Aligned normal trivialisations

Two linear maps onto the plane with the same kernel are aligned when the symmetric part of the
change from one to the other is positive.  The maps aligned with a given one form a convex set, so
a continuous normal trivialisation of a family of curves is replaced up to a straight path by the
derivative of a smooth function, and functions with this property glue by partitions of unity.

## Main definitions

* `HigherFusion.AreAligned A ν`: the maps `A` and `ν` are aligned.

## Main results

* `HigherFusion.AreAligned.combination`: straight paths of aligned maps stay aligned.
* `HigherFusion.eventually_areAligned`: alignment persists along continuous families.
-/

open Filter Topology

noncomputable section

namespace HigherFusion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
  {A B ν : E →L[ℝ] Fin n → ℝ}

/-- Two maps onto the coordinate space are aligned: they have the same kernel, and at each vector
outside it their values have positive scalar product. -/
def AreAligned (A ν : E →L[ℝ] Fin n → ℝ) : Prop :=
  (∀ v, ν v = 0 → A v = 0) ∧ ∀ v, ν v ≠ 0 → 0 < ∑ i, A v i * ν v i

/-- A map is aligned with itself. -/
theorem AreAligned.refl (ν : E →L[ℝ] Fin n → ℝ) : AreAligned ν ν := by
  refine ⟨fun _ h => h, fun v hv => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩

/-- Aligned maps have the same kernel. -/
theorem AreAligned.eq_zero_iff (h : AreAligned A ν) {v : E} : A v = 0 ↔ ν v = 0 :=
  ⟨fun hA => by_contra fun hν => (h.2 v hν).ne' (by simp [hA]), h.1 v⟩

/-- Alignment is symmetric. -/
theorem AreAligned.symm (h : AreAligned A ν) : AreAligned ν A :=
  ⟨fun _ hv => h.eq_zero_iff.1 hv, fun v hv =>
    (h.2 v fun hν => hv (h.1 v hν)).trans_le (Finset.sum_le_sum fun _ _ => (mul_comm _ _).le)⟩

/-- The maps aligned with a given one form a convex set. -/
theorem convex_setOf_areAligned (ν : E →L[ℝ] Fin n → ℝ) :
    Convex ℝ {A : E →L[ℝ] Fin n → ℝ | AreAligned A ν} := by
  intro A hA B hB a b ha hb hab
  refine ⟨fun v hv => by simp [hA.1 v hv, hB.1 v hv], fun v hv => ?_⟩
  have h : ∑ i, (a • A + b • B) v i * ν v i =
      a * ∑ i, A v i * ν v i + b * ∑ i, B v i * ν v i := by
    simp only [add_apply, smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, Finset.mul_sum]
  rw [h]
  rcases lt_or_eq_of_le ha with ha' | rfl
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hA.2 v hv)) (mul_nonneg hb (hB.2 v hv).le)
  · rw [show b = 1 by linarith]
    simpa using hB.2 v hv

/-- A straight path between aligned maps is aligned with both ends. -/
theorem AreAligned.combination (h : AreAligned A ν) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    AreAligned ((1 - t) • ν + t • A) ν ∧ AreAligned A ((1 - t) • ν + t • A) :=
  ⟨convex_setOf_areAligned ν (AreAligned.refl ν) h (sub_nonneg.2 ht₁) ht₀ (sub_add_cancel 1 t),
    (convex_setOf_areAligned A h.symm (AreAligned.refl A) (sub_nonneg.2 ht₁) ht₀
      (sub_add_cancel 1 t)).symm⟩

/-- A map aligned with an onto map is onto, on every subspace on which that map is. -/
theorem AreAligned.surjective {F : Type*} [AddCommGroup F] [Module ℝ F] (h : AreAligned A ν)
    (P : F →ₗ[ℝ] E) (hP : Function.Surjective fun v => ν (P v)) :
    Function.Surjective fun v => A (P v) := by
  obtain ⟨S, hS⟩ := (ν.toLinearMap.comp P).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hP)
  have hinj : Function.Injective ((A.toLinearMap.comp P).comp S) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    exact (LinearMap.congr_fun hS w).symm.trans (h.eq_zero_iff.1 hw)
  intro w
  obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective hinj w
  exact ⟨S u, hu⟩

/-- Along continuous families with the kernels of the second contained in those of the first,
alignment persists near a point at which the second is onto. -/
theorem eventually_areAligned {X : Type*} [TopologicalSpace X] {a b : X → E →L[ℝ] Fin n → ℝ}
    {s : Set X} {x : X} (ha : ContinuousWithinAt a s x) (hb : ContinuousWithinAt b s x)
    (hb₀ : Function.Surjective (b x)) (h : AreAligned (a x) (b x))
    (hker : ∀ᶠ y in 𝓝[s] x, ∀ v, b y v = 0 → a y v = 0) :
    ∀ᶠ y in 𝓝[s] x, AreAligned (a y) (b y) := by
  obtain ⟨R, hR⟩ := (b x).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hb₀)
  let R' : (Fin n → ℝ) →L[ℝ] E := LinearMap.toContinuousLinearMap R
  have hR' : ∀ w, b x (R' w) = w := fun w => LinearMap.congr_fun hR w
  have hunit : ∀ᶠ y in 𝓝[s] x, IsUnit ((b y).comp R') := by
    have h1 : IsUnit ((b x).comp R') := by
      rw [show (b x).comp R' = 1 from ContinuousLinearMap.ext hR']
      exact isUnit_one
    exact (hb.clm_comp continuousWithinAt_const).preimage_mem_nhdsWithin
      (Units.isOpen.mem_nhds h1)
  have hsphere : ∀ᶠ y in 𝓝[s] x, ∀ w ∈ Metric.sphere (0 : Fin n → ℝ) 1,
      0 < ∑ i, a y (R' w) i * b y (R' w) i := by
    let q : (E →L[ℝ] Fin n → ℝ) × (E →L[ℝ] Fin n → ℝ) → (Fin n → ℝ) → ℝ :=
      fun p w => ∑ i, p.1 (R' w) i * p.2 (R' w) i
    have hq : ∀ᶠ p in 𝓝 (a x, b x), ∀ w ∈ Metric.sphere (0 : Fin n → ℝ) 1, 0 < q p w := by
      refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun w hw => ?_
      have hc : Continuous fun z : ((E →L[ℝ] Fin n → ℝ) × (E →L[ℝ] Fin n → ℝ)) ×
          (Fin n → ℝ) => q z.1 z.2 :=
        continuous_finsetSum _ fun i _ => by fun_prop
      refine hc.continuousAt.eventually (isOpen_Ioi.mem_nhds (h.2 _ ?_))
      rw [hR']
      exact ne_zero_of_mem_unit_sphere ⟨w, hw⟩
    exact (ha.prodMk hb).eventually hq
  filter_upwards [hunit, hsphere, hker] with y hu hs hk
  refine ⟨hk, fun v hv => ?_⟩
  obtain ⟨u, hu'⟩ := hu
  set w := (u.inv : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) (b y v)
  have hw : b y (R' w) = b y v := by
    have := DFunLike.congr_fun u.val_inv (b y v)
    rw [hu'] at this
    exact this
  have ha' : a y (R' w) = a y v := by
    have := hk (R' w - v) (by rw [map_sub, hw, sub_self])
    rwa [map_sub, sub_eq_zero] at this
  have hw0 : w ≠ 0 := fun h0 => hv (by rw [← hw, h0, map_zero, map_zero])
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have := hs (‖w‖⁻¹ • w) (by simp [norm_smul, hn.ne'])
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, hw, ha'] at this
  rw [Finset.sum_congr rfl (g := fun i => ‖w‖⁻¹ ^ 2 * (a y v i * b y v i)) fun i _ => by ring,
    ← Finset.mul_sum] at this
  exact (pos_iff_pos_of_mul_pos this).1 (by positivity)

end HigherFusion
