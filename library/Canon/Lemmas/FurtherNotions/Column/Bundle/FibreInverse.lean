/-
Families of increasing functions of the unit interval and their inverses.
-/
import Canon.Lemmas.Manifold.ParametrisationInverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The inverses of a smooth family of increasing functions of the unit interval

Let `k (v, ·)`, for `v` in an open set `V`, be functions of `[0, 1]` with positive derivative and
with the values `0` at `0` and `1` at `1`, which depend smoothly on `v` too.  They are bijections of
`[0, 1]`, and their inverses depend smoothly on `v` and the value, up to the end points of `[0, 1]`.

## Main results

* `FurtherNotions.Column.exists_contDiffOn_fibreInverse`: the inverses form a smooth family.
-/

open Set Filter Topology
open scoped ContDiff

namespace FurtherNotions.Column

/-- A function of `[0, 1]` with positive derivative, with the values `0` at `0` and `1` at `1`, is
strictly increasing and maps `[0, 1]` onto itself. -/
theorem strictMonoOn_and_image_eq {g : ℝ → ℝ} (h0 : g 0 = 0) (h1 : g 1 = 1)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ∃ d, 0 < d ∧ HasDerivWithinAt g d (Icc 0 1) t) :
    StrictMonoOn g (Icc 0 1) ∧ g '' Icc 0 1 = Icc 0 1 := by
  have hc : ContinuousOn g (Icc 0 1) := fun t ht => by
    obtain ⟨d, -, hd⟩ := hg t ht
    exact hd.continuousWithinAt
  have hm : StrictMonoOn g (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hc fun t ht => ?_
    obtain ⟨d, hd, hgd⟩ := hg t (interior_subset ht)
    rw [(hgd.hasDerivAt (mem_interior_iff_mem_nhds.1 ht)).deriv]
    exact hd
  refine ⟨hm, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have h2 := hm.monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1
    have h3 := hm.monotoneOn ht (right_mem_Icc.2 zero_le_one) ht.2
    rw [h0] at h2
    rw [h1] at h3
    exact ⟨h2, h3⟩
  · have h2 := intermediate_value_Icc zero_le_one hc
    rwa [h0, h1] at h2

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

/-- **The inverses of a smooth family of increasing functions of `[0, 1]` form a smooth family**,
up to the end points of `[0, 1]`. -/
theorem exists_contDiffOn_fibreInverse {V : Set P} (hV : IsOpen V) {k : P × ℝ → ℝ}
    (hk : ContDiffOn ℝ ∞ k (V ×ˢ Icc 0 1)) (h0 : ∀ v ∈ V, k (v, 0) = 0)
    (h1 : ∀ v ∈ V, k (v, 1) = 1)
    (hd : ∀ v ∈ V, ∀ t ∈ Icc (0 : ℝ) 1, ∃ d, 0 < d ∧
      HasDerivWithinAt (fun t => k (v, t)) d (Icc 0 1) t) :
    ∃ ψ : P × ℝ → ℝ, ContDiffOn ℝ ∞ ψ (V ×ˢ Icc 0 1) ∧ ∀ v ∈ V, ∀ t ∈ Icc (0 : ℝ) 1,
      ψ (v, t) ∈ Icc (0 : ℝ) 1 ∧ k (v, ψ (v, t)) = t := by
  classical
  have hex : ∀ z : P × ℝ, ∃ t, z ∈ V ×ˢ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 ∧ k (z.1, t) = z.2 := by
    intro z
    by_cases hz : z ∈ V ×ˢ Icc (0 : ℝ) 1
    · have h2 : z.2 ∈ (fun t => k (z.1, t)) '' Icc 0 1 := by
        rw [(strictMonoOn_and_image_eq (h0 _ hz.1) (h1 _ hz.1) (hd _ hz.1)).2]
        exact hz.2
      obtain ⟨t, ht, hkt⟩ := h2
      exact ⟨t, fun _ => ⟨ht, hkt⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose ψ hψ using hex
  have hmono : ∀ v ∈ V, StrictMonoOn (fun t => k (v, t)) (Icc 0 1) := fun v hv =>
    (strictMonoOn_and_image_eq (h0 v hv) (h1 v hv) (hd v hv)).1
  -- the inverse is continuous
  have hcont : ContinuousOn ψ (V ×ˢ Icc 0 1) := by
    intro z hz
    have hka : ∀ a ∈ Icc (0 : ℝ) 1, Tendsto (fun y : P × ℝ => k (y.1, a)) (𝓝[V ×ˢ Icc 0 1] z)
        (𝓝 (k (z.1, a))) := fun a ha => by
      have h2 : ContinuousWithinAt (fun y : P × ℝ => k (y.1, a)) (V ×ˢ Icc 0 1) z :=
        (hk.continuousOn (z.1, a) ⟨hz.1, ha⟩).comp (f := fun y : P × ℝ => (y.1, a))
          (by fun_prop) fun y hy => ⟨hy.1, ha⟩
      exact h2
    have hsnd : Tendsto (fun y : P × ℝ => y.2) (𝓝[V ×ˢ Icc 0 1] z) (𝓝 z.2) :=
      continuous_snd.continuousWithinAt
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rcases lt_or_ge a 0 with ha0 | ha0
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact ha0.trans_le (hψ y hy).1.1
      · have haI : a ∈ Icc (0 : ℝ) 1 := ⟨ha0, ha.le.trans (hψ z hz).1.2⟩
        have h2 : k (z.1, a) < z.2 := by
          rw [← (hψ z hz).2]
          exact hmono _ hz.1 haI (hψ z hz).1 ha
        filter_upwards [(hka a haI).eventually_lt hsnd h2, self_mem_nhdsWithin] with y hy hyS
        rw [← (hψ y hyS).2] at hy
        exact (hmono _ hyS.1).lt_iff_lt haI (hψ y hyS).1 |>.1 hy
    · rcases lt_or_ge 1 a with ha1 | ha1
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hψ y hy).1.2.trans_lt ha1
      · have haI : a ∈ Icc (0 : ℝ) 1 := ⟨(hψ z hz).1.1.trans ha.le, ha1⟩
        have h2 : z.2 < k (z.1, a) := by
          rw [← (hψ z hz).2]
          exact hmono _ hz.1 (hψ z hz).1 haI ha
        filter_upwards [hsnd.eventually_lt (hka a haI) h2, self_mem_nhdsWithin] with y hy hyS
        rw [← (hψ y hyS).2] at hy
        exact (hmono _ hyS.1).lt_iff_lt (hψ y hyS).1 haI |>.1 hy
  refine ⟨ψ, ?_, fun v hv t ht => hψ (v, t) ⟨hv, ht⟩⟩
  -- the map of the product
  have hS : UniqueDiffOn ℝ (V ×ˢ Icc (0 : ℝ) 1) :=
    hV.uniqueDiffOn.prod (uniqueDiffOn_Icc zero_lt_one)
  have hf : ContDiffOn ℝ ∞ (fun z : P × ℝ => (z.1, k z)) (V ×ˢ Icc 0 1) :=
    contDiff_fst.contDiffOn.prodMk hk
  have hg : ContDiffOn ℝ ∞ (fun z : P × ℝ => (z.1, ψ z)) (V ×ˢ Icc 0 1) := by
    intro z hz
    have hm : (z.1, ψ z) ∈ V ×ˢ Icc (0 : ℝ) 1 := ⟨hz.1, (hψ z hz).1⟩
    refine hf.contDiffWithinAt_of_leftInverse (by simp) hS (continuousOn_fst.prodMk hcont)
      (fun y hy => ⟨hy.1, (hψ y hy).1⟩) (fun y hy => Prod.ext rfl (hψ y hy).2) hz ?_
    -- the derivative is invertible
    obtain ⟨d, hd0, hdk⟩ := hd z.1 hz.1 (ψ z) (hψ z hz).1
    have hkd := ((hk _ hm).differentiableWithinAt (by simp)).hasFDerivWithinAt
    set L := fderivWithin ℝ k (V ×ˢ Icc 0 1) (z.1, ψ z)
    have hL : L (0, 1) = d := by
      have h2 : HasDerivWithinAt (fun t : ℝ => (z.1, t)) ((0 : P), (1 : ℝ)) (Icc 0 1) (ψ z) :=
        (hasDerivWithinAt_const _ _ _).prodMk (hasDerivWithinAt_id _ _)
      have h3 := hkd.comp_hasDerivWithinAt (ψ z) h2 fun t ht => ⟨hz.1, ht⟩
      exact (uniqueDiffOn_Icc zero_lt_one _ (hψ z hz).1).eq_deriv _ h3 hdk
    have hfd : fderivWithin ℝ (fun z : P × ℝ => (z.1, k z)) (V ×ˢ Icc 0 1) (z.1, ψ z) =
        (ContinuousLinearMap.fst ℝ P ℝ).prod L :=
      (hasFDerivWithinAt_fst.prodMk hkd).fderivWithin (hS _ hm)
    have hLp : ∀ w : P × ℝ, L w = L (w.1, 0) + w.2 * d := fun w => by
      have h2 : w = (w.1, 0) + w.2 • ((0 : P), (1 : ℝ)) := by
        ext <;> simp
      conv_lhs => rw [h2, map_add, map_smul, hL, smul_eq_mul]
    refine ⟨ContinuousLinearEquiv.equivOfInverse ((ContinuousLinearMap.fst ℝ P ℝ).prod L)
      ((ContinuousLinearMap.fst ℝ P ℝ).prod (d⁻¹ • (ContinuousLinearMap.snd ℝ P ℝ -
        L ∘L ((ContinuousLinearMap.inl ℝ P ℝ) ∘L ContinuousLinearMap.fst ℝ P ℝ)))) (fun w => ?_)
      fun w => ?_, by rw [hfd]; rfl⟩
    · refine Prod.ext rfl ?_
      show d⁻¹ * (L w - L (w.1, 0)) = w.2
      rw [hLp w, add_sub_cancel_left, mul_comm w.2, inv_mul_cancel_left₀ hd0.ne']
    · refine Prod.ext rfl ?_
      show L (w.1, d⁻¹ * (w.2 - L (w.1, 0))) = w.2
      rw [hLp]
      field_simp
      ring
  exact contDiff_snd.comp_contDiffOn hg

end FurtherNotions.Column
