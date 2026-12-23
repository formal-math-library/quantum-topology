/-
The cores of a winding frame and the wound family are in subordinate position.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingSurgery
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Family

/-!
# The subordinate position of the wound family

The meridian of a winding frame meets the wound longitude in one point.  Each of the other cores
meets its translate in two points and is moved to it in the middle of its band, off all other
circles.  So the cores and the wound family are in the position of a triple subordinate to a knot.

## Main result

* `FloerAnalysis.Surgery.WindingFrame.hasSubordinatePosition_wound`
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer

noncomputable section

namespace FloerAnalysis.Surgery.WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (F : WindingFrame S d)
  {δ : ℝ} {f : ℝ → ℝ}

/-- The meridian meets the wound longitude in the middle of its band. -/
theorem range_core_inter_wound_self (hf : IsShift δ f) :
    range (F.core F.μ) ∩ range (F.wound f F.μ) = {F.band F.μ (F.s₀ + f 0, 0)} := by
  refine subset_antisymm ?_ (singleton_subset_iff.2
    ⟨⟨Circle.exp (F.s₀ + f 0), F.core_exp _ _⟩, Circle.exp 0, F.wound_self_exp f (by simp)⟩)
  rintro _ ⟨⟨v, rfl⟩, u, hu⟩
  obtain ⟨-, s, r, rfl, -, h⟩ := wound_core_cases hf hu
  rcases h with ⟨h, -⟩ | ⟨-, rfl, -⟩
  · exact absurd rfl h
  · rw [mem_singleton_iff, ← hu, F.wound_self_exp f (by simp)]

/-- The other cores meet their translates at the two ends of a diameter. -/
theorem range_core_inter_wound (hf : IsShift δ f) {i : Fin d} (hi : i ≠ F.μ) :
    range (F.core i) ∩ range (F.wound f i) = {F.band i (0, 0), F.band i (π, 0)} := by
  have h0 : translateHeight 0 = 0 := by simp [translateHeight]
  have hπ : translateHeight π = 0 := by simp [translateHeight]
  refine subset_antisymm ?_ (insert_subset_iff.2 ⟨⟨⟨Circle.exp 0, F.core_exp _ _⟩, Circle.exp 0,
    by rw [F.wound_exp f hi, h0]⟩, singleton_subset_iff.2 ⟨⟨Circle.exp π, F.core_exp _ _⟩,
      Circle.exp π, by rw [F.wound_exp f hi, hπ]⟩⟩)
  rintro _ ⟨⟨v, rfl⟩, u, hu⟩
  obtain ⟨-, s, r, rfl, -, h⟩ := wound_core_cases hf hu
  rcases h with ⟨-, hs, -⟩ | ⟨h, -⟩
  · rw [← hu, F.wound_exp f hi, hs]
    rw [translateHeight, div_eq_zero_iff, Real.sin_eq_zero_iff] at hs
    obtain ⟨n, rfl⟩ := hs.resolve_right (by norm_num)
    rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
    · refine Or.inl ?_
      rw [← (F.isBand i).periodic_int k 0, show ((2 * k : ℤ) : ℝ) * π = 0 + k * (2 * π) by
        push_cast; ring]
    · refine Or.inr ?_
      rw [mem_singleton_iff, ← (F.isBand i).periodic_int k π,
        show ((2 * k + 1 : ℤ) : ℝ) * π = π + k * (2 * π) by push_cast; ring]
  · exact absurd h hi

/-- **The cores and the wound family are in subordinate position** for every point off the middles
of the other bands. -/
theorem hasSubordinatePosition_wound [RiemannSurface S] (hf : IsShift δ f) {w : S}
    (hw : ∀ i, i ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 4 → F.band i p ≠ w) :
    HasSubordinatePosition F.core (F.wound f) w 1 := by
  have hsm := fun s => (translateHeight_spec.2.2 s).trans_lt (by norm_num : (1 / 4 : ℝ) < 1)
  refine ⟨1, {F.μ}, rfl, fun i j hij => disjoint_left.2 ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rintro _ ⟨v, rfl⟩ ⟨u, hu⟩
    exact hij (wound_core_cases hf hu).1
  · obtain rfl := Finset.mem_singleton.1 hi
    rw [Equiv.Perm.one_apply, F.range_core_inter_wound_self hf, ncard_singleton]
  · rw [Finset.mem_singleton] at hi
    rw [Equiv.Perm.one_apply, F.range_core_inter_wound hf hi]
    refine ⟨ncard_pair fun h => ?_, ?_⟩
    · obtain ⟨-, k, hk⟩ := (F.isBand i).injective _ _ (by simp) (by simp) h
      have h1 : (-1 : ℝ) = 2 * k := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
      have h2 : (-1 : ℤ) = 2 * k := by exact_mod_cast h1
      omega
    · have hgc := continuous_graphCircle_mul (F.isBand i) translateHeight_spec.1.continuous
        translateHeight_spec.2.1
      have hex : ∀ r s : ℝ, graphCircle (F.band i) (fun x => r * translateHeight x)
          (Circle.exp s) = F.band i (s, r * translateHeight s) := fun r s =>
        Manifold.circleDescent_exp ((F.isBand i).periodic_graph
          (h := fun x => r * translateHeight x) fun x =>
            congrArg (r * ·) (translateHeight_spec.2.1 x)) s
      have h1 : (fun u => graphCircle (F.band i)
          (fun x => ((1 : unitInterval) : ℝ) * translateHeight x) u) = F.wound f i :=
          funext fun u => by
        obtain ⟨s, rfl⟩ := Circle.exp_surjective u
        rw [hex, F.wound_exp f hi, Icc.coe_one, one_mul]
      refine ⟨fun p => graphCircle (F.band i) (fun x => (p.1 : ℝ) * translateHeight x) p.2,
        hgc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd), fun u => ?_,
        ?_, ?_, ?_⟩
      · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
        exact (hex _ s).trans (by rw [Icc.coe_zero, zero_mul, F.core_exp])
      · show Injective fun u => graphCircle (F.band i)
          (fun x => ((1 : unitInterval) : ℝ) * translateHeight x) u
        rw [h1, wound, update_of_ne hi]
        exact ((F.isBand i).isSmoothEmbedding_graph translateHeight_spec.1 translateHeight_spec.2.1
          hsm).isEmbedding.injective
      · exact congrArg range h1
      · rintro ⟨r, u⟩
        obtain ⟨s, rfl⟩ := Circle.exp_surjective u
        have hr : |(r : ℝ) * translateHeight s| ≤ 1 / 4 := by
          rw [abs_mul, abs_of_nonneg r.2.1]
          exact (mul_le_of_le_one_left (abs_nonneg _) r.2.2).trans (translateHeight_spec.2.2 s)
        simp only [hex]
        rintro (h | h | h)
        · exact hw i hi _ hr h
        · simp only [otherCircles, empty_union, mem_iUnion] at h
          obtain ⟨j, hj, v, hv⟩ := h
          obtain ⟨x, -, hx⟩ := F.exists_core_eq j v
          exact hj (F.band_disjoint j i _ _ (by simp) (hr.trans_lt (by norm_num))
            (hx.symm.trans hv))
        · simp only [otherCircles, empty_union, mem_iUnion] at h
          obtain ⟨j, hj, v, hv⟩ := h
          rcases F.wound_cases hf j v with ⟨-, x, -, hx⟩ | ⟨-, θ, hθ, -, hx⟩ | ⟨-, -, hx⟩ <;>
            rw [hx] at hv
          · exact hj (F.band_disjoint j i _ _ (hsm x) (hr.trans_lt (by norm_num)) hv)
          · exact hi (F.band_disjoint F.μ i _ _ hθ (hr.trans_lt (by norm_num)) hv).symm
          · exact F.long_notMem_band i _ v hi (hr.trans_lt (by norm_num)) hv

end FloerAnalysis.Surgery.WindingFrame

end
