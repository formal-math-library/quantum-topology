/-
Halves which overlap on their ends make up a manifold with a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Union
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.StretchedBundle

/-!
# Overlapping halves

A manifold is covered by parts of two others, which overlap in pieces of their ends.  Then it has a
metric with a long neck, whose halves are these parts.

## Main result

* `FurtherProofs.InstantonKnot.IsStretched.exists_longNeck`: the long neck.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function
open FurtherProofs.PropertyP (lateTime lateTime_lt_iff lateTime_of_ge lateTime_pos_iff
  frameDeriv_comp_real)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {n : ℕ} {T₁ : MetricFrame I₁ L (n + 1)}
  {T₂ : MetricFrame I₂ R (n + 1)} {K : Type*} {Φ : K → T₁.End J} {Φ' : K → T₂.End J}
  {g : ∀ k, (Φ k).Slice ≃ₜ (Φ' k).Slice} {a : L → M} {a' : R → M}
  {c : ∀ k, ℝ × (Φ k).Slice → M} {s : L → ℝ} {s' : R → ℝ} {r : ℝ}
  {j : OpenPartialHomeomorph L M} {j' : OpenPartialHomeomorph R M} {b : ℝ → ℝ}

/-- The points of the ends. -/
theorem exists_map_sign_mul_eq {x : L} (hx : x ∈ ⋃ k, (Φ k).map.target) :
    ∃ k, ∃ t, 0 < t ∧ ∃ y, (Φ k).map ((Φ k).sign * t, y) = x := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 hx
  refine ⟨k, (Φ k).sign * ((Φ k).map.symm x).1, ((Φ k).mem_source_map _).1
    ((Φ k).map.map_target hk), ((Φ k).map.symm x).2, ?_⟩
  rw [← mul_assoc, (Φ k).sign_mul_self, one_mul]
  exact (Φ k).map.right_inv hk

/-- The time at a place of an end. -/
theorem IsEndTime.apply_map_sign_mul (hs : IsEndTime Φ s)
    (k : K) {t : ℝ} (ht : 0 < t) (y : (Φ k).Slice) :
    s ((Φ k).map ((Φ k).sign * t, y)) = lateTime (t - 1) := by
  rw [hs.apply_map k _ (((Φ k).mem_source_sign_mul y).2 ht), ← mul_assoc, (Φ k).sign_mul_self,
    one_mul]

/-- **The long neck** of a manifold which is covered by two halves. -/
theorem IsStretched.exists_longNeck [IsManifold I ∞ M] (st : IsStretched Φ Φ' g a a' c r j j' b)
    (hΦ : AreOpposite Φ Φ' g) (hs : IsEndTime Φ s) (hs' : IsEndTime Φ' s') (hr : 0 < r)
    (hj : j.source = {x | s x < 2 * r}) (hj' : j'.source = {x | s' x < 2 * r})
    (hj1 : ContMDiffOn I₁ I ∞ j j.source) (hj2 : ContMDiffOn I I₁ ∞ j.symm j.target)
    (hj1' : ContMDiffOn I₂ I ∞ j' j'.source) (hj2' : ContMDiffOn I I₂ ∞ j'.symm j'.target)
    (hcov : j.target ∪ j'.target = univ) : ∃ hU : T₁.IsUnion I T₂ j j',
      ∃ X : LongNeck T₁ s T₂ s' hU.union r, X.left = j ∧ X.right = j' := by
  have hjc (k : K) {t : ℝ} (ht : t ∈ Ioo 3 (2 * r + 3)) (y : (Φ k).Slice) :
      j ((Φ k).map ((Φ k).sign * t, y)) =
        j' ((Φ' k).map ((Φ' k).sign * (2 * r + 6 - t), g k y)) := by
    have h1 : (Φ' k).sign * (2 * r + 6 - t) = (Φ k).sign * (t - (2 * r + 6)) := by
      rw [hΦ.sign_eq]
      ring
    rw [h1, (st.apply_map_left k t y ⟨by linarith [ht.1], ht.2⟩).2,
      (st.apply_map_right k t y ⟨ht.1, by linarith [ht.2]⟩).2]
  have hs0 (k : K) {t : ℝ} (ht : 0 < t) (y : (Φ k).Slice) :
      (Φ k).map ((Φ k).sign * t, y) ∈ j.source ↔ t < 2 * r + 3 := by
    rw [hj]
    show s _ < _ ↔ _
    rw [hs.apply_map_sign_mul k ht, lateTime_lt_iff (by linarith)]
    constructor <;> intro h <;> linarith
  have hs0' (k : K) {t : ℝ} (ht : 0 < t) (y : (Φ' k).Slice) :
      (Φ' k).map ((Φ' k).sign * t, y) ∈ j'.source ↔ t < 2 * r + 3 := by
    rw [hj']
    show s' _ < _ ↔ _
    rw [hs'.apply_map_sign_mul k ht, lateTime_lt_iff (by linarith)]
    constructor <;> intro h <;> linarith
  have hU : T₁.IsUnion I T₂ j j' := by
    refine ⟨hj1, hj2, hj1', hj2', hcov, ?_⟩
    refine (st.isIdentification (F₁ := .trivial T₁ ℝ) (F₂ := .trivial T₂ ℝ)
      (B := fun k => .trivial (Φ k).frame ℝ) (B' := fun k => .trivial (Φ' k).frame ℝ)
        hΦ (fun k => ?_) (fun k => ?_)
          fun k => (hΦ.isIdentification k).trivial).toIsIdentification
    · rw [MetricBundle.cylinder_trivial]
      exact (Φ k).isIdentification.trivial
    · rw [MetricBundle.cylinder_trivial]
      exact (Φ' k).isIdentification.trivial
  -- the time on the necks
  classical
  set σ : M → ℝ := fun p => if p ∈ j.target then s (j.symm p) - r else r - s' (j'.symm p) with hσ
  have hσ1 {x : L} (hx : x ∈ j.source) : σ (j x) = s x - r := by
    rw [hσ]
    simp only [j.map_source hx, if_true, j.left_inv hx]
  have hσ2 {x : R} (hx : x ∈ j'.source) : σ (j' x) = r - s' x := by
    by_cases hp : j' x ∈ j.target
    · obtain ⟨z, hz, he⟩ : ∃ z ∈ j.source, j z = j' x :=
        ⟨j.symm (j' x), j.map_target hp, j.right_inv hp⟩
      obtain ⟨k, t, ht, y, rfl⟩ := st.exists_of_mem_source z
        ⟨hz, by simpa [he] using j'.map_source hx⟩
      have h1 : 0 < 2 * r + 6 - t := by linarith [ht.2]
      obtain rfl : x = (Φ' k).map ((Φ' k).sign * (2 * r + 6 - t), g k y) :=
        j'.injOn hx ((hs0' k h1 _).2 (by linarith [ht.1])) (he.symm.trans (hjc k ht y))
      rw [← he, hσ1 hz, hs.apply_map_sign_mul k (by linarith [ht.1]), hs'.apply_map_sign_mul k h1,
        lateTime_of_ge (by linarith [ht.1]), lateTime_of_ge (by linarith [ht.2])]
      ring
    · rw [hσ]
      simp only [hp, if_false, j'.left_inv hx]
  have hσ3 : hU.union.IsNeckTime σ := by
    have h1 {p : M} (hp : p ∈ j.target) : σ =ᶠ[𝓝 p] fun q => s (j.symm q) - r := by
      filter_upwards [j.open_target.mem_nhds hp] with q hq using if_pos hq
    have h2 {p : M} (hp : p ∈ j'.target) : σ =ᶠ[𝓝 p] fun q => r - s' (j'.symm q) := by
      filter_upwards [j'.open_target.mem_nhds hp] with q hq
      rw [← hσ2 (j'.map_target hq), j'.right_inv hq]
    have h3 : ContMDiff I 𝓘(ℝ) ∞ σ := fun p => by
      rcases hcov.ge (mem_univ p) with hp | hp
      · exact (((hs.contMDiff _).comp p (hj2.contMDiffAt (j.open_target.mem_nhds hp))).sub
          contMDiffAt_const).congr_of_eventuallyEq (h1 hp)
      · exact (contMDiffAt_const.sub ((hs'.contMDiff _).comp p
          (hj2'.contMDiffAt (j'.open_target.mem_nhds hp)))).congr_of_eventuallyEq (h2 hp)
    refine ⟨h3, fun p => ?_⟩
    rcases hcov.ge (mem_univ p) with hp | hp
    · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = p := ⟨j.symm p, j.map_target hp, j.right_inv hp⟩
      refine (Finset.sum_congr rfl fun i _ => ?_).trans_le (hs.sum_sq_frameDeriv_le x)
      have h4 : σ ∘ j =ᶠ[𝓝 x] fun z => s z - r := by
        filter_upwards [j.open_source.mem_nhds hx] with z hz using hσ1 hz
      rw [← hU.isIdentification_left.frameDeriv_comp hx i (h3.mdifferentiableAt (by simp)),
        frameDeriv, h4.mfderiv_eq]
      refine congrArg (· ^ 2) ((frameDeriv_comp_real (p := fun t => t - r)
        (differentiableAt_id.sub_const r) (hs.contMDiff.mdifferentiableAt (by simp)) i).trans ?_)
      simp
    · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j'.source, j' x = p :=
        ⟨j'.symm p, j'.map_target hp, j'.right_inv hp⟩
      refine (Finset.sum_congr rfl fun i _ => ?_).trans_le (hs'.sum_sq_frameDeriv_le x)
      have h4 : σ ∘ j' =ᶠ[𝓝 x] fun z => r - s' z := by
        filter_upwards [j'.open_source.mem_nhds hx] with z hz using hσ2 hz
      rw [← hU.isIdentification_right.frameDeriv_comp hx i (h3.mdifferentiableAt (by simp)),
        frameDeriv, h4.mfderiv_eq, ← neg_sq (frameDeriv T₂.frame i s' x)]
      refine congrArg (· ^ 2) ((frameDeriv_comp_real (p := fun t => r - t)
        (differentiableAt_id.const_sub r) (hs'.contMDiff.mdifferentiableAt (by simp)) i).trans ?_)
      simp
  have hX : T₁.IsNeckHalf hU.union j s σ r := by
    refine ⟨hU.isIdentification_left, hj, Subset.antisymm (fun p hp => ?_) fun p hp => ?_,
      fun x hx => hσ1 (hj ▸ hx)⟩
    · have h1 := hσ1 (j.map_target hp)
      have h2 : s (j.symm p) < 2 * r := hj.le (j.map_target hp)
      rw [j.right_inv hp] at h1
      show σ p < r
      linarith
    · by_contra hp'
      obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j'.source, j' x = p := by
        have h1 := (hcov.ge (mem_univ p)).resolve_left hp'
        exact ⟨j'.symm p, j'.map_target h1, j'.right_inv h1⟩
      have h1 : 0 < s' x := by linarith [hσ2 hx, show σ (j' x) < r from hp]
      obtain ⟨k, t, ht, y, rfl⟩ := exists_map_sign_mul_eq (by_contra fun hx' => by
        linarith [hs'.eq_neg_one x hx'])
      have h2 := (hs0' k ht y).1 hx
      rw [hs'.apply_map_sign_mul k ht, lateTime_pos_iff] at h1
      have h3 := hjc k (t := 2 * r + 6 - t) ⟨by linarith, by linarith⟩ ((g k).symm y)
      rw [sub_sub_cancel, Homeomorph.apply_symm_apply] at h3
      exact hp' (h3 ▸ j.map_source ((hs0 k (by linarith) _).2 (by linarith)))
  have hX' : T₂.IsNeckHalf hU.union j' s' (fun p => -σ p) r := by
    refine ⟨hU.isIdentification_right, hj', Subset.antisymm (fun p hp => ?_) fun p hp => ?_,
      fun x hx => by rw [hσ2 (hj' ▸ hx), neg_sub]⟩
    · have h1 := hσ2 (j'.map_target hp)
      have h2 : s' (j'.symm p) < 2 * r := hj'.le (j'.map_target hp)
      rw [j'.right_inv hp] at h1
      show -σ p < r
      linarith
    · by_contra hp'
      obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = p := by
        have h1 := (hcov.ge (mem_univ p)).resolve_right hp'
        exact ⟨j.symm p, j.map_target h1, j.right_inv h1⟩
      have h1 : 0 < s x := by linarith [hσ1 hx, show -σ (j x) < r from hp]
      obtain ⟨k, t, ht, y, rfl⟩ := exists_map_sign_mul_eq (by_contra fun hx' => by
        linarith [hs.eq_neg_one x hx'])
      have h2 := (hs0 k ht y).1 hx
      rw [hs.apply_map_sign_mul k ht, lateTime_pos_iff] at h1
      exact hp' (hjc k ⟨by linarith, h2⟩ y ▸ j'.map_source ((hs0' k (by linarith) _).2
        (by linarith)))
  exact ⟨hU, ⟨j, j', σ, hr, hσ3, hs.toIsNeckTime, hs'.toIsNeckTime, hX, hX'⟩, rfl, rfl⟩

end FurtherProofs.InstantonKnot
