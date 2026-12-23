/-
Halves which overlap on their ends make up an orbifold with a long neck.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothFunction
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.StretchedBundle

/-!
# Overlapping halves

An orbifold is covered by parts of two others, which overlap in pieces of their ends.  If its metric
is the given one on both parts, then it has a long neck, whose halves are these parts.

## Main result

* `FurtherProofs.Orbifold.IsStretched.exists_longNeck`: the long neck.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function
open FurtherProofs.PropertyP (lateTime lateTime_lt_iff lateTime_of_ge lateTime_pos_iff)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L] {E₂ : Type*} [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {n : ℕ} {T₁ : MetricFrame I₁ L (n + 1)}
  {T₂ : MetricFrame I₂ R (n + 1)} {K : Type*} {Φ : K → T₁.End J} {Φ' : K → T₂.End J}
  {g : ∀ k, (Φ k).Slice ≃ₜ (Φ' k).Slice} {a : L → M} {a' : R → M} {c : ∀ k, ℝ × (Φ k).Slice → M}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {j : OpenPartialHomeomorph L M} {j' : OpenPartialHomeomorph R M}
  {b : ℝ → ℝ}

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

/-- **The long neck** of an orbifold which is covered by two halves. -/
theorem IsStretched.exists_longNeck (st : IsStretched Φ Φ' g a a' c r j j' b)
    (hΦ : AreOpposite Φ Φ' g) (hs : IsEndTime Φ s) (hs' : IsEndTime Φ' s') (hr : 0 < r)
    (hj : j.source = {x | s x < 2 * r}) (hj' : j'.source = {x | s' x < 2 * r})
    {T : MetricFrame I M (n + 1)} (hT : T₁.IsIdentification T j) (hT' : T₂.IsIdentification T j')
    (hcov : j.target ∪ j'.target = univ) :
    ∃ X : LongNeck T₁ s T₂ s' T r, X.left = j ∧ X.right = j' := by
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
  have hσ3 : T.IsNeckTime σ := by
    have h1 {x : L} (hx : x ∈ j.source) : σ ∘ j =ᶠ[𝓝 x] fun z => s z - r := by
      filter_upwards [j.open_source.mem_nhds hx] with z hz using hσ1 hz
    have h2 {x : R} (hx : x ∈ j'.source) : σ ∘ j' =ᶠ[𝓝 x] fun z => r - s' z := by
      filter_upwards [j'.open_source.mem_nhds hx] with z hz using hσ2 hz
    have h3 : IsSmoothFunction I σ := isSmoothFunction_iff.2 fun p => by
      rcases hcov.ge (mem_univ p) with hp | hp
      · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = p := ⟨_, j.map_target hp, j.right_inv hp⟩
        exact (hT.isSmoothFunctionAt_comp_iff hx).1 (IsSmoothFunctionAt.congr_of_eventuallyEq
          (f := fun z => s z - r) ((hs.contMDiff _).sub contMDiffAt_const) (h1 hx))
      · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j'.source, j' x = p := ⟨_, j'.map_target hp, j'.right_inv hp⟩
        exact (hT'.isSmoothFunctionAt_comp_iff hx).1 (IsSmoothFunctionAt.congr_of_eventuallyEq
          (f := fun z => r - s' z) (contMDiffAt_const.sub (hs'.contMDiff _)) (h2 hx))
    refine ⟨h3, fun p => ?_⟩
    rcases hcov.ge (mem_univ p) with hp | hp
    · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = p := ⟨_, j.map_target hp, j.right_inv hp⟩
      refine (Finset.sum_congr rfl fun i _ => ?_).trans_le (hs.sum_sq_frameDeriv_le x)
      rw [← hT.frameDeriv_comp hx i (h3.isDiffFunctionAt _), T₁.frameDeriv_congr i (h1 hx)]
      refine congrArg (· ^ 2) ((T₁.frameDeriv_comp_real i (p := fun t => t - r)
        (differentiableAt_id.sub_const r) (hs.contMDiff.isDiffFunctionAt _)).trans ?_)
      simp
    · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j'.source, j' x = p := ⟨_, j'.map_target hp, j'.right_inv hp⟩
      refine (Finset.sum_congr rfl fun i _ => ?_).trans_le (hs'.sum_sq_frameDeriv_le x)
      rw [← hT'.frameDeriv_comp hx i (h3.isDiffFunctionAt _), T₂.frameDeriv_congr i (h2 hx),
        ← neg_sq (T₂.frameDeriv i s' x)]
      refine congrArg (· ^ 2) ((T₂.frameDeriv_comp_real i (p := fun t => r - t)
        (differentiableAt_id.const_sub r) (hs'.contMDiff.isDiffFunctionAt _)).trans ?_)
      simp
  have hX : T₁.IsNeckHalf T j s σ r := by
    refine ⟨hT, hj, Subset.antisymm (fun p hp => ?_) fun p hp => ?_,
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
  have hX' : T₂.IsNeckHalf T j' s' (fun p => -σ p) r := by
    refine ⟨hT', hj', Subset.antisymm (fun p hp => ?_) fun p hp => ?_,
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
  exact ⟨⟨j, j', σ, hr, hσ3, hs.toIsNeckTime, hs'.toIsNeckTime, hX, hX'⟩, rfl, rfl⟩

end FurtherProofs.Orbifold
