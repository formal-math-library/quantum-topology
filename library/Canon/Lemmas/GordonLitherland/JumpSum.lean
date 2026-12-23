/-
Increases along paths that leave the domain of a potential at finitely many times.
-/
import Canon.Lemmas.GordonLitherland.Increments
import Canon.Lemmas.Analysis.CircleValued

/-!
# Sums of jumps

A real function on an interval that is locally constant off finitely many points changes over
the interval by the sum of its jumps at these points.  So the increase of a circle-valued
function along a path is the change of a lift defined off finitely many times plus the sum of the
jumps at those times.

## Main results

* `AddCircle.sub_eq_sum_jumps`, `AddCircle.sum_jumps_eq_zero`.
* `AddCircle.liftIncrease_eq_add_sum_jumps`, `AddCircle.liftIncrease_eq_sum_jumps`.
-/

open Set Topology Filter

namespace AddCircle

/-- A function locally constant off finitely many interior points changes over an interval by the
sum of its jumps there. -/
theorem sub_eq_sum_jumps {G : ℝ → ℝ} {j : ℝ → ℝ} (T : Finset ℝ) {a b : ℝ} (hab : a ≤ b)
    (hT : ∀ τ ∈ T, τ ∈ Ioo a b)
    (hconst : ∀ t ∈ Icc a b, t ∉ T → ∀ᶠ s in 𝓝[Icc a b] t, G s = G t)
    (hjump : ∀ τ ∈ T, ∀ᶠ s in 𝓝[>] (0 : ℝ), G (τ + s) - G (τ - s) = j τ) :
    G b - G a = ∑ τ ∈ T, j τ := by
  induction T using Finset.induction_on_max generalizing b with
  | empty =>
    rw [Finset.sum_empty, sub_eq_zero]
    exact (isPreconnected_Icc.induction₂ (fun x y => G x = G y)
      (fun t ht => (hconst t ht (Finset.notMem_empty t)).mono fun _ h => h.symm)
      (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) (left_mem_Icc.2 hab)
      (right_mem_Icc.2 hab)).symm
  | insert τ T hlt ih =>
    have hτ := hT τ (Finset.mem_insert_self _ _)
    have hτT : τ ∉ T := fun h => lt_irrefl τ (hlt τ h)
    -- a small step to the left of the last jump
    obtain ⟨s, ⟨hs, hsj⟩, hs0⟩ : ∃ s, ((∀ τ' ∈ T, τ' < τ - s) ∧ G (τ + s) - G (τ - s) = j τ) ∧
        s ∈ Ioo 0 (min (τ - a) (b - τ)) := by
      have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ τ' ∈ T, τ' < τ - s :=
        (Finset.eventually_all T).2 fun τ' h' => nhdsWithin_le_nhds
          ((continuous_const.sub continuous_id).continuousAt.eventually_const_lt
            (by simpa using hlt τ' h'))
      exact ((h1.and (hjump τ (Finset.mem_insert_self _ _))).and
        (Ioo_mem_nhdsGT (lt_min (by linarith [hτ.1]) (by linarith [hτ.2])))).exists
    obtain ⟨hs0, hs1⟩ := hs0
    rw [lt_min_iff] at hs1
    have key := ih (b := τ - s) (by linarith)
      (fun τ' h' => ⟨(hT τ' (Finset.mem_insert_of_mem h')).1, hs τ' h'⟩)
      (fun t ht htT => nhdsWithin_mono t (Icc_subset_Icc_right (by linarith))
        (hconst t ⟨ht.1, by linarith [ht.2]⟩
          (by simp only [Finset.mem_insert, htT, or_false]; exact fun h => by linarith [ht.2])))
      fun τ' h' => hjump τ' (Finset.mem_insert_of_mem h')
    have hright : G b = G (τ + s) := by
      refine (isPreconnected_Icc.induction₂ (fun x y => G x = G y) (fun t ht => ?_)
        (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm)
        (right_mem_Icc.2 (by linarith : τ + s ≤ b)) (left_mem_Icc.2 (by linarith)))
      exact Filter.Eventually.mono (p := fun s => G s = G t)
        (nhdsWithin_mono t (Icc_subset_Icc_left (by linarith [hτ.1])) (hconst t
        ⟨by linarith [ht.1, hτ.1], ht.2⟩ (by
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun h => by linarith [ht.1], fun h => by linarith [ht.1, hlt t h]⟩)))
        fun _ h => h.symm
    rw [Finset.sum_insert hτT, ← key, ← hsj, hright]
    ring

/-- The jumps of a periodic function that is locally constant off finitely many points of a
period sum to zero. -/
theorem sum_jumps_eq_zero {G : ℝ → ℝ} {j : ℝ → ℝ} (T : Finset ℝ) {a P : ℝ} (hP : 0 ≤ P)
    (hG : G (a + P) = G a) (hT : ∀ τ ∈ T, τ ∈ Ioo a (a + P))
    (hconst : ∀ t ∈ Icc a (a + P), t ∉ T → ∀ᶠ s in 𝓝[Icc a (a + P)] t, G s = G t)
    (hjump : ∀ τ ∈ T, ∀ᶠ s in 𝓝[>] (0 : ℝ), G (τ + s) - G (τ - s) = j τ) :
    ∑ τ ∈ T, j τ = 0 := by
  rw [← sub_eq_sum_jumps T (by linarith) hT hconst hjump, hG, sub_self]

variable {p : ℝ} [Fact (0 < p)]

/-- The increase along a path with a lift off finitely many times is the change of the lift plus
the jumps. -/
theorem liftIncrease_eq_add_sum_jumps {Φ : ℝ → AddCircle p} {f j : ℝ → ℝ} (T : Finset ℝ)
    {a b : ℝ} (hab : a ≤ b) (hΦ : ContinuousOn Φ (Icc a b)) (hT : ∀ τ ∈ T, τ ∈ Ioo a b)
    (hf : ∀ t ∈ Icc a b, t ∉ T →
      ContinuousWithinAt f (Icc a b) t ∧ ∀ᶠ s in 𝓝[Icc a b] t, (f s : AddCircle p) = Φ s)
    (hjump : ∀ τ ∈ T, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      liftIncrease Φ (τ - s) (τ + s) - (f (τ + s) - f (τ - s)) = j τ) :
    liftIncrease Φ a b = f b - f a + ∑ τ ∈ T, j τ := by
  rw [← uIcc_of_le hab] at hΦ
  obtain ⟨θ, hθ, hlift⟩ := exists_lift_uIcc hΦ
  have key := sub_eq_sum_jumps (G := fun t => θ t - f t) (j := j) T hab hT (fun t ht htT => ?_)
    fun τ hτ => ?_
  · rw [liftIncrease_eq (c := 0) hθ fun t ht => by rw [hlift t ht, add_zero]]
    linarith
  · rw [uIcc_of_le hab] at hθ hlift
    obtain ⟨hfc, hfl⟩ := hf t ht htT
    have hg : ContinuousWithinAt (fun s => θ s - f s) (Icc a b) t := (hθ t ht).sub hfc
    have h0 : ∀ᶠ s in 𝓝[Icc a b] t,
        ((θ s - f s : ℝ) : AddCircle p) = ((θ t - f t : ℝ) : AddCircle p) := by
      filter_upwards [hfl, self_mem_nhdsWithin] with s hs hsI
      rw [coe_sub, coe_sub, hlift s hsI, hlift t ht, hs, hfl.self_of_nhdsWithin ht, sub_self,
        sub_self]
    have hsmall : ∀ᶠ s in 𝓝[Icc a b] t, |(θ s - f s) - (θ t - f t)| < p := by
      have h := hg.tendsto.eventually (Metric.ball_mem_nhds (θ t - f t) (Fact.out : 0 < p))
      exact h.mono fun s hs => by rwa [Real.dist_eq] at hs
    filter_upwards [h0, hsmall] with s hs hs'
    exact eq_of_coe_eq_of_abs_sub_lt hs (by rwa [abs_of_pos (Fact.out : 0 < p)])
  · filter_upwards [hjump τ hτ, Ioo_mem_nhdsGT (lt_min (sub_pos.2 (hT τ hτ).1)
      (sub_pos.2 (hT τ hτ).2))] with s hs hs'
    obtain ⟨hs0, hs1⟩ := hs'
    rw [lt_min_iff] at hs1
    have hsub : uIcc (τ - s) (τ + s) ⊆ uIcc a b := by
      rw [uIcc_of_le (by linarith), uIcc_of_le hab]
      exact Icc_subset_Icc (by linarith) (by linarith)
    rw [liftIncrease_eq (c := 0) (hθ.mono hsub) fun t ht => by
      rw [hlift t (hsub ht), add_zero]] at hs
    linarith

/-- Over a period of a periodic lift the increase is the sum of the jumps. -/
theorem liftIncrease_eq_sum_jumps {Φ : ℝ → AddCircle p} {f j : ℝ → ℝ} (T : Finset ℝ)
    {a P : ℝ} (hP : 0 ≤ P) (hΦ : ContinuousOn Φ (Icc a (a + P)))
    (hfP : f (a + P) = f a) (hT : ∀ τ ∈ T, τ ∈ Ioo a (a + P))
    (hf : ∀ t ∈ Icc a (a + P), t ∉ T →
      ContinuousWithinAt f (Icc a (a + P)) t ∧
        ∀ᶠ s in 𝓝[Icc a (a + P)] t, (f s : AddCircle p) = Φ s)
    (hjump : ∀ τ ∈ T, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      liftIncrease Φ (τ - s) (τ + s) - (f (τ + s) - f (τ - s)) = j τ) :
    liftIncrease Φ a (a + P) = ∑ τ ∈ T, j τ := by
  rw [liftIncrease_eq_add_sum_jumps T (by linarith) hΦ hT hf hjump, hfP, sub_self, zero_add]

end AddCircle
