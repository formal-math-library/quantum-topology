/-
Passages of nudged loops and the changes of the product of jumps round the circles.
-/
import Canon.Lemmas.GordonLitherland.NudgeJumps

/-!
# Passages and changes of the product of jumps

Each passage of a nudged loop of one family through the circles contributes to its linking number
with the other family the change of the product of the two jumps there, up to the sign of the
circle and `4π`.  Round each circle these changes cancel, so the contributions of all passages of
both families sum to zero.

## Main results

* `Knot.GordonLitherland.exists_hit_times`: the times of the passages in a period.
* `Knot.GordonLitherland.IsCrossedPair.exists_hit_value`: one passage.
* `Knot.GordonLitherland.IsCrossedPair.sum_hit_values_eq_zero`: the sum over all passages.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Knot.GordonLitherland

/-- The times in a suitable period at which a closed curve that passes each point of `X` once is
in `X`. -/
theorem exists_hit_times {z : ℝ → E3} {X : Set E3} (hzp : Function.Periodic z (2 * Real.pi))
    (hfin : (range z ∩ X).Finite)
    (huniq : ∀ t t', z t ∈ X → z t' = z t → ∃ k : ℤ, t' - t = k * (2 * Real.pi)) :
    ∃ (a₀ : ℝ) (T : Finset ℝ), (∀ τ ∈ T, τ ∈ Ioo a₀ (a₀ + 2 * Real.pi)) ∧
      (∀ t ∈ Icc a₀ (a₀ + 2 * Real.pi), z t ∈ X ↔ t ∈ T) ∧ InjOn z T ∧
      ∀ p ∈ range z ∩ X, ∃ τ ∈ T, z τ = p := by
  classical
  have h2π : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hinj : ∀ a, InjOn z {t ∈ Ico a (a + 2 * Real.pi) | z t ∈ X} := fun a s hs t ht e => by
    obtain ⟨k, hk⟩ := huniq s t hs.2 e.symm
    have h1 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
      linarith [hs.1.1, ht.1.2]
    have h2 : (-1 : ℝ) * (2 * Real.pi) < k * (2 * Real.pi) := by
      linarith [hs.1.2, ht.1.1]
    have h1' : k < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1 h2π.le
    have h2' : -1 < k := by exact_mod_cast lt_of_mul_lt_mul_right h2 h2π.le
    obtain rfl : k = 0 := by omega
    simp only [Int.cast_zero, zero_mul] at hk
    linarith
  have hfin' : ∀ a, {t ∈ Ico a (a + 2 * Real.pi) | z t ∈ X}.Finite := fun a =>
    Finite.of_finite_image (hfin.subset (by rintro _ ⟨t, ht, rfl⟩; exact ⟨⟨t, rfl⟩, ht.2⟩)) (hinj a)
  obtain ⟨a₀, ha₀, ha₀'⟩ := ((Ico_infinite (by linarith : (0 : ℝ) < 0 + 2 * Real.pi)).sdiff
    (hfin' 0)).nonempty
  have ha : z a₀ ∉ X := fun hX => ha₀' ⟨ha₀, hX⟩
  refine ⟨a₀, (hfin' a₀).toFinset, fun τ hτ => ?_, fun t ht => ?_, ?_, ?_⟩
  · simp only [Finite.mem_toFinset, mem_ofPred_eq, mem_Ico] at hτ
    exact ⟨lt_of_le_of_ne hτ.1.1 fun e => ha (e ▸ hτ.2), hτ.1.2⟩
  · simp only [Finite.mem_toFinset, mem_ofPred_eq, mem_Ico]
    refine ⟨fun hX => ⟨⟨ht.1, lt_of_le_of_ne ht.2 fun e => ha ?_⟩, hX⟩, fun h => h.2⟩
    rwa [e, hzp a₀] at hX
  · simpa using hinj a₀
  · rintro p ⟨⟨t, rfl⟩, hX⟩
    obtain ⟨τ, hτ, e⟩ := hzp.exists_mem_Ico h2π t a₀
    exact ⟨τ, by simp [hτ.1, hτ.2, e ▸ hX], e.symm⟩

variable {F S B C : Set E3} {n m : ℕ} {L : Link (𝓡 3) E3 n} {c : Link (𝓡 3) E3 m}
  {J J' : Type*} [Fintype J] [Fintype J'] {w : J → ℤ} {w' : J' → ℤ} {a : J → ℝ → E3}
  {a' : J' → ℝ → E3} {f f' : E3 → ℝ}

/-- The changes of the product of jumps round the circle `c i` at the time `τ`. -/
def jumpChange (F S B C : Set E3) (c : Link (𝓡 3) E3 m) (w : J → ℤ) (w' : J' → ℤ)
    (a : J → ℝ → E3) (a' : J' → ℝ → E3) (f f' : E3 → ℝ) (i : Fin m) (τ s : ℝ) : ℝ :=
  jumpProduct F S c.carrier B C (angleSum w a) (angleSum w' a') f f' (c i (τ + s)) -
    jumpProduct F S c.carrier B C (angleSum w a) (angleSum w' a') f f' (c i (τ - s))

/-- The change does not depend on the order of the families. -/
theorem jumpChange_comm (hf : IsPotentialOn C (angleSum w a) f)
    (hf' : IsPotentialOn C (angleSum w' a') f') (i : Fin m) (τ s : ℝ) :
    jumpChange F S B C c w' w a' a f' f i τ s = jumpChange F S B C c w w' a a' f f' i τ s := by
  have hX : ∀ r, c i r ∈ c.carrier := fun r => mem_iUnion.2 ⟨i, r, rfl⟩
  rw [jumpChange, jumpChange, jumpProduct_comm hf hf' (hX _), jumpProduct_comm hf hf' (hX _)]

/-- **One passage.**  At a point where the loop `j` of the second family crosses a circle, off the
first family, the weighted jump at the passage of every nudge of the loop into `C` is the change
of the product of jumps divided by `4π` and the sign of the circle. -/
theorem IsCrossedPair.exists_hit_value (h : IsCrossedPair L c F S) (hc : IsColouring F S B C)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hp : ∀ j, Function.Periodic (a j) (2 * Real.pi))
    (hgen : IsGenericFamily F S c.carrier a') (hf : IsPotentialOn C (angleSum w a) f)
    (hf' : IsPotentialOn C (angleSum w' a') f') {nw : J' → ℤ}
    (hnw : ∀ j, ((∀ t, a' j t ∈ F) ∧ nw j = w' j) ∨ ((∀ t, a' j t ∈ S) ∧ nw j = -w' j))
    {j : J'} {t : ℝ} (hX : a' j t ∈ c.carrier) (hoff : a' j t ∉ curveSupport a) :
    ∃ e : ℝ,
      (∀ N : ℝ → E3, ContDiff ℝ ∞ N → N t = 0 →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ r in 𝓝[≠] t, a' j r + ε • N r ∈ C) →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ), (nw j : ℝ) *
          (AddCircle.liftIncrease (fun r => angleSum w a (a' j r + ε • N r)) (t - s) (t + s) -
            (f (a' j (t + s) + ε • N (t + s)) - f (a' j (t - s) + ε • N (t - s)))) = e) ∧
      ∀ i τ, c i τ = a' j t → ∀ᶠ s in 𝓝[>] (0 : ℝ),
        jumpChange F S B C c w w' a a' f f' i τ s =
          4 * Real.pi * circleSign F S c.carrier B C (c i) τ * e := by
  obtain ⟨φ, hφ, hq, hsub⟩ := h.exists_isCrossingChart hc hX
    ((isClosed_curveSupport (fun j => (ha j).continuous) hp).isOpen_compl.mem_nhds hoff)
  have hdisj : Disjoint φ.source (curveSupport a) := disjoint_left.2 fun q hq hqa => hsub hq hqa
  have hΦ : ContinuousOn (angleSum w a) φ.source :=
    (continuousOn_angleSum (fun j => (ha j).of_le ENat.LEInfty.out) hp).mono fun q hq => hsub hq
  obtain ⟨g, hg⟩ := hφ.exists_isQuadrantJump hΦ hf
  have hd : DifferentiableAt ℝ (a' j) t := (hgen.contDiff j).differentiable (by simp) t
  obtain ⟨hvF, hvS, hvne⟩ := hφ.fderiv_loop_apply hd (hgen.mem j) hX hq (hgen.transversal j t hX)
  refine ⟨-(w' j : ℝ) * Real.sign (fderiv ℝ φ (a' j t) (deriv (a' j) t) 1 -
    fderiv ℝ φ (a' j t) (deriv (a' j) t) 0) * g, fun N hN hN0 hC => ?_, fun i τ hi => ?_⟩
  · rcases hnw j with ⟨hF, e⟩ | ⟨hS, e⟩
    · rw [hvF hF] at hvne ⊢
      filter_upwards [hφ.eventually_passage_nudge hΦ hg (hgen.contDiff j).continuous hN.continuous
        hd (hN.differentiable (by simp) t) hq hX hN0 hC (Or.inr rfl) hvne.symm] with ε hε
      filter_upwards [hε] with s hs
      rw [hs, e, sub_zero]
      ring
    · rw [hvS hS] at hvne ⊢
      filter_upwards [hφ.eventually_passage_nudge hΦ hg (hgen.contDiff j).continuous hN.continuous
        hd (hN.differentiable (by simp) t) hq hX hN0 hC (Or.inl rfl) hvne] with ε hε
      filter_upwards [hε] with s hs
      rw [hs, e, zero_sub, Real.sign_neg, Int.cast_neg]
      ring
  · have hqi : c i τ ∈ φ.source := hi ▸ hq
    filter_upwards [eventually_jumpProduct_sub_eq hp ha hgen hf hf' hφ hdisj hg hi.symm hqi]
      with s hs
    rw [jumpChange, hs, circleSign_eq i hφ hqi]
    ring

/-- **The passages sum to zero.**  If at each point of the finite set `P`, which holds all points
of both families on the circles, the change of the product of jumps is `4π` times the sign of
the circle times `D`, then the values of `D` on `P` sum to zero. -/
theorem IsCrossedPair.sum_hit_values_eq_zero (h : IsCrossedPair L c F S)
    (hc : IsColouring F S B C)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hp : ∀ j, Function.Periodic (a j) (2 * Real.pi))
    (ha' : ∀ j, ContDiff ℝ ∞ (a' j)) (hp' : ∀ j, Function.Periodic (a' j) (2 * Real.pi))
    (hf : IsPotentialOn C (angleSum w a) f) (hf' : IsPotentialOn C (angleSum w' a') f')
    (P : Finset E3) (hP : (P : Set E3) = (curveSupport a ∪ curveSupport a') ∩ c.carrier)
    {D : E3 → ℝ} (hD : ∀ i τ, c i τ ∈ P → ∀ᶠ s in 𝓝[>] (0 : ℝ),
      jumpChange F S B C c w w' a a' f f' i τ s =
        4 * Real.pi * circleSign F S c.carrier B C (c i) τ * D (c i τ)) :
    ∑ p ∈ P, D p = 0 := by
  classical
  have hX : ∀ i r, c i r ∈ c.carrier := fun i r => mem_iUnion.2 ⟨i, r, rfl⟩
  have huniq : ∀ i t t', c i t' = c i t → ∃ k : ℤ, t' - t = k * (2 * Real.pi) :=
    fun i t t' e => (c.injective' i i t' t e).2
  have htimes : ∀ i, ∃ (a₀ : ℝ) (T : Finset ℝ), (∀ τ ∈ T, τ ∈ Ioo a₀ (a₀ + 2 * Real.pi)) ∧
      (∀ t ∈ Icc a₀ (a₀ + 2 * Real.pi), c i t ∈ (P : Set E3) ↔ t ∈ T) ∧ InjOn (c i) T ∧
      ∀ p ∈ range (c i) ∩ (P : Set E3), ∃ τ ∈ T, c i τ = p := fun i =>
    exists_hit_times (c.periodic i) (P.finite_toSet.subset inter_subset_right)
      fun t t' _ => huniq i t t'
  choose a₀ T hT hTiff hTinj hTsurj using htimes
  have hcircle : ∀ i, ∑ τ ∈ T i, D (c i τ) = 0 := fun i => by
    have hsum := sum_jumpProduct_changes_eq_zero h hc ha hp ha' hp' hf hf' i (T i) (a₀ i) (hT i)
      (fun t ht hts => (hTiff i t ht).1 (by rw [hP]; exact ⟨hts, hX i t⟩))
      (d := fun τ => 4 * Real.pi * circleSign F S c.carrier B C (c i) 0 * D (c i τ))
      fun τ hτ => by
        filter_upwards [hD i τ ((hTiff i τ (Ioo_subset_Icc_self (hT i τ hτ))).2 hτ)] with s hs
        rw [← (circleSign_eq_circleSign h hc i τ).1]
        exact hs
    rw [← Finset.mul_sum] at hsum
    refine (mul_eq_zero.1 hsum).resolve_left (mul_ne_zero (by positivity) fun h0 => ?_)
    have := (circleSign_eq_circleSign h hc i 0).2
    rw [h0] at this
    norm_num at this
  refine Eq.trans ?_ ((Finset.sum_sigma (Finset.univ : Finset (Fin m)) T
    fun q => D (c q.1 q.2)).trans
    (Finset.sum_eq_zero fun i _ => hcircle i))
  symm
  refine Finset.sum_bij (fun q _ => c q.1 q.2) (fun q hq => ?_) (fun q hq q' hq' e => ?_)
    (fun p hp => ?_) fun q _ => rfl
  · exact (hTiff _ _ (Ioo_subset_Icc_self (hT _ _ (Finset.mem_sigma.1 hq).2))).2
      (Finset.mem_sigma.1 hq).2
  · obtain ⟨i, τ⟩ := q
    obtain ⟨i', τ'⟩ := q'
    obtain rfl : i = i' := (c.injective' i i' τ τ' e).1
    exact Sigma.ext rfl (heq_of_eq (hTinj i (Finset.mem_sigma.1 hq).2
      (Finset.mem_sigma.1 hq').2 e))
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 ((hP ▸ (Finset.mem_coe.2 hp) :
      p ∈ (curveSupport a ∪ curveSupport a') ∩ c.carrier).2)
    obtain ⟨τ, hτ, e⟩ := hTsurj i _ ⟨⟨t, rfl⟩, hp⟩
    exact ⟨⟨i, τ⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ i, hτ⟩, e⟩

end Knot.GordonLitherland
