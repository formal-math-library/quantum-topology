/-
The isotropy of the classes without linking with one colour.
-/
import Canon.Lemmas.GordonLitherland.CircleHits
import Canon.Lemmas.GordonLitherland.Loops.Position
import Canon.Lemmas.GordonLitherland.Nudge
import Canon.Lemmas.GordonLitherland.NudgeField

/-!
# Isotropy

Let two weighted families of loops of a crossed pair, each made of loops `x` of `F` with weights
`p` and loops `y` of `S` with weights `q`, link no loop of the colour `C` in the sense that
`∑ p lk (x, z) = ∑ q lk (y, z)`.  For families in general position, whose points on the circles
are different, the difference of the Gordon–Litherland forms `lk (x, τ x') - lk (y, τ y')`
vanishes on them: it is the sum of the linking numbers of each family with the other one nudged
into `C`, and these are changes of the product of the two jumps round the circles.

## Main results

* `Knot.GordonLitherland.IsCrossedPair.transfer_sum_eq_zero_of_generic`.
-/

open Set Topology Filter
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Knot.GordonLitherland

variable {F S B C : Set E3} {n m : ℕ} {L : Link (𝓡 3) E3 n} {c : Link (𝓡 3) E3 m}

/-- A velocity of a curve of a set is in the tangent cone. -/
theorem deriv_mem_tangentConeAt {A : Set E3} {x : ℝ → E3} {t : ℝ} (hx : DifferentiableAt ℝ x t)
    (hA : ∀ s, x s ∈ A) : deriv x t ∈ tangentConeAt ℝ A (x t) := by
  have h1 := (hx.hasFDerivAt.hasFDerivWithinAt (s := univ)).mapsTo_tangent_cone
    (by simp : (1 : ℝ) ∈ tangentConeAt ℝ univ t)
  rw [fderiv_apply_one_eq_deriv] at h1
  exact tangentConeAt_mono (by rintro _ ⟨s, -, rfl⟩; exact hA s) h1

variable {J J' : Type*} [Fintype J] [Fintype J'] {w : J → ℤ} {w' : J' → ℤ} {a : J → ℝ → E3}
  {a' : J' → ℝ → E3} {f f' : E3 → ℝ}

/-- The linking numbers of one family with the nudges of the other are sums of values at the
points of the second family on the circles, each the change of the product of jumps there. -/
theorem IsCrossedPair.exists_side_values (h : IsCrossedPair L c F S) (hc : IsColouring F S B C)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hp : ∀ j, Function.Periodic (a j) (2 * Real.pi))
    (hsub : curveSupport a ⊆ F ∪ S) (hgen : IsGenericFamily F S c.carrier a')
    (hf : IsPotentialOn C (angleSum w a) f) (hf' : IsPotentialOn C (angleSum w' a') f')
    {nw : J' → ℤ}
    (hnw : ∀ j, ((∀ t, a' j t ∈ F) ∧ nw j = w' j) ∨ ((∀ t, a' j t ∈ S) ∧ nw j = -w' j))
    (hoff : ∀ j t, a' j t ∈ c.carrier → a' j t ∉ curveSupport a) {N : J' → ℝ → E3}
    (hN : ∀ j, ContDiff ℝ ∞ (N j)) (hNp : ∀ j, Function.Periodic (N j) (2 * Real.pi))
    (hN0 : ∀ j t, a' j t ∈ c.carrier → N j t = 0)
    (hNC : ∀ j, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t, a' j t ∉ c.carrier → a' j t + ε • N j t ∈ C) :
    ∃ D : E3 → ℝ,
      (∀ i τ, c i τ ∈ curveSupport a' → ∀ᶠ s in 𝓝[>] (0 : ℝ),
        jumpChange F S B C c w w' a a' f f' i τ s =
          4 * Real.pi * circleSign F S c.carrier B C (c i) τ * D (c i τ)) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), 4 * Real.pi * ∑ j, (nw j : ℝ) * ∑ k, (w k : ℝ) *
          curveLinkingNumber (a k) (fun t => a' j t + ε • N j t) =
        ∑ q ∈ hgen.finite.toFinset, D q := by
  classical
  have hcirc : ∀ q ∈ curveSupport a' ∩ c.carrier, ∃ e : ℝ, ∀ i τ, c i τ = q →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), jumpChange F S B C c w w' a a' f f' i τ s =
        4 * Real.pi * circleSign F S c.carrier B C (c i) τ * e := by
    rintro q ⟨hq, hqX⟩
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hq
    obtain ⟨e, -, he⟩ := h.exists_hit_value hc ha hp hgen hf hf' hnw hqX (hoff j t hqX)
    exact ⟨e, he⟩
  refine ⟨fun q => if hq : q ∈ curveSupport a' ∩ c.carrier then (hcirc q hq).choose else 0,
    fun i τ hq => ?_, ?_⟩
  · have hq' : c i τ ∈ curveSupport a' ∩ c.carrier := ⟨hq, mem_iUnion.2 ⟨i, τ, rfl⟩⟩
    simp only [dif_pos hq']
    exact (hcirc _ hq').choose_spec i τ rfl
  set D : E3 → ℝ := fun q =>
    if hq : q ∈ curveSupport a' ∩ c.carrier then (hcirc q hq).choose else 0 with hD
  have hmem : ∀ j t, a' j t ∈ curveSupport a' := fun j t => mem_iUnion.2 ⟨j, t, rfl⟩
  have htimes : ∀ j, ∃ (a₀ : ℝ) (T : Finset ℝ), (∀ τ ∈ T, τ ∈ Ioo a₀ (a₀ + 2 * Real.pi)) ∧
      (∀ t ∈ Icc a₀ (a₀ + 2 * Real.pi), a' j t ∈ c.carrier ↔ t ∈ T) ∧ InjOn (a' j) T ∧
      ∀ q ∈ range (a' j) ∩ c.carrier, ∃ τ ∈ T, a' j τ = q := fun j =>
    exists_hit_times (hgen.periodic j)
      (hgen.finite.subset fun q hq => ⟨mem_iUnion.2 ⟨j, hq.1⟩, hq.2⟩)
      fun t t' hX e => (hgen.unique j j t t' hX e).2
  choose a₀ T hT hTiff hTinj hTsurj using htimes
  have hpass : ∀ j, ∀ τ ∈ T j, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ), (nw j : ℝ) *
      (AddCircle.liftIncrease (fun r => angleSum w a (a' j r + ε • N j r)) (τ - s) (τ + s) -
        (f (a' j (τ + s) + ε • N j (τ + s)) - f (a' j (τ - s) + ε • N j (τ - s)))) =
      D (a' j τ) := fun j τ hτ => by
    have hX : a' j τ ∈ c.carrier := (hTiff j τ (Ioo_subset_Icc_self (hT j τ hτ))).2 hτ
    obtain ⟨e, hpe, hce⟩ := h.exists_hit_value hc ha hp hgen hf hf' hnw hX (hoff j τ hX)
    have hiso : ∀ᶠ r in 𝓝[≠] τ, a' j r ∉ c.carrier := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Icc_mem_nhds (hT j τ hτ).1 (hT j τ hτ).2),
        nhdsWithin_le_nhds (((T j).erase τ).finite_toSet.isClosed.isOpen_compl.mem_nhds
          (by simp : τ ∈ ((((T j).erase τ) : Finset ℝ) : Set ℝ)ᶜ))] with r hne hr hrT hrX
      exact hrT (Finset.mem_erase.2 ⟨hne, (hTiff j r hr).1 hrX⟩)
    have heq : e = D (a' j τ) := by
      have hq : a' j τ ∈ curveSupport a' ∩ c.carrier := ⟨hmem j τ, hX⟩
      obtain ⟨i, σ, hi⟩ := mem_iUnion.1 hX
      obtain ⟨s, h1, h2⟩ := ((hce i σ hi).and ((hcirc _ hq).choose_spec i σ hi)).exists
      simp only [hD, dif_pos hq]
      refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero four_ne_zero Real.pi_ne_zero) fun h0 => ?_)
        (h1.symm.trans h2)
      have := (circleSign_eq_circleSign h hc i σ).2
      rw [h0] at this
      norm_num at this
    rw [← heq]
    exact hpe (N j) (hN j) (hN0 j τ hX)
      ((hNC j).mono fun ε hε => hiso.mono fun r hr => hε r hr)
  have hdisjC : ∀ q ∈ C, q ∉ curveSupport a := fun q hq hqa =>
    (hc.union_eq ▸ Or.inr hq : q ∈ (F ∪ S)ᶜ) (hsub hqa)
  filter_upwards [eventually_all.2 hNC,
    eventually_all.2 fun j => (eventually_all_finset (T j)).2 (hpass j)] with ε hC hε
  have hz0 : ∀ j t, a' j t ∈ c.carrier → a' j t + ε • N j t = a' j t := fun j t ht => by
    rw [hN0 j t ht, smul_zero, add_zero]
  have hsum : ∀ j, (nw j : ℝ) * (4 * Real.pi * ∑ k, (w k : ℝ) *
      curveLinkingNumber (a k) (fun t => a' j t + ε • N j t)) = ∑ τ ∈ T j, D (a' j τ) := fun j => by
    rcases eq_or_ne (nw j) 0 with h0 | h0
    · rw [h0, Int.cast_zero, zero_mul, eq_comm]
      refine Finset.sum_eq_zero fun τ hτ => ?_
      obtain ⟨s, hs⟩ := (hε j τ hτ).exists
      rw [← hs, h0, Int.cast_zero, zero_mul]
    have h0' : (nw j : ℝ) ≠ 0 := Int.cast_ne_zero.2 h0
    rw [mul_sum_curveLinkingNumber_eq_sum_passages ha hp hc.isOpen_right hf
      ((hgen.contDiff j).add ((hN j).const_smul ε))
      (fun t => by simp only [hgen.periodic j t, hNp j t]) (fun t => ?_) (T j) (hT j)
      (fun t ht htT => hC j t fun hX => htT ((hTiff j t ht).1 hX))
      (e := fun τ => D (a' j τ) / nw j) fun τ hτ => (hε j τ hτ).mono fun s hs => by
        rw [← hs, mul_div_cancel_left₀ _ h0'],
      Finset.mul_sum]
    · exact Finset.sum_congr rfl fun τ _ => mul_div_cancel₀ _ h0'
    · by_cases ht : a' j t ∈ c.carrier
      · rw [hz0 j t ht]; exact hoff j t ht
      · exact hdisjC _ (hC j t ht)
  rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ => (mul_left_comm _ _ _).trans (hsum j),
    ← Finset.sum_sigma Finset.univ T fun q => D (a' q.1 q.2)]
  refine Finset.sum_bij (fun q _ => a' q.1 q.2) (fun q hq => ?_) (fun q hq q' hq' e => ?_)
    (fun p hp => ?_) fun q _ => rfl
  · rw [Finite.mem_toFinset]
    exact ⟨hmem _ _, (hTiff _ _ (Ioo_subset_Icc_self (hT _ _ (Finset.mem_sigma.1 hq).2))).2
      (Finset.mem_sigma.1 hq).2⟩
  · obtain ⟨j, τ⟩ := q
    obtain ⟨j', τ'⟩ := q'
    have hτ := (Finset.mem_sigma.1 hq).2
    obtain rfl : j' = j := (hgen.unique j j' τ τ'
      ((hTiff j τ (Ioo_subset_Icc_self (hT j τ hτ))).2 hτ) e.symm).1
    exact Sigma.ext rfl (heq_of_eq (hTinj j' hτ (Finset.mem_sigma.1 hq').2 e))
  · rw [Finite.mem_toFinset] at hp
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp.1
    obtain ⟨τ, hτ, e⟩ := hTsurj j p ⟨hj, hp.2⟩
    exact ⟨⟨j, τ⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ j, hτ⟩, e⟩

/-- Fields that nudge the loops of a family into the second colour and are the given normals at
the points of a closed set. -/
theorem IsCrossedPair.exists_nudges {ι κ : Type*} (h : IsCrossedPair L c F S)
    (hc : IsColouring F S B C) {x : ι → ℝ → E3} {y : κ → ℝ → E3} (hx : ∀ i, IsLoopIn F (x i))
    (hy : ∀ k, IsLoopIn S (y k)) (hL : ∀ j t, Sum.elim x y j t ∉ L.carrier)
    (htr : ∀ j t, Sum.elim x y j t ∈ c.carrier →
      ¬(deriv (Sum.elim x y j) t ∈ tangentConeAt ℝ F (Sum.elim x y j t) ∧
        deriv (Sum.elim x y j) t ∈ tangentConeAt ℝ S (Sum.elim x y j t)))
    {Q : Set E3} (hQ : IsClosed Q)
    (hQc : ∀ j t, Sum.elim x y j t ∈ Q → Sum.elim x y j t ∉ c.carrier) {nF nS : E3 → E3}
    (hF1 : ∀ q ∈ F \ S, ‖nF q‖ = 1 ∧ ∀ v ∈ tangentConeAt ℝ F q, ⟪nF q, v⟫ = 0)
    (hF2 : ∀ p ∈ F \ S, ∃ (U : Set E3) (g : E3 → E3), IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
      ∀ q ∈ U ∩ (F \ S), nF q = g q)
    (hF3 : ∀ K ⊆ F \ S, IsCompact K → ∃ δ > (0 : ℝ), ∀ q ∈ K, ∀ ε ∈ Ioo 0 δ,
      q + ε • nF q ∈ C ∧ q - ε • nF q ∈ B)
    (hS1 : ∀ q ∈ S \ F, ‖nS q‖ = 1 ∧ ∀ v ∈ tangentConeAt ℝ S q, ⟪nS q, v⟫ = 0)
    (hS2 : ∀ p ∈ S \ F, ∃ (U : Set E3) (g : E3 → E3), IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
      ∀ q ∈ U ∩ (S \ F), nS q = g q)
    (hS3 : ∀ K ⊆ S \ F, IsCompact K → ∃ δ > (0 : ℝ), ∀ q ∈ K, ∀ ε ∈ Ioo 0 δ,
      q + ε • nS q ∈ C ∧ q - ε • nS q ∈ B) :
    ∃ N : ι ⊕ κ → ℝ → E3, (∀ j, ContDiff ℝ ∞ (N j) ∧ Function.Periodic (N j) (2 * Real.pi) ∧
      (∀ t, Sum.elim x y j t ∈ c.carrier → N j t = 0) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t, Sum.elim x y j t ∉ c.carrier →
        Sum.elim x y j t + ε • N j t ∈ C) ∧
      (∀ i t, (∀ v ∈ tangentConeAt ℝ F (x i t), ⟪N (Sum.inl i) t, v⟫ = 0) ∧
        (x i t ∈ Q → N (Sum.inl i) t = nF (x i t))) ∧
      ∀ k t, (∀ v ∈ tangentConeAt ℝ S (y k t), ⟪N (Sum.inr k) t, v⟫ = 0) ∧
        (y k t ∈ Q → N (Sum.inr k) t = nS (y k t)) := by
  have hl : ∀ i, ∃ N : ℝ → E3, ContDiff ℝ ∞ N ∧ Function.Periodic N (2 * Real.pi) ∧
      (∀ t, ∀ v ∈ tangentConeAt ℝ F (x i t), ⟪N t, v⟫ = 0) ∧
      (∀ t, x i t ∈ c.carrier → N t = 0) ∧ (∀ t, x i t ∈ Q → N t = nF (x i t)) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t, x i t ∉ c.carrier → x i t + ε • N t ∈ C := fun i =>
    h.exists_nudge hc hF1 hF2 hF3 (hx i) (fun t => hL (Sum.inl i) t)
      (fun t ht hS => htr (Sum.inl i) t ht ⟨deriv_mem_tangentConeAt
        ((hx i).contDiff.differentiable (by simp) t) (hx i).mem, hS⟩) hQ
      fun t => hQc (Sum.inl i) t
  have hr : ∀ k, ∃ N : ℝ → E3, ContDiff ℝ ∞ N ∧ Function.Periodic N (2 * Real.pi) ∧
      (∀ t, ∀ v ∈ tangentConeAt ℝ S (y k t), ⟪N t, v⟫ = 0) ∧
      (∀ t, y k t ∈ c.carrier → N t = 0) ∧ (∀ t, y k t ∈ Q → N t = nS (y k t)) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t, y k t ∉ c.carrier → y k t + ε • N t ∈ C := fun k =>
    h.swap.exists_nudge hc.symm hS1 hS2 hS3 (hy k) (fun t => hL (Sum.inr k) t)
      (fun t ht hF => htr (Sum.inr k) t ht ⟨hF, deriv_mem_tangentConeAt
        ((hy k).contDiff.differentiable (by simp) t) (hy k).mem⟩) hQ
      fun t => hQc (Sum.inr k) t
  choose Nl hl using hl
  choose Nr hr using hr
  exact ⟨Sum.elim Nl Nr, Sum.forall.2
    ⟨fun i => ⟨(hl i).1, (hl i).2.1, (hl i).2.2.2.1, (hl i).2.2.2.2.2⟩,
      fun k => ⟨(hr k).1, (hr k).2.1, (hr k).2.2.2.1, (hr k).2.2.2.2.2⟩⟩,
    fun i t => ⟨(hl i).2.2.1 t, (hl i).2.2.2.2.1 t⟩,
    fun k t => ⟨(hr k).2.2.1 t, (hr k).2.2.2.2.1 t⟩⟩

/-- The weights of the angle sum are those of the nudges, with the sign changed on `S`. -/
theorem elim_weights {α β : Type*} {u : α → ℝ → E3} {v : β → ℝ → E3} (hu : ∀ i, IsLoopIn F (u i))
    (hv : ∀ k, IsLoopIn S (v k)) (r : α → ℤ) (s : β → ℤ) (j : α ⊕ β) :
    ((∀ t, Sum.elim u v j t ∈ F) ∧ Sum.elim r s j = Sum.elim r (fun k => -s k) j) ∨
      ((∀ t, Sum.elim u v j t ∈ S) ∧ Sum.elim r s j = -Sum.elim r (fun k => -s k) j) := by
  cases j with
  | inl i => exact Or.inl ⟨(hu i).mem, rfl⟩
  | inr k => exact Or.inr ⟨(hv k).mem, by simp⟩

/-- Two weighted sums commute. -/
theorem sum_mul_sum_comm {α β : Type*} [Fintype α] [Fintype β] (u : α → ℤ) (v : β → ℤ)
    (M : α → β → ℤ) : ∑ b, v b * ∑ a, u a * M a b = ∑ a, u a * ∑ b, v b * M a b := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The double sums of the two forms regrouped by loop. -/
theorem sum_forms_eq_sum_linking {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι']
    [Fintype κ'] (p : ι → ℤ) (q : κ → ℤ) (p' : ι' → ℤ) (q' : κ' → ℤ) (X Y : ι → ι' → ℤ)
    (U V : κ → κ' → ℤ) (P : κ → ι' → ℤ) (R : ι → κ' → ℤ) :
    ((∑ i', p' i' * (∑ i, p i * X i i' - ∑ k, q k * P k i')) +
        ∑ k', q' k' * (∑ i, p i * R i k' - ∑ k, q k * U k k')) +
      ((∑ i, p i * (∑ i', p' i' * Y i i' - ∑ k', q' k' * R i k')) +
        ∑ k, q k * (∑ i', p' i' * P k i' - ∑ k', q' k' * V k k')) =
      (∑ i, ∑ i', p i * p' i' * (X i i' + Y i i')) -
        ∑ k, ∑ k', q k * q' k' * (U k k' + V k k') := by
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_mul_sum_comm p p' X, sum_mul_sum_comm q p' P, sum_mul_sum_comm p q' R,
    sum_mul_sum_comm q q' U]
  simp only [Finset.mul_sum, mul_assoc]
  ring

/-- **Isotropy in general position.** -/
theorem IsCrossedPair.transfer_sum_eq_zero_of_generic {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ]
    [Fintype ι'] [Fintype κ'] (h : IsCrossedPair L c F S) (hc : IsColouring F S B C)
    {x : ι → ℝ → E3} {y : κ → ℝ → E3} {x' : ι' → ℝ → E3} {y' : κ' → ℝ → E3}
    (hx : ∀ i, IsLoopIn F (x i)) (hy : ∀ k, IsLoopIn S (y k)) (hx' : ∀ i, IsLoopIn F (x' i))
    (hy' : ∀ k, IsLoopIn S (y' k)) (hgen : IsGenericFamily F S c.carrier (Sum.elim x y))
    (hgen' : IsGenericFamily F S c.carrier (Sum.elim x' y'))
    (hL : ∀ j t, Sum.elim x y j t ∉ L.carrier) (hL' : ∀ j t, Sum.elim x' y' j t ∉ L.carrier)
    (hdisj : Disjoint (curveSupport (Sum.elim x y) ∩ c.carrier)
      (curveSupport (Sum.elim x' y') ∩ c.carrier))
    {p : ι → ℤ} {q : κ → ℤ} {p' : ι' → ℤ} {q' : κ' → ℤ}
    (hR : ∀ z, IsLoopIn C z → ∑ i, p i * curveLinkingNumber (x i) z -
      ∑ k, q k * curveLinkingNumber (y k) z = 0)
    (hR' : ∀ z, IsLoopIn C z → ∑ i, p' i * curveLinkingNumber (x' i) z -
      ∑ k, q' k * curveLinkingNumber (y' k) z = 0)
    {M : ι → ι' → ℤ} (hM : ∀ i i', IsTransferLinkingNumber F (x i) (x' i') (M i i'))
    {M' : κ → κ' → ℤ} (hM' : ∀ k k', IsTransferLinkingNumber S (y k) (y' k') (M' k k')) :
    (∑ i, ∑ i', p i * p' i' * M i i') - ∑ k, ∑ k', q k * q' k' * M' k k' = 0 := by
  classical
  set a := Sum.elim x y
  set a' := Sum.elim x' y'
  set w : ι ⊕ κ → ℤ := Sum.elim p fun k => -q k with hw
  set w' : ι' ⊕ κ' → ℤ := Sum.elim p' fun k => -q' k with hw'
  have hmem : ∀ j t, a j t ∈ curveSupport a := fun j t => mem_iUnion.2 ⟨j, t, rfl⟩
  have hmem' : ∀ j t, a' j t ∈ curveSupport a' := fun j t => mem_iUnion.2 ⟨j, t, rfl⟩
  have hoff' : ∀ j t, a' j t ∈ c.carrier → a' j t ∉ curveSupport a := fun j t ht hs =>
    disjoint_left.1 hdisj ⟨hs, ht⟩ ⟨hmem' j t, ht⟩
  have hoff : ∀ j t, a j t ∈ c.carrier → a j t ∉ curveSupport a' := fun j t ht hs =>
    disjoint_left.1 hdisj ⟨hmem j t, ht⟩ ⟨hs, ht⟩
  have hsub : curveSupport a ⊆ F ∪ S := fun z hz => by
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hz
    exact (hgen.mem j).elim (fun hF => Or.inl (hF t)) fun hS => Or.inr (hS t)
  have hsub' : curveSupport a' ⊆ F ∪ S := fun z hz => by
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hz
    exact (hgen'.mem j).elim (fun hF => Or.inl (hF t)) fun hS => Or.inr (hS t)
  have hCoff : ∀ {D : Set E3}, D ⊆ F ∪ S → Disjoint C D := fun hD => disjoint_left.2 fun z hz hzD =>
    (hc.union_eq ▸ Or.inr hz : z ∈ (F ∪ S)ᶜ) (hD hzD)
  obtain ⟨f, hf⟩ := exists_isPotentialOn_angleSum (w := w)
    (fun j => (hgen.contDiff j).of_le ENat.LEInfty.out) hgen.periodic hc.isOpen_right (hCoff hsub)
    fun z hz => by
      rw [Fintype.sum_sum_type, ← hR z hz]
      simp [hw, a, sub_eq_add_neg]
  obtain ⟨f', hf'⟩ := exists_isPotentialOn_angleSum (w := w')
    (fun j => (hgen'.contDiff j).of_le ENat.LEInfty.out) hgen'.periodic hc.isOpen_right
    (hCoff hsub') fun z hz => by
      rw [Fintype.sum_sum_type, ← hR' z hz]
      simp [hw', a', sub_eq_add_neg]
  obtain ⟨nF, hF1, hF2, hF3⟩ :=
    hc.exists_normal h.isCompact_right.isClosed h.isSurfaceAt_of_notMem.1
  obtain ⟨nS, hS1, hS2, hS3⟩ :=
    hc.symm.exists_normal h.isCompact_left.isClosed h.isSurfaceAt_of_notMem.2
  have hclosed : IsClosed (curveSupport a) :=
    isClosed_curveSupport (fun j => (hgen.contDiff j).continuous) hgen.periodic
  have hclosed' : IsClosed (curveSupport a') :=
    isClosed_curveSupport (fun j => (hgen'.contDiff j).continuous) hgen'.periodic
  obtain ⟨N, hN, hNF, hNS⟩ := h.exists_nudges hc hx hy hL hgen.transversal hclosed'
    (fun j t hQ hX => hoff j t hX hQ) hF1 hF2 hF3 hS1 hS2 hS3
  obtain ⟨N', hN', hNF', hNS'⟩ := h.exists_nudges hc hx' hy' hL' hgen'.transversal hclosed
    (fun j t hQ hX => hoff' j t hX hQ) hF1 hF2 hF3 hS1 hS2 hS3
  obtain ⟨D', hD', hE'⟩ := h.exists_side_values hc hgen.contDiff hgen.periodic hsub hgen' hf hf'
    (elim_weights hx' hy' p' q') hoff' (fun j => (hN' j).1) (fun j => (hN' j).2.1)
    (fun j => (hN' j).2.2.1)
    fun j => (hN' j).2.2.2
  obtain ⟨D, hD, hE⟩ := h.exists_side_values hc hgen'.contDiff hgen'.periodic hsub' hgen hf' hf
    (elim_weights hx hy p q) hoff (fun j => (hN j).1) (fun j => (hN j).2.1) (fun j => (hN j).2.2.1)
    fun j => (hN j).2.2.2
  -- the values at the points of both families cancel
  have hzero : (∑ z ∈ hgen'.finite.toFinset, D' z) + ∑ z ∈ hgen.finite.toFinset, D z = 0 := by
    have hd : Disjoint hgen'.finite.toFinset hgen.finite.toFinset :=
      Finite.disjoint_toFinset.2 hdisj.symm
    have hcar : ∀ z ∈ hgen.finite.toFinset, z ∉ hgen'.finite.toFinset :=
      fun z hz hz' => Finset.disjoint_left.1 hd hz' hz
    rw [Finset.sum_congr rfl fun z hz => (if_pos hz : (if z ∈ hgen'.finite.toFinset then D' z
        else D z) = D' z).symm,
      Finset.sum_congr rfl fun z hz => (if_neg (hcar z hz) : (if z ∈ hgen'.finite.toFinset then D' z
        else D z) = D z).symm, ← Finset.sum_union hd]
    refine h.sum_hit_values_eq_zero hc hgen.contDiff hgen.periodic hgen'.contDiff hgen'.periodic
      hf hf' _ ?_ fun i τ hiτ => ?_
    · rw [Finset.coe_union, Finite.coe_toFinset, Finite.coe_toFinset, ← union_inter_distrib_right,
        union_comm]
    · rcases Finset.mem_union.1 hiτ with hz | hz
      · rw [if_pos hz]
        exact hD' i τ ((Finite.mem_toFinset _).1 hz).1
      · rw [if_neg (hcar _ hz)]
        filter_upwards [hD i τ ((Finite.mem_toFinset _).1 hz).1] with s hs
        rw [← jumpChange_comm hf hf', hs]
  -- loops of the two surfaces are apart
  have hne : ∀ {u v : ℝ → E3}, (∀ s, u s ∈ F) → (∀ t, v t ∈ S) → (∀ s, u s ∉ L.carrier) →
      (∀ s, u s ∈ c.carrier → u s ∉ range v) → ∀ s t, u s ≠ v t := fun hu hv huL huc s t e =>
    ((h.inter_eq ▸ (⟨hu s, e ▸ hv t⟩ : _ ∈ F ∩ S)) : _ ∈ L.carrier ∪ c.carrier).elim (huL s)
      fun hX => huc s hX ⟨t, e.symm⟩
  have hxy : ∀ i k' s t, x i s ≠ y' k' t := fun i k' => hne (hx i).mem (hy' k').mem
    (fun s => hL (Sum.inl i) s)
    fun s hX hr => hoff (Sum.inl i) s hX (mem_iUnion.2 ⟨Sum.inr k', hr⟩)
  have hxy' : ∀ i' k s t, x' i' s ≠ y k t := fun i' k => hne (hx' i').mem (hy k).mem
    (fun s => hL' (Sum.inl i') s)
    fun s hX hr => hoff' (Sum.inl i') s hX (mem_iUnion.2 ⟨Sum.inr k, hr⟩)
  have hsymm : ∀ {u v : ℝ → E3}, ContDiff ℝ ∞ u → ContDiff ℝ ∞ v → (∀ s t, u s ≠ v t) →
      curveLinkingNumber u v = curveLinkingNumber v u := fun hu hv hd => by
    rw [curveLinkingNumber, curveLinkingNumber, Knot.linkingIntegral_symm
      (hu.of_le ENat.LEInfty.out) (hv.of_le ENat.LEInfty.out) hd]
  -- the short nudges
  have hTF : ∀ i i', ∀ᶠ ε in 𝓝[>] (0 : ℝ), M i i' =
      curveLinkingNumber (x i) (fun t => x' i' t + ε • N' (Sum.inl i') t) +
        curveLinkingNumber (x' i') (fun t => x i t + ε • N (Sum.inl i) t) := fun i i' =>
    (eventually_transfer_eq_nudge_add_nudge h.isCompact_left h.isSurfaceAt_left
      h.isSurfaceWithEdgeAt_left (hx i) (hx' i') (hN _).1 (hN _).2.1 (fun t => (hNF i t).1)
      (hN' _).1 (hN' _).2.1 (fun t => (hNF' i' t).1) (fun s t e => by
        have hs : x i s ∈ curveSupport a' := e ▸ hmem' (Sum.inl i') t
        have hs' : x' i' t ∈ curveSupport a := by rw [← e]; exact hmem (Sum.inl i) s
        rw [(hNF i s).2 hs, (hNF' i' t).2 hs', e]
        refine ⟨rfl, fun h0 => ?_⟩
        have hX : x' i' t ∈ F \ S := ⟨(hx' i').mem t, fun hS =>
          ((h.inter_eq ▸ (⟨(hx' i').mem t, hS⟩ : _ ∈ F ∩ S)) : _ ∈ L.carrier ∪ c.carrier).elim
            (hL' (Sum.inl i') t) fun hX => hoff' (Sum.inl i') t hX hs'⟩
        simpa [h0] using (hF1 _ hX).1) (hM i i')).mono fun ε hε => hε.2
  have hTS : ∀ k k', ∀ᶠ ε in 𝓝[>] (0 : ℝ), M' k k' =
      curveLinkingNumber (y k) (fun t => y' k' t + ε • N' (Sum.inr k') t) +
        curveLinkingNumber (y' k') (fun t => y k t + ε • N (Sum.inr k) t) := fun k k' =>
    (eventually_transfer_eq_nudge_add_nudge h.isCompact_right h.isSurfaceAt_right
      h.swap.isSurfaceWithEdgeAt_left (hy k) (hy' k') (hN _).1 (hN _).2.1 (fun t => (hNS k t).1)
      (hN' _).1 (hN' _).2.1 (fun t => (hNS' k' t).1) (fun s t e => by
        have hs : y k s ∈ curveSupport a' := e ▸ hmem' (Sum.inr k') t
        have hs' : y' k' t ∈ curveSupport a := by rw [← e]; exact hmem (Sum.inr k) s
        rw [(hNS k s).2 hs, (hNS' k' t).2 hs', e]
        refine ⟨rfl, fun h0 => ?_⟩
        have hX : y' k' t ∈ S \ F := ⟨(hy' k').mem t, fun hF =>
          ((h.inter_eq ▸ (⟨hF, (hy' k').mem t⟩ : _ ∈ F ∩ S)) : _ ∈ L.carrier ∪ c.carrier).elim
            (hL' (Sum.inr k') t) fun hX => hoff' (Sum.inr k') t hX hs'⟩
        simpa [h0] using (hS1 _ hX).1) (hM' k k')).mono fun ε hε => hε.2
  have hpush : ∀ {u v W : ℝ → E3}, ContDiff ℝ ∞ u → Function.Periodic u (2 * Real.pi) →
      ContDiff ℝ ∞ v → Function.Periodic v (2 * Real.pi) → ContDiff ℝ ∞ W →
      Function.Periodic W (2 * Real.pi) → (∀ s t, u s ≠ v t) → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      curveLinkingNumber u (fun t => v t + ε • W t) = curveLinkingNumber u v :=
    fun hu hup hv hvp hW hWp hd => nhdsWithin_le_nhds
      ((eventually_curveLinkingNumber_push hu hup hv hvp hW hWp hd).mono fun ε hε => hε.2)
  obtain ⟨ε, eTF, eTS, e1, e2, e3, e4, eD', eD⟩ :=
    ((eventually_all.2 fun i => eventually_all.2 (hTF i)).and <|
    (eventually_all.2 fun k => eventually_all.2 (hTS k)).and <|
    (eventually_all.2 fun k => eventually_all.2 fun i' => hpush (hy k).contDiff (hy k).periodic
      (hx' i').contDiff (hx' i').periodic (hN' (Sum.inl i')).1 (hN' (Sum.inl i')).2.1
      fun s t => (hxy' i' k t s).symm).and <|
    (eventually_all.2 fun i => eventually_all.2 fun k' => hpush (hx i).contDiff (hx i).periodic
      (hy' k').contDiff (hy' k').periodic (hN' (Sum.inr k')).1 (hN' (Sum.inr k')).2.1
      (hxy i k')).and <|
    (eventually_all.2 fun k' => eventually_all.2 fun i => hpush (hy' k').contDiff (hy' k').periodic
      (hx i).contDiff (hx i).periodic (hN (Sum.inl i)).1 (hN (Sum.inl i)).2.1
      fun s t => (hxy i k' t s).symm).and <|
    (eventually_all.2 fun i' => eventually_all.2 fun k => hpush (hx' i').contDiff
      (hx' i').periodic (hy k).contDiff (hy k).periodic (hN (Sum.inr k)).1 (hN (Sum.inr k)).2.1
      (hxy' i' k)).and <|
    hE'.and hE).exists
  have hS0 : (∑ j, Sum.elim p' q' j *
      ∑ k, w k * curveLinkingNumber (a k) fun t => a' j t + ε • N' j t) +
      ∑ j, Sum.elim p q j *
        ∑ k, w' k * curveLinkingNumber (a' k) (fun t => a j t + ε • N j t) = 0 := by
    have hreal := congrArg₂ (· + ·) eD' eD
    simp only [← mul_add] at hreal
    rw [hzero] at hreal
    exact_mod_cast (mul_eq_zero.1 hreal).resolve_left (by positivity)
  simp only [Fintype.sum_sum_type, hw, hw', a, a', Sum.elim_inl, Sum.elim_inr, neg_mul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg, e1, e2, e3, e4] at hS0
  simp only [hsymm (hy' _).contDiff (hx _).contDiff fun s t => (hxy _ _ t s).symm,
    hsymm (hx' _).contDiff (hy _).contDiff (hxy' _ _)] at hS0
  rw [← hS0, sum_forms_eq_sum_linking p q p' q'
    (fun i i' => curveLinkingNumber (x i) fun t => x' i' t + ε • N' (Sum.inl i') t)
    (fun i i' => curveLinkingNumber (x' i') fun t => x i t + ε • N (Sum.inl i) t)
    (fun k k' => curveLinkingNumber (y k) fun t => y' k' t + ε • N' (Sum.inr k') t)
    (fun k k' => curveLinkingNumber (y' k') fun t => y k t + ε • N (Sum.inr k) t)
    (fun k i' => curveLinkingNumber (y k) (x' i')) fun i k' => curveLinkingNumber (x i) (y' k')]
  simp only [eTF, eTS]

end Knot.GordonLitherland
