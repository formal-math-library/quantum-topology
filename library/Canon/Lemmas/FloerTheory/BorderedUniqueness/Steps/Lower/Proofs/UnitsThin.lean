/-
Lemmas only: the lift of a thin domain that has one cut on its own.
-/
import Canon.Lemmas.FloerAnalysis.ISO.PeriodicBridge

/-!
# Lifts of thin domains

A function split along two families that is constant across every cut of the first but one, and
takes two consecutive values at that one, is the value of a lift with coefficient one there and
zero on the other cuts of the first family, up to its sign.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_lift_single`: the lift.
-/

open Set Filter Topology Function FloerAnalysis FloerAnalysis.Isotopy Manifold3

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {S : Type*} [TopologicalSpace S] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {W C : CutFamily S ι}

/-- **The lift of a thin domain.**  Let `T` split along two families, be locally constant at a
point of every cut of the first but the `k`-th off the second, and take both values `a` and
`a + 1` and no other near such a point of the `k`-th.  Then a lift with the coefficient one on
the `k`-th cut and zero on the others of the first family has the value zero where `T` has. -/
theorem exists_lift_single (hW : ∀ i, W.curve i ⊆ closure (W.curve i \ C.union))
    (hC : ∀ j, C.curve j ⊆ closure (C.curve j \ W.union)) {T : S → ℤ}
    (hT : IsSplit W.union C.union T) {b : Set S} (hb : b ⊆ (W.union ∪ C.union)ᶜ)
    (hTb : ∀ y ∈ b, T y = 0) {k : ι}
    (hother : ∀ i, i ≠ k → ∃ q ∈ W.curve i, q ∉ C.union ∧
      ∃ a : ℤ, ∀ᶠ x in 𝓝 q, x ∉ W.union → T x = a)
    (hjump : ∃ q ∈ W.curve k, q ∉ C.union ∧ ∃ a : ℤ,
      (∀ᶠ x in 𝓝 q, x ∉ W.union → T x = a ∨ T x = a + 1) ∧
      q ∈ closure {x | x ∉ W.union ∧ T x = a} ∧ q ∈ closure {x | x ∉ W.union ∧ T x = a + 1}) :
    ∃ (κ : ι → ℤ) (Λ : C(S, ℝ)), IsPeriodicLift W C b (Pi.single k 1) κ Λ ∧
      ∀ x ∉ W.union ∪ C.union, T x = 0 → liftValue W C (Pi.single k 1) κ Λ x = 0 := by
  obtain ⟨n, m, L, hL, hv⟩ := exists_periodicLift_of_isSplit hb hT hTb hW hC
  -- the first combination with `T` is continuous off the second family
  have hsum : ∀ x ∉ W.union ∪ C.union, W.combo n x + (T x : ℝ) = L x - C.combo m x := fun x hx => by
    rw [← hv x hx, liftValue]
    ring
  have hn : ∀ i, i ≠ k → n i = 0 := fun i hi => by
    obtain ⟨q, hq, hqC, a, ha⟩ := hother i hi
    refine W.eq_zero_of_tendsto_combo n hq C.isClosed_union hqC
      ((((L.continuous.continuousAt.sub (C.continuousAt_combo_of_notMem m hqC)).sub
        (continuousAt_const (y := (a : ℝ)))).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ha] with x hx hx'
    have h1 := hsum x hx
    rw [hx' fun h => hx (Or.inl h)] at h1
    simp only [Pi.sub_apply]
    linarith
  obtain ⟨q, hq, hqC, a, hab, ha₀, ha₁⟩ := hjump
  set f : S → ℝ := fun x => L x - C.combo m x - W.combo (Function.update n k 0) x
  have hfq : ContinuousAt f q :=
    (L.continuous.continuousAt.sub (C.continuousAt_combo_of_notMem m hqC)).sub
      (W.continuousAt_combo _ fun i hi => by rw [W.eq_of_mem hi hq]; simp)
  have hk : ∀ x ∉ W.union ∪ C.union, (n k : ℝ) * W.cut k x + (T x : ℝ) = f x := fun x hx => by
    have h1 := hsum x hx
    rw [W.combo_eq_add n k x] at h1
    simp only [f]
    linarith
  have hCo : ∀ᶠ x in 𝓝 q, x ∉ C.union := C.isClosed_union.isOpen_compl.mem_nhds hqC
  -- the coefficient is a sign
  have hne : n k ≠ 0 := fun h0 => by
    have key : ∀ c : ℤ, q ∈ closure {x | x ∉ W.union ∧ T x = c} → f q = c := fun c hc => by
      have : (𝓝[{x | x ∉ W.union ∧ T x = c}] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hc
      refine tendsto_nhds_unique (l := 𝓝[{x | x ∉ W.union ∧ T x = c}] q)
        (hfq.tendsto.mono_left nhdsWithin_le_nhds) ((tendsto_congr' ?_).2 tendsto_const_nhds)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hCo] with x hx hxC
      rw [← hk x fun h => h.elim hx.1 hxC, h0, hx.2]
      simp
    have := (key a ha₀).symm.trans (key (a + 1) ha₁)
    norm_cast at this
    linarith
  obtain ⟨N, hN, hNo, hqN⟩ := _root_.mem_nhds_iff.1
    (hab.and (hCo.and (W.others_compl_mem_nhds hq)))
  obtain ⟨U, Up, Um, g, hU, hqU, hUN, -, -, -, -, hd, hun, hclp, hclm, hg, hgp, hgm⟩ :=
    (W.isCut k).sides q hq N (hNo.mem_nhds hqN)
  have hsub : ∀ x ∈ Up ∪ Um, x ∈ N ∧ x ∉ W.union ∪ C.union := fun x hx => by
    obtain ⟨hxU, hxk⟩ := hun.subset hx
    obtain ⟨-, hxC, hxo⟩ := hN (hUN hxU)
    refine ⟨hUN hxU, fun h => h.elim (fun h => ?_) hxC⟩
    obtain ⟨i, hi⟩ := W.mem_union.1 h
    rcases eq_or_ne i k with rfl | hik
    exacts [hxk hi, hxo (mem_iUnion₂.2 ⟨i, hik, hi⟩)]
  -- near the point the values on one side lie within one of each other and of the other side
  have key : ∀ (V : Set S) (e : ℝ), V ⊆ Up ∪ Um → q ∈ closure V →
      (∀ x ∈ V, W.cut k x = g x - e) →
      f q - n k * (g q - e) ∈ Icc (a : ℝ) (a + 1) := fun V e hV hqV he => by
    have : (𝓝[V] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hqV
    have hlim : Tendsto (fun x => f x - n k * (g x - e)) (𝓝[V] q) (𝓝 (f q - n k * (g q - e))) :=
      (hfq.sub (continuousAt_const.mul ((hg.continuousAt (hU.mem_nhds hqU)).sub
        continuousAt_const))).tendsto.mono_left nhdsWithin_le_nhds
    refine isClosed_Icc.mem_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨hxN, hxWC⟩ := hsub x (hV hx)
    have h1 := hk x hxWC
    rw [he x hx] at h1
    rw [show f x - n k * (g x - e) = (T x : ℝ) by linarith]
    rcases (hN hxN).1 fun h => hxWC (Or.inl h) with h | h <;> rw [h] <;> simp
  have h₁ := key Up 1 subset_union_left hclp fun x hx => by rw [hgp x hx]; ring
  have h₀ := key Um 0 subset_union_right hclm fun x hx => by
    rw [hgm x ⟨(hun.subset (Or.inr hx)).1, fun h => disjoint_left.1 hd h hx⟩]; ring
  have habs : n k = 1 ∨ n k = -1 := by
    have h2 : |(n k : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith [h₁.1, h₀.2, h₁.2, h₀.1],
      by linarith [h₁.2, h₀.1]⟩
    rw [← Int.cast_abs] at h2
    have h3 : |n k| ≤ 1 := by exact_mod_cast h2
    rw [abs_le] at h3
    omega
  -- with its sign the lift has coefficient one
  have hsq : n k * n k = 1 := by rcases habs with h | h <;> rw [h] <;> rfl
  have hsingle : n k • n = Pi.single k 1 := funext fun i => by
    rcases eq_or_ne i k with rfl | hik
    · simp [hsq]
    · simp [hik, hn i hik]
  have hcombo : ∀ (F : CutFamily S ι) (p : ι → ℤ) (x : S),
      F.combo (n k • p) x = n k * F.combo p x := fun F p x => by
    simp [CutFamily.combo, Finset.mul_sum, mul_assoc]
  let Λ : C(S, ℝ) := ⟨fun x => n k * L x, continuous_const.mul L.continuous⟩
  have hvalue : ∀ x, liftValue W C (Pi.single k 1) (n k • m) Λ x =
      n k * liftValue W C n m L x := fun x => by
    simp only [liftValue, ← hsingle, hcombo, Λ, ContinuousMap.coe_mk]
    ring
  refine ⟨n k • m, Λ, ⟨fun x => ?_, fun y hy => ?_⟩, fun x hx h0 => ?_⟩
  · rw [← hsingle]
    simp only [hcombo, ← mul_add, Λ, ContinuousMap.coe_mk]
    rw [← zsmul_eq_mul, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_zsmul, hL.1]
  · rw [hvalue, hL.2 y hy, mul_zero]
  · rw [hvalue, hv x hx, h0, Int.cast_zero, mul_zero]

end FloerTheory.BorderedUniqueness.Lower

end
