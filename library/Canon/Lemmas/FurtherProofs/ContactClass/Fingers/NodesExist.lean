/-
Nodes of a periodic height function at which a curve is embedded.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.RegularNodes
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Nodes exist

A closed curve with a smooth periodic height has nodes near given regular levels. The levels are
moved a little one after the other, so that the curve has no double points in the zones of the nodes
and avoids given points there.

## Main results

* `FurtherProofs.ContactClass.exists_levels`: the moved levels;
* `FurtherProofs.ContactClass.exists_isNodes`: the nodes.
-/

open Set Filter Topology
open scoped ContDiff Real

namespace FurtherProofs.ContactClass

/-- **Regular levels in general position.** The levels `l i` are moved a little, to `c i`, so that
the curve has no double points over the bands about them and avoids the points `F` there. -/
theorem exists_levels {X : Type*} [TopologicalSpace X] [T2Space X] {t : ℝ → ℝ}
    (ht : ContDiff ℝ ∞ t) (hper : ∀ u, t (u + 2 * π) = t u) {N : ℕ} {l : ℕ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hd : ∀ i ≤ N, ∀ u, |t u - l i| ≤ δ → deriv t u ≠ 0) {f : ℝ → X}
    (hf : ∀ i ≤ N, ∀ u, |t u - l i| ≤ δ → ContinuousAt f u) (hfper : ∀ u, f (u + 2 * π) = f u)
    (hfi : ∀ i ≤ N, ∀ u u', |t u - l i| ≤ δ → |t u' - l i| ≤ δ → f u = f u' →
      ∃ j : ℤ, u' = u + j * (2 * π)) {F : Set X} (hF : F.Finite) :
    ∃ (c : ℕ → ℝ) (η : ℝ), 0 < η ∧ (∀ i ≤ N, |c i - l i| + η < δ) ∧
      (∀ i ≤ N, (∃ u, t u = l i) → ∃ u, t u = c i) ∧
      (∀ i ≤ N, ∀ u, |t u - c i| ≤ η → f u ∉ F) ∧
      ∀ i ≤ N, ∀ j ≤ N, ∀ u u', |t u - c i| ≤ η → |t u' - c j| ≤ η → f u = f u' →
        ∃ n : ℤ, u' = u + n * (2 * π) := by
  have hp : ∀ u (j : ℤ), t (u - j * (2 * π)) = t u := fun u j =>
    Function.Periodic.sub_int_mul_eq hper j
  have hfp : ∀ u (j : ℤ), f (u - j * (2 * π)) = f u := fun u j =>
    Function.Periodic.sub_int_mul_eq hfper j
  have hdiff : Differentiable ℝ t := ht.differentiable (by simp)
  -- the values of `f` on a level are finitely many
  have hfin : ∀ i ≤ N, ∀ a, |a - l i| ≤ δ → (f '' {u | t u = a}).Finite := by
    intro i hi a ha
    have h1 : {u | u ∈ Icc 0 (2 * π) ∧ t u = a}.Finite := by
      by_contra hinf
      obtain ⟨x, -, hx⟩ := (Set.not_finite.1 hinf).exists_accPt_of_subset_isCompact
        isCompact_Icc fun u hu => hu.1
      have h2 : ∀ᶠ u in 𝓝[≠] x, t u ≠ a := by
        by_cases h : t x = a
        · exact (hdiff x).hasDerivAt.eventually_ne (hd i hi x (h ▸ ha))
        · exact (ht.continuous.continuousAt.eventually_ne h).filter_mono nhdsWithin_le_nhds
      obtain ⟨u, hu, hu'⟩ := ((accPt_iff_frequently_nhdsNE.1 hx).and_eventually h2).exists
      exact hu' hu.2
    refine (h1.image f).subset ?_
    rintro _ ⟨u, hu, rfl⟩
    have h2 := Int.floor_le (u / (2 * π))
    have h3 := (Int.lt_floor_add_one (u / (2 * π))).le
    rw [le_div_iff₀ Real.two_pi_pos] at h2
    rw [div_le_iff₀ Real.two_pi_pos] at h3
    exact ⟨u - ⌊u / (2 * π)⌋ * (2 * π), ⟨⟨by linarith, by linarith⟩, (hp _ _).trans hu⟩, hfp _ _⟩
  -- a level that avoids finitely many values
  have hnext : ∀ i ≤ N, ∀ Y : Set X, Y.Finite → ∃ a, |a - l i| < δ / 4 ∧
      ((∃ u, t u = l i) → ∃ u, t u = a) ∧ ∀ u, t u = a → f u ∉ Y := by
    intro i hi Y hY
    have h1 : {a | |a - l i| < δ / 4 ∧ ((∃ u, t u = l i) → ∃ u, t u = a)} ∈ 𝓝 (l i) := by
      have h2 : ∀ᶠ a in 𝓝 (l i), |a - l i| < δ / 4 := Metric.ball_mem_nhds _ (by positivity)
      by_cases h : ∃ u, t u = l i
      · obtain ⟨u, hu⟩ := h
        have h3 : range t ∈ 𝓝 (l i) := by
          rw [← hu, ← HasStrictDerivAt.map_nhds_eq (ht.contDiffAt.hasStrictDerivAt (by simp))
            (hd i hi u (by simpa [hu] using hδ.le))]
          exact range_mem_map
        filter_upwards [h2, h3] with a h2 h3 using ⟨h2, fun _ => h3⟩
      · filter_upwards [h2] with a h2 using ⟨h2, fun h' => absurd h' h⟩
    have h2 : (⋃ y ∈ Y, {a | |a - l i| ≤ δ ∧ ∃ u, t u = a ∧ f u = y}).Finite := by
      refine hY.biUnion fun y _ => Set.Subsingleton.finite ?_
      rintro _ ⟨h3, u, rfl, hu⟩ _ ⟨h4, u', rfl, hu'⟩
      obtain ⟨j, rfl⟩ := hfi i hi u u' h3 h4 (hu.trans hu'.symm)
      exact (Function.Periodic.int_mul hper j u).symm
    obtain ⟨a, ha, ha'⟩ := ((infinite_of_mem_nhds (l i) h1).sdiff h2).nonempty
    exact ⟨a, ha.1, ha.2, fun u hu hY => ha' (mem_biUnion hY
      ⟨by linarith [ha.1], u, hu, rfl⟩)⟩
  -- levels with different values
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ i < N + 1, |c i - l i| < δ / 4 ∧
      ((∃ u, t u = l i) → ∃ u, t u = c i) ∧ ∀ u, t u = c i → f u ∉ F ∧
        ∀ j < i, ∀ u', t u' = c j → f u ≠ f u' := by
    suffices h : ∀ n ≤ N + 1, ∃ c : ℕ → ℝ, ∀ i < n, |c i - l i| < δ / 4 ∧
        ((∃ u, t u = l i) → ∃ u, t u = c i) ∧ ∀ u, t u = c i → f u ∉ F ∧
          ∀ j < i, ∀ u', t u' = c j → f u ≠ f u' from h (N + 1) le_rfl
    intro n
    induction n with
    | zero => exact fun _ => ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ n ih =>
      intro hn
      obtain ⟨c, hc⟩ := ih (by omega)
      obtain ⟨a, h1, h2, h3⟩ := hnext n (by omega) (F ∪ ⋃ j ∈ Iio n, f '' {u | t u = c j})
        (hF.union ((finite_Iio n).biUnion fun j hj => hfin j (by have := mem_Iio.1 hj; omega) (c j)
          (by linarith [(hc j hj).1])))
      refine ⟨Function.update c n a, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · rw [Function.update_of_ne h.ne]
        obtain ⟨h4, h5, h6⟩ := hc i h
        refine ⟨h4, h5, fun u hu => ⟨(h6 u hu).1, fun j hj u' hu' => (h6 u hu).2 j hj u' ?_⟩⟩
        rwa [Function.update_of_ne (hj.trans h).ne] at hu'
      · rw [Function.update_self]
        refine ⟨h1, h2, fun u hu => ⟨fun h => h3 u hu (.inl h), fun j hj u' hu' h => ?_⟩⟩
        rw [Function.update_of_ne hj.ne] at hu'
        exact h3 u hu (.inr (mem_biUnion (mem_Iio.2 hj) ⟨u', hu', h.symm⟩))
  have hcl : ∀ i ≤ N, ∀ w ≤ δ / 2, ∀ u, |t u - c i| ≤ w → |t u - l i| ≤ δ := fun i hi w _ u _ => by
    linarith [abs_sub_le (t u) (c i) (l i), (hc i (by omega)).1]
  -- thin bands about the levels
  have hmem : ∀ i ≤ N, ∀ U : Set X, IsOpen U → f '' {u | t u = c i} ⊆ U →
      ∀ᶠ w in 𝓝 0, ∀ u, |t u - c i| ≤ w → f u ∈ U := fun i hi U hU h =>
    eventually_forall_mem (O := f ⁻¹' U) ht.continuous hp
      (fun u j hu => by rwa [mem_preimage, hfp] at hu) fun b hb =>
        (hf i hi b (hcl i hi 0 (by positivity) b (by simp [hb]))).preimage_mem_nhds
          (hU.mem_nhds (h ⟨b, hb, rfl⟩))
  have h1 : ∀ᶠ w in 𝓝 0, ∀ i ∈ Iic N, ∀ u, |t u - c i| ≤ w → f u ∉ F :=
    (eventually_all_finite (finite_Iic N)).2 fun i hi => hmem i hi Fᶜ hF.isClosed.isOpen_compl (by
      rintro _ ⟨u, hu, rfl⟩
      exact ((hc i (Nat.lt_succ_of_le hi)).2.2 u hu).1)
  have h2 : ∀ᶠ w in 𝓝 0, ∀ i ∈ Iic N, ∀ j ∈ Iio i, ∀ u u', |t u - c i| ≤ w → |t u' - c j| ≤ w →
      f u ≠ f u' := by
    refine (eventually_all_finite (finite_Iic N)).2 fun i hi =>
      (eventually_all_finite (finite_Iio i)).2 fun j hj => ?_
    have hi' : i ≤ N := hi
    have hj' : j < i := hj
    obtain ⟨U, V, hU, hV, hiU, hjV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
      (hfin i hi (c i) (by linarith [(hc i (by omega)).1])).isCompact
      (hfin j (by omega) (c j) (by linarith [(hc j (by omega)).1])).isCompact (by
        rw [disjoint_left]
        rintro _ ⟨u, hu, rfl⟩ ⟨u', hu', h⟩
        exact ((hc i (by omega)).2.2 u hu).2 j hj u' hu' h.symm)
    filter_upwards [hmem i hi U hU hiU, hmem j (by omega) V hV hjV] with w h1 h2 u u' hu hu' h
    exact disjoint_left.1 hUV (h1 u hu) (h ▸ h2 u' hu')
  obtain ⟨η, ⟨⟨hηF, hηf⟩, hηδ⟩, hη⟩ := (((h1.and h2).and (eventually_le_nhds
    (half_pos hδ))).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hη : 0 < η := hη
  refine ⟨c, η, hη, fun i hi => by linarith [(hc i (by omega)).1], fun i hi =>
    (hc i (by omega)).2.1, hηF, fun i hi j hj u u' hu hu' h => ?_⟩
  rcases lt_trichotomy i j with h3 | rfl | h3
  · exact absurd h.symm (hηf j hj i h3 u' u hu' hu)
  · exact hfi i hi u u' (hcl i hi η hηδ u hu) (hcl i hi η hηδ u' hu') h
  · exact absurd h (hηf i hi j h3 u u' hu hu')

/-- **Nodes exist.** -/
theorem exists_isNodes {X : Type*} [TopologicalSpace X] [T2Space X] {t : ℝ → ℝ}
    (ht : ContDiff ℝ ∞ t) (hper : ∀ u, t (u + 2 * π) = t u) {N : ℕ} {l : ℕ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hl : ∀ i < N, l i + 2 * δ < l (i + 1))
    (hr : ∀ u, t u ∈ Ioo (l 0 + δ) (l N - δ))
    (hd : ∀ i ≤ N, ∀ u, |t u - l i| ≤ δ → deriv t u ≠ 0) (h0 : ∃ i ≤ N, ∃ u, t u = l i)
    {f : ℝ → X} (hf : ∀ i ≤ N, ∀ u, |t u - l i| ≤ δ → ContinuousAt f u)
    (hfper : ∀ u, f (u + 2 * π) = f u)
    (hfi : ∀ i ≤ N, ∀ u u', |t u - l i| ≤ δ → |t u' - l i| ≤ δ → f u = f u' →
      ∃ j : ℤ, u' = u + j * (2 * π)) {F : Set X} (hF : F.Finite) :
    ∃ m b r Θ W, IsNodes t {u | ∃ i ≤ N, |t u - l i| ≤ δ} m b r Θ W ∧
      IsSunkRoot {u | ∃ i ≤ N, |t u - l i| ≤ δ} m b r Θ W ∧
      (∀ u u' x x', IsNear b r u x → IsNear b r u' x' → ∀ θ ∈ Icc (0 : ℝ) 1,
        (1 - θ) * t u + θ * Θ u = (1 - θ) * t u' + θ * Θ u' →
          ∃ i < N, t x ∈ Icc (l i - δ) (l (i + 1) + δ) ∧ t x' ∈ Icc (l i - δ) (l (i + 1) + δ)) ∧
      (∀ k k' u u', |u - b k| ≤ 5 * r k → |u' - b k'| ≤ 5 * r k' → f u = f u' →
        ∃ j : ℤ, u' = u + j * (2 * π)) ∧
      (∀ k u, |u - b k| ≤ 5 * r k → f u ∉ F) ∧
      ∀ u ∈ Icc (b 0 - 5 * r 0) (b 1 + 5 * r 1), f u ∉ F := by
  obtain ⟨c, η, hη, hc, hct, hcF, hcf⟩ := exists_levels ht hper hδ hd hf hfper hfi hF
  have hc' : ∀ i ≤ N, l i - δ < c i - η ∧ c i + η < l i + δ := fun i hi => by
    have h := abs_lt.1 (lt_sub_iff_add_lt.2 (hc i hi))
    exact ⟨by linarith, by linarith⟩
  have hcl : ∀ i ≤ N, ∀ u, |t u - c i| ≤ η → |t u - l i| ≤ δ := fun i hi u hu => by
    linarith [abs_sub_le (t u) (c i) (l i), hc i hi]
  obtain ⟨m, b, r, Θ, W, hN, hroot, hslab⟩ := exists_isNodes_levels ht hper (l := c) (N := N) hη
    (fun i hi => by linarith [hl i hi, (hc' i hi.le).2, (hc' (i + 1) hi).1])
    (fun u => ⟨by linarith [(hr u).1, (hc' 0 (by omega)).2],
      by linarith [(hr u).2, (hc' N le_rfl).1]⟩) (fun i hi u hu => hd i hi u (hcl i hi u hu))
    (let ⟨i, hi, h⟩ := h0; ⟨i, hi, hct i hi h⟩)
  have hS : ∀ u, (∃ i ≤ N, |t u - c i| ≤ η) → ∃ i ≤ N, |t u - l i| ≤ δ := fun u ⟨i, hi, h⟩ =>
    ⟨i, hi, hcl i hi u h⟩
  refine ⟨m, b, r, Θ, W, { hN with
    mem := fun k u hu => hS u (hN.mem k u hu)
    depth_eq_zero := fun u hu => hN.depth_eq_zero u fun h => hu (hS u h) }, { hroot with
    depth_root := fun u hu => ⟨hS u (hroot.depth_root u hu).1, (hroot.depth_root u hu).2⟩ },
    fun u u' x x' hx hx' θ hθ h => ?_, fun k k' u u' hu hu' h => ?_, fun k u hu => ?_,
    fun u hu => ?_⟩
  · obtain ⟨i, hi, h1, h2⟩ := hslab u u' x x' hx hx' θ hθ h
    have h3 := hc' i hi.le
    have h4 := hc' (i + 1) hi
    exact ⟨i, hi, ⟨by linarith [h1.1], by linarith [h1.2]⟩,
      ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
  · obtain ⟨i, hi, h1⟩ := hN.mem k u hu
    obtain ⟨j, hj, h2⟩ := hN.mem k' u' hu'
    exact hcf i hi j hj u u' h1 h2 h
  · obtain ⟨i, hi, h⟩ := hN.mem k u hu
    exact hcF i hi u h
  · obtain ⟨i, hi, h⟩ := (hroot.depth_root u hu).1
    exact hcF i hi u h

end FurtherProofs.ContactClass
