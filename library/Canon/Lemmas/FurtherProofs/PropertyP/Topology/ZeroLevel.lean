/-
The zeros of a function without local extrema on a simply connected compact space.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Topology.Homotopy.Lifting

/-!
# The zeros of a function without local extrema

On a simply connected compact space let a function have no local extremum off a connected closed
set, the edge, and let its zeros on the edge be connected.  Then all its zeros are connected: a part
of the zeros off the edge would give a map to the circle that turns once across this part, and the
largest and the least value of its angle would both be taken on the edge.

## Main results

* `FurtherProofs.PropertyP.isPreconnected_zeros`
-/

open Set Filter Topology

namespace FurtherProofs.PropertyP

variable {D : Type*} [TopologicalSpace D] {w θ : D → ℝ} {e : Set D}

/-- A function that nowhere decreases where another increases takes its largest value on the edge,
if the other has no local maximum off the edge. -/
private theorem exists_mem_of_monotone [CompactSpace D] [Nonempty D] (hw : Continuous w)
    (hθ : Continuous θ) (hmono : ∀ x, ∀ᶠ y in 𝓝 x, w x ≤ w y → θ x ≤ θ y)
    (hmax : ∀ x ∉ e, ¬ IsLocalMax w x) : ∃ x ∈ e, ∀ y, θ y ≤ θ x := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hθ.continuousOn
  obtain ⟨x, hx, hxw⟩ := (isClosed_eq hθ (continuous_const (y := θ x₀))).isCompact.exists_isMaxOn
    ⟨x₀, rfl⟩ hw.continuousOn
  have hx' : θ x = θ x₀ := hx
  refine ⟨x, not_not.1 fun hxe => hmax x hxe ?_, fun y => hx' ▸ hx₀ (mem_univ y)⟩
  filter_upwards [hmono x] with y hy
  by_contra! h
  exact h.not_ge (hxw (le_antisymm (hx₀ (mem_univ y)) (hx' ▸ hy h.le)))

/-- Near a point two functions with the same exponentials differ by a constant. -/
private theorem eventually_sub_eq {f g : D → ℝ} {x : D} (hf : ContinuousAt f x)
    (hg : ContinuousAt g x) (h : ∀ᶠ y in 𝓝 x, Circle.exp (f y) = Circle.exp (g y)) :
    ∀ᶠ y in 𝓝 x, f y - g y = f x - g x := by
  have h1 : ∀ᶠ y in 𝓝 x, |f y - g y - (f x - g x)| < 2 * Real.pi := by
    have h2 : ContinuousAt (fun y => |f y - g y - (f x - g x)|) x :=
      ((hf.sub hg).sub continuousAt_const).abs
    exact h2.eventually_lt_const (by simpa using Real.pi_pos)
  filter_upwards [h, h1] with y hy hy1
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hy
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h.self_of_nhds
  have h3 : f y - g y - (f x - g x) = (m - n : ℤ) * (2 * Real.pi) := by
    push_cast
    linarith
  rw [h3, abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at hy1
  have h4 : (m - n : ℤ) = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hy1)
  rw [h4, Int.cast_zero, zero_mul] at h3
  linarith

/-- A function on a connected set with the exponential one is constant. -/
private theorem eq_of_exp_eq_one (he : IsPreconnected e) (hθ : Continuous θ)
    (h : ∀ x ∈ e, Circle.exp (θ x) = 1) {x y : D} (hx : x ∈ e) (hy : y ∈ e) : θ x ≤ θ y := by
  by_contra! hlt
  have hc : 0 < min Real.pi (θ x - θ y) := lt_min Real.pi_pos (sub_pos.2 hlt)
  obtain ⟨t, ht, hty⟩ := he.intermediate_value hy hx hθ.continuousOn
    (show θ y + min Real.pi (θ x - θ y) ∈ Icc (θ y) (θ x) from
      ⟨by linarith, by linarith [min_le_right Real.pi (θ x - θ y)]⟩)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((h t ht).trans (h y hy).symm)
  rw [hty, add_right_inj] at hm
  have h1 := min_le_left Real.pi (θ x - θ y)
  rw [hm] at hc h1
  have h2 : (0 : ℝ) < m := pos_of_mul_pos_left hc Real.two_pi_pos.le
  have h3 : (1 : ℝ) ≤ m := by exact_mod_cast Int.cast_pos.1 h2
  nlinarith [Real.pi_pos]

/-- **The zeros of a function without local extrema.** -/
theorem isPreconnected_zeros [T2Space D] [CompactSpace D] [SimplyConnectedSpace D]
    [LocallyPathConnectedSpace D] (hw : Continuous w) (he : IsClosed e) (hec : IsPreconnected e)
    (hz : IsPreconnected {x | x ∈ e ∧ w x = 0}) (hmax : ∀ x ∉ e, ¬ IsLocalMax w x)
    (hmin : ∀ x ∉ e, ¬ IsLocalMin w x) : IsPreconnected {x | w x = 0} := by
  have hZ : IsClosed {x | w x = 0} := isClosed_eq hw continuous_const
  -- no part of the zeros is off the edge
  have key : ∀ A B : Set D, IsClosed A → IsClosed B → {x | w x = 0} ⊆ A ∪ B → Disjoint A B →
      (∀ x ∈ A, w x = 0) → Disjoint A e → A = ∅ := by
    intro A B hA hB hAB hd hA0 hAe
    by_contra hne
    obtain ⟨z, hzA⟩ := nonempty_iff_ne_empty.2 hne
    obtain ⟨U, hU, hAU, hUB⟩ := normal_exists_closure_subset hA (hB.union he).isOpen_compl
      fun x hx hx' => hx'.elim (disjoint_left.1 hd hx) (disjoint_left.1 hAe hx)
    obtain ⟨U', hU', hAU', hU'U⟩ := normal_exists_closure_subset hA hU hAU
    obtain ⟨ε, hε, h1⟩ := (isClosed_closure.sdiff hU').isCompact.exists_forall_le'
      (s := closure U \ U') (f := fun x => |w x|) (a := 0) hw.abs.continuousOn fun x hx =>
        abs_pos.2 fun h0 => (hAB h0).elim (fun h => hx.2 (hAU' h)) fun h => hUB hx.1 (.inl h)
    -- a map to the circle that turns once across the part
    set T : D → ℝ := fun x => Real.pi * (1 + max (-1) (min 1 (w x / ε)))
    have hT : Continuous T := continuous_const.mul
      (continuous_const.add (continuous_const.max (continuous_const.min (hw.div_const ε))))
    have hTmono : ∀ {x y}, w x ≤ w y → T x ≤ T y := fun h => by
      have := Real.pi_pos
      simp only [T]
      gcongr
    have hT1 : ∀ x, ε ≤ |w x| → Circle.exp (T x) = 1 := fun x hx => by
      rcases le_abs.1 hx with h | h
      · have h2 : 1 ≤ w x / ε := (one_le_div hε).2 h
        simp only [T]
        rw [min_eq_left h2, max_eq_right (by norm_num), one_add_one_eq_two, mul_comm,
          Circle.exp_two_pi]
      · have h2 : w x / ε ≤ -1 := by rw [div_le_iff₀ hε]; linarith
        simp only [T]
        rw [min_eq_right (by linarith), max_eq_left h2, add_neg_cancel, mul_zero, Circle.exp_zero]
    classical
    set f : D → Circle := fun x => if x ∈ U then Circle.exp (T x) else 1
    have hfU : ∀ x ∈ U, f =ᶠ[𝓝 x] fun y => Circle.exp (T y) := fun x hx => by
      filter_upwards [hU.mem_nhds hx] with y hy
      simp [f, hy]
    have hf1 : ∀ x ∉ U', f x = 1 := fun x hx => by
      by_cases hxU : x ∈ U
      · simp only [f, hxU, if_true]
        exact hT1 x (h1 x ⟨subset_closure hxU, hx⟩)
      · simp [f, hxU]
    have hfU' : ∀ x ∉ closure U', f =ᶠ[𝓝 x] fun _ => 1 := fun x hx => by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      exact hf1 y fun h => hy (subset_closure h)
    have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => by
      by_cases hx : x ∈ U
      · exact (Circle.exp.continuous.comp hT).continuousAt.congr (hfU x hx).symm
      · exact continuousAt_const.congr (hfU' x fun h => hx (hU'U h)).symm
    obtain ⟨t, ht⟩ := Circle.exp_surjective (f z)
    obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨f, hfc⟩ z t
      ht
    have hθf : ∀ x, Circle.exp (θ x) = f x := fun x => congrFun hθ x
    have hloc : ∀ x, ∀ᶠ y in 𝓝 x, (w x ≤ w y → θ x ≤ θ y) ∧ (w y ≤ w x → θ y ≤ θ x) := fun x => by
      by_cases hx : x ∈ U
      · filter_upwards [eventually_sub_eq (g := T) θ.continuous.continuousAt hT.continuousAt
          ((hfU x hx).mono fun y hy => (hθf y).trans hy)] with y hy
        exact ⟨fun h => by linarith [hTmono h], fun h => by linarith [hTmono h]⟩
      · filter_upwards [eventually_sub_eq (g := fun _ => 0) θ.continuous.continuousAt
          continuousAt_const ((hfU' x fun h => hx (hU'U h)).mono fun y hy => by
            rw [hθf, hy, Circle.exp_zero])] with y hy
        exact ⟨fun _ => by linarith, fun _ => by linarith⟩
    -- its angle has its extreme values on the edge
    have : Nonempty D := ⟨z⟩
    obtain ⟨x, hx, hxM⟩ := exists_mem_of_monotone hw θ.continuous
      (fun x => (hloc x).mono fun y h => h.1) hmax
    obtain ⟨y, hy, hym⟩ := exists_mem_of_monotone (w := fun x => -w x) (θ := fun x => -θ x) hw.neg
      θ.continuous.neg (fun x => (hloc x).mono fun y h h' => neg_le_neg (h.2 (neg_le_neg_iff.1 h')))
      fun x hx h => hmin x hx (by simpa using h.neg)
    have hexp : ∀ x ∈ e, Circle.exp (θ x) = 1 := fun x hx => (hθf x).trans
      (hf1 x fun h => hUB (subset_closure (hU'U (subset_closure h))) (.inr hx))
    have h5 : θ z = θ x := le_antisymm (hxM z)
      ((eq_of_exp_eq_one hec θ.continuous hexp hx hy).trans (neg_le_neg_iff.1 (hym z)))
    have h6 : Circle.exp Real.pi = 1 := by
      have h7 : T z = Real.pi := by simp [T, hA0 z hzA]
      rw [← h7, show Circle.exp (T z) = f z from (hfU z (hAU hzA)).self_of_nhds.symm, ← hθf, h5,
        hexp x hx]
    have h7 := congrArg (fun c : Circle => (c : ℂ)) h6
    norm_num [Circle.coe_exp, Complex.exp_pi_mul_I] at h7
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hZ]
  intro u v hu hv huv hd
  have hside : ∀ u v : Set D, IsClosed u → IsClosed v → {x | w x = 0} ⊆ u ∪ v → Disjoint u v →
      {x | x ∈ e ∧ w x = 0} ⊆ v → {x | w x = 0} ⊆ v := fun u v hu hv huv hd h => by
    have h1 := key ({x | w x = 0} ∩ u) v (hZ.inter hu) hv
      (fun x hx => (huv hx).imp (fun h => ⟨hx, h⟩) id) (hd.mono_left inter_subset_right)
      (fun x hx => hx.1) (disjoint_left.2 fun x hx hxe => disjoint_left.1 hd hx.2 (h ⟨hxe, hx.1⟩))
    exact fun x hx => (huv hx).resolve_left fun h2 => (h1.subset ⟨hx, h2⟩ : x ∈ (∅ : Set D))
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hz u v hu hv
    (fun x hx => huv hx.2) (by rw [hd.inter_eq, inter_empty]) with h | h
  · exact .inl (hside v u hv hu (by rwa [union_comm]) hd.symm h)
  · exact .inr (hside u v hu hv huv hd h)

end FurtherProofs.PropertyP
