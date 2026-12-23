/-
Single strands around the circle that follow two strands of a thin knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BlockPlaces
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.CommonParts
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Rings
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Rings along blocks

A long chord of a thin knot joins two of its strands across the axis.  Near its ends they are parts
of one strand around the circle, and there are such strands with one bound for all words with a
given number of blocks.

## Main result

* `KnotContact.Thin.Blocks.exists_isRing`: strands around the circle near two opposite steps.
-/

open Filter Set Topology Braid Function
open scoped ContDiff

noncomputable section

namespace KnotContact.Thin

/-- The angles near the multiples of a full turn, continued with this period. -/
private def nearAngle (x : ℝ) : ℝ :=
  Real.smoothTransition (3 - 4 * Real.sin x ^ 2) * Real.arcsin (Real.sin x)

private theorem contDiff_nearAngle : ContDiff ℝ ∞ nearAngle := by
  have h0 : ContDiff ℝ ∞ fun x => Real.smoothTransition (3 - 4 * Real.sin x ^ 2) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain hx | hx := lt_or_ge (Real.sin x ^ 2) 1
  · exact h0.contDiffAt.mul ((Real.contDiffAt_arcsin (fun h => by norm_num [h] at hx)
      fun h => by norm_num [h] at hx).comp x Real.contDiff_sin.contDiffAt)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have h1 : Continuous fun y => Real.sin y ^ 2 := by fun_prop
    filter_upwards [h1.continuousAt.eventually_const_lt
      (show 3 / 4 < Real.sin x ^ 2 by linarith)] with y hy
    rw [nearAngle, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

private theorem nearAngle_add_two_pi (x : ℝ) : nearAngle (x + 2 * Real.pi) = nearAngle x := by
  rw [nearAngle, Real.sin_add_two_pi, nearAngle]

private theorem nearAngle_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 2) : nearAngle x = x := by
  have h1 : Real.sin x ^ 2 ≤ 1 / 4 := by
    have h2 := (Real.abs_sin_le_abs (x := x)).trans hx
    rw [← sq_abs]
    nlinarith [abs_nonneg (Real.sin x)]
  rw [abs_le] at hx
  rw [nearAngle, Real.smoothTransition.one_of_one_le (by linarith), one_mul,
    Real.arcsin_sin (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi])]

/-- A function of the angle with given values near two opposite angles. -/
private theorem exists_periodic {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (a : ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f.Periodic (2 * Real.pi) ∧
      (∀ t, |t - a| ≤ 1 / 2 → f t = u t) ∧ (∀ t, |t - (a + Real.pi)| ≤ 1 / 2 → f t = v t) ∧
      ((∀ t, 0 < u t) → (∀ t, 0 < v t) → ∀ t, 0 < f t) := by
  have h1 {x : ℝ} (hx : |x| ≤ 1 / 2) : 1 / 2 ≤ Real.cos x := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := x), sq_abs x, abs_nonneg x]
  have h2 : ContDiff ℝ ∞ fun x => Real.smoothTransition (1 / 2 + Real.cos x) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have h3 := contDiff_nearAngle
  refine ⟨fun t => Real.smoothTransition (1 / 2 + Real.cos (t - a)) * u (a + nearAngle (t - a)) +
    (1 - Real.smoothTransition (1 / 2 + Real.cos (t - a))) *
      v (a + Real.pi + nearAngle (t - (a + Real.pi))), ?_, fun t => ?_, fun t ht => ?_,
      fun t ht => ?_, fun h4 h5 t => ?_⟩
  · fun_prop
  · simp only [add_sub_right_comm, Real.cos_add_two_pi, nearAngle_add_two_pi]
  · dsimp only
    rw [Real.smoothTransition.one_of_one_le (by linarith [h1 ht]), nearAngle_of_abs_le ht]
    simp
  · have h4 : Real.cos (t - a) = -Real.cos (t - (a + Real.pi)) := by
      rw [← Real.cos_add_pi]
      ring_nf
    dsimp only
    rw [Real.smoothTransition.zero_of_nonpos (by linarith [h1 ht]), nearAngle_of_abs_le ht]
    simp
  · have h6 := Real.smoothTransition.nonneg (1 / 2 + Real.cos (t - a))
    have h7 := Real.smoothTransition.le_one (1 / 2 + Real.cos (t - a))
    have h8 := h4 (a + nearAngle (t - a))
    have h9 := h5 (a + Real.pi + nearAngle (t - (a + Real.pi)))
    dsimp only
    obtain h | h := h6.eq_or_lt
    · rw [← h]
      simpa using h9
    · exact add_pos_of_pos_of_nonneg (mul_pos h h8) (mul_nonneg (by linarith) h9.le)

namespace Blocks

variable {n M : ℕ} {δ : ℝ}

/-- Two strands over opposite angles are parts of one strand around the circle, and there is a bound
for all words with `M` blocks. -/
private theorem exists_isRing_of_angle (hδ : δ ∈ Icc (1 / 2) (3 / 2)) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ β : Blocks n, β.length = M → ∀ a ∈ Icc 0 (2 * Real.pi), ∀ i j : Fin n, ∃ f g : ℝ → ℝ,
      IsRing C f g ∧ (∀ t, |t - a| ≤ 1 / 4 → f t = β.radius δ i t ∧ g t = β.height δ i t) ∧
        ∀ t, |t - (a + Real.pi)| ≤ 1 / 4 → f t = β.radius δ j t ∧ g t = β.height δ j t := by
  have := (List.finite_length_eq (Option (Fin (n - 1) × Bool)) M).to_subtype
  have key (x : {β : Blocks n | β.length = M} × Fin 32 × Fin n × Fin n) :=
    have h := isConfLoop x.1.1 hδ
    (⟨exists_periodic (h.contDiff_r x.2.2.1) (h.contDiff_r x.2.2.2) (x.2.1 / 4 : ℝ),
      exists_periodic (h.contDiff_z x.2.2.1) (h.contDiff_z x.2.2.2) (x.2.1 / 4 : ℝ)⟩ : _ ∧ _)
  choose f hf hfp hfu hfv hpos using fun x => (key x).1
  choose g hg hgp hgu hgv _ using fun x => (key x).2
  have hf0 x := hpos x ((isConfLoop x.1.1 hδ).pos _) ((isConfLoop x.1.1 hδ).pos _)
  obtain ⟨C, hC⟩ := exists_forall_abs_le (σ := 1) (g := fun x => deriv (f x))
    (fun x => (hf x).continuous_deriv (by simp)) fun x θ => by
      rw [← deriv_comp_add_const]
      exact congrArg (deriv · θ) (funext (hfp x))
  obtain ⟨D, hD⟩ := exists_forall_abs_le (σ := 1) (g := fun x t => (f x t)⁻¹)
    (fun x => (hf x).continuous.inv₀ fun t => (hf0 x t).ne') fun x θ => congrArg _ (hfp x θ)
  refine ⟨max 1 (max C D), le_max_left _ _, fun β hβ a ha i j => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : Fin 32, |a - k / 4| ≤ 1 / 4 := by
    have h1 : 0 ≤ 4 * a := by linarith [ha.1]
    have h2 := Nat.floor_le h1
    have h3 := Nat.lt_floor_add_one (4 * a)
    refine ⟨⟨⌊4 * a⌋₊, (Nat.floor_lt h1).2 ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩
    · push_cast
      linarith [ha.2, Real.pi_lt_d2]
    all_goals
      dsimp only
      linarith
  obtain ⟨x, hx⟩ : ∃ x : {β : Blocks n | β.length = M} × Fin 32 × Fin n × Fin n,
    x = (⟨β, hβ⟩, k, i, j) := ⟨_, rfl⟩
  refine ⟨f x, g x, ⟨hf x, hg x, fun t => ?_, fun t => (hC x t).trans (by simp), hfp x, hgp x⟩,
    fun t ht => ?_, fun t ht => ?_⟩
  · have h1 : (f x t)⁻¹ ≤ max 1 (max C D) := ((le_abs_self _).trans (hD x t)).trans (by simp)
    rwa [inv_le_iff_one_le_mul₀ (hf0 x t)] at h1
  · have h1 : |t - x.2.1 / 4| ≤ 1 / 2 := by
      rw [hx]
      have h2 := abs_add_le (t - a) (a - k / 4)
      rw [sub_add_sub_cancel] at h2
      linarith
    rw [hfu x t h1, hgu x t h1, hx]
    exact ⟨rfl, rfl⟩
  · have h1 : |t - (x.2.1 / 4 + Real.pi)| ≤ 1 / 2 := by
      rw [hx]
      have h2 := abs_add_le (t - (a + Real.pi)) (a - k / 4)
      rw [show t - (a + Real.pi) + (a - k / 4) = t - (k / 4 + Real.pi) by ring] at h2
      linarith
    rw [hfv x t h1, hgv x t h1, hx]
    exact ⟨rfl, rfl⟩

private theorem wideAngle_mem {m : ℕ} (hm : 0 < m) (s : ZMod (2 * m)) :
    wideAngle s ∈ Icc 0 (2 * Real.pi) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1 : (s.val : ℝ) + 1 ≤ 2 * m := by exact_mod_cast ZMod.val_lt s
  refine ⟨mul_nonneg (by positivity) (by positivity), ?_⟩
  rw [wideAngle, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

/-- The angles of opposite slices. -/
private theorem wideAngle_opposite {m : ℕ} (hm : 0 < m) (s : ZMod (2 * m)) :
    wideAngle (opposite s) = wideAngle s + Real.pi ∨
      wideAngle s = wideAngle (opposite s) + Real.pi := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have h1 := ZMod.val_lt s
  rw [wideAngle, wideAngle, opposite, ZMod.val_add, ZMod.val_natCast_of_lt (by omega)]
  obtain h2 | h2 := lt_or_ge (s.val + m) (2 * m)
  · left
    rw [Nat.mod_eq_of_lt h2]
    push_cast
    field_simp
    ring
  · right
    rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega), Nat.cast_sub h2]
    push_cast
    field_simp
    ring

/-- A strand that follows one of a thin knot with the same letter in the step passes through its
places. -/
private theorem point_eq_place (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (hM : 0 < M) {q l : ℕ}
    (hq : 6 * (l + 1) ≤ q) (hq' : (l + 1) * Real.pi / (M * q : ℕ) ≤ 1 / 4) {β γ : Blocks n}
    (hβ : β.length = M) (hγ : γ.length = M) {s : ZMod (2 * (M * q))}
    (hs : β.letter q s = γ.letter q s) {k : Fin n} {f g : ℝ → ℝ}
    (h : ∀ t, |t - wideAngle s| ≤ 1 / 4 →
      f t = γ.radius δ (γ.strandAt q s k) t ∧ g t = γ.height δ (γ.strandAt q s k) t)
    (b ε : ℝ) {x : ℝ} (hx : |x| ≤ l * Real.pi / (M * q : ℕ)) :
    point (ripple (M * q) b (b ^ 2) fun _ : Fin 1 => f) (ripple (M * q) b 0 fun _ => g) ε 0
      (wideAngle s + x) = KnotFamily.place δ b ε β s x k := by
  have hm : (0 : ℝ) < (M * q : ℕ) := Nat.cast_pos.2 (Nat.mul_pos hM (by omega))
  have h1 := turn_strandAt_congr hδ hM hβ hγ hq hs (θ := wideAngle s + x) (by simpa using hx) k
  have h2 := h (wideAngle s + x - Real.sin (4 * (M * q : ℕ) * (wideAngle s + x)) /
    (4 * (M * q : ℕ))) <| by
      have h3 : |Real.sin (4 * (M * q : ℕ) * (wideAngle s + x)) / (4 * (M * q : ℕ))| ≤
          Real.pi / (M * q : ℕ) := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * (M * q : ℕ))]
        exact div_le_div₀ Real.pi_pos.le
          ((Real.abs_sin_le_one _).trans (by linarith [Real.two_le_pi])) hm (by linarith)
      rw [add_sub_assoc, add_sub_cancel_left]
      refine ((abs_sub _ _).trans (add_le_add hx h3)).trans (le_trans (le_of_eq ?_) hq')
      ring
  simp only [KnotFamily.place, point, ripple, radius, height, h1, h2]

/-- **Two strands of a thin knot on opposite sides of the axis** are parts of one strand around the
circle near their steps.  It depends on the steps, their letters and the numbers of the strands
alone, and there is one bound for all of these. -/
theorem exists_isRing (hM : 0 < M) (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (l : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ q : ℕ in atTop,
      ∃ f g : ZMod (2 * (M * q)) → Option (Fin (n - 1) × Bool) → Option (Fin (n - 1) × Bool) →
        Fin n → Fin n → ℝ → ℝ, ∀ s o o' i j, IsRing C (f s o o' i j) (g s o o' i j) ∧
      ∀ b ε : ℝ, ∀ β : Blocks n, β.length = M → β.letter q s = o → β.letter q (opposite s) = o' →
        ∀ x : ℝ, |x| ≤ l * Real.pi / (M * q : ℕ) →
          point (ripple (M * q) b (b ^ 2) fun _ : Fin 1 => f s o o' i j)
            (ripple (M * q) b 0 fun _ => g s o o' i j) ε 0 (wideAngle s + x) =
              KnotFamily.place δ b ε β s x j ∧
          point (ripple (M * q) b (b ^ 2) fun _ : Fin 1 => f s o o' i j)
            (ripple (M * q) b 0 fun _ => g s o o' i j) ε 0 (wideAngle (opposite s) + x) =
              KnotFamily.place δ b ε β (opposite s) x i := by
  obtain ⟨C, hC1, hC⟩ := exists_isRing_of_angle (n := n) (M := M) hδ
  refine ⟨C, hC1, ?_⟩
  filter_upwards [eventually_ge_atTop (6 * (l + 1)), ((tendsto_const_div_atTop_nhds_zero_nat
    ((l + 1) * Real.pi)).comp (tendsto_id.const_mul_atTop' hM)).eventually_le_const
      (show (0 : ℝ) < 1 / 4 by norm_num)] with q hq hq'
  have hm : 0 < M * q := Nat.mul_pos hM (by omega)
  have key (s : ZMod (2 * (M * q))) (o o' : Option (Fin (n - 1) × Bool)) (i j : Fin n) :
      ∃ (f g : ℝ → ℝ) (γ : Blocks n), IsRing C f g ∧ γ.length = M ∧
        (∀ β : Blocks n, β.length = M → β.letter q s = o → β.letter q (opposite s) = o' →
          β.letter q s = γ.letter q s ∧ β.letter q (opposite s) = γ.letter q (opposite s)) ∧
        (∀ t, |t - wideAngle s| ≤ 1 / 4 →
          f t = γ.radius δ (γ.strandAt q s j) t ∧ g t = γ.height δ (γ.strandAt q s j) t) ∧
        ∀ t, |t - wideAngle (opposite s)| ≤ 1 / 4 →
          f t = γ.radius δ (γ.strandAt q (opposite s) i) t ∧
            g t = γ.height δ (γ.strandAt q (opposite s) i) t := by
    obtain ⟨γ, hγ, h⟩ : ∃ γ : Blocks n, γ.length = M ∧ ∀ β : Blocks n, β.length = M →
        β.letter q s = o → β.letter q (opposite s) = o' →
          β.letter q s = γ.letter q s ∧ β.letter q (opposite s) = γ.letter q (opposite s) := by
      by_cases h : ∃ γ : Blocks n, γ.length = M ∧ γ.letter q s = o ∧ γ.letter q (opposite s) = o'
      · obtain ⟨γ, h1, h2, h3⟩ := h
        exact ⟨γ, h1, fun β _ h4 h5 => ⟨h4.trans h2.symm, h5.trans h3.symm⟩⟩
      · exact ⟨.replicate M none, List.length_replicate,
          fun β h1 h2 h3 => absurd ⟨β, h1, h2, h3⟩ h⟩
    obtain h1 | h1 := wideAngle_opposite hm s
    · obtain ⟨f, g, h2, h3, h4⟩ := hC γ hγ _ (wideAngle_mem hm s)
        (γ.strandAt q s j) (γ.strandAt q (opposite s) i)
      exact ⟨f, g, γ, h2, hγ, h, h3, h1 ▸ h4⟩
    · obtain ⟨f, g, h2, h3, h4⟩ := hC γ hγ _ (wideAngle_mem hm (opposite s))
        (γ.strandAt q (opposite s) i) (γ.strandAt q s j)
      exact ⟨f, g, γ, h2, hγ, h, h1 ▸ h4, h3⟩
  choose f g γ h hγ hβγ h1 h2 using key
  refine ⟨f, g, fun s o o' i j => ⟨h s o o' i j, fun b ε β hβ ho ho' x hx => ?_⟩⟩
  obtain ⟨h3, h4⟩ := hβγ s o o' i j β hβ ho ho'
  exact ⟨point_eq_place hδ hM hq hq' hβ (hγ s o o' i j) h3 (h1 s o o' i j) b ε hx,
    point_eq_place hδ hM hq hq' hβ (hγ s o o' i j) h4 (h2 s o o' i j) b ε hx⟩

end Blocks

end KnotContact.Thin

end
