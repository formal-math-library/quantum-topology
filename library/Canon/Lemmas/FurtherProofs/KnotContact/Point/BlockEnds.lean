/-
Products over a thin knot along a braid word in blocks, at the ends of the blocks.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.RestProducts
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BlockPlaces

/-!
# Products at the ends of the blocks

Near the ends of the blocks the strands of a thin knot along a braid word rest.  So a disc with a
chord from the centre to the knot at the end of a block and a chord back to the centre has at most
one short chord between them.

## Main results

* `KnotContact.Thin.Blocks.eventually_rest_products`
-/

open Filter Set Braid
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace KnotContact.Thin.Blocks

variable {n : ℕ}

/-- Near the ends of the blocks the strands rest at their places. -/
private theorem turn_eq_slot {δ : ℝ} (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (β : Blocks n) (k : Fin n)
    {j : ℕ} (hj : j < 2 * β.length) {θ : ℝ} (hθ : |β.length * (θ / Real.pi) - j| ≤ 1 / 6) :
    β.turn δ k θ = (β.slot j k).val := by
  have hM : (1 : ℝ) ≤ β.length := by exact_mod_cast (by omega : 1 ≤ β.length)
  have hj' : (j : ℝ) + 1 ≤ 2 * β.length := by exact_mod_cast hj
  have hpi := Real.pi_pos
  have h1 : β.length * ((θ + 2 * Real.pi) / Real.pi) = β.length * (θ / Real.pi) + 2 * β.length := by
    field_simp
  rw [abs_le] at hθ
  obtain ⟨t, ht⟩ : ∃ t, t = β.length * (θ / Real.pi) := ⟨_, rfl⟩
  have h2 : θ = t * (Real.pi / β.length) := by
    rw [ht]
    field_simp
  have h3 : 0 < Real.pi / β.length := by positivity
  have h4 : 2 * Real.pi = 2 * β.length * (Real.pi / β.length) := by field_simp
  rw [← ht] at hθ h1
  obtain h | h := lt_or_ge t 0
  · obtain rfl : j = 0 := Nat.lt_one_iff.1 (by exact_mod_cast (by linarith : (j : ℝ) < 1))
    push_cast at hθ
    obtain ⟨l, rfl⟩ := (β.slot β.length).surjective k
    rw [← turn_add_two_pi, turn_of_mem_Icc hδ, h1, place_of_length_le _ _ (by linarith)]
    · rfl
    · rw [h2, h4, ← add_mul]
      exact ⟨mul_nonneg (by linarith) h3.le, mul_le_mul_of_nonneg_right (by linarith) h3.le⟩
  have h5 : θ ∈ Icc 0 (2 * Real.pi) := by
    rw [h2, h4]
    exact ⟨mul_nonneg h h3.le, mul_le_mul_of_nonneg_right (by linarith) h3.le⟩
  rw [turn_of_mem_Icc hδ _ _ h5, ← ht, place]
  obtain h' | h' := lt_or_ge t j
  · obtain _ | j := j
    · exact absurd h (not_le.2 (by simpa using h'))
    · push_cast at hθ h'
      have h6 : ⌊t⌋₊ = j := (Nat.floor_eq_iff h).2 ⟨by linarith, h'⟩
      have h7 : Int.fract t = t - j := by
        rw [Int.fract, ← natCast_floor_eq_intCast_floor h, h6]
      rw [h6, h7, slot_succ]
      obtain _ | a := β.getD j none
      exacts [rfl, halfTurn_of_one_le a _ (by linarith [hδ.2])]
  · have h6 : ⌊t⌋₊ = j := (Nat.floor_eq_iff h).2 ⟨h', by linarith⟩
    have h7 : Int.fract t = t - j := by
      rw [Int.fract, ← natCast_floor_eq_intCast_floor h, h6]
    rw [h6, h7]
    obtain _ | a := β.getD j none
    exacts [rfl, halfTurn_of_nonpos a _ (by linarith [hδ.1])]

/-- Near the end of a block the strands rest at their places, if the blocks are long. -/
private theorem turn_of_dvd {d : ℝ} (hd : d ∈ Icc (1 / 2) (3 / 2)) (β : Blocks n)
    (hβ : 0 < β.length) {q : ℕ} (hq : 24 ≤ q) {s : ZMod (2 * (β.length * q))} (hs : q ∣ s.val)
    {θ : ℝ} (hθ : θ ∈ Icc (narrowAngle s - 2 * Real.pi / (β.length * q : ℕ))
      (narrowAngle s + 2 * Real.pi / (β.length * q : ℕ))) (k : Fin n) :
    β.turn d k (θ - Real.sin (4 * (β.length * q : ℕ) * θ) / (4 * (β.length * q : ℕ))) =
      (β.slot (s.val / q) k).val := by
  have hpi := Real.pi_pos
  have hM : (0 : ℝ) < β.length := Nat.cast_pos.2 hβ
  have hq' : (24 : ℝ) ≤ q := by exact_mod_cast hq
  have : NeZero (2 * (β.length * q)) := ⟨by positivity⟩
  obtain ⟨j, hj⟩ := hs
  have h1 := ZMod.val_lt s
  rw [hj, Nat.mul_div_cancel_left _ (by omega)]
  refine turn_eq_slot hd β k (lt_of_mul_lt_mul_left (a := q) (by linarith) (Nat.zero_le q)) ?_
  have h2 : |Real.sin (4 * (β.length * q : ℕ) * θ) / (4 * (β.length * q : ℕ))| ≤
      Real.pi / (β.length * q : ℕ) := by
    have h3 : (0 : ℝ) < (β.length * q : ℕ) := by positivity
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * (β.length * q : ℕ))]
    exact div_le_div₀ hpi.le ((Real.abs_sin_le_one _).trans (by linarith [Real.two_le_pi])) h3
      (by linarith)
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Real.sin (4 * (β.length * q : ℕ) * θ) / (4 * (β.length * q : ℕ)) :=
    ⟨_, rfl⟩
  rw [← hσ] at h2 ⊢
  have h3 : β.length * ((θ - σ) / Real.pi) - j =
      β.length / Real.pi * (θ - narrowAngle s - σ) + 1 / (2 * q) := by
    rw [narrowAngle, hj]
    push_cast
    field_simp
    ring
  have h4 : |θ - narrowAngle s - σ| ≤ 3 * (Real.pi / (β.length * q : ℕ)) := by
    rw [mul_div_assoc] at hθ
    refine (abs_sub _ _).trans ?_
    have h5 : |θ - narrowAngle s| ≤ 2 * (Real.pi / (β.length * q : ℕ)) :=
      abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    linarith
  rw [h3]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by positivity : 0 < β.length / Real.pi),
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * q))]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left h4 (by positivity)) _).trans ?_
  have h5 : β.length / Real.pi * (3 * (Real.pi / (β.length * q : ℕ))) + 1 / (2 * q) =
      7 / 2 / q := by
    push_cast
    field_simp
    ring
  rw [h5, div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- At rest the middle one of three strands is outside of the line through the two others. -/
private theorem rest_convex (σ : Equiv.Perm (Fin n)) (z₀ : ℝ) {y : Fin n → ℂ}
    (hy : y = fun i => (n ^ 2 - σ i ^ 2 + (z₀ - σ i) * Complex.I : ℂ)) :
    (Function.Injective fun i => (y i).im) ∧ ∀ i j l, (y i).im < (y j).im → (y j).im < (y l).im →
      0 < ((y i - y j) * star (y l - y j)).im := by
  have h1 (i : Fin n) : (y i).re = n ^ 2 - σ i ^ 2 ∧ (y i).im = z₀ - σ i := by
    rw [hy]
    constructor <;> simp [sq]
  refine ⟨fun i j h => ?_, fun i j l h h' => ?_⟩
  · simp only [h1, sub_right_inj, Nat.cast_inj, Fin.val_inj] at h
    exact σ.injective h
  · rw [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    simp only [Complex.sub_re, Complex.sub_im, h1] at h h' ⊢
    have h2 := mul_pos (mul_pos (sub_pos.2 h) (sub_pos.2 h')) (sub_pos.2 (h.trans h'))
    linarith

/-- **Products at the ends of the blocks** have at most one short chord. -/
theorem eventually_rest_products (n : ℕ) {M : ℕ} (hM : 0 < M) {d : ℝ} (hd : d ∈ Icc (1 / 2) (3 / 2))
    (b z₀ : ℝ) : ∀ᶠ q : ℕ in atTop, ∀ (β : Blocks n) (r z : Fin n → ℝ → ℝ), β.length = M →
      r = ripple (M * q) b (b ^ 2) (β.radius d) →
      z = ripple (M * q) b 0 (fun i θ => β.height d i θ + z₀) →
      IsSliced (M * q) (β.slot M) r z →
      ∀ {k₀ : ℝ → ℝ}, ContDiff ℝ ∞ k₀ → (∀ a, k₀ a ∈ Icc (0 : ℝ) 1) → (∀ a ≤ 4, k₀ a = 1) →
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∀ i t, ⟪point r z ε i t, deriv (point r z ε i) t⟫ = 0 →
        Real.sin (2 * (M * q : ℕ) * t) = 0) →
      ∀ (K : SpaceKnot) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K 0) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ (l : ℕ) (x : Fin (l + 1) → ℝ) (u : ℂ → Phase) (c : LinkChord K 0)
        (e : Fin (l + 1) → LinkChord K 0) (b : Fin (l + 1) → Bool),
      IsDisc (conormalCone K ∪ fibreCone 0) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
        (c.cylinder false) (fun i => (e i).cylinder (b i)) →
      c.IsToKnot →
      (∀ i : Fin l, (e i.castSucc).IsPure ∧ b i.castSucc = false ∧ (e i.castSucc).length < 1) →
      b (Fin.last l) = true → (e (Fin.last l)).IsFromKnot →
      ∀ (f : S.FramedChord) (g : Fin (l + 1) → S.FramedChord) (A : Fin (l + 2) → Fin 3 → ℤ),
      f.IsOver (c.cylinder false) → (∀ i, (g i).IsOver ((e i).cylinder (b i))) →
      S.HasClasses u x g f A → ∀ s t : Fin (l + 1) → Fin 3 → ℝ,
      s = Fin.cons f.left (fun i : Fin l => (g i.castSucc).right) →
      t = (fun j => (g j).left + turns (A j.castSucc)) →
      ∑ j, n * (t j 0 - s j 0) = 0 → ∀ s₀ : ZMod (2 * (M * q)), q ∣ s₀.val →
      (∃ q : ℤ, n * s 0 0 = narrowAngle s₀ + 2 * Real.pi * q) → ∀ δ : ℤˣ,
      |∑ j, (Θ (t j) - Θ (s j)) - δ * Real.pi| < 1 →
        l ≤ 1 ∧ (∀ i : Fin l, 0 < δ * (e i.castSucc).start.2 2) ∧
          ∀ j, 0 < δ * (Θ (t j) - Θ (s j)) := by
  choose η hη H using fun σ : Equiv.Perm (Fin n) =>
    exists_margin_of_rest_mixed (rest_convex σ z₀ rfl).1 (rest_convex σ z₀ rfl).2
  have hwave (σ : Equiv.Perm (Fin n)) : ∀ᶠ q : ℕ in atTop, (b ^ 2 + |b|) / (M * q : ℕ) ≤ η σ :=
    ((tendsto_const_div_atTop_nhds_zero_nat _).comp
      (tendsto_id.const_mul_atTop' hM)).eventually_le_const (hη σ)
  filter_upwards [eventually_all.2 hwave, eventually_ge_atTop 24]
    with q hq hq24 β r z hβ hr hz h k₀ hk hk₀ h1
  subst hβ
  have hm0 : 0 < β.length * q := Nat.mul_pos hM (by omega)
  obtain ⟨C, -, h'⟩ := h.exists_isTame hm0
  filter_upwards [eventually_all.2 fun σ => H σ hm0 C hk hk₀ h1] with ε H hcrit K i₀ hK S Θ hΘ hΘ' l
    x u c e b' hu hc he hb hlast f g A hf hg hA s t hs ht hsum s₀ hs₀ hstart δ hδ
  set w : ℝ → ℝ := fun θ => Real.cos (2 * (β.length * q : ℕ) * θ) / (β.length * q : ℕ) with hw
  refine H (β.slot (s₀.val / q)) h'.toIsSteep (θ₀ := narrowAngle s₀) (B := fun θ => b ^ 2 * w θ)
    (s₀ := fun θ => 1 + b * w θ) (fun θ hθ => ?_) hcrit K i₀ hK S Θ hΘ hΘ' l x u c e b' hu hc he hb
      hlast f g A hf hg hA s t hs ht hsum hstart δ hδ
  have hw1 : |w θ| ≤ 1 / (β.length * q : ℕ) := by
    rw [abs_div, Nat.abs_cast]
    gcongr
    exact Real.abs_cos_le_one _
  have h2 := mul_le_mul_of_nonneg_left hw1 (add_nonneg (sq_nonneg b) (abs_nonneg b))
  rw [mul_one_div] at h2
  have h3 := h2.trans (hq (β.slot (s₀.val / q)))
  have h4 := mul_nonneg (sq_nonneg b) (abs_nonneg (w θ))
  have h5 := mul_nonneg (abs_nonneg b) (abs_nonneg (w θ))
  refine ⟨?_, ?_, fun i => ?_⟩
  · rw [abs_mul, abs_sq]
    linarith
  · rw [add_sub_cancel_left, abs_mul]
    linarith
  · have h6 := turn_of_dvd hd β hM hq24 hs₀ hθ i
    rw [hr, hz, ripple, ripple, radius, height, h6, Complex.natCast_re, Complex.natCast_im]
    simp only [hw]
    push_cast
    ring

end KnotContact.Thin.Blocks

end
