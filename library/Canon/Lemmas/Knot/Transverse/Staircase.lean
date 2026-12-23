/-
Flattening the clockwise edges of a transverse polygon.
-/
import Canon.Lemmas.Knot.Transverse.NearClass
import Canon.Lemmas.Knot.Transverse.Bend
import Canon.Lemmas.Knot.Polygon.Subdivision

/-!
# Staircases

Along a clockwise edge of a transverse polygon the height grows faster than `-cross2`.  The edge
is replaced by a fine staircase of short counterclockwise edges that carry the excess of height
and short clockwise edges along which the height grows only slightly faster than `-cross2`.

`Knot.IsFlat B q`: at every horizontal radial chord between two clockwise edges with factor `σ`,
`σ` times the rise of the inner edge is less than minus its cross product.

* `Knot.IsTransPath.exists_stairs`: the staircases, as bends of a subdivided polygon.
* `Knot.IsTransPath.exists_flat`: an injective transverse polygon without radial edges may be
  replaced by a flat one without changing the transverse isotopy class of the nearby links.
-/

open scoped Manifold Topology

open PolyLink Filter

noncomputable section

namespace Knot

variable {n : ℕ}

/-- At every horizontal radial chord between two clockwise edges, with factor `σ`, the rise of
the inner edge times `σ` is less than minus its cross product. -/
def IsFlat (B : Fin n → Set ℝ) (q : Fin n → ℝ → R3) : Prop :=
  ∀ i a b, IsGap (B i) a b → cross2 (q i a) (q i b) < 0 → ∀ s ∈ Set.Icc a b,
    ∀ j c d, IsGap (B j) c d → cross2 (q j c) (q j d) < 0 → ∀ t ∈ Set.Icc c d,
      ∀ σ ∈ Set.Ico (0 : ℝ) 1, Coincides (q i s) (q j t) σ →
        σ * (q j d 2 - q j c 2) < -cross2 (q j c) (q j d)

/-- **One step of a staircase.**  Over a clockwise step from `A` to `E` of width `L`, with
enough excess of height, a small bend next to the vertical line through `A` gives two edges
that satisfy the bounds; the first runs counterclockwise, and the second clockwise and flat. -/
theorem eventually_stair_step {A E : R3} {k η κ R C m L δ : ℝ} (hη : 0 < η) (hηκ : η ≤ κ / 2)
    (hR : 1 ≤ R) (hC : 0 < C) (hL : 0 < L) (hδ : 0 < δ) (hk : 0 < k) (hcross : cross2 A E = -k)
    (hnorm : ‖E - A‖ ≤ C * L) (hexcess : (1 + 2 * η) * k ≤ E 2 - A 2) (hm : m * L ≤ k) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ D, D = bendPoint A E A 1 (E 2 - (1 + η) * k) e →
      IsBendVertex δ A E D ∧
      (η * m * (L / 2) ≤ contactIncrement A D ∧ ‖D - A‖ ≤ (8 + 4 * R) * C * (L / 2) ∧
        0 < cross2 A D) ∧
      (η * m * (L / 2) ≤ contactIncrement D E ∧ ‖E - D‖ ≤ (8 + 4 * R) * C * (L / 2) ∧
        cross2 D E < 0 ∧ (1 - κ) * (E 2 - D 2) < -cross2 D E) := by
  set h := E 2 - (1 + η) * k with hdef
  have hηk : 0 < η * k := mul_pos hη hk
  have hμ : η * m * (L / 2) < η * k := by
    linarith [mul_le_mul_of_nonneg_left hm hη.le]
  have h1 : η * k ≤ h - A 2 := by rw [hdef]; linarith
  have hrise : E 2 - A 2 ≤ C * L :=
    (le_abs_self _).trans ((abs_apply_le_norm (E - A) 2).trans hnorm)
  have hRC : 0 ≤ R * (C * L) := by positivity
  have hCL : 0 < C * L := mul_pos hC hL
  have hbd : C * L + C * L < (8 + 4 * R) * C * (L / 2) := by linarith
  have hv : ‖(!₂[A 0, A 1, h] : R3) - A‖ ≤ C * L := by
    refine (norm_le_abs_add_abs_add_abs _).trans ?_
    simp [abs_of_pos (hηk.trans_le h1)]
    rw [hdef]
    linarith
  have ev1 := eventually_bendPoint_neg (A := A) (E := E) (P := A) (σ := 1) (h := h)
    (f := fun D => η * m * (L / 2) - contactIncrement A D)
    (by unfold contactIncrement cross2; fun_prop)
    (by simp [contactIncrement, cross2, mul_comm (A 0)]; linarith)
  have ev2 := eventually_bendPoint_neg (A := A) (E := E) (P := A) (σ := 1) (h := h)
    (f := fun D => η * m * (L / 2) - contactIncrement D E)
    (by unfold contactIncrement cross2; fun_prop) (by
      have hc := hcross
      simp only [cross2] at hc
      simp [contactIncrement, cross2, hdef]
      linarith)
  have ev3 := eventually_bendPoint_neg (A := A) (E := E) (P := A) (σ := 1) (h := h)
    (f := fun D => ‖D - A‖ - (8 + 4 * R) * C * (L / 2)) (by fun_prop) (by linarith)
  have ev4 := eventually_bendPoint_neg (A := A) (E := E) (P := A) (σ := 1) (h := h)
    (f := fun D => ‖E - D‖ - (8 + 4 * R) * C * (L / 2)) (by fun_prop) (by
      have h4 := norm_sub_le_norm_sub_add_norm_sub E A (!₂[A 0, A 1, h] : R3)
      rw [norm_sub_rev A] at h4
      linarith)
  have ev5 := eventually_bendPoint_neg (A := A) (E := E) (P := A) (σ := 1) (h := h)
    (f := fun D => (1 - κ) * (E 2 - D 2) + cross2 D E) (by unfold cross2; fun_prop) (by
      have hc := hcross
      simp only [cross2] at hc
      simp [cross2, hdef]
      linarith [mul_le_mul_of_nonneg_right hηκ hk.le, mul_pos (mul_pos hη (show 0 < κ by linarith)) hk])
  have ev6 := eventually_isBendVertex_left (A := A) (E := E) (h := h) (by linarith)
    (by linarith) (by rw [hdef]; linarith) hδ
  filter_upwards [ev1, ev2, ev3, ev4, ev5, ev6] with e g1 g2 g3 g4 g5 ⟨g6, g7, g8⟩ D hD
  subst hD
  exact ⟨g6, ⟨by linarith, by linarith, g7⟩, by linarith, by linarith, g8, by linarith⟩

namespace IsTransPath

variable {B : Fin n → Set ℝ} {γ μ C : ℝ} {q : Fin n → ℝ → R3}

/-- **Staircases.**  An injective transverse polygon has more break points
such that, for every slope `δ`, a bend of each of its clockwise edges gives a flat polygon, with
injective mixtures, without changing the transverse isotopy class of the nearby links. -/
theorem exists_stairs (h : IsTransPath B γ μ C q)
    (hinj : ∀ i j s t, q i s = q j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∃ (B₁ : Fin n → Set ℝ) (γ₁ : ℝ), (∀ i, IsBreakSet (B₁ i) γ₁) ∧ (∀ i, B i ⊆ B₁ i) ∧
      ∀ δ, 0 < δ → ∃ (B' : Fin n → Set ℝ) (γ' μ' C' : ℝ) (q' : Fin n → ℝ → R3),
        IsTransPath B' γ' μ' C' q' ∧ IsBend B₁ B' δ q q' ∧ MixInjective B₁ q q' ∧
        IsFlat B' q' ∧
        ∀ L : Link (𝓡 3) R3 n, NearTransverseIso q L → NearTransverseIso q' L := by
  classical
  have hμ := h.rate_pos
  have hC := h.speed_pos
  obtain ⟨κ, hκ, hκ1, hsep⟩ := h.exists_le_one_sub hinj
  obtain ⟨R, hR, hRle⟩ := h.exists_norm_le
  have hinv : ∀ i a b (k : ℤ), cross2 (q i a) (q i b) < 0 →
      cross2 (q i (a + k * (2 * Real.pi))) (q i (b + k * (2 * Real.pi))) < 0 := fun i a b k hab => by
    rwa [(h.periodic i).int_mul k, (h.periodic i).int_mul k]
  -- the excess of height and the cross product on the clockwise edges
  have hslack : ∀ i, ∃ e, 0 < e ∧ ∀ a b, IsGap (B i) a b → cross2 (q i a) (q i b) < 0 →
      e ≤ contactIncrement (q i a) (q i b) / (-2 * cross2 (q i a) (q i b)) := fun i =>
    (h.breaks i).exists_pos_forall_le_gap (hinv i)
      (fun a b k => by rw [(h.periodic i).int_mul k, (h.periodic i).int_mul k])
      fun a b hg hab => div_pos (lt_of_lt_of_le (mul_pos hμ (sub_pos.2 hg.2.2.1)) (h.rate i a b hg))
        (by linarith)
  have hturn : ∀ i, ∃ e, 0 < e ∧ ∀ a b, IsGap (B i) a b → cross2 (q i a) (q i b) < 0 →
      e ≤ -cross2 (q i a) (q i b) / (b - a) := fun i =>
    (h.breaks i).exists_pos_forall_le_gap (hinv i)
      (fun a b k => by
        rw [(h.periodic i).int_mul k, (h.periodic i).int_mul k]
        congr 1
        ring)
      fun a b hg hab => div_pos (by linarith) (sub_pos.2 hg.2.2.1)
  choose e he0 he using hslack
  choose m hm0 hm using hturn
  obtain ⟨e₀, he₀, he₀le⟩ := exists_pos_forall_le_of_finite e he0
  obtain ⟨m₀, hm₀, hm₀le⟩ := exists_pos_forall_le_of_finite m hm0
  set η := min (κ / 2) e₀ with hηdef
  have hη : 0 < η := lt_min (half_pos hκ) he₀
  have hηκ : η ≤ κ / 2 := min_le_left _ _
  have hηe : η ≤ e₀ := min_le_right _ _
  set μ' := min μ (η * m₀) with hμ'def
  set C' := (8 + 4 * R) * C with hC'def
  have hμ' : 0 < μ' := lt_min hμ (mul_pos hη hm₀)
  have hC' : 0 < C' := by positivity
  have hCC' : C ≤ C' := le_mul_of_one_le_left hC.le (by linarith)
  obtain ⟨c, hc, hfar⟩ := exists_farSep (K := Unit) (fun _ => q)
    (fun i => (h.continuous i).comp continuous_snd) (fun _ => h.periodic) (fun _ => hinj)
    (show 0 < μ' / (8 * C' ^ 2) by positivity)
  obtain ⟨ξ, hξ, hsep⟩ := hsep μ' C' hμ' hC'
  -- the number of steps
  obtain ⟨N, hN⟩ := exists_nat_gt
    (max (4 * Real.pi * C' / min ξ (min (μ' / (16 * C')) (c / 8))) 1)
  have hN1 : (1 : ℝ) < N := (le_max_right _ _).trans_lt hN
  have hN0 : 0 < N := by exact_mod_cast zero_lt_one.trans hN1
  have hN' : (0 : ℝ) < N := by linarith
  have htol : 2 * C' * (2 * Real.pi / N) ≤ min ξ (min (μ' / (16 * C')) (c / 8)) := by
    have h1 := ((le_max_left _ _).trans_lt hN).le
    rw [div_le_iff₀ (lt_min hξ (lt_min (by positivity) (by linarith)))] at h1
    rw [mul_div_assoc', div_le_iff₀ hN']
    linarith
  -- the steps
  set φ : ℕ → ℝ := fun k => k / N with hφdef
  have hφstep : ∀ k, φ (k + 1) - φ k = 1 / N := fun k => by
    simp only [hφdef]
    push_cast
    ring
  have hB : ∀ i, ∃ B₁ : Set ℝ, IsBreakSet B₁ (1 / N * γ) ∧ B i ⊆ B₁ ∧
      ∀ x y, IsGap B₁ x y → ∃ a b, IsGap (B i) a b ∧ y - x = (b - a) / N := fun i => by
    obtain ⟨B₁, h1, h2, -, -, h5⟩ := (h.breaks i).exists_subdivision hN0 (φ := φ) (by simp [hφdef])
      (div_self hN'.ne') (fun k _ => by linarith [hφstep k, show (0 : ℝ) < 1 / N by positivity])
      (δ := 1 / N) (by positivity) (fun k _ => (hφstep k).ge)
    refine ⟨B₁, h1, h2, fun x y hxy => ?_⟩
    obtain ⟨a, b, hg, k, -, rfl, rfl⟩ := h5 x y hxy
    exact ⟨a, b, hg, by linear_combination (b - a) * hφstep k⟩
  choose B₁ hB₁ hsub₁ hlen using hB
  refine ⟨B₁, _, hB₁, hsub₁, fun δ hδ => ?_⟩
  obtain ⟨h₁, hcr⟩ := h.subdivide hB₁ hsub₁
  -- one bend for every step
  have hev : ∀ i a b, IsGap (B₁ i) a b → ∀ᶠ e in 𝓝[>] (0 : ℝ), cross2 (q i a) (q i b) < 0 →
      ∀ D, D = bendPoint (q i a) (q i b) (q i a) 1
          (q i b 2 - (1 + η) * -cross2 (q i a) (q i b)) e →
        IsBendVertex δ (q i a) (q i b) D ∧
        (η * m₀ * ((b - a) / 2) ≤ contactIncrement (q i a) D ∧
          ‖D - q i a‖ ≤ C' * ((b - a) / 2) ∧ 0 < cross2 (q i a) D) ∧
        (η * m₀ * ((b - a) / 2) ≤ contactIncrement D (q i b) ∧
          ‖q i b - D‖ ≤ C' * ((b - a) / 2) ∧ cross2 D (q i b) < 0 ∧
          (1 - κ) * (q i b 2 - D 2) < -cross2 D (q i b)) := by
    intro i a b hg
    refine eventually_imp_distrib_left.2 fun hab => ?_
    obtain ⟨x, y, hxy, hxa, hby, hcross⟩ := hcr i a b hg
    have hd := sub_pos.2 hxy.2.2.1
    have hr : 0 < (b - a) / (y - x) := div_pos (sub_pos.2 hg.2.2.1) hd
    have hbad : cross2 (q i x) (q i y) < 0 := neg_of_mul_neg_right (hcross ▸ hab) hr.le
    refine eventually_stair_step hη hηκ hR hC (sub_pos.2 hg.2.2.1) hδ (neg_pos.2 hab)
      (neg_neg _).symm (h₁.speed i a b hg) ?_ ?_
    · have h1 := hηe.trans ((he₀le i).trans (he i x y hxy hbad))
      rw [le_div_iff₀ (by linarith)] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hr.le
      rw [← h.contactIncrement_of_gap hxy ⟨hxa, by linarith [hg.2.2.1]⟩
        ⟨by linarith [hg.2.2.1], hby⟩] at h2
      unfold contactIncrement at h2
      rw [hcross] at h2 ⊢
      linarith
    · have h1 := (hm₀le i).trans (hm i x y hxy hbad)
      rw [le_div_iff₀ hd] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hr.le
      rw [show (b - a) / (y - x) * (m₀ * (y - x)) = m₀ * (b - a) by field_simp] at h2
      rw [hcross]
      linarith
  obtain ⟨e', he'⟩ := (h₁.eventually_forall_gap (P := fun A E L e => cross2 A E < 0 →
    ∀ D, D = bendPoint A E A 1 (E 2 - (1 + η) * -cross2 A E) e →
      IsBendVertex δ A E D ∧
      (η * m₀ * (L / 2) ≤ contactIncrement A D ∧ ‖D - A‖ ≤ C' * (L / 2) ∧ 0 < cross2 A D) ∧
      (η * m₀ * (L / 2) ≤ contactIncrement D E ∧ ‖E - D‖ ≤ C' * (L / 2) ∧ cross2 D E < 0 ∧
        (1 - κ) * (E 2 - D 2) < -cross2 D E)) hev).exists
  -- the new break points and vertices
  set ψ : ℕ → ℝ := fun k => k / 2 with hψdef
  have hψmono : ∀ k < 2, ψ k < ψ (k + 1) := fun k _ => by simp [hψdef]; linarith
  have hB' : ∀ i, ∃ B' : Set ℝ, IsBreakSet B' (1 / 2 * (1 / N * γ)) ∧ B₁ i ⊆ B' ∧
      (∀ x, x ∈ B' ↔ ∃ a b, IsGap (B₁ i) a b ∧ ∃ k < 2, x = a + ψ k * (b - a)) ∧
      (∀ a b, IsGap (B₁ i) a b →
        IsGap B' a (a + 1 / 2 * (b - a)) ∧ IsGap B' (a + 1 / 2 * (b - a)) b) ∧
      ∀ x y, IsGap B' x y → ∃ a b, IsGap (B₁ i) a b ∧ ((x = a ∧ y = a + 1 / 2 * (b - a)) ∨
        (x = a + 1 / 2 * (b - a) ∧ y = b)) := fun i => by
    obtain ⟨B', h1, h2, h3, h4, h5⟩ := (hB₁ i).exists_subdivision two_pos (φ := ψ)
      (by simp [hψdef]) (by simp [hψdef]) hψmono
      (δ := 1 / 2) (by norm_num) (fun k _ => by simp [hψdef]; linarith)
    refine ⟨B', h1, h2, h3, fun a b hg => ⟨?_, ?_⟩, fun x y hxy => ?_⟩
    · simpa [hψdef] using h4 a b hg 0 two_pos
    · have := h4 a b hg 1 one_lt_two
      norm_num [hψdef] at this ⊢
      exact this
    · obtain ⟨a, b, hg, k, hk, rfl, rfl⟩ := h5 x y hxy
      refine ⟨a, b, hg, ?_⟩
      interval_cases k <;> norm_num [hψdef]
  choose B' hB' hsub' hmem hgap' hgaps using hB'
  let W : Fin n → ℝ → ℝ → ℕ → R3 := fun i a b k =>
    if cross2 (q i a) (q i b) < 0 ∧ k = 1 then
      bendPoint (q i a) (q i b) (q i a) 1 (q i b 2 - (1 + η) * -cross2 (q i a) (q i b)) e'
    else q i (a + ψ k * (b - a))
  have hq : ∀ i, ∃ q' : ℝ → R3, Function.Periodic q' (2 * Real.pi) ∧
      IsPLPath (B' i) (1 / 2 * (1 / N * γ)) q' ∧
      ∀ a b, IsGap (B₁ i) a b → ∀ k ≤ 2, q' (a + ψ k * (b - a)) = W i a b k := fun i =>
    (hB₁ i).exists_subdivided_path two_pos (by simp [hψdef]) (by simp [hψdef]) hψmono
      (hB' i) (hmem i) (p := q i)
      (fun a b l k => by
        have e : a + l * (2 * Real.pi) + ψ k * (b + l * (2 * Real.pi) - (a + l * (2 * Real.pi))) =
            a + ψ k * (b - a) + l * (2 * Real.pi) := by ring
        simp only [W, e, (h.periodic i).int_mul l _])
      (fun a b _ => by simp [W, hψdef]) (fun a b _ => by simp [W, hψdef])
  choose q' hper' hpl' hval using hq
  -- the values at the vertices
  have hvals : ∀ i a b, IsGap (B₁ i) a b → q' i a = q i a ∧ q' i b = q i b ∧
      (¬cross2 (q i a) (q i b) < 0 →
        q' i (a + 1 / 2 * (b - a)) = q i (a + 1 / 2 * (b - a))) ∧
      (cross2 (q i a) (q i b) < 0 → q' i (a + 1 / 2 * (b - a)) =
        bendPoint (q i a) (q i b) (q i a) 1 (q i b 2 - (1 + η) * -cross2 (q i a) (q i b)) e') := by
    intro i a b hg
    have v0 := hval i a b hg 0 (by norm_num)
    have v1 := hval i a b hg 1 (by norm_num)
    have v2 := hval i a b hg 2 le_rfl
    simp [W, hψdef] at v0 v1 v2
    refine ⟨v0, v2, fun hc => ?_, fun hc => ?_⟩
    · rw [if_neg hc] at v1
      simpa using v1
    · rw [if_pos hc] at v1
      simpa using v1
  obtain ⟨h₂, hcr₂⟩ := h₁.subdivide hB' hsub'
  have hq₂ : IsTransPath B' _ μ' C' q := h₂.mono hμ' (min_le_left _ _) hCC'
  -- the two kinds of new edges
  have hedge : ∀ i x y, IsGap (B' i) x y →
      (μ' * (y - x) ≤ contactIncrement (q' i x) (q' i y) ∧ ‖q' i y - q' i x‖ ≤ C' * (y - x)) ∧
      (cross2 (q' i x) (q' i y) < 0 →
        (1 - κ) * (q' i y 2 - q' i x 2) < -cross2 (q' i x) (q' i y)) := by
    intro i x y hxy
    obtain ⟨a, b, hg, hcase⟩ := hgaps i x y hxy
    obtain ⟨va, vb, vgood, vbad⟩ := hvals i a b hg
    have hlen : y - x = (b - a) / 2 := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
    by_cases hbad : cross2 (q i a) (q i b) < 0
    · obtain ⟨-, ⟨hl1, hl2, hl3⟩, hr1, hr2, hr3, hr4⟩ := he' i a b hg hbad _ rfl
      rw [← vbad hbad] at hl1 hl2 hl3 hr1 hr2 hr3 hr4
      have hμle := mul_le_mul_of_nonneg_right (min_le_right μ (η * m₀))
        (show 0 ≤ (b - a) / 2 by linarith [hg.2.2.1])
      rw [hlen]
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [va]
        exact ⟨⟨hμle.trans hl1, hl2⟩, fun hneg => absurd hneg hl3.le.not_gt⟩
      · rw [vb]
        exact ⟨⟨hμle.trans hr1, hr2⟩, fun _ => hr4⟩
    · have heq : q' i x = q i x ∧ q' i y = q i y := by
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨va, vgood hbad⟩, ⟨vgood hbad, vb⟩]
      rw [heq.1, heq.2]
      refine ⟨⟨hq₂.rate i x y hxy, hq₂.speed i x y hxy⟩, fun hneg => absurd hneg ?_⟩
      have hI : x ∈ Set.Icc a b ∧ y ∈ Set.Icc a b := by
        have := hg.2.2.1
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
      rw [h₁.cross2_of_gap hg hI.1 hI.2, not_lt]
      exact mul_nonneg (div_nonneg (sub_nonneg.2 hxy.2.2.1.le) (sub_nonneg.2 hg.2.2.1.le))
        (not_lt.1 hbad)
  have h' : IsTransPath B' (1 / 2 * (1 / N * γ)) μ' C' q' :=
    ⟨hμ', hC', hB', hpl', hper', fun i x y hxy => (hedge i x y hxy).1.1,
      fun i x y hxy => (hedge i x y hxy).1.2⟩
  have hbend : IsBend B₁ B' δ q q' := by
    refine ⟨hsub', fun i x hx => ?_, fun i a b hg hc x hx hI => ?_, fun i a b hg hc => ?_⟩
    · obtain ⟨a, b, hg, hax, hxb⟩ := (hB₁ i).exists_gap x
      obtain rfl : x = a := le_antisymm (not_lt.1 fun hlt => hg.notMem hx hlt hxb) hax
      exact (hvals i x b hg).1
    · obtain ⟨va, vb, vgood, -⟩ := hvals i a b hg
      obtain ⟨g1, g2⟩ := hgap' i a b hg
      rcases hI.1.eq_or_lt with rfl | hax
      · exact va
      rcases hI.2.eq_or_lt with rfl | hxb
      · exact vb
      rcases lt_trichotomy x (a + 1 / 2 * (b - a)) with h1 | rfl | h1
      · exact (g1.notMem hx hax h1).elim
      · exact vgood hc
      · exact (g2.notMem hx h1 hxb).elim
    · refine ⟨_, (hgap' i a b hg).1, (hgap' i a b hg).2, ?_⟩
      rw [(hvals i a b hg).2.2.2 hc]
      exact (he' i a b hg hc _ rfl).1
  -- the staircase is close to the polygon
  have hclose : ∀ i t, ‖q' i t - q i t‖ ≤ 2 * C' * (2 * Real.pi / N) := by
    intro i t
    obtain ⟨a, b, hg, hat, htb⟩ := (hB₁ i).exists_gap t
    have hta : |t - a| ≤ 2 * Real.pi / N := by
      obtain ⟨x, y, hxy, hlen'⟩ := hlen i a b hg
      rw [abs_of_nonneg (sub_nonneg.2 hat)]
      have := div_le_div_of_nonneg_right (show y - x ≤ 2 * Real.pi by
        linarith [hxy.le_two_pi (h.breaks i)]) hN'.le
      linarith
    have e2 : q' i t - q i t = (q' i t - q' i a) - (q i t - q i a) := by
      rw [(hvals i a b hg).1]
      abel
    rw [e2]
    refine (norm_sub_le _ _).trans ?_
    have h1 := (h'.norm_sub_le_mul i (s := a) (t := t)).trans
      (mul_le_mul_of_nonneg_left hta hC'.le)
    have h2 := (hq₂.norm_sub_le_mul i (s := a) (t := t)).trans
      (mul_le_mul_of_nonneg_left hta hC'.le)
    linarith
  have htol1 : 2 * C' * (2 * Real.pi / N) ≤ ξ := htol.trans (min_le_left _ _)
  have htol2 : 2 * C' * (2 * Real.pi / N) ≤ min (μ' / (16 * C')) (c / 8) :=
    htol.trans (min_le_right _ _)
  refine ⟨B', _, μ', C', q', h', hbend,
    hbend.mixInjective_of_close hB₁ hq₂ h' hq₂ (hfar ()) (T := 2 * C' * (2 * Real.pi / N))
      ((htol2.trans (min_le_right _ _)).trans_lt (by linarith))
      (fun i t => by rw [sub_self, norm_zero]; positivity) hclose, ?_,
    fun L hL => hq₂.nearTransverseIso_of_close h' (hfar ()) hc
      (fun i t => (hclose i t).trans htol2) hL⟩
  intro i a b hg hbad s hs j c' d hg' hbad' t ht σ hσ hco
  have hσκ := hsep B' _ q' h' (fun i t => (hclose i t).trans htol1) i s
    (h'.abs_add_abs_pos hg hbad.ne hs) j t σ hσ hco
  have h1 := (hedge j c' d hg').2 hbad'
  have h2 : 0 < q' j d 2 - q' j c' 2 := by
    have h3 := (hedge j c' d hg').1.1
    have h4 := mul_pos hμ' (sub_pos.2 hg'.2.2.1)
    unfold contactIncrement at h3
    linarith
  have h5 := mul_le_mul_of_nonneg_right hσκ h2.le
  linarith

/-- **Flattening.**  An injective transverse polygon without radial edges may be replaced by a
flat one without changing the transverse isotopy class of the nearby links. -/
theorem exists_flat (h : IsTransPath B γ μ C q)
    (hinj : ∀ i j s t, q i s = q j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hne : ∀ i a b, IsGap (B i) a b → cross2 (q i a) (q i b) ≠ 0)
    {L : Link (𝓡 3) R3 n} (hL : NearTransverseIso q L) :
    ∃ (B' : Fin n → Set ℝ) (γ' μ' C' : ℝ) (q' : Fin n → ℝ → R3), IsTransPath B' γ' μ' C' q' ∧
      (∀ i j s t, q' i s = q' j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      (∀ i a b, IsGap (B' i) a b → cross2 (q' i a) (q' i b) ≠ 0) ∧ IsFlat B' q' ∧
      NearTransverseIso q' L := by
  obtain ⟨B₁, γ₁, hB₁, hsub₁, hstairs⟩ := h.exists_stairs hinj
  obtain ⟨B', γ', μ', C', q', h', hbend, hmix, hflat, hclass⟩ := hstairs 1 one_pos
  obtain ⟨h₁, hcr⟩ := h.subdivide hB₁ hsub₁
  refine ⟨B', γ', μ', C', q', h', hmix.injective,
    fun i x y hxy => hbend.cross2_ne h₁ (fun i x y hxy => ?_) hxy, hflat, hclass L hL⟩
  obtain ⟨a, b, hg, -, -, he⟩ := hcr i x y hxy
  rw [he]
  exact mul_ne_zero (div_pos (sub_pos.2 hxy.2.2.1) (sub_pos.2 hg.2.2.1)).ne' (hne i a b hg)

end IsTransPath

end Knot
