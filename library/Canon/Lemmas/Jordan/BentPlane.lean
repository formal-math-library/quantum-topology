/-
The plane is bent to the left.
-/
import Canon.Lemmas.Jordan.ChordStraightening
import Canon.Lemmas.Jordan.Sweep

/-!
# Bending the plane to the left

Upright lines that come from above turn round under the first quadrant and go up again on the left
of it.

## Main results

* `Jordan.exists_homeomorph_fold`: the plane is folded along a line.
* `Jordan.exists_homeomorph_bent`: the plane is bent to the left.
-/

open Set

namespace Jordan

/-- **Folding the plane along a line.** -/
theorem exists_homeomorph_fold (p q r : ℝ) {a b : ℝ} (h : -1 < p * a + q * b) :
    ∃ K : ℂ ≃ₜ ℂ, ∀ x y, K ⟨x, y⟩ =
      ⟨x + a * min (p * x + q * y + r) 0, y + b * min (p * x + q * y + r) 0⟩ := by
  set m : ℂ → ℝ := fun z => min (p * z.re + q * z.im + r) 0
  have hm : Continuous m := by fun_prop
  have hc (k : ℝ) : Continuous fun z : ℂ => (⟨z.re + a * (k * m z), z.im + b * (k * m z)⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((by fun_prop : Continuous fun z : ℂ => z.re + a * (k * m z)).prodMk (by fun_prop))
  have h1 : 0 < 1 + (p * a + q * b) := by linarith
  obtain ⟨u, hu', hu⟩ : ∃ u, 0 < u ∧ u * (1 + (p * a + q * b)) = 1 :=
    ⟨_, inv_pos.2 h1, inv_mul_cancel₀ h1.ne'⟩
  have key (z : ℂ) (k : ℝ) (hk : 0 < 1 + (p * a + q * b) * k) :
      m ⟨z.re + a * (k * m z), z.im + b * (k * m z)⟩ = (1 + (p * a + q * b) * k) * m z := by
    simp only [m]
    rcases le_total (p * z.re + q * z.im + r) 0 with h' | h'
    · rw [min_eq_left h', min_eq_left]
      · ring
      · nlinarith
    · rw [min_eq_right h']
      simpa using h'
  refine ⟨⟨⟨fun z => ⟨z.re + a * (1 * m z), z.im + b * (1 * m z)⟩,
    fun z => ⟨z.re + a * (-u * m z), z.im + b * (-u * m z)⟩, fun z => ?_, fun z => ?_⟩,
    hc _, hc _⟩, fun x y => by simp [m]⟩
  · have := key z 1 (by linarith)
    refine Complex.ext ?_ ?_ <;> simp only [this]
    · linear_combination (-(a * m z)) * hu
    · linear_combination (-(b * m z)) * hu
  · have := key z (-u) (by linarith)
    refine Complex.ext ?_ ?_ <;> simp only [this]
    · linear_combination (-(a * m z)) * hu
    · linear_combination (-(b * m z)) * hu

/-- **The plane is bent to the left.** The first quadrant stays where it is. The half lines under it
turn round and end up on its left. -/
theorem exists_homeomorph_bent : ∃ B : ℂ ≃ₜ ℂ, (∀ z, 0 ≤ z.re → 0 ≤ z.im → B z = z) ∧
    (∀ x : ℝ, 1 / 2 ≤ x → B ⟨x, -2⟩ = ⟨-x, 2⟩) ∧
    (∀ z, 0 ≤ z.re → z.im ≤ -2 → (B z).im = -z.im) ∧
    (∀ z, z.re ≤ 0 → 0 ≤ (B z).im ∧ (z.im ≤ -2 → 2 ≤ (B z).im) ∧
      ((B z).im ≤ 2 → -1 / 2 < (B z).re)) ∧
    ∀ z, 2 ≤ z.im → 2 ≤ (B z).im := by
  obtain ⟨K₁, h₁⟩ := exists_homeomorph_fold 1 1 0 (a := 1) (b := -1) (by norm_num)
  obtain ⟨K₂, h₂⟩ := exists_homeomorph_fold 1 0 0 (a := -4 / 5) (b := -1) (by norm_num)
  obtain ⟨K₃, h₃⟩ := exists_homeomorph_fold 1 0 (1 / 2) (a := 4) (b := 0) (by norm_num)
  simp only [one_mul, zero_mul, add_zero] at h₁ h₂ h₃
  obtain ⟨Φ, h₀, h₀', h₀''⟩ := exists_homeomorph_sweep (f := id)
    (g := fun x => -(3 * max x 0 + 2)) (by fun_prop) (fun x => neg_lt_zero.2 (by positivity))
    continuous_id strictMono_id Function.surjective_id
  have e₀ (z : ℂ) (h : 0 ≤ z.im) : Φ.symm z = z := by
    rw [Homeomorph.symm_apply_eq, h₀ z h]
  have e₁ (x y : ℝ) (hx : x ≤ 0) : Φ.symm ⟨x, y⟩ = ⟨x, y⟩ := by
    rcases le_total 0 y with h | h
    · exact e₀ _ h
    rw [Homeomorph.symm_apply_eq]
    rcases le_total (-2) y with h' | h'
    · have := h₀' x (-y / 2) (by linarith) (by linarith)
      simp only [max_eq_right hx, id] at this
      ring_nf at this
      exact this.symm
    · have := h₀'' x (y + 2) (by linarith)
      simp only [max_eq_right hx, id] at this
      ring_nf at this
      exact this.symm
  have e₂ (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ -2) : Φ.symm ⟨x, y⟩ = ⟨x, y - 3 * x⟩ := by
    rw [Homeomorph.symm_apply_eq]
    have := h₀'' x (y + 2) (by linarith)
    simp only [max_eq_left hx, id] at this
    ring_nf at this ⊢
    exact this.symm
  have k (x y : ℝ) (h : x + y ≤ 0) (h' : 2 * x + y ≤ 0) :
      K₂ (K₁ ⟨x, y⟩) = ⟨(2 * x + y) / 5, -3 * x - y⟩ := by
    rw [h₁, h₂, min_eq_left h, min_eq_left (by linarith)]
    congr 1 <;> ring
  have k' (x y : ℝ) (h : 0 ≤ x + y) (h' : x ≤ 0) : K₂ (K₁ ⟨x, y⟩) = ⟨x / 5, y - x⟩ := by
    rw [h₁, h₂, min_eq_right h, mul_zero, add_zero, min_eq_left h']
    congr 1 <;> ring
  have hB : ∀ z : ℂ, 0 ≤ z.re → 0 ≤ z.im → K₃ (K₂ (K₁ (Φ.symm z))) = z := by
    rintro ⟨x, y⟩ hx hy
    simp only at hx hy
    simp [e₀ ⟨x, y⟩ hy, h₁, h₂, h₃, min_eq_right (add_nonneg hx hy), min_eq_right hx]
    positivity
  refine ⟨Φ.symm.trans (K₁.trans (K₂.trans K₃)), hB, fun x hx => ?_,
    fun ⟨x, y⟩ hx hy => ?_, fun ⟨x, y⟩ hx => ?_, fun ⟨x, y⟩ hy => ?_⟩ <;>
    simp only [Homeomorph.trans_apply] at *
  · rw [e₂ x _ (by linarith) le_rfl, k _ _ (by linarith) (by linarith), h₃,
      min_eq_left (by linarith)]
    congr 1 <;> ring
  · rw [e₂ x y hx hy, k _ _ (by linarith) (by linarith), h₃]
    ring
  · rw [e₁ x y hx]
    rcases le_total (x + y) 0 with h | h
    · rw [k x y h (by linarith), h₃]
      refine ⟨by linarith, fun _ => by linarith, fun _ => ?_⟩
      simp only
      rw [min_eq_right (by linarith)]
      linarith
    · rw [k' x y h hx, h₃]
      refine ⟨by linarith, fun _ => by linarith, fun _ => ?_⟩
      simp only
      rw [min_eq_right (by linarith)]
      linarith
  · rcases le_total 0 x with hx | hx
    · rw [hB _ hx (by linarith)]
      exact hy
    · rw [e₁ x y hx]
      rcases le_total (x + y) 0 with h | h
      · rw [k x y h (by linarith), h₃]
        linarith
      · rw [k' x y h hx, h₃]
        linarith

/-- **Upright segments are bent to the left.** They are carried onto given arcs. -/
theorem exists_homeomorph_bent_segments {n : ℕ} {γ : ℕ → Set ℂ}
    (hγ : ∀ k < n, IsArc (γ k) ⟨-(k + 1 / 2), 2⟩ ⟨k + 1 / 2, 0⟩ ∧
      ∀ z ∈ γ k, z = ⟨-(k + 1 / 2), 2⟩ ∨ z = ⟨k + 1 / 2, 0⟩ ∨
        z.im < 2 ∧ (z.im < 0 ∨ z.re ≤ -1 / 2))
    (hd : ∀ j k, j < k → k < n → Disjoint (γ j) (γ k)) :
    ∃ B : ℂ ≃ₜ ℂ, (∀ z, 0 ≤ z.re → 0 ≤ z.im → B z = z) ∧
      (∀ z, z.im ≤ -2 ∨ 2 ≤ z.im → 2 ≤ (B z).im) ∧
      (∀ z, 0 ≤ z.re → z.im < -2 → 2 < (B z).im) ∧
      ∀ k < n, B '' segment ℝ ⟨k + 1 / 2, -2⟩ ⟨k + 1 / 2, 0⟩ = γ k := by
  obtain ⟨B, h₁, h₂, h₃, h₄, h₅⟩ := exists_homeomorph_bent
  have ha (k : ℕ) : (1 / 2 : ℝ) ≤ k + 1 / 2 := by simp
  have hp (k : ℕ) : B.symm ⟨-(k + 1 / 2), 2⟩ = ⟨k + 1 / 2, -2⟩ := by
    rw [Homeomorph.symm_apply_eq, h₂ _ (ha k)]
  have hq (k : ℕ) : B.symm ⟨k + 1 / 2, 0⟩ = ⟨k + 1 / 2, 0⟩ := by
    rw [Homeomorph.symm_apply_eq, h₁ ⟨k + 1 / 2, 0⟩ (by linarith [ha k]) le_rfl]
  have hC (k : ℕ) (hk : k < n) :
      IsArc (B.symm '' γ k) ⟨k + 1 / 2, -2⟩ ⟨k + 1 / 2, 0⟩ := by
    have h := (hγ k hk).1.image B.symm.continuous.continuousOn B.symm.injective.injOn
    rwa [hp, hq] at h
  obtain ⟨M, hM⟩ := ((Finset.range n).isCompact_biUnion fun k hk =>
    (hC k (Finset.mem_range.1 hk)).isCompact).bddAbove_image Complex.continuous_re.continuousOn
  have hM' {k : ℕ} (hk : k < n) {z : ℂ} (hz : z ∈ B.symm '' γ k) : z.re < M + 1 := by
    have := hM ⟨z, mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, hz⟩, rfl⟩
    linarith
  have hA : interior (Icc 0 (M + 1) ×ℂ Icc (-2) 0) = Ioo 0 (M + 1) ×ℂ Ioo (-2) 0 := by
    rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
  have hL (k : ℕ) (hk : k < n) : IsChordArc (Icc 0 (M + 1) ×ℂ Icc (-2) 0) (B.symm '' γ k)
      ⟨k + 1 / 2, -2⟩ ⟨k + 1 / 2, 0⟩ := by
    have hkM : (k : ℝ) + 1 / 2 < M + 1 := hM' hk (hC k hk).left_mem
    have hk0 : (0 : ℝ) < k + 1 / 2 := by linarith [ha k]
    refine ⟨hC k hk, ⟨⟨hk0.le, hkM.le⟩, by simp⟩, ⟨⟨hk0.le, hkM.le⟩, by simp⟩,
      fun h => (hA ▸ h).2.1.false, fun h => (hA ▸ h).2.2.false, fun z hz => ?_, ?_⟩
    · have hzM := hM' hk hz
      obtain ⟨w, hw, rfl⟩ := hz
      rcases (hγ k hk).2 w hw with rfl | rfl | ⟨h, h'⟩
      · exact .inr (.inl (hp k))
      · exact .inr (.inr (hq k))
      · obtain ⟨z, rfl⟩ := B.surjective w
        rw [B.symm_apply_apply] at hzM ⊢
        have h0 : 0 < z.re := by
          by_contra! h0
          obtain ⟨h₆, -, h₇⟩ := h₄ z h0
          rcases h' with h' | h' <;> linarith [h₇ h.le]
        refine .inl (hA ▸ ⟨⟨h0, hzM⟩, ?_, ?_⟩)
        · by_contra! h1
          linarith [h₃ z h0.le h1]
        · by_contra! h1
          rw [h₁ z h0.le h1] at h'
          rcases h' with h' | h' <;> linarith
    · rintro z ⟨a, b, ha, hb, hab, rfl⟩
      obtain rfl : b = 1 - a := by linarith
      have e : a • (⟨k + 1 / 2, -2⟩ : ℂ) + (1 - a) • ⟨k + 1 / 2, 0⟩ = ⟨k + 1 / 2, -2 * a⟩ := by
        apply Complex.ext <;> simp <;> ring
      rw [hA, e]
      exact ⟨⟨hk0, hkM⟩, by linarith, by linarith⟩
  obtain ⟨g, hg, hg'⟩ := exists_homeomorph_straighten_chords (Finset.range n)
    (fun k => ⟨k + 1 / 2, -2⟩) (fun k => ⟨k + 1 / 2, 0⟩) (A := Icc 0 (M + 1) ×ℂ Icc (-2) 0)
    (fun k => B.symm '' γ k)
    (((convex_Icc 0 (M + 1)).linear_preimage Complex.reLm).inter
      ((convex_Icc (-2) 0).linear_preimage Complex.imLm))
    (isCompact_Icc.reProdIm isCompact_Icc) (fun k hk => hL k (Finset.mem_range.1 hk))
    (fun j hj k hk hjk z _ hz hz' => by
      obtain ⟨w, hw, rfl⟩ := hz
      obtain ⟨w', hw', e⟩ := hz'
      obtain rfl := B.symm.injective e
      rw [Finset.mem_range] at hj hk
      rcases hjk.lt_or_gt with h | h
      exacts [disjoint_left.1 (hd _ _ h hk) hw hw', disjoint_left.1 (hd _ _ h hj) hw' hw])
    (fun j _ k _ hjk e => by
      rcases e.subset (mem_insert _ _) with h | h
      · exact hjk (by simpa using congrArg Complex.re h)
      · exact absurd (congrArg Complex.im h) (by norm_num))
  have hg₀ (z : ℂ) (h : ¬ (-2 < z.im ∧ z.im < 0)) : g z = z := hg z fun h' => h (hA ▸ h').2
  refine ⟨g.trans B, fun z hx hy => ?_, fun z hz => ?_, fun z hx hy => ?_, fun k hk => ?_⟩
  · rw [Homeomorph.trans_apply, hg₀ z fun h => h.2.not_ge hy, h₁ z hx hy]
  · rw [Homeomorph.trans_apply, hg₀ z fun h => by rcases hz with hz | hz <;> linarith [h.1, h.2]]
    rcases hz with hz | hz
    · rcases le_total 0 z.re with h | h
      · rw [h₃ z h hz]
        linarith
      · exact (h₄ z h).2.1 hz
    · exact h₅ z hz
  · rw [Homeomorph.trans_apply, hg₀ z fun h => h.1.not_gt hy, h₃ z hx hy.le]
    linarith
  · refine (image_comp B g _).trans ?_
    rw [hg' k (Finset.mem_range.2 hk), ← image_comp, B.self_comp_symm, image_id]

end Jordan
