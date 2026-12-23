/-
A bend of a filled transverse polygon is filled.
-/
import Canon.Lemmas.Knot.Filling.Path
import Canon.Lemmas.Knot.Transverse.Bend

/-!
# Bends of filled polygons

When a family bends the clockwise edges of a filled transverse polygon once, and all mixtures of
the two families are injective, the triangles of the bends can be pushed together: a point of such
a triangle is a point of a mixture.

* `Knot.Filling.exists_mix_of_mem_triangle`: that point.
* `Knot.Filling.IsFilledPath.bend`: the bent family is filled.
-/

open PolyLink Filter Topology

noncomputable section

namespace Knot.Filling

variable {n : ℕ} {B B' : Fin n → Set ℝ} {γ γ' μ μ' C C' δ : ℝ} {q q' : Fin n → ℝ → R3}

/-- A point of the triangle of a bend lies on a path between the edge and the bent edge. -/
theorem exists_mix_of_mem_triangle (h : IsTransPath B γ μ C q) (h' : IsTransPath B' γ' μ' C' q')
    (heq : ∀ i, ∀ x ∈ B i, q' i x = q i x) {i : Fin n} {a b m : ℝ} (hg : IsGap (B i) a b)
    (hg₁ : IsGap (B' i) a m) (hg₂ : IsGap (B' i) m b) {X : R3}
    (hX : X ∈ triangle (q i a) (q i b) (q' i m)) :
    ∃ t ∈ Set.Icc a b, ∃ u : ℝ, u ∈ Set.Icc (0 : ℝ) 1 ∧ X = q i t + u • (q' i t - q i t) := by
  obtain ⟨α, β, γ₀, hα, hβ, hγ, hsum, hXe⟩ := hX
  have ham := hg₁.2.2.1
  have hmb := hg₂.2.2.1
  have hd : 0 < b - a := by linarith
  set ν := (m - a) / (b - a) with hν
  have hν0 : 0 < ν := div_pos (by linarith) hd
  have hν1 : ν < 1 := (div_lt_one hd).2 (by linarith)
  rcases le_total β (ν * (α + β)) with hcase | hcase
  · set τ := γ₀ + β / ν with hτ
    have hτ0 : 0 ≤ τ := by positivity
    have hτ1 : τ ≤ 1 := by
      have : β / ν ≤ α + β := by rw [div_le_iff₀ hν0]; linarith
      linarith
    rcases hτ0.eq_or_lt with h0 | h0
    · refine ⟨a, ⟨le_rfl, by linarith⟩, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have hb0 : β = 0 := by
        by_contra hb
        linarith [div_pos (hβ.lt_of_ne (Ne.symm hb)) hν0]
      have hc0 : γ₀ = 0 := by
        rw [hb0, zero_div, add_zero] at hτ
        linarith
      rw [hXe, hb0, hc0, show α = 1 by linarith]
      module
    · have htm : a + τ * (m - a) ≤ m := by
        linarith [mul_le_of_le_one_left (sub_nonneg.2 ham.le) hτ1]
      have hta : a ≤ a + τ * (m - a) := le_add_of_nonneg_right (mul_nonneg hτ0 (by linarith))
      refine ⟨a + τ * (m - a), ⟨hta, by linarith⟩, γ₀ / τ,
        ⟨by positivity, (div_le_one h0).2 (by linarith [div_nonneg hβ hν0.le])⟩, ?_⟩
      have e1 : q i (a + τ * (m - a)) = q i a + (τ * ν) • (q i b - q i a) := by
        rw [h.apply_of_gap hg ⟨hta, by linarith⟩, add_sub_cancel_left, hν, mul_div_assoc]
      have e2 : q' i (a + τ * (m - a)) = q i a + τ • (q' i m - q i a) := by
        rw [h'.apply_of_gap hg₁ ⟨hta, htm⟩, add_sub_cancel_left, mul_div_assoc,
          div_self (sub_pos.2 ham).ne', mul_one, heq i a hg.1]
      have hk : γ₀ / τ * τ = γ₀ := div_mul_cancel₀ _ h0.ne'
      have hb' : τ * ν = γ₀ * ν + β := by rw [hτ, add_mul, div_mul_cancel₀ _ hν0.ne']
      rw [e1, e2, hXe, show α = 1 - β - γ₀ by linarith]
      ext l
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (ν * (q i b l - q i a l) - q' i m l + q i a l) * hk -
        (q i b l - q i a l) * hb'
  · set τ := γ₀ + α / (1 - ν) with hτ
    have hν' : 0 < 1 - ν := sub_pos.2 hν1
    have hτ0 : 0 ≤ τ := by positivity
    have hτ1 : τ ≤ 1 := by
      have : α / (1 - ν) ≤ α + β := by rw [div_le_iff₀ hν']; linarith
      linarith
    rcases hτ0.eq_or_lt with h0 | h0
    · refine ⟨b, ⟨by linarith, le_rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have ha0 : α = 0 := by
        by_contra ha
        linarith [div_pos (hα.lt_of_ne (Ne.symm ha)) hν']
      have hc0 : γ₀ = 0 := by
        rw [ha0, zero_div, add_zero] at hτ
        linarith
      rw [hXe, ha0, hc0, show β = 1 by linarith]
      module
    · have htm : m ≤ b - τ * (b - m) := by
        linarith [mul_le_of_le_one_left (sub_nonneg.2 hmb.le) hτ1]
      have htb : b - τ * (b - m) ≤ b := sub_le_self _ (mul_nonneg hτ0 (by linarith))
      refine ⟨b - τ * (b - m), ⟨by linarith, htb⟩, γ₀ / τ,
        ⟨by positivity, (div_le_one h0).2 (by linarith [div_nonneg hα hν'.le])⟩, ?_⟩
      have e1 : q i (b - τ * (b - m)) = q i a + (1 - τ * (1 - ν)) • (q i b - q i a) := by
        rw [h.apply_of_gap hg ⟨by linarith, htb⟩, show (b - τ * (b - m) - a) / (b - a) =
          1 - τ * (1 - ν) by rw [hν]; field_simp; ring]
      have e2 : q' i (b - τ * (b - m)) = q' i m + (1 - τ) • (q i b - q' i m) := by
        rw [h'.apply_of_gap hg₂ ⟨htm, htb⟩, show (b - τ * (b - m) - m) / (b - m) = 1 - τ by
          field_simp [(sub_pos.2 hmb).ne']; ring, heq i b hg.2.1]
      have hk : γ₀ / τ * τ = γ₀ := div_mul_cancel₀ _ h0.ne'
      have ha' : τ * (1 - ν) = γ₀ * (1 - ν) + α := by
        rw [hτ, add_mul, div_mul_cancel₀ _ hν'.ne']
      rw [e1, e2, hXe, show β = 1 - α - γ₀ by linarith]
      ext l
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (q i b l - q' i m l - (1 - ν) * (q i b l - q i a l)) * hk +
        (q i b l - q i a l) * ha'

/-- Mixture points of two gaps that are not translates agree only at common ends. -/
theorem eq_ends_of_mix (hB : ∀ i, IsBreakSet (B i) γ) (heq : ∀ i, ∀ x ∈ B i, q' i x = q i x)
    (hmix : MixInjective B q q') {i j : Fin n} {a b c d t s u v : ℝ} (hg : IsGap (B i) a b)
    (hg' : IsGap (B j) c d) (hne : ¬(i = j ∧ ∃ k : ℤ, c = a + k * (2 * Real.pi)))
    (ht : t ∈ Set.Icc a b) (hs : s ∈ Set.Icc c d) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (he : q i t + u • (q' i t - q i t) = q j s + v • (q' j s - q j s)) :
    (t = a ∨ t = b) ∧ (s = c ∨ s = d) := by
  classical
  -- a translate of a point lies in the same gap as the point
  have hclass : ∀ {l : Fin n} {x₀ y₀ a' b' x : ℝ}, IsGap (B l) x₀ y₀ → IsGap (B l) a' b' →
      x ∈ Set.Ico x₀ y₀ → ((∃ k : ℤ, x + k * (2 * Real.pi) ∈ Set.Ico a' b') ↔
        ∃ k : ℤ, x₀ + k * (2 * Real.pi) = a') := by
    intro l x₀ y₀ a' b' x h₁ h₂ hx
    constructor
    · rintro ⟨k, hk⟩
      rcases (h₁.shift (hB l) k).eq_or_eq h₂ (s := x + k * (2 * Real.pi))
        ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨hk.1, hk.2.le⟩ with h | ⟨h, -⟩ | ⟨-, h⟩
      · exact ⟨k, h.1⟩
      · linarith [hx.2]
      · linarith [hk.2]
    · rintro ⟨k, hk⟩
      obtain rfl := hk
      have hb' := h₂.eq_of_left (h₁.shift (hB l) k)
      exact ⟨k, by linarith [hx.1], by linarith [hx.2]⟩
  set θ : Fin n → ℝ → ℝ := fun l x =>
    if l = i ∧ ∃ k : ℤ, x + k * (2 * Real.pi) ∈ Set.Ico a b then u
    else if l = j ∧ ∃ k : ℤ, x + k * (2 * Real.pi) ∈ Set.Ico c d then v else 0 with hθ
  have hper : ∀ x a' b', (∃ k : ℤ, x + 2 * Real.pi + k * (2 * Real.pi) ∈ Set.Ico a' b') ↔
      ∃ k : ℤ, x + k * (2 * Real.pi) ∈ Set.Ico (a' : ℝ) b' := fun x a' b' =>
    ⟨fun ⟨k, hk⟩ => ⟨k + 1, by push_cast; convert hk using 1; ring⟩,
      fun ⟨k, hk⟩ => ⟨k - 1, by push_cast; convert hk using 1; ring⟩⟩
  have hw : IsWeight B θ := by
    refine ⟨fun l x => ?_, fun l x => ?_, fun l x₀ y₀ h₁ x hx => ?_⟩
    · simp only [hθ]
      split_ifs
      exacts [hu, hv, ⟨le_rfl, zero_le_one⟩]
    · simp only [hθ, hper]
    · have hx₀ : x₀ ∈ Set.Ico x₀ y₀ := ⟨le_rfl, h₁.2.2.1⟩
      have k1 : (l = i ∧ ∃ k : ℤ, x + k * (2 * Real.pi) ∈ Set.Ico a b) ↔
          (l = i ∧ ∃ k : ℤ, x₀ + k * (2 * Real.pi) ∈ Set.Ico a b) :=
        and_congr_right fun hl => by
          subst hl
          rw [hclass h₁ hg hx, hclass h₁ hg hx₀]
      have k2 : (l = j ∧ ∃ k : ℤ, x + k * (2 * Real.pi) ∈ Set.Ico c d) ↔
          (l = j ∧ ∃ k : ℤ, x₀ + k * (2 * Real.pi) ∈ Set.Ico c d) :=
        and_congr_right fun hl => by
          subst hl
          rw [hclass h₁ hg' hx, hclass h₁ hg' hx₀]
      simp only [hθ, k1, k2]
  have h1 : mixPath q q' θ i t = q i t + u • (q' i t - q i t) := by
    rcases ht.2.eq_or_lt with rfl | htb
    · simp [mixPath, heq i _ hg.2.1]
    · simp only [mixPath, hθ]
      rw [if_pos ⟨trivial, 0, by simpa using And.intro ht.1 htb⟩]
  have h2 : mixPath q q' θ j s = q j s + v • (q' j s - q j s) := by
    rcases hs.2.eq_or_lt with rfl | hsd
    · simp [mixPath, heq j _ hg'.2.1]
    · simp only [mixPath, hθ]
      rw [if_neg, if_pos ⟨trivial, 0, by simpa using And.intro hs.1 hsd⟩]
      rintro ⟨hji, hk⟩
      subst hji
      obtain ⟨k, hk⟩ := (hclass hg' hg ⟨hs.1, hsd⟩).1 hk
      exact hne ⟨rfl, -k, by push_cast; linarith⟩
  obtain ⟨hij, k, hk⟩ := hmix θ hw i j t s (h1.trans (he.trans h2.symm))
  subst hij
  have htab : t = a ∨ t = b := by
    rcases (hg'.shift (hB i) k).eq_or_eq hg (s := t) ⟨by linarith [hs.1], by linarith [hs.2]⟩ ht with
      h | ⟨-, h⟩ | ⟨-, h⟩
    · exact absurd ⟨rfl, -k, by push_cast; linarith [h.1]⟩ hne
    · exact Or.inl h
    · exact Or.inr h
  refine ⟨htab, ?_⟩
  have hsB : s ∈ B i := by
    have := (hB i).add_int_mul_mem (show t ∈ B i by rcases htab with rfl | rfl; exacts [hg.1, hg.2.1]) (-k)
    rwa [show t + ((-k : ℤ) : ℝ) * (2 * Real.pi) = s by push_cast; linarith] at this
  rcases hs.1.eq_or_lt with h | h
  · exact Or.inl h.symm
  rcases hs.2.eq_or_lt with h' | h'
  · exact Or.inr h'
  exact (hg'.notMem hsB h h').elim

/-- **A bend of a filled polygon is filled**, if all mixtures are injective and the new clockwise
edges turn less than the clearness of the old ones. -/
theorem IsFilledPath.bend (h : IsFilledPath B γ μ C q) {S : Set (ℂ × ℂ)} (hδ : 0 < δ)
    (hS : IsFilling (pathEdges B q) S)
    (hclear : ∀ i a b, IsGap (B i) a b → cross2 (q i a) (q i b) < 0 →
      RightClear δ S (q i a) (q i b))
    (h' : IsTransPath B' γ' μ' C' q') (hb : IsBend B B' δ q q') (hmix : MixInjective B q q') :
    IsFilledPath B' γ' μ' C' q' := by
  classical
  have hB := h.trans.breaks
  have hB' := h'.breaks
  choose! m hm1 hm2 hm3 using hb.bend
  have hper : ∀ i (k : ℤ) x, q i (x + k * (2 * Real.pi)) = q i x := fun i k x =>
    (h.trans.periodic i).int_mul k x
  have hper' : ∀ i (k : ℤ) x, q' i (x + k * (2 * Real.pi)) = q' i x := fun i k x =>
    (h'.periodic i).int_mul k x
  have hbadk : ∀ i a b (k : ℤ), cross2 (q i a) (q i b) < 0 →
      cross2 (q i (a + k * (2 * Real.pi))) (q i (b + k * (2 * Real.pi))) < 0 := fun i a b k hc => by
    rwa [hper, hper]
  have hmk : ∀ i a b (k : ℤ), IsGap (B i) a b → cross2 (q i a) (q i b) < 0 →
      m i (a + k * (2 * Real.pi)) (b + k * (2 * Real.pi)) = m i a b + k * (2 * Real.pi) :=
    fun i a b k hg hc => (hm1 i _ _ (hg.shift (hB i) k) (hbadk i a b k hc)).eq_of_left
      ((hm1 i a b hg hc).shift (hB' i) k)
  -- translates have the same triangle
  have htrans : ∀ i a b c d (k : ℤ), IsGap (B i) a b → IsGap (B i) c d →
      c = a + k * (2 * Real.pi) → d = b + k * (2 * Real.pi) := fun i a b c d k hg hg' hc => by
    subst hc
    exact hg'.eq_of_left (hg.shift (hB i) k)
  have hK : {x : R3 × R3 × R3 | ∃ i a b, IsGap (B i) a b ∧ cross2 (q i a) (q i b) < 0 ∧
      x = (q i a, q i b, q' i (m i a b))}.Finite := by
    refine ((Set.finite_univ (α := Fin n)).biUnion fun i _ => ((hB i).finite_gaps).image
      fun p => (q i p.1, q i p.2, q' i (m i p.1 p.2))).subset ?_
    rintro x ⟨i, a, b, hg, hc, rfl⟩
    obtain ⟨k, hk, hk'⟩ := (hB i).exists_shift_mem hg
    exact Set.mem_biUnion (Set.mem_univ i)
      ⟨(a + k * (2 * Real.pi), b + k * (2 * Real.pi)), ⟨hk, hk'⟩,
        by simp only [hper, hmk i a b k hg hc, hper']⟩
  set K := hK.toFinset with hKdef
  have hmemK : ∀ x, x ∈ K ↔ ∃ i a b, IsGap (B i) a b ∧ cross2 (q i a) (q i b) < 0 ∧
      x = (q i a, q i b, q' i (m i a b)) := fun x => hK.mem_toFinset
  -- the points of the segments and triangles are mixture points
  have hseg : ∀ i a b, IsGap (B i) a b → ∀ X ∈ segment ℝ (q i a) (q i b),
      ∃ t ∈ Set.Icc a b, X = q i t := by
    intro i a b hg X hX
    obtain ⟨σ, h0, h1, rfl⟩ := mem_segment_iff.1 hX
    have hd := sub_pos.2 hg.2.2.1
    have hmem : a + σ * (b - a) ∈ Set.Icc a b := ⟨by nlinarith, by nlinarith⟩
    refine ⟨_, hmem, ?_⟩
    rw [h.trans.apply_of_gap hg hmem, add_sub_cancel_left, mul_div_assoc, div_self hd.ne', mul_one]
  have hbatch : IsBatch (pathEdges B q) S K := by
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · obtain ⟨i, a, b, hg, hc, rfl⟩ := (hmemK x).1 hx
      have hv := hm3 i a b hg hc
      obtain ⟨hra, hrb⟩ := h.rises i a b hg hc
      refine IsPush.of_rightClear hδ.le (hclear i a b hg hc) ⟨i, a, b, hg, rfl⟩ hv.area
        hv.lt_apex hv.apex_lt hra hrb ?_
      rintro X hX e ⟨j, c, d, hg', rfl⟩ hne hXe
      obtain ⟨t, ht, u, hu, hXt⟩ := exists_mix_of_mem_triangle h.trans h' hb.eq hg
        (hm1 i a b hg hc) (hm2 i a b hg hc) hX
      obtain ⟨s, hs, hXs⟩ := hseg j c d hg' X hXe
      obtain ⟨h1, h2⟩ := eq_ends_of_mix hB hb.eq hmix hg hg' (fun ⟨hij, k, hk⟩ => hne <| by
          subst hij
          rw [htrans i a b c d k hg hg' hk, hk, hper, hper])
        ht hs hu (v := 0) ⟨le_rfl, zero_le_one⟩ (by rw [zero_smul, add_zero, ← hXt, hXs])
      refine ⟨?_, ?_⟩
      · rcases h1 with rfl | rfl
        · exact Or.inl (by simp [hXt, hb.eq i _ hg.1])
        · exact Or.inr (by simp [hXt, hb.eq i _ hg.2.1])
      · exact h2.imp (fun e => by rw [hXs, e]) fun e => by rw [hXs, e]
    · obtain ⟨i, a, b, hg, hc, rfl⟩ := (hmemK x).1 hx
      obtain ⟨j, c, d, hg', hc', rfl⟩ := (hmemK y).1 hy
      have hnot : ¬(i = j ∧ ∃ k : ℤ, c = a + k * (2 * Real.pi)) := fun ⟨hij, k, hk⟩ => hxy <| by
        subst hij
        rw [htrans i a b c d k hg hg' hk, hk, hmk i a b k hg hc, hper, hper, hper']
      refine ⟨fun e => hnot ?_, fun e => hnot ?_, fun X hX hX' => ?_⟩
      · obtain ⟨hij, k, hk⟩ := h.inj i j a c e
        exact ⟨hij, -k, by push_cast; linarith⟩
      · obtain ⟨hij, k, hk⟩ := h.inj i j b d e
        subst hij
        refine ⟨rfl, -k, hg'.eq_of_right ?_⟩
        rw [show d = b + ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; linarith]
        exact hg.shift (hB i) (-k)
      · obtain ⟨t, ht, u, hu, hXt⟩ := exists_mix_of_mem_triangle h.trans h' hb.eq hg
          (hm1 i a b hg hc) (hm2 i a b hg hc) hX
        obtain ⟨s, hs, v, hv, hXs⟩ := exists_mix_of_mem_triangle h.trans h' hb.eq hg'
          (hm1 j c d hg' hc') (hm2 j c d hg' hc') hX'
        obtain ⟨h1, h2⟩ := eq_ends_of_mix hB hb.eq hmix hg hg' hnot ht hs hu hv
          (hXt.symm.trans hXs)
        refine ⟨?_, ?_⟩
        · rcases h1 with rfl | rfl
          · exact Or.inl (by simp [hXt, hb.eq i _ hg.1])
          · exact Or.inr (by simp [hXt, hb.eq i _ hg.2.1])
        · rcases h2 with rfl | rfl
          · exact Or.inl (by simp [hXs, hb.eq j _ hg'.1])
          · exact Or.inr (by simp [hXs, hb.eq j _ hg'.2.1])
  obtain ⟨S', hS', hsurf⟩ := hbatch.exists_filling hS
  have hev : ∀ᶠ δ' in 𝓝[>] (0 : ℝ), ∀ x ∈ K,
      (cross2 x.1 x.2.2 < 0 → RightClear δ' S' x.1 x.2.2) ∧
        (cross2 x.2.2 x.2.1 < 0 → RightClear δ' S' x.2.2 x.2.1) := by
    refine (eventually_all_finset K).2 fun x hx => ?_
    obtain ⟨i, a, b, hg, hc, rfl⟩ := (hmemK x).1 hx
    have hv := hm3 i a b hg hc
    have hcl := hclear i a b hg hc
    refine (eventually_imp_distrib_left.2 fun hneg => ?_).and
      (eventually_imp_distrib_left.2 fun hneg => ?_)
    · exact hbatch.exists_rightClear_left hS hsurf hx hδ hcl (hv.turn_left hneg)
    · exact hbatch.exists_rightClear_right hS hsurf hx hδ hcl (hv.turn_right hneg)
  obtain ⟨δ', hδ', hδ'0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hinj' := hmix.injective
  -- the kind of a new edge
  have hnew : ∀ i x y, IsGap (B' i) x y → ∃ a b, IsGap (B i) a b ∧ a ≤ x ∧ y ≤ b ∧
      ((¬cross2 (q i a) (q i b) < 0 ∧ q' i x = q i x ∧ q' i y = q i y) ∨
        (cross2 (q i a) (q i b) < 0 ∧ (q i a, q i b, q' i (m i a b)) ∈ K ∧
          ((x = a ∧ y = m i a b) ∨ (x = m i a b ∧ y = b)))) := by
    intro i x y hxy
    obtain ⟨a, b, hg, hax, hyb, hcase⟩ := hb.gap_cases hB hxy
    refine ⟨a, b, hg, hax, hyb, hcase.imp_right ?_⟩
    rintro ⟨hc, m', hm', -, -, hxy'⟩
    obtain rfl := hm'.eq_of_left (hm1 i a b hg hc)
    exact ⟨hc, (hmemK _).2 ⟨i, a, b, hg, hc, rfl⟩, hxy'⟩
  have hpart : ∀ e' ∈ pathEdges B' q', ∃ e ∈ batchEdges (pathEdges B q) K, ∃ s r : ℝ, 0 ≤ s ∧
      s < r ∧ r ≤ 1 ∧ e'.1 = e.1 + s • (e.2 - e.1) ∧ e'.2 = e.1 + r • (e.2 - e.1) := by
    rintro e ⟨i, x, y, hxy, rfl⟩
    obtain ⟨a, b, hg, hax, hyb, hcase⟩ := hnew i x y hxy
    have hd := sub_pos.2 hg.2.2.1
    have hlt := hxy.2.2.1
    rcases hcase with ⟨hc, ex, ey⟩ | ⟨hc, hk, hxy'⟩
    · refine ⟨(q i a, q i b), Or.inl ⟨⟨i, a, b, hg, rfl⟩, fun k hk e => hc ?_⟩,
        (x - a) / (b - a), (y - a) / (b - a), div_nonneg (by linarith) hd.le,
        div_lt_div_of_pos_right (by linarith) hd, (div_le_one hd).2 (by linarith), ?_, ?_⟩
      · obtain ⟨j, c, d, hg', hc', rfl⟩ := (hmemK k).1 hk
        simp only [Prod.mk.injEq] at e
        rwa [e.1, e.2]
      · rw [ex]
        exact h.trans.apply_of_gap hg ⟨hax, by linarith⟩
      · rw [ey]
        exact h.trans.apply_of_gap hg ⟨by linarith, hyb⟩
    · refine ⟨(q' i x, q' i y), Or.inr ⟨_, hk, ?_⟩, 0, 1, le_rfl, one_pos, le_rfl,
        by simp, by simp⟩
      rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (by simp [hb.eq i _ hg.1])
      · exact Or.inr (by simp [hb.eq i _ hg.2.1])
  have hfill : IsFilling (pathEdges B' q') S' := by
    refine hS'.subdivide (finite_pathEdges h') (Set.Subset.antisymm ?_ ?_) hpart
    · intro X hX
      obtain ⟨e', he', hXe⟩ := mem_carrier.1 hX
      obtain ⟨e, he, s, r, hs, hsr, hr, e1, e2⟩ := hpart e' he'
      refine mem_carrier.2 ⟨e, he, ?_⟩
      obtain ⟨σ, h0, h1, rfl⟩ := mem_segment_iff.1 hXe
      refine mem_segment_iff.2 ⟨s + σ * (r - s), by nlinarith, by nlinarith, ?_⟩
      rw [e1, e2]
      module
    · intro X hX
      obtain ⟨e, he, hXe⟩ := mem_carrier.1 hX
      rcases he with ⟨⟨i, a, b, hg, rfl⟩, hk⟩ | ⟨k, hk, hk'⟩
      · have hc : ¬cross2 (q i a) (q i b) < 0 := fun hc =>
          hk _ ((hmemK _).2 ⟨i, a, b, hg, hc, rfl⟩) rfl
        obtain ⟨t, ht, rfl⟩ := hseg i a b hg X hXe
        rw [carrier_pathEdges h']
        refine Set.mem_iUnion.2 ⟨i, t, ?_⟩
        rcases ht.2.eq_or_lt with rfl | htb
        · exact hb.eq i _ hg.2.1
        obtain ⟨x, y, hxy, hxt, hty⟩ := (hB' i).exists_gap t
        obtain ⟨a', b', hg', hax, hyb, hcase⟩ := hnew i x y hxy
        have hab : a' = a ∧ b' = b := by
          rcases hg'.eq_or_eq hg (s := t) ⟨by linarith, by linarith⟩ ht with h1 | ⟨h1, -⟩ | ⟨-, h1⟩
          · exact h1
          · linarith
          · linarith
        obtain ⟨rfl, rfl⟩ := hab
        rcases hcase with ⟨-, ex, ey⟩ | ⟨hc', -⟩
        · have h₀ := (h.trans.subdivide hB' hb.subset).1
          rw [h'.apply_of_gap hxy ⟨hxt, hty.le⟩, h₀.apply_of_gap hxy ⟨hxt, hty.le⟩, ex, ey]
        · exact absurd hc' hc
      · obtain ⟨i, a, b, hg, hc, rfl⟩ := (hmemK k).1 hk
        rcases hk' with rfl | rfl
        · exact mem_carrier.2 ⟨_, ⟨i, _, _, hm1 i a b hg hc, rfl⟩, by rwa [hb.eq i a hg.1]⟩
        · exact mem_carrier.2 ⟨_, ⟨i, _, _, hm2 i a b hg hc, rfl⟩, by rwa [hb.eq i b hg.2.1]⟩
  refine ⟨h', hinj', fun i x y hxy => hb.cross2_ne h.trans h.ne hxy,
    ⟨S', δ', hδ'0, hfill, fun i x y hxy hneg => ?_⟩, fun i x y hxy hneg => ?_⟩
  · obtain ⟨a, b, hg, hax, hyb, hcase⟩ := hnew i x y hxy
    rcases hcase with ⟨hc, ex, ey⟩ | ⟨hc, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exfalso
      rw [ex, ey, h.trans.cross2_of_gap hg ⟨hax, by linarith [hxy.2.2.1]⟩
        ⟨by linarith [hxy.2.2.1], hyb⟩] at hneg
      exact hc (neg_of_mul_neg_right hneg
        (div_nonneg (sub_nonneg.2 hxy.2.2.1.le) (sub_nonneg.2 hg.2.2.1.le)))
    · rw [hb.eq i _ hg.1] at hneg ⊢
      exact (hδ' _ hk).1 hneg
    · rw [hb.eq i _ hg.2.1] at hneg ⊢
      exact (hδ' _ hk).2 hneg
  -- the edges at the ends of a new clockwise edge rise
  obtain ⟨a, b, hg, hax, hyb, hcase⟩ := hnew i x y hxy
  have hlt := hxy.2.2.1
  rcases hcase with ⟨hc, ex, ey⟩ | ⟨hc, hk, hxy'⟩
  · exfalso
    rw [ex, ey, h.trans.cross2_of_gap hg ⟨hax, by linarith⟩ ⟨by linarith, hyb⟩] at hneg
    exact hc (neg_of_mul_neg_right hneg (div_nonneg (by linarith) (by linarith [hg.2.2.1])))
  obtain ⟨hra, hrb⟩ := h.rises i a b hg hc
  have key : ∀ w, (w = a ∨ w = b ∨ w = m i a b) → Rises (pathEdges B' q') (q' i w) := by
    rintro w hw e ⟨j, x', y', hxy₂, rfl⟩ hev
    obtain ⟨c, d, hg', hcx, hyd, hcase'⟩ := hnew j x' y' hxy₂
    have hlt' := hxy₂.2.2.1
    rcases hcase' with ⟨hc', ex, ey⟩ | ⟨hc', hk', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    swap
    · simpa [hb.eq j _ hg'.1] using (hm3 j x' d hg' hc').lt_apex
    swap
    · simpa [hb.eq j _ hg'.2.1] using (hm3 j c y' hg' hc').apex_lt
    -- the end of a kept edge at `w` is an end of the old edge
    obtain ⟨z, hzx, hz⟩ : ∃ z, (z = x' ∨ z = y') ∧ q' j z = q' i w := by
      rcases hev with hev | hev
      exacts [⟨x', Or.inl rfl, hev⟩, ⟨y', Or.inr rfl, hev⟩]
    obtain ⟨hji, k, hk₀⟩ := hinj' j i z w hz
    subst hji
    have hzI : z ∈ Set.Icc c d := by rcases hzx with rfl | rfl <;> constructor <;> linarith
    have hwB : w ∈ B j := by
      rcases hw with rfl | rfl | rfl
      · exact hg.1
      · exact hg.2.1
      · exfalso
        have ha' := (hm1 j a b hg hc).2.2.1
        have hb' := (hm2 j a b hg hc).2.2.1
        rcases (hg.shift (hB j) k).eq_or_eq hg' (s := z) ⟨by linarith, by linarith⟩ hzI with
          ⟨h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hc' (by rw [← h1, ← h2]; exact hbadk j a b k hc)
        · linarith
        · linarith
    have hzB : z ∈ B j := by
      have := (hB j).add_int_mul_mem hwB k
      rwa [show w + k * (2 * Real.pi) = z by linarith] at this
    have hrise : q j c 2 < q j d 2 := by
      have hwv : q' j w = q j a ∨ q' j w = q j b := by
        rcases hw with rfl | rfl | rfl
        · exact Or.inl (hb.eq j _ hg.1)
        · exact Or.inr (hb.eq j _ hg.2.1)
        · exact (hg.notMem hwB (hm1 j a b hg hc).2.2.1 (hm2 j a b hg hc).2.2.1).elim
      have hcd : q j c = q' j w ∨ q j d = q' j w := by
        rw [← hz, hb.eq j z hzB]
        rcases hzI.1.eq_or_lt with h1 | h1
        · exact Or.inl (by rw [h1])
        rcases hzI.2.eq_or_lt with h2 | h2
        · exact Or.inr (by rw [h2])
        exact (hg'.notMem hzB h1 h2).elim
      rcases hwv with hv | hv
      · exact hra _ ⟨j, c, d, hg', rfl⟩ (hcd.imp (·.trans hv) (·.trans hv))
      · exact hrb _ ⟨j, c, d, hg', rfl⟩ (hcd.imp (·.trans hv) (·.trans hv))
    simp only [ex, ey, h.trans.apply_of_gap' hg' (⟨hcx, by linarith⟩ : x' ∈ Set.Icc c d),
      h.trans.apply_of_gap' hg' (⟨by linarith, hyd⟩ : y' ∈ Set.Icc c d)]
    have hd' := sub_pos.2 hg'.2.2.1
    have h1 := mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_right (show x' - c < y' - c by linarith) hd') (sub_pos.2 hrise)
    linarith
  rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨key _ (Or.inl rfl), key _ (Or.inr (Or.inr rfl))⟩
  · exact ⟨key _ (Or.inr (Or.inr rfl)), key _ (Or.inr (Or.inl rfl))⟩

end Knot.Filling
