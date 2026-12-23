/-
Margins around the tangencies of a ball, and levels valid when its one bad pair is split.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.SameValue
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Separation
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Shifts
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Levels.Generic

/-!
# Margins and a split pair

Levels with a margin lie farther than the margin from all tangency heights and separate different
heights by it. If the only tangencies of opposite signs at one height are on the level `c`, such
levels with `c` are valid for every ball whose tangencies are within the margin of these, those
above `c` and below it by a nonzero amount according to their signs. Markings of one path with
valid levels at a time correspond near it.

## Main definitions and results

* `HandleCalculus.Gamma4.IsMargin`, `HandleCalculus.Gamma4.exists_margin`
* `HandleCalculus.Gamma4.IsMargin.isValid_of_shifted`
* `HandleCalculus.Gamma4.IsMargin.exists_isValid_of_separated_pair`
* `HandleCalculus.Gamma4.exists_sameValue_of_isValid`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

/-- The levels keep farther than `η` from all tangency heights and separate different heights
by it. -/
structure IsMargin (G : Finset ℝ) (η : ℝ) (B : Set (ℂ × ℝ)) : Prop where
  pos : 0 < η
  gap : ∀ a ∈ G, ∀ i τ, IsTangency B i τ → η < |a - i.2|
  sep : ∀ i τ j υ, IsTangency B i τ → IsTangency B j υ → i.2 < j.2 →
    ∃ a ∈ G, i.2 + η ≤ a ∧ a ≤ j.2 - η

/-- Levels with a margin exist, with any smaller margin as well. -/
theorem exists_margin {B : Set (ℂ × ℝ)} (hfin : {x | ∃ τ, IsTangency B x τ}.Finite) :
    ∃ (G : Finset ℝ) (η₀ : ℝ), 0 < η₀ ∧ ∀ η, 0 < η → η ≤ η₀ → IsMargin G η B := by
  obtain ⟨G, hreg, hsep, -⟩ := exists_separating_levels hfin
  have h : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ a ∈ G, ∀ i ∈ {x | ∃ τ, IsTangency B x τ}, η < |a - i.2| :=
    G.eventually_all.2 fun a ha => hfin.eventually_all.2 fun i ⟨τ, hi⟩ =>
      nhdsWithin_le_nhds (eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 (hreg a ha i τ hi).symm)))
  obtain ⟨η₀, hη₀, hpos⟩ := (h.and self_mem_nhdsWithin).exists
  refine ⟨G, η₀, hpos, fun η hη hle => ⟨hη, fun a ha i τ hi => hle.trans_lt (hη₀ a ha i ⟨τ, hi⟩),
    fun i τ j υ hi hj hij => ?_⟩⟩
  obtain ⟨a, ha, h1, h2⟩ := hsep i τ j υ hi hj hij
  have e1 := hle.trans_lt (hη₀ a ha i ⟨τ, hi⟩)
  have e2 := hle.trans_lt (hη₀ a ha j ⟨υ, hj⟩)
  rw [abs_of_pos (sub_pos.2 h1)] at e1
  rw [abs_of_neg (sub_neg.2 h2)] at e2
  exact ⟨a, ha, by linarith, by linarith⟩

namespace IsMargin

variable {G : Finset ℝ} {η : ℝ} {B : Set (ℂ × ℝ)}

/-- Different heights are two margins apart. -/
theorem two_mul_le (h : IsMargin G η B) {i j : ℂ × ℝ} {τ υ : ℝ} (hi : IsTangency B i τ)
    (hj : IsTangency B j υ) (hij : i.2 ≠ j.2) : 2 * η ≤ |i.2 - j.2| := by
  rcases lt_or_gt_of_ne hij with h' | h'
  · obtain ⟨a, -, h1, h2⟩ := h.sep i τ j υ hi hj h'
    rw [abs_of_neg (sub_neg.2 h')]
    linarith
  · obtain ⟨a, -, h1, h2⟩ := h.sep j υ i τ hj hi h'
    rw [abs_of_pos (sub_pos.2 h')]
    linarith

/-- **Levels valid when the pair on `c` is split.** -/
theorem isValid_of_shifted (h : IsMargin G η B) {c : ℝ}
    (hsame : ∀ i τ j υ, IsTangency B i τ → IsTangency B j υ → i.2 = j.2 → τ * υ < 0 → i.2 = c)
    {A : Finset ℝ} (hG : G ⊆ A) (hc : c ∈ A) {B' : Set (ℂ × ℝ)} {w : ℝ} (hw : w ≠ 0)
    (hA : ∀ a ∈ A, (a = c ∨ |w| < |a - c|) ∧
      ∀ i τ, IsTangency B i τ → i.2 ≠ c → η ≤ |a - i.2|)
    (hnear : ∀ z τ, IsTangency B' z τ → ∃ i τi, IsTangency B i τi ∧ 0 < τi * τ ∧
      |z.2 - i.2| < η ∧ (i.2 = c → (0 < τ → z.2 = c + w) ∧ (τ < 0 → z.2 = c - w))) :
    IsValid A B' := by
  have hτ0 : ∀ {z : ℂ × ℝ} {τ : ℝ}, IsTangency B' z τ → τ ≠ 0 := fun {z τ} hz => by
    obtain ⟨i, τi, -, hs, -⟩ := hnear z τ hz
    exact right_ne_zero_of_mul hs.ne'
  refine isValid_of_split (η := η) (B := B) (fun i τi hi j τj hj hle _ => ?_) ?_
    (fun i τi hi j τj hj hij => ?_) (fun z τ hz => ?_) ?_
  · obtain ⟨a, ha, h1, h2⟩ := h.sep i τi j τj hi hj (by linarith [h.pos])
    exact ⟨a, hG ha, h1, h2⟩
  · intro a ha z τ hz hza
    obtain ⟨i, τi, hi, -, hzi, hzc⟩ := hnear z τ hz
    obtain ⟨hac, haη⟩ := hA a ha
    by_cases hic : i.2 = c
    · have hz' : z.2 = c + w ∨ z.2 = c - w :=
        (hτ0 hz).lt_or_gt.elim (fun hn => .inr ((hzc hic).2 hn)) fun hp => .inl ((hzc hic).1 hp)
      rcases hac with rfl | hlt
      · rcases hz' with e | e <;> exact hw (by linarith)
      · rcases hz' with e | e <;> rw [← hza, e] at hlt <;> simp at hlt
    · have := haη i τi hi hic
      rw [← hza] at this
      exact this.not_gt hzi
  · obtain ⟨a, -, h1, h2⟩ := h.sep i τi j τj hi hj hij
    linarith
  · obtain ⟨i, τi, hi, hs, hzi, -⟩ := hnear z τ hz
    exact ⟨i, τi, hi, hs, hzi⟩
  · intro z τ z' τ' i τi j τj hz hz' hi hj hiτ hjτ hneg hzi hzj hij
    have hij' : τi * τj < 0 := by nlinarith [_root_.mul_pos hiτ hjτ]
    have hic := hsame i τi j τj hi hj hij hij'
    obtain ⟨k, τk, hk, hkτ, hzk, hkc⟩ := hnear z τ hz
    obtain ⟨l, τl, hl, hlτ, hzl, hlc⟩ := hnear z' τ' hz'
    have hkc' : k.2 = c := by
      by_contra hne
      have := h.two_mul_le hk hi (hic.symm ▸ hne)
      have := abs_sub_le k.2 z.2 i.2
      rw [abs_sub_comm k.2 z.2] at this
      linarith
    have hlc' : l.2 = c := by
      by_contra hne
      have := h.two_mul_le hl hj ((hij.symm.trans hic).symm ▸ hne)
      have := abs_sub_le l.2 z'.2 j.2
      rw [abs_sub_comm l.2 z'.2] at this
      linarith
    refine ⟨c, hc, ?_⟩
    rcases (hτ0 hz).lt_or_gt with hn | hp
    · have hp' : 0 < τ' := pos_of_mul_neg_right (by linarith [hneg]) hn.le
      rw [(hkc hkc').2 hn, (hlc hlc').1 hp', mem_uIcc]
      rcases le_total w 0 with hw' | hw'
      · exact .inr ⟨by linarith, by linarith⟩
      · exact .inl ⟨by linarith, by linarith⟩
    · have hn' : τ' < 0 := neg_of_mul_neg_right hneg hp.le
      rw [(hkc hkc').1 hp, (hlc hlc').2 hn', mem_uIcc]
      rcases le_total w 0 with hw' | hw'
      · exact .inl ⟨by linarith, by linarith⟩
      · exact .inr ⟨by linarith, by linarith⟩

/-- If the pair on `c` is in different components of the section, levels without `c` are
valid. -/
theorem exists_isValid_of_separated_pair (h : IsMargin G η B) (hB : IsCompact (frontier B))
    {c : ℝ} {x y : ℂ × ℝ} (hx : x ∈ frontier B) (hxc : x.2 = c) (hy : y ∈ frontier B)
    (hyc : y.2 = c)
    (hpair : ∀ i τ j υ, IsTangency B i τ → IsTangency B j υ → i.2 = j.2 → τ * υ < 0 →
      i = x ∧ j = y ∨ i = y ∧ j = x)
    (hmid : ∀ i τ, IsTangency B i τ → i.2 ≠ c → 2 * η ≤ |i.2 - c|)
    (hne : y ∉ connectedComponentIn (frontier B ∩ Prod.snd ⁻¹' {c}) x) :
    ∃ A, IsValid A B := by
  classical
  have hne' : x ∉ connectedComponentIn (frontier B ∩ Prod.snd ⁻¹' {c}) y := fun hm => hne (by
    rw [← connectedComponentIn_eq hm]
    exact mem_connectedComponentIn ⟨hy, hyc⟩)
  obtain ⟨e, ⟨he1, he2, heη⟩, (he : 0 < e)⟩ :=
    ((((eventually_notMem_band_component hB hx hxc hne).and
    ((eventually_notMem_band_component hB hy hyc hne').and
      (nhdsWithin_le_nhds (eventually_lt_nhds h.pos))))).and self_mem_nhdsWithin).exists
  refine ⟨G ∪ {c - e, c + e}, isValid_of_separated_or (fun a ha z τ hz hza => ?_)
    fun z τ z' τ' hz hz' hneg => ?_⟩
  · rcases Finset.mem_union.1 ha with ha | ha
    · have := h.gap a ha z τ hz
      rw [hza, sub_self, abs_zero] at this
      linarith [h.pos]
    · by_cases hzc : z.2 = c
      · rw [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ha | ha <;> linarith [hzc, hza, ha]
      · have := hmid z τ hz hzc
        rw [hza] at this
        rw [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> simp [abs_of_pos he] at this <;> linarith
  · rcases lt_trichotomy z.2 z'.2 with hlt | heq | hgt
    · obtain ⟨a, ha, h1, h2⟩ := h.sep z τ z' τ' hz hz' hlt
      exact .inl ⟨a, Finset.mem_union_left _ ha,
        mem_uIcc_of_le (by linarith [h.pos]) (by linarith [h.pos])⟩
    · refine .inr ?_
      have hlo : c - e ∈ G ∪ {c - e, c + e} := by simp
      have hhi : c + e ∈ G ∪ {c - e, c + e} := by simp
      rcases hpair z τ z' τ' hz hz' heq hneg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [notMem_sheet_of_band hlo hhi he hxc he1, notMem_sheet_of_band hlo hhi he hyc he2]
    · obtain ⟨a, ha, h1, h2⟩ := h.sep z' τ' z τ hz' hz hgt
      exact .inl ⟨a, Finset.mem_union_left _ ha,
        mem_uIcc_of_ge (by linarith [h.pos]) (by linarith [h.pos])⟩

/-- A margin serves a ball with some of the tangencies only. -/
theorem mono (h : IsMargin G η B) {B' : Set (ℂ × ℝ)}
    (hsub : ∀ z τ, IsTangency B' z τ → ∃ τ', IsTangency B z τ') : IsMargin G η B' :=
  ⟨h.pos, fun a ha i τ hi => let ⟨τ', hτ'⟩ := hsub i τ hi; h.gap a ha i τ' hτ',
    fun i τ j υ hi hj hij =>
      let ⟨τ', hτ'⟩ := hsub i τ hi
      let ⟨υ', hυ'⟩ := hsub j υ hj
      h.sep i τ' j υ' hτ' hυ' hij⟩

/-- A margin serves the images under diffeomorphisms keeping the heights. -/
theorem image (h : IsMargin G η B) {L : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hL : ∀ p, (L p).2 = p.2) :
    IsMargin G η (L '' B) := by
  have key : ∀ {z τ}, IsTangency (L '' B) z τ → IsTangency B (L.symm z) τ :=
    isTangency_of_image_of_height hL
  refine ⟨h.pos, fun a ha i τ hi => ?_, fun i τ j υ hi hj hij => ?_⟩
  · rw [← symm_snd_of_height hL i]
    exact h.gap a ha _ τ (key hi)
  · have := h.sep _ τ _ υ (key hi) (key hj)
    rw [symm_snd_of_height hL i, symm_snd_of_height hL j] at this
    exact this hij

end IsMargin

/-- Markings of a path near a time with valid levels correspond. -/
theorem exists_sameValue_of_isValid {Ω : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hΩ : IsDiffeoPath Ω)
    (hpos : ∀ t, IsPositive (Ω t)) {t₀ : ℝ} {A : Finset ℝ} (h : IsValid A (Ω t₀ '' unitBall)) :
    ∃ ε > 0, ∀ u u', |u - t₀| < ε → |u' - t₀| < ε → SameValue (Ω u) (Ω u') := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_isValid hΩ h)
  refine ⟨ε, hε, fun u u' hu hu' => ?_⟩
  have := SameValue.of_path (P := fun s => Ω (u + s * (u' - u))) (A := A)
    (hΩ.reparam (contDiff_const.add (contDiff_id.mul contDiff_const))) (fun s => hpos _)
    fun s hs => hball <| by
      have h := (convex_ball t₀ ε).add_smul_sub_mem (show u ∈ ball t₀ ε from hu)
        (show u' ∈ ball t₀ ε from hu') hs
      rwa [smul_eq_mul, mem_ball] at h
  simpa using this

end HandleCalculus.Gamma4

end
