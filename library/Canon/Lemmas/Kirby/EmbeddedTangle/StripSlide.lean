/-
Slides of strands over closed strands of diagrams.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.StripPair
import Canon.Lemmas.Kirby.EmbeddedTangle.StripParallel
import Canon.Lemmas.Kirby.EmbeddedTangle.Turns

/-!
# Slides of diagrams

The closure of a line of a strip is a closed component, and the closed strip beside it leads to a
parallel of it.  So a strand on the right of the closure slides over it.

## Main results

* `Kirby.CubeTangle.related_slide_of_strip`: the diagrams before and after the slide.
-/

open CategoryTheory Set Function
open TangleB hiding strands

noncomputable section

namespace Kirby.CubeTangle

open KirbyDiagram

variable {l l' : ℕ} {A A' N X Y P : Finset ℝ} {D : ∀ n, KirbyDiagram (l + n + 0) (l' + n + 0)}
  {q : ℝ × ℝ → ℝ × ℝ × ℝ} {η r n u : ℝ} {S : Set (ℝ × ℝ × ℝ)} {𝒟 : Set (Set (ℝ × ℝ × ℝ))}
  {T : MarkedStrand l 0 l' 0} {p : ℝ × ℝ × ℝ}

/-- The ends of the turns lie on the vertical lines that they join. -/
theorem mem_Icc_of_mem_turns {p : ℝ × ℝ} (hp : p ∈ turns) :
    p.1 ∈ Icc (-1) 1 ∧ |p.2| ≤ 2 ∧ (|p.2| = 2 → p.1 = -1 ∨ p.1 = 1) := by
  obtain ⟨t, ht, h⟩ := hp
  have h1 := bend_abscissa_mem (C := 0) (p := (-1, t)) (by norm_num)
  have h2 := smoothHump_le_bendMap_snd id (C := 0) (p := (-1, t)) (by norm_num)
  have h3 := bendMap_snd_le id (C := 0) (p := (-1, t)) (by norm_num)
  have h4 := Curve.smoothHump_nonneg ht.1 ht.2
  have h5 : (bendMap id 0 (-1, t)).2 = 0 → (bendMap id 0 (-1, t)).1 = -1 ∨
      (bendMap id 0 (-1, t)).1 = 1 := fun h => by
    obtain rfl | h6 := ht.1.eq_or_lt
    · exact Or.inl (by rw [bendMap_of_le _ _ (by norm_num)]; rfl)
    obtain rfl | h7 := ht.2.eq_or_lt
    · exact Or.inr (by rw [bendMap_of_ge _ _ (by norm_num)]; norm_num)
    exact absurd (h2.trans_eq h) (Curve.smoothHump_pos h6 h7).not_ge
  have h6 : (bendMap id 0 (-1, t)).1 ∈ Icc (-1) 1 := ⟨h1.1, h1.2.trans_eq (by norm_num)⟩
  simp only at h3 h2
  rcases h with rfl | rfl
  · refine ⟨by simpa using h6, ?_, fun h => ?_⟩
    · rw [abs_le]
      constructor <;> simp only [Prod.snd_sub] <;> linarith
    · rw [Prod.snd_sub, abs_of_nonpos (by simp only; linarith)] at h
      simpa using h5 (by simp only at h; linarith)
  · refine ⟨⟨by simp only [Prod.fst_sub]; linarith [h6.2], by
      simp only [Prod.fst_sub]; linarith [h6.1]⟩, ?_, fun h => ?_⟩
    · rw [abs_le]
      constructor <;> simp only [Prod.snd_sub] <;> linarith
    · rw [Prod.snd_sub, abs_of_nonneg (by simp only; linarith)] at h
      refine (h5 (by simp only at h; linarith)).symm.imp (fun e => ?_) fun e => ?_ <;>
        simp [e]

/-- The part of the cube on the right of a strip. -/
def returnWindow : Set (ℝ × ℝ × ℝ) :=
  {p | 1 / 2 < p.1 ∧ p.2.2 ∈ Ioo (1 / 2 : ℝ) (3 / 4)}

/-- On the right of a strip there are only the strands that stand there. -/
theorem IsStripOf.notMem_returnWindow (h : IsStripOf D A ∅ A' ∅ q η S 𝒟)
    (hp : p ∈ outerStrands A A' N ∪ stripPart '' S) : p ∉ returnWindow := by
  intro hp'
  obtain ⟨-, ⟨h1, -⟩ | ⟨h1, -⟩⟩ | ⟨s, hs, rfl⟩ := hp
  · linarith [h1.2, hp'.2.1]
  · linarith [h1.1, hp'.2.2]
  · obtain ⟨_, _, K, rfl, -⟩ := h.exists_eq
    have h1 := hp'.1
    simp only [stripPart] at h1
    linarith [(K.fst_mem_Ioo hs).2]

/-- On the right of a strip the closed lines are vertical. -/
theorem eq_of_mem_closedLine (hq : IsFlatStrip q (3 / 8) η) (hu : |u - 3 / 8| < η)
    (hp : p ∈ closedLine q u) (hp' : p ∈ returnWindow) : p.1 = 1 - u / 2 ∧ p.2.1 = 0 := by
  obtain ⟨x, y, z⟩ := p
  obtain ⟨h1, h2⟩ := hp'
  obtain ⟨hu', hs⟩ := mem_Ioo_of_abs_lt hq hu
  obtain ⟨p, hp, e⟩ | ⟨h5, h6, -⟩ | h5 | h5 := mem_closedLine.1 hp
  · have := (hq.mem p (hs hp)).1.2
    rw [e] at this
    simp only at this h1
    linarith
  · exact ⟨h5, h6⟩
  · have := snd_snd_nonneg_of_mem_bentLine (by linarith [hu'.2]) h5
    simp only at this
    linarith [h2.2]
  · have := snd_snd_nonneg_of_mem_bentLine (by linarith [hu'.2]) h5
    simp only at this
    linarith [h2.1]

/-- The closure of a strand beside another strand, by a nested minimum and a nested maximum. -/
theorem related_closure (h₁ : l + (1 + 1) + 1 = l + 1 + 0 + 2)
    (h₂ : l' + 1 + 0 + 2 = l' + (1 + 1) + 1) :
    Related ((((KirbyDiagram.id l).tensor (nestedCup 1)).tensor (KirbyDiagram.id 1)).comp
      (((strands h₁).comp ((T.realize 1).tensor (KirbyDiagram.id 2))).comp ((strands h₂).comp
        (((KirbyDiagram.id l').tensor (nestedCap 1)).tensor (KirbyDiagram.id 1)))))
      (T.closure.tensor (KirbyDiagram.id 1)) := by
  have e₁ : Related ((strands h₁).comp ((T.realize 1).tensor (.id 2)))
      (((T.realize 1).tensor (.id 1)).tensor (.id 1)) :=
    ((Related.refl _).comp ((Related.refl _).tensor (related_tensor_id 1 1).symm)).trans
      ((related_tensor_assoc (T.realize 1) (.id 1) (.id 1)).symm.trans (related_comp_id _))
  have e₂ : Related ((strands h₂).comp
      (((KirbyDiagram.id l').tensor (nestedCap 1)).tensor (KirbyDiagram.id 1)))
      (((KirbyDiagram.id l').tensor cap).tensor (.id 1)) :=
    (related_id_comp _).trans (((Related.refl _).tensor related_nestedCap_one).tensor (.refl _))
  have key : ∀ {a b c : ℕ} (f : KirbyDiagram a b) (g : KirbyDiagram b c),
      Related ((f.tensor (.id 1)).comp (g.tensor (.id 1))) ((f.comp g).tensor (.id 1)) :=
    fun f g => (related_tensor_comp f g (.id 1) (.id 1)).symm.trans
      ((Related.refl _).tensor (related_id_comp _))
  exact ((((Related.refl _).tensor related_nestedCup_one).tensor (.refl _)).comp
    ((e₁.comp e₂).trans (key _ _))).trans (key _ _)

/-- A maximum with a minimum above it, on the right of a strip. -/
theorem mem_image_returnPart_turns {R : Set (ℝ × ℝ × ℝ)} (hr : 0 < r) (hR : R = {p | p.2.1 = 0 ∧
      p.2.2 ∈ Icc 0 1 ∧ (p.1 = 5 / 8 ∨ 2 * (1 / 16) ≤ |p.2.2 - 1 / 2| ∧
        (p.1 = 5 / 8 + 6 * r - 2 * r ∨ p.1 = 5 / 8 + 6 * r + 2 * r) ∨
          ((p.1 - (5 / 8 + 6 * r)) / (2 * r), (p.2.2 - 1 / 2) / (1 / 16)) ∈ turns)}) (x y z : ℝ) :
    (x, y, z) ∈ returnPart '' R ↔ y = 0 ∧ z ∈ Icc (1 / 2 : ℝ) (3 / 4) ∧ (x = 13 / 16 ∨
      2 * (1 / 64) ≤ |z - 5 / 8| ∧ (x = 13 / 16 + 2 * r ∨ x = 13 / 16 + 4 * r) ∨
        ((x - (13 / 16 + 3 * r)) / r, (z - 5 / 8) / (1 / 64)) ∈ turns) := by
  have e₁ : (2 * x - 1 - (5 / 8 + 6 * r)) / (2 * r) = (x - (13 / 16 + 3 * r)) / r := by
    field_simp
    ring
  have e₂ : (4 * z - 2 - 1 / 2) / (1 / 16) = (z - 5 / 8) / (1 / 64) := by ring
  have e₃ : |4 * z - 2 - 1 / 2| = 4 * |z - 5 / 8| := by
    rw [show 4 * z - 2 - 1 / 2 = 4 * (z - 5 / 8) by ring, abs_mul, abs_of_pos four_pos]
  rw [mem_image_returnPart, hR]
  simp only [mem_ofPred_eq, e₁, e₂, e₃]
  refine and_congr_right fun _ => and_congr ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩ (or_congr ?_ (or_congr_left (and_congr ?_
      (or_congr ?_ ?_)))) <;> constructor <;> intro h <;> linarith

/-- **A slide over the closure of a line of a strip.** -/
theorem IsStripOf.isSlide (h : IsStripOf D A ∅ A' ∅ q η S 𝒟) (hA : AreEnds l 0 A ∅)
    (hA' : AreEnds l' 0 A' ∅) (hr : 0 < r) (hη : 4 * r < η) (hr' : r < 1 / 64)
    {K K' : CubeTangle X Y}
    (hC : K.undotted = sideStrands A A' {13 / 16 + 4 * r} S ∪ closedLine q (3 / 8))
    (hd : K.disks = (stripPart '' ·) '' 𝒟) (hd' : K'.disks = K.disks)
    (hK' : ∀ x y z, (x, y, z) ∈ K'.undotted ↔
      (x, y, z) ∈ outerStrands A A' {13 / 16 + 4 * r} ∪ stripPart '' S ∨
        (y = 0 ∧ z ∈ Icc (1 / 2 : ℝ) (3 / 4) ∧ (x = 13 / 16 ∨
          2 * (1 / 64) ≤ |z - 5 / 8| ∧ (x = 13 / 16 + 2 * r ∨ x = 13 / 16 + 4 * r) ∨
            ((x - (13 / 16 + 3 * r)) / r, (z - 5 / 8) / (1 / 64)) ∈ turns)) ∨
          ∃ u, (u = 3 / 8 ∨ u = 3 / 8 - 4 * r) ∧ (x, y, z) ∈ closedLine q u ∧
            ¬(x = 1 - u / 2 ∧ z ∈ Ioo (1 / 2 : ℝ) (3 / 4))) : K.IsSlide K' := by
  have hq := h.isFlatStrip
  have hη₀ : |(3 / 8 : ℝ) - 3 / 8| < η := by simpa using hq.pos
  have hη₁ : |3 / 8 - 4 * r - 3 / 8| < η := by
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]
    exact hη
  obtain ⟨_, _, K₀, rfl, rfl, -⟩ := h.exists_eq
  obtain ⟨a, ha, h1, hbox, hout⟩ := h.exists_isParallel hA hA' hr hη (N := {13 / 16 + 4 * r})
    (by simp only [Finset.mem_singleton, forall_eq]; linarith) hC hd
  -- the box round the strand that slides
  let B : Set (ℝ × ℝ × ℝ) :=
    {p | |p.1 - (13 / 16 + 3 * r)| < 4 * r ∧ |p.2.1| < 1 / 2 ∧ |p.2.2 - 5 / 8| < 2 * (1 / 64)}
  have hB : ∀ p ∈ B, p ∈ returnWindow ∧ p.1 < 1 ∧ p.2.1 ∈ Ioo (-1 : ℝ) 1 := by
    rintro p ⟨h1, h2, h3⟩
    obtain ⟨h1, h1'⟩ := abs_lt.1 h1
    obtain ⟨h2, h2'⟩ := abs_lt.1 h2
    obtain ⟨h3, h3'⟩ := abs_lt.1 h3
    exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
  have hB₀ : ∀ x z, |x - (13 / 16 + 3 * r)| ≤ r → (x, (0 : ℝ), z) ∉ B →
      2 * (1 / 64) ≤ |z - 5 / 8| := fun x z hx hb =>
    not_lt.1 fun h => hb ⟨by simp only; linarith, by norm_num, h⟩
  refine ⟨a, 13 / 16 + 3 * r, 5 / 8, r, 1 / 2, 1 / 64, B, ha, ⟨hr, by norm_num, by norm_num⟩, rfl,
    fun p hp => ?_, ?_, ?_, fun t ht u hu => ?_, fun t ht u hu hp => ?_, hd', ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hB p hp
    exact ⟨by linarith [h1.1], h2, h3.1, h3.2, by linarith [h1.2.1], by linarith [h1.2.2]⟩
  · rw [hd]
    rintro _ ⟨Δ, hΔ, rfl⟩
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ hs'
    have h1 := (hB _ hs').1.1
    simp only [stripPart] at h1
    linarith [(subset_openBox_of_mem_disks hΔ hs).2.1]
  · ext ⟨x, y, z⟩
    constructor
    · rintro ⟨hp, hpB⟩
      obtain (hp | ⟨h1, h2, -⟩) | hp := hC.subset hp
      · exact absurd (hB _ hpB).1 (h.notMem_returnWindow hp)
      · exact ⟨hpB, Or.inr (by simp only [Finset.mem_singleton] at h1 ⊢; linarith), h2⟩
      · obtain ⟨h1, h2⟩ := eq_of_mem_closedLine hq hη₀ hp (hB _ hpB).1
        exact ⟨hpB, Or.inl (by simp only at h1 ⊢; linarith), h2⟩
    · rintro ⟨hpB, h1, h2⟩
      have h3 := Ioo_subset_Icc_self (hB _ hpB).1.2
      refine ⟨hC.superset ?_, hpB⟩
      obtain h1 | h1 := h1
      · exact Or.inr (mem_closedLine.2 (Or.inr (Or.inl ⟨by simp only at h1; linarith, h2, h3⟩)))
      · exact Or.inl (Or.inr ⟨by simp only [Finset.mem_singleton] at h1 ⊢; linarith, h2, h3⟩)
  · rw [hbox t ht u hu]
    exact Prod.ext (by ring) (Prod.ext rfl (by ring))
  · exact (hout t ht u hu (hB _ hp).1.1).not_gt hp.2.2
  · -- the Kirby tangle after the slide
    rw [h1]
    ext ⟨x, y, z⟩
    rw [hK']
    constructor
    · rintro (hp | ⟨rfl, hz, hp⟩ | ⟨u, hu, hp, hp'⟩)
      · exact Or.inl ⟨Or.inl (hC.superset (Or.inl (Or.inl hp))), fun hb =>
          h.notMem_returnWindow hp (hB _ hb).1⟩
      · by_cases hb : (x, (0 : ℝ), z) ∈ B
        · refine Or.inr ⟨hb, ?_, rfl⟩
          obtain hp | ⟨hp, -⟩ | hp := hp
          · exact Or.inl (by simp only; linarith)
          · exact absurd hp hb.2.2.not_ge
          · exact Or.inr hp
        · have key : x = 13 / 16 ∨ x = 13 / 16 + 2 * r ∨ x = 13 / 16 + 4 * r := by
            refine hp.imp_right fun hp => hp.elim And.right fun hp => ?_
            obtain ⟨h2, h3, h4⟩ := mem_Icc_of_mem_turns hp
            simp only [mem_Icc, le_div_iff₀ hr, div_le_iff₀ hr] at h2
            have h5 := hB₀ x z (abs_le.2 ⟨by linarith, by linarith⟩) hb
            have e : |(z - 5 / 8) / (1 / 64)| = 64 * |z - 5 / 8| := by
              rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)]
              ring
            simp only [e] at h3 h4
            refine (h4 (by linarith)).imp (fun h => ?_) fun h => ?_ <;>
              rw [div_eq_iff hr.ne'] at h <;> linarith
          refine Or.inl ⟨?_, hb⟩
          obtain rfl | rfl | rfl := key
          · exact Or.inl (hC.superset (Or.inr (mem_closedLine.2
              (Or.inr (Or.inl ⟨by norm_num, rfl, hz⟩)))))
          · exact Or.inr (mem_closedLine.2 (Or.inr (Or.inl ⟨by ring, rfl, hz⟩)))
          · exact Or.inl (hC.superset (Or.inl (Or.inr ⟨by simp, rfl, hz⟩)))
      · refine Or.inl ⟨?_, fun hb => hp' ?_⟩
        · obtain rfl | rfl := hu
          · exact Or.inl (hC.superset (Or.inr hp))
          · exact Or.inr hp
        · have h2 : |u - 3 / 8| < η := by
            obtain rfl | rfl := hu
            exacts [hη₀, hη₁]
          exact ⟨(eq_of_mem_closedLine hq h2 hp (hB _ hb).1).1, (hB _ hb).1.2⟩
    · rintro (⟨hp | hp, hb⟩ | ⟨hb, hp, rfl⟩)
      · obtain (hp | ⟨h2, h3, h4⟩) | hp := hC.subset hp
        · exact Or.inl hp
        · obtain rfl : x = 13 / 16 + 4 * r := by simpa using h2
          obtain rfl : y = 0 := h3
          exact Or.inr (Or.inl ⟨rfl, h4, Or.inr (Or.inl ⟨hB₀ _ z (abs_le.2
            ⟨by linarith, by linarith⟩) hb, Or.inr rfl⟩)⟩)
        · by_cases h' : x = 1 - 3 / 8 / 2 ∧ z ∈ Ioo (1 / 2 : ℝ) (3 / 4)
          · obtain ⟨-, h2⟩ := eq_of_mem_closedLine hq hη₀ hp ⟨by simp only; linarith [h'.1], h'.2⟩
            exact Or.inr (Or.inl ⟨h2, Ioo_subset_Icc_self h'.2, Or.inl (by linarith [h'.1])⟩)
          · exact Or.inr (Or.inr ⟨_, Or.inl rfl, hp, h'⟩)
      · by_cases h' : x = 1 - (3 / 8 - 4 * r) / 2 ∧ z ∈ Ioo (1 / 2 : ℝ) (3 / 4)
        · obtain ⟨-, h2⟩ := eq_of_mem_closedLine hq hη₁ hp ⟨by simp only; linarith [h'.1], h'.2⟩
          obtain rfl : y = 0 := h2
          exact Or.inr (Or.inl ⟨rfl, Ioo_subset_Icc_self h'.2, Or.inr (Or.inl
            ⟨hB₀ x z (abs_le.2 ⟨by linarith [h'.1], by linarith [h'.1]⟩) hb,
              Or.inl (by linarith [h'.1])⟩)⟩)
        · exact Or.inr (Or.inr ⟨_, Or.inr rfl, hp, h'⟩)
      · exact Or.inr (Or.inl ⟨rfl, Ioo_subset_Icc_self (hB _ hb).1.2,
          hp.imp (fun h => by simp only at h; linarith) Or.inr⟩)

/-- **Slides of diagrams**: a strand slides over the closure of a distinguished strand, which has a
strip. -/
theorem related_slide_of_strip
    (h : IsStripOf (fun n => T.realize n) A ∅ A' ∅ q η S 𝒟) (hA : AreEnds l 0 A ∅)
    (hA' : AreEnds l' 0 A' ∅) : Related (T.closure.tensor (.id 1)) T.slid := by
  have hq := h.isFlatStrip
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 0 < r ∧ r < min (η / 4) (1 / 64) :=
    exists_between (lt_min (by linarith [hq.pos]) (by norm_num))
  obtain ⟨hη, hr'⟩ := lt_min_iff.1 hr'
  have hη₀ : |(3 / 8 : ℝ) - 3 / 8| < η := by simpa using hq.pos
  have hη₁ : |3 / 8 - 4 * r - 3 / 8| < η := by
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]
    linarith
  -- the strands on the right of the strip
  obtain ⟨R, hR, hRu⟩ := exists_isPlain_strands (X := {5 / 8, 5 / 8 + 8 * r}) (n := 2) (by
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨by norm_num, by linarith, by linarith⟩) (Finset.card_pair (by linarith))
  obtain ⟨R', hR', hR'u⟩ := exists_turns (X := {5 / 8, 5 / 8 + 4 * r, 5 / 8 + 8 * r})
    (x₀ := 5 / 8) (c := 5 / 8 + 6 * r) (r := 2 * r) (d := 1 / 2) (h := 1 / 16) (by linarith)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (fun x => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      refine or_congr ?_ (or_congr ?_ ?_) <;> constructor <;> intro e <;> linarith)
  have hX : ∀ (B : Finset ℝ) (x : ℝ), x ∈ B.image (· / 2) ∪ {13 / 16 + 4 * r} ↔
      2 * x ∈ B ∨ x ∈ ({13 / 16 + 4 * r} : Finset ℝ) := fun B x => by
    rw [Finset.mem_union, Finset.mem_image]
    exact or_congr_left ⟨fun ⟨y, hy, e⟩ => by rwa [← e, mul_div_cancel₀ _ two_ne_zero], fun h =>
      ⟨_, h, by simp⟩⟩
  -- the two Kirby tangles
  have hP : ∀ x, x ∈ ({5 / 8, 5 / 8 + 8 * r} : Finset ℝ) ↔
      1 - x ∈ ({3 / 8} : Finset ℝ) ∨ (x + 1) / 2 ∈ ({13 / 16 + 4 * r} : Finset ℝ) := fun x => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine or_congr ?_ ?_ <;> constructor <;> intro e <;> linarith
  obtain ⟨K, hu, hd, hc⟩ := h.exists_closure hA hA' (by simpa using hη₀)
    (by simp only [Finset.mem_singleton, forall_eq]
        exact ⟨⟨by linarith, by linarith⟩, by linarith⟩)
    (hX A) (hX A') hP (hasClass_of_isPlain (w := .id 2) hR) (n := 1) (m := 1) rfl rfl rfl rfl
  obtain ⟨K', hu', hd', hc'⟩ := h.exists_closure hA hA' (U := {3 / 8, 3 / 8 - 4 * r})
    (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        exact ⟨hη₀, hη₁⟩)
    (by simp only [Finset.mem_singleton, forall_eq, Finset.mem_insert, forall_eq_or_imp]
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
    (hX A) (hX A') (fun x => by
      simp only [Finset.mem_insert, Finset.mem_singleton, or_assoc]
      refine or_congr ?_ (or_congr ?_ ?_) <;> constructor <;> intro e <;> linarith)
    (hR'.hasClass ((KirbyDiagram.isUndotted_id 1).tensor
      (KirbyDiagram.isUndotted_cap.comp KirbyDiagram.isUndotted_cup))) (n := 2)
    (m := 1) (Finset.card_pair (by linarith)) rfl rfl rfl
  refine ⟨_, _, K, K', (related_closure rfl rfl).hasClass_iff.1 hc, hc',
    .rel _ _ (Or.inr (Or.inr (Or.inr (h.isSlide hA hA' hr (by linarith) hr' ?_ ?_ ?_ ?_))))⟩
  · rw [hu, union_assoc (outerStrands A A' _ ∪ stripPart '' S),
      image_returnPart_union hq (by simpa using hη₀) hRu hP]
    simp [sideStrands, union_assoc]
  · rw [hd, hR.1, image_empty, union_empty]
  · rw [hd, hd', hR.1, hR'.1]
  · intro x y z
    rw [hu', mem_union, mem_union, or_assoc, mem_iUnion₂, mem_image_returnPart_turns hr hR'u]
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_prop]
    rfl

end Kirby.CubeTangle

end
