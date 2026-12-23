/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.StripMap

/-!
# Stretched strips

The strips of a ribbon graph are stretched along the arcs.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.strip`: the strips in their coordinates.
* `FurtherTheory.GraphHQFT.RibbonGraph.StripMap.ofStretch`: the bijections of the strips.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.exists_along`: the coordinate of a map to a strip.
* `FurtherTheory.GraphHQFT.RibbonGraph.exists_join`: a strip that is divided in three.
-/

open Set RibbonGraphB

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

/-- The strip from the middle of an arc to one of its ends, in its coordinates. -/
def strip (h : Fin Γ.arcs × Bool) (p : ℝ × ℝ) : W.W :=
  block (h, true) (p.1, 0, p.2)

theorem block_eq_strip (a : Γ.Flank) {p : ℝ × ℝ} (hp : p ∈ stripBox) :
    block a (p.1, 0, p.2) = strip a.1 p :=
  block_zero_eq a.1 a.2 true hp

theorem eq_of_strip_eq {h : Fin Γ.arcs × Bool} {s t ζ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hζ : ζ ∈ Icc (-1 : ℝ) 1) (e : strip h (s, ζ) = strip h (t, ζ)) :
    s = t :=
  congrArg Prod.fst
    (injOn_strip (h, true) (x₁ := (s, ζ)) (x₂ := (t, ζ)) ⟨hs, hζ⟩ ⟨ht, hζ⟩ e)

/-- A strip starts in the middle of its arc. -/
theorem strip_zero (h : Fin Γ.arcs × Bool) (ζ : ℝ) :
    strip h (0, ζ) = Γ.arc h.1 (1 / 2, 1 / 2, ζ) := by
  obtain ⟨s, hs, h₀, e⟩ | ⟨l, -, s, hs, e, -⟩ := block_cases (Γ := Γ) (h, true) (p := (0, 0, 0))
    (by norm_num [FieldTheoryResults.SurgeryHQFT.box])
  · obtain rfl := h₀.1 rfl
    rw [strip, e, armBlock]
    simp
  · norm_num at e
    linarith [hs.1]

/-- A strip is stretched along its arc. -/
theorem bijOn_stretch {b : ℝ × ℝ → ℝ} (hc : ContinuousOn b stripBox)
    (hb : ∀ ζ ∈ Icc (-1 : ℝ) 1, StrictMonoOn (fun s => b (s, ζ)) (Icc 0 1))
    (he : ∀ e, ∀ ζ ∈ Icc (-1 : ℝ) 1, b (level e, ζ) = level e) :
    BijOn (fun p => (b p, p.2)) stripBox stripBox := by
  have h₀ : ∀ ζ ∈ Icc (-1 : ℝ) 1, b (0, ζ) = 0 ∧ b (1, ζ) = 1 := fun ζ hζ =>
    ⟨by simpa [level] using he false ζ hζ, by simpa [level] using he true ζ hζ⟩
  refine ⟨fun p hp => ⟨⟨?_, ?_⟩, hp.2⟩, fun p hp q hq e => ?_, fun p hp => ?_⟩
  · rw [← (h₀ _ hp.2).1]
    exact (hb _ hp.2).monotoneOn ⟨le_rfl, zero_le_one⟩ hp.1 hp.1.1
  · rw [← (h₀ _ hp.2).2]
    exact (hb _ hp.2).monotoneOn hp.1 ⟨zero_le_one, le_rfl⟩ hp.1.2
  · obtain ⟨s, ζ⟩ := p
    obtain ⟨s', ζ'⟩ := q
    obtain ⟨e, rfl : ζ = ζ'⟩ := Prod.ext_iff.1 e
    exact Prod.ext ((hb ζ hp.2).injOn hp.1 hq.1 e) rfl
  · obtain ⟨s, hs, e⟩ := intermediate_value_Icc zero_le_one (hc.comp
      (f := fun s : ℝ => (s, p.2)) (by fun_prop) fun s hs => ⟨hs, hp.2⟩)
        (by rw [Function.comp_apply, Function.comp_apply, (h₀ _ hp.2).1, (h₀ _ hp.2).2]; exact hp.1)
    exact ⟨(s, p.2), ⟨hs, hp.2⟩, Prod.ext e rfl⟩

/-- Bijections of the strips that stretch them along the arcs. -/
def StripMap.ofStretch (b : Fin Γ.arcs × Bool → ℝ × ℝ → ℝ) (hc : ∀ h, ContinuousOn (b h) stripBox)
    (hb : ∀ h, ∀ ζ ∈ Icc (-1 : ℝ) 1, StrictMonoOn (fun s => b h (s, ζ)) (Icc 0 1))
    (he : ∀ h e, ∀ ζ ∈ Icc (-1 : ℝ) 1, b h (level e, ζ) = level e) : Γ.StripMap where
  map h p := (b h p, p.2)
  continuousOn h := (hc h).prodMk continuousOn_snd
  bijOn h := bijOn_stretch (hc h) (hb h) (he h)
  map_corner h e z := Prod.ext (he h e _ (outward_mem z)) rfl
  block_eq a c p hp q hq h := by
    have hζ : p.2 = q.2 := (Prod.ext_iff.1 (block_eq_block (mem_box_of_mem_stripBox hp)
      (mem_box_of_mem_stripBox hq) h).1).2
    rcases strip_eq_cases hp hq h with ⟨e, e'⟩ | ⟨e, e₁, e₂⟩
    · obtain rfl : p = q := Prod.ext e' hζ
      obtain ⟨a, o⟩ := a
      obtain ⟨c, o'⟩ := c
      obtain rfl : a = c := e
      exact block_zero_eq a o o' ((bijOn_stretch (hc a) (hb a) (he a)).mapsTo hp)
    · have h₁ : b a.1 p = p.1 := by
        rw [show p = (level e, p.2) from Prod.ext e₁ rfl]
        exact he _ _ _ hp.2
      have h₂ : b c.1 q = q.1 := by
        rw [show q = (level e, q.2) from Prod.ext e₂ rfl]
        exact he _ _ _ hq.2
      rwa [h₁, h₂]

/-- **The coordinate along a strip** of a map to the strip. -/
theorem exists_along (h : Fin Γ.arcs × Bool) {F : ℝ × ℝ → W.W} (hF : ContinuousOn F stripBox)
    (H : ∀ p ∈ stripBox, ∃ t ∈ Icc (0 : ℝ) 1, F p = strip h (t, p.2)) :
    ∃ τ : ℝ × ℝ → ℝ, ContinuousOn τ stripBox ∧
      ∀ p ∈ stripBox, τ p ∈ Icc (0 : ℝ) 1 ∧ F p = strip h (τ p, p.2) := by
  have : CompactSpace stripBox := isCompact_iff_compactSpace.1 isCompact_stripBox
  have hσ : Topology.IsClosedEmbedding fun p : stripBox => strip h p :=
    (continuousOn_iff_continuous_domRestrict.1 (continuousOn_strip (h, true))).isClosedEmbedding
      (injOn_iff_injective.1 (injOn_strip (h, true)))
  choose! τ hτ H using H
  refine ⟨τ, ?_, fun p hp => ⟨hτ p hp, H p hp⟩⟩
  rw [continuousOn_iff_continuous_domRestrict] at hF ⊢
  exact continuous_fst.comp (continuous_subtype_val.comp ((hσ.continuous_iff
    (f := fun p : stripBox => (⟨(τ p, p.1.2), hτ p p.2, p.2.2⟩ : stripBox))).2
      (hF.congr fun p => H p p.2)))

/-- **Three parts of a strip**: functions that rise, fall and rise along it are joined to one that
rises. -/
theorem exists_join {f₁ f₂ f₃ : ℝ × ℝ → ℝ} (h₁ : ContinuousOn f₁ stripBox)
    (h₂ : ContinuousOn f₂ stripBox) (h₃ : ContinuousOn f₃ stripBox)
    (m₁ : ∀ ζ ∈ Icc (-1 : ℝ) 1, StrictMonoOn (fun s => f₁ (s, ζ)) (Icc 0 1))
    (m₂ : ∀ ζ ∈ Icc (-1 : ℝ) 1, StrictAntiOn (fun s => f₂ (s, ζ)) (Icc 0 1))
    (m₃ : ∀ ζ ∈ Icc (-1 : ℝ) 1, StrictMonoOn (fun s => f₃ (s, ζ)) (Icc 0 1))
    (e₁ : ∀ ζ ∈ Icc (-1 : ℝ) 1, f₁ (1, ζ) = f₂ (1, ζ))
    (e₂ : ∀ ζ ∈ Icc (-1 : ℝ) 1, f₂ (0, ζ) = f₃ (0, ζ)) :
    ∃ b : ℝ × ℝ → ℝ, ContinuousOn b stripBox ∧
      (∀ ζ ∈ Icc (-1 : ℝ) 1, StrictMonoOn (fun s => b (s, ζ)) (Icc 0 1)) ∧
      ∀ p ∈ stripBox, b (p.1 / 3, p.2) = f₁ p ∧ b ((2 - p.1) / 3, p.2) = f₂ p ∧
        b ((2 + p.1) / 3, p.2) = f₃ p := by
  let q : ℝ → ℝ := fun x => max 0 (min 1 x)
  have hq : Continuous q := by fun_prop
  have hm : ∀ x, q x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hq₀ : ∀ x ≤ 0, q x = 0 := fun x hx => max_eq_left ((min_le_right _ _).trans hx)
  have hq₁ : ∀ x, 1 ≤ x → q x = 1 := fun x hx => by simp [q, hx]
  have hq' : ∀ x ∈ Icc (0 : ℝ) 1, q x = x := fun x hx => by simp [q, hx.1, hx.2]
  have hmono : Monotone q := fun x y h => by simp only [q]; gcongr
  have hlt : ∀ x y, x < y → x < 1 → 0 < y → q x < q y := fun x y h h₁ h₀ => by
    simp only [q]
    grind
  refine ⟨fun p => f₁ (q (3 * p.1), p.2) + (f₂ (q (2 - 3 * p.1), p.2) - f₂ (1, p.2)) +
    (f₃ (q (3 * p.1 - 2), p.2) - f₃ (0, p.2)), ?_, fun ζ hζ s hs t ht hst => ?_, fun p hp => ?_⟩
  · have key : ∀ {f : ℝ × ℝ → ℝ} {u : ℝ → ℝ}, ContinuousOn f stripBox → Continuous u →
        (∀ x, u x ∈ Icc (0 : ℝ) 1) → ContinuousOn (fun p : ℝ × ℝ => f (u p.1, p.2)) stripBox :=
      fun hf hu hu' => hf.comp (by fun_prop) fun p hp => ⟨hu' _, hp.2⟩
    exact ((key h₁ (u := fun x => q (3 * x)) (by fun_prop) fun _ => hm _).add
      ((key h₂ (u := fun x => q (2 - 3 * x)) (by fun_prop) fun _ => hm _).sub
        (key h₂ continuous_const fun _ => by norm_num))).add
      ((key h₃ (u := fun x => q (3 * x - 2)) (by fun_prop) fun _ => hm _).sub
        (key h₃ continuous_const fun _ => by norm_num))
  · have a₁ := (m₁ ζ hζ).monotoneOn (hm (3 * s)) (hm (3 * t)) (hmono (by linarith))
    have a₂ := (m₂ ζ hζ).antitoneOn (hm (2 - 3 * t)) (hm (2 - 3 * s)) (hmono (by linarith))
    have a₃ := (m₃ ζ hζ).monotoneOn (hm (3 * s - 2)) (hm (3 * t - 2)) (hmono (by linarith))
    simp only at a₁ a₂ a₃ ⊢
    rcases lt_or_ge s (1 / 3) with h | h
    · have := m₁ ζ hζ (hm (3 * s)) (hm (3 * t)) (hlt _ _ (by linarith) (by linarith)
        (by linarith [hs.1]))
      simp only at this
      linarith
    rcases lt_or_ge s (2 / 3) with h' | h'
    · have := m₂ ζ hζ (hm (2 - 3 * t)) (hm (2 - 3 * s)) (hlt _ _ (by linarith) (by linarith)
        (by linarith))
      simp only at this
      linarith
    · have := m₃ ζ hζ (hm (3 * s - 2)) (hm (3 * t - 2)) (hlt _ _ (by linarith)
        (by linarith [ht.2]) (by linarith))
      simp only at this
      linarith
  · obtain ⟨s, ζ⟩ := p
    have hs : s ∈ Icc (0 : ℝ) 1 := hp.1
    have c₁ := e₁ ζ hp.2
    have c₂ := e₂ ζ hp.2
    refine ⟨?_, ?_, ?_⟩
    · simp only
      rw [hq' _ ⟨by linarith [hs.1], by linarith [hs.2]⟩, hq₁ _ (by linarith [hs.2]),
        hq₀ _ (by linarith [hs.2]), show 3 * (s / 3) = s by ring]
      ring
    · simp only
      rw [hq₁ _ (by linarith [hs.2]), hq' (2 - _) ⟨by linarith [hs.1], by linarith [hs.2]⟩,
        hq₀ _ (by linarith [hs.1]), show 2 - 3 * ((2 - s) / 3) = s by ring]
      linarith
    · simp only
      rw [hq₁ _ (by linarith [hs.1]), hq₀ _ (by linarith [hs.1]),
        hq' _ ⟨by linarith [hs.1], by linarith [hs.2]⟩, show 3 * ((2 + s) / 3) - 2 = s by ring]
      linarith

end FurtherTheory.GraphHQFT.RibbonGraph

end
