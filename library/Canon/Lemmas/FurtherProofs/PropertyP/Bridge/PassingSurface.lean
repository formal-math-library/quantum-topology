/-
A surface in a slice passes a hole.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.DividedPlaces

/-!
# Surfaces which pass holes

The surface where a map to the circle is `-1` in a slice before a hole can be moved to that in a
slice behind the hole and a surface next to the hole.  So if insertions next to the hole give zero,
the insertions in the two slices agree.

## Main results

* `FurtherProofs.PropertyP.IsInvariant.eq_of_bump`
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {n : Counting} (hn : IsInvariant n) {X : TwistedSpace} (hX : X.IsConnected)
  {U : Set X.toPiece} {E : X.toPiece → ℂ} {t β : X.toPiece → ℝ} {a b a' b' : ℝ}

include hn hX

/-- **A surface passes a hole.**  The function `β` is one next to the hole and zero outside a
neighbourhood. -/
theorem IsInvariant.eq_of_bump (hab : a < b) (hba : b < a') (hab' : a' < b') (hU : IsOpen U)
    (hUg : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U,
      g • x ∈ U ∧ E (g • x) = E x ∧ t (g • x) = t x ∧ β (g • x) = β x)
    (hE : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ E U) (hE1 : ∀ x ∈ U, ‖E x‖ = 1)
    (ht : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ t U) (hβ : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ β U)
    (hβt : ∀ x ∈ U, β x ≠ 0 → t x ∈ Ioo b a')
    (hc : IsCompact {x | x ∈ U ∧ t x ∈ Icc a b' ∧ β x ≤ 1 / 2}) {p p' : Place X.toPiece}
    (hp : p.region ⊆ U) (hp' : p'.region ⊆ U)
    (hpE : ∀ x ∈ p.region, p.toFun x = stepBetween a b (t x) + (1 - stepBetween a b (t x)) * E x)
    (hpE' : ∀ x ∈ p'.region,
      p'.toFun x = stepBetween a' b' (t x) + (1 - stepBetween a' b' (t x)) * E x)
    (hpU : ∀ x ∈ U, t x ∈ Ioo a b → x ∈ p.region) (hpU' : ∀ x ∈ U, t x ∈ Ioo a' b' → x ∈ p'.region)
    {l : List (Place X.toPiece)} (hl : IsSeparated (p :: l)) (hl' : IsSeparated (p' :: l))
    (hlβ : ∀ q ∈ l, Disjoint q.zeros {x | x ∈ U ∧ β x = 1 / 2 ∧ E x = -1})
    (h0 : ∀ q : Place X.toPiece,
      q.zeros ⊆ {x | x ∈ U ∧ β x = 1 / 2 ∧ E x = -1} → n X (q :: l) = 0) :
    n X (p :: l) = n X (p' :: l) := by
  let σ (x : X.toPiece) : ℝ := stepBetween a b (t x)
  let s (x : X.toPiece) : ℝ := stepBetween a' b' (t x)
  let σ' (x : X.toPiece) : ℝ := 1 - (1 - s x) * (1 - β x)
  let K : Set X.toPiece := {x | x ∈ U ∧ t x ∈ Icc a b' ∧ β x ≤ 1 / 2}
  have hσ : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ σ U := contDiff_stepBetween.contMDiff.comp_contMDiffOn ht
  have hs : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ s U := contDiff_stepBetween.contMDiff.comp_contMDiffOn ht
  have hσ' : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ σ' U := by
    have h1 : ContDiff ℝ ∞ fun w : ℝ × ℝ => 1 - (1 - w.1) * (1 - w.2) := by fun_prop
    exact h1.contMDiff.comp_contMDiffOn (hs.prodMk_space hβ)
  have hβ0 (x) (hx : x ∈ U) (h : t x ≤ b ∨ a' ≤ t x) : β x = 0 := by
    by_contra h1
    exact h.elim (hβt x hx h1).1.not_ge (hβt x hx h1).2.not_ge
  have hg (g : Fin 2 → ℤˣ) (x) (hx : x ∈ U) :
      E (g • x) = E x ∧ σ (g • x) = σ x ∧ σ' (g • x) = σ' x := by
    obtain ⟨-, h1, h2, h3⟩ := hUg g x hx
    exact ⟨h1, by simp only [σ, h2], by simp only [σ', s, h2, h3]⟩
  have hσK : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, (1 - r) * σ x + r * σ' x = 1 / 2 → x ∈ K := by
    intro r hr x hx h
    refine ⟨hx, ⟨not_lt.1 fun h1 => ?_, not_lt.1 fun h1 => ?_⟩, not_lt.1 fun h1 => ?_⟩
    · simp only [σ, σ', s, hβ0 x hx (.inl (h1.trans hab).le), stepBetween_of_le hab h1.le,
        stepBetween_of_le hab' (h1.trans (hab.trans hba)).le] at h
      norm_num at h
    · simp only [σ, σ', s, stepBetween_of_ge hab' h1.le,
        stepBetween_of_ge hab ((hba.trans hab').trans h1).le] at h
      norm_num at h
    · have h2 := hβt x hx (by linarith)
      simp only [σ, σ', s, stepBetween_of_ge hab h2.1.le, stepBetween_of_le hab' h2.2.le] at h
      have h3 := mul_nonneg hr.1 (sub_nonneg.2 h1.le)
      obtain rfl : r = 1 := le_antisymm hr.2 (by linarith)
      linarith
  have hKU : K ⊆ U := fun x hx => hx.1
  obtain ⟨p₀, hp₀, hf₀⟩ := Place.exists_of_step hU (fun g x hx => (hUg g x hx).1) hE hE1 hσ
    (fun g x hx => ⟨(hg g x hx).1, (hg g x hx).2.1⟩) hc hKU fun x hx h0 =>
      hσK 0 ⟨le_rfl, zero_le_one⟩ x hx (by simpa using h0)
  obtain ⟨p₁, hp₁, hf₁⟩ := Place.exists_of_step hU (fun g x hx => (hUg g x hx).1) hE hE1 hσ'
    (fun g x hx => ⟨(hg g x hx).1, (hg g x hx).2.2⟩) hc hKU fun x hx h0 =>
      hσK 1 ⟨zero_le_one, le_rfl⟩ x hx (by simpa using h0)
  have M := Place.isMove_of_step hp₀ hp₁ hE hE1 hσ hσ' hg (fun x _ => hf₀ x) (fun x _ => hf₁ x) hc
    hKU hσK
  have hz₀ : ∀ x ∈ p₀.zeros, x ∈ U ∧ t x ∈ Ioo a b := fun x hx => by
    have h1 : x ∈ U := hp₀ ▸ hx.1
    have h2 : σ x = 1 / 2 := eq_half_of_add_eq_zero (hE1 x h1) ((hf₀ x).symm.trans hx.2)
    rw [stepBetween_eq_half_iff hab] at h2
    exact ⟨h1, by linarith, by linarith⟩
  have hz₁ : ∀ x ∈ p₁.zeros, x ∈ U ∧ ((t x ∈ Ioo a' b' ∧ β x = 0) ∨
      t x ∈ Ioo b a' ∧ β x = 1 / 2 ∧ E x = -1) := fun x hx => by
    have h1 : x ∈ U := hp₁ ▸ hx.1
    have h2 := (hf₁ x).symm.trans hx.2
    have h3 : σ' x = 1 / 2 := eq_half_of_add_eq_zero (hE1 x h1) h2
    refine ⟨h1, (em (β x = 0)).imp (fun h4 => ⟨?_, h4⟩) fun h4 => ?_⟩
    · have h5 : s x = 1 / 2 := by simpa [σ', h4] using h3
      rw [stepBetween_eq_half_iff hab'] at h5
      exact ⟨by linarith, by linarith⟩
    · have h5 := hβt x h1 h4
      have h6 : s x = 0 := stepBetween_of_le hab' h5.2.le
      refine ⟨h5, by simpa [σ', h6] using h3, ?_⟩
      rw [h3] at h2
      push_cast at h2
      linear_combination 2 * h2
  have hV : IsOpen (U ∩ t ⁻¹' Ioi a') := ht.continuousOn.isOpen_inter_preimage hU isOpen_Ioi
  have hW : IsOpen (U ∩ t ⁻¹' Iio a') := ht.continuousOn.isOpen_inter_preimage hU isOpen_Iio
  have hVg : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U ∩ t ⁻¹' Ioi a', g • x ∈ U ∩ t ⁻¹' Ioi a' := fun g x hx =>
    ⟨(hUg g x hx.1).1, hx.2.trans_eq (hUg g x hx.1).2.2.1.symm⟩
  obtain ⟨q₁, q₂, hq, hq₁, hq₂⟩ := Place.exists_isPartition hV hW hVg
    (fun g x hx => ⟨(hUg g x hx.1).1, (hUg g x hx.1).2.2.1.trans_lt hx.2⟩)
    (disjoint_left.2 fun x hx hx' => (show a' < t x from hx.2).not_gt hx'.2) (p := p₁)
    fun x hx => by
      obtain ⟨h1, h2 | h2⟩ := hz₁ x hx
      exacts [.inl ⟨h1, h2.1.1⟩, .inr ⟨h1, h2.1.2⟩]
  have hz₂ : q₂.zeros ⊆ {x | x ∈ U ∧ β x = 1 / 2 ∧ E x = -1} := fun x hx => by
    obtain ⟨h1, h2⟩ := hq₂.subset hx
    obtain ⟨h3, h4 | h4⟩ := hz₁ x h1
    exacts [(lt_asymm h4.1.1 h2.2).elim, ⟨h3, h4.2⟩]
  -- all lists are separated
  obtain ⟨hpl, hl₀⟩ := List.pairwise_cons.1 hl
  have hpl' := (List.pairwise_cons.1 hl').1
  have hz : p₀.zeros ⊆ p.zeros := fun x hx => by
    obtain ⟨h1, h2⟩ := hz₀ x hx
    exact ⟨hpU x h1 h2, (hpE x (hpU x h1 h2)).trans ((hf₀ x).symm.trans hx.2)⟩
  have hz' : q₁.zeros ⊆ p'.zeros := fun x hx => by
    obtain ⟨h1, h2⟩ := hq₁.subset hx
    obtain ⟨h3, h4 | h4⟩ := hz₁ x h1
    · refine ⟨hpU' x h3 h4.1, (hpE' x (hpU' x h3 h4.1)).trans ?_⟩
      simpa [hf₁, σ', h4.2] using h1.2
    · exact (lt_asymm h4.1.2 h2.2).elim
  have hs₀ : IsSeparated (p₀ :: l) :=
    List.pairwise_cons.2 ⟨fun q hq => (hpl q hq).mono_left hz, hl₀⟩
  have hs₁ : IsSeparated (q₁ :: l) :=
    List.pairwise_cons.2 ⟨fun q hq => (hpl' q hq).mono_left hz', hl₀⟩
  have hs : IsSeparated (p₁ :: l) := List.pairwise_cons.2 ⟨fun q hq =>
    (disjoint_union_left.2 ⟨(hpl' q hq).mono_left hz', (hlβ q hq).symm.mono_left hz₂⟩).mono_left
      fun x hx => ?_, hl₀⟩
  · rw [hn.move hX hl hs₀ ?_, hn.move hX hs₀ hs M, hn.partition hX hs hq, h0 q₂ hz₂, add_zero,
      hn.move hX hs₁ hl' ?_]
    · have h1 : ∀ x ∈ p'.zeros, x ∈ q₁.zeros := fun x hx => by
        have h1 := hp' hx.1
        have h2 := (hpE' x hx.1).symm.trans hx.2
        have h3 := (stepBetween_eq_half_iff hab').1 (eq_half_of_add_eq_zero (hE1 x h1) h2)
        have h4 : a' < t x := by linarith
        refine hq₁.ge ⟨⟨hp₁ ▸ h1, (hf₁ x).trans ?_⟩, h1, h4⟩
        simpa [σ', hβ0 x h1 (.inr h4.le)] using h2
      refine Place.isMove_of_eqOn ((q₁.isOpen_region.inter p'.isOpen_region).inter hV)
        (fun g x hx => ⟨⟨q₁.smul_mem g hx.1.1, p'.smul_mem g hx.1.2⟩, hVg g x hx.2⟩)
        inter_subset_left (union_subset (fun x hx => ⟨⟨hx.1, (hz' hx).1⟩, (hq₁.subset hx).2⟩)
          fun x hx => ⟨⟨(h1 x hx).1, hx.1⟩, (hq₁.subset (h1 x hx)).2⟩) fun x hx => ?_
      rw [hq.apply_left x hx.1.1, hf₁, hpE' x hx.1.2]
      simp [σ', s, hβ0 x hx.2.1 (.inr (le_of_lt hx.2.2))]
    · exact Place.isMove_of_eqOn p.isOpen_region (fun g x hx => p.smul_mem g hx)
        (subset_inter subset_rfl (hp.trans hp₀.ge)) (union_subset (fun x hx => hx.1)
          fun x hx => (hz hx).1) fun x hx => (hpE x hx).trans (hf₀ x).symm
  · rw [hq₁, hq₂]
    obtain ⟨h1, h2 | h2⟩ := hz₁ x hx
    exacts [.inl ⟨hx, h1, h2.1.1⟩, .inr ⟨hx, h1, h2.1.2⟩]

end FurtherProofs.PropertyP
