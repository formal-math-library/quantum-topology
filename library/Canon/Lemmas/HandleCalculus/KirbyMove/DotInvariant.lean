/-
An invariant of the moves of the Kirby calculus: the mod 2 first homology vanishes.
-/
import Canon.HandleCalculus.KirbyMove
import Canon.Lemmas.HandleCalculus.KirbyDiagram.Basic
import Canon.Lemmas.HandleCalculus.KirbyMove.Crossing
import Canon.Lemmas.HandleCalculus.KirbyMove.Direction
import Canon.Lemmas.Kirby.SlideLinking
import Mathlib.Data.ZMod.Basic

/-!
# An invariant of the moves

Read modulo 2, the linking numbers of the framed circles with the dotted ones present the first
homology with coefficients in `ZMod 2` of the handlebody of a diagram.

* `HandleCalculus.DotInvariant.Trivial`: no non-zero combination of dotted circles links every
  framed circle evenly.
* `HandleCalculus.DotInvariant.trivial_iff_of_moveEquivalent`: the moves keep this property.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace HandleCalculus.DotInvariant

open KirbyDiagram

/-- The linking numbers of a diagram, modulo 2. -/
def parity (D : KirbyDiagram) (k l : Fin D.numComponents) : ZMod 2 :=
  (D.link.toLink.sphereLinkingNumber k l : ZMod 2)

/-- A combination `y` of the dotted circles links every framed circle evenly. -/
def IsEven (D : KirbyDiagram) (y : Fin D.numComponents → ZMod 2) : Prop :=
  (∀ k, k ∉ D.dotted → y k = 0) ∧ ∀ k, k ∉ D.dotted → ∑ d, y d * parity D k d = 0

/-- No non-zero combination of dotted circles links every framed circle evenly. -/
def Trivial (D : KirbyDiagram) : Prop := ∀ y, IsEven D y → y = 0

theorem cast_sign (b : Bool) : ((bif b then (-1 : ℤ) else 1 : ℤ) : ZMod 2) = 1 := by
  cases b <;> decide

theorem cast_unit {u : ℤ} (h : u = 1 ∨ u = -1) : (u : ZMod 2) = 1 := by
  rcases h with rfl | rfl <;> decide

/-- Transport along a matching of the components: the framed rows are combined invertibly. -/
theorem trivial_iff_of_rows {D D' : KirbyDiagram}
    (e : Fin D.numComponents ≃ Fin D'.numComponents)
    (hd : ∀ k, e k ∈ D'.dotted ↔ k ∈ D.dotted)
    (h : ∀ y : Fin D.numComponents → ZMod 2, (∀ k, k ∉ D.dotted → y k = 0) →
      ((∀ k, k ∉ D.dotted → ∑ d, y d * parity D' (e k) (e d) = 0) ↔
        ∀ k, k ∉ D.dotted → ∑ d, y d * parity D k d = 0)) :
    Trivial D ↔ Trivial D' := by
  have hiff : ∀ y : Fin D'.numComponents → ZMod 2, IsEven D' y ↔ IsEven D (y ∘ e) := fun y => by
    constructor
    · rintro ⟨h0, hk⟩
      have h0' : ∀ k, k ∉ D.dotted → y (e k) = 0 := fun k hk' => h0 _ fun he => hk' ((hd k).1 he)
      refine ⟨h0', (h _ h0').1 fun k hk' => ?_⟩
      have := hk (e k) fun he => hk' ((hd k).1 he)
      rw [← e.sum_comp] at this
      exact this
    · rintro ⟨h0, hk⟩
      refine ⟨fun k hk' => ?_, fun k hk' => ?_⟩ <;>
        obtain ⟨l, rfl⟩ := e.surjective k <;>
        have hl : l ∉ D.dotted := fun he => hk' ((hd l).2 he)
      · exact h0 l hl
      · rw [← e.sum_comp]
        exact (h _ h0).2 hk l hl
  constructor
  · exact fun ht y hy => funext fun k => by
      simpa using congrFun (ht _ ((hiff y).1 hy)) (e.symm k)
  · exact fun ht y hy => funext fun k => by
      have := congrFun (ht (y ∘ e.symm) ((hiff _).2 (by simpa [Function.comp_assoc] using hy))) (e k)
      simpa using this

/-- Isotopic diagrams share the property. -/
theorem trivial_iff_of_isIsotopic {D D' : KirbyDiagram} (h : D.IsIsotopic D') :
    Trivial D ↔ Trivial D' := by
  obtain ⟨e, ε, hi, -, hd⟩ := h
  refine trivial_iff_of_rows e.symm (fun k => by simp [hd]) fun y _ => ?_
  have hp : ∀ k l, parity D' (e.symm k) (e.symm l) = parity D k l := fun k l => by
    rw [parity, ← hi.sphereLinkingNumber_eq, Knot.Link.sphereLinkingNumber_reorient,
      Knot.Link.sphereLinkingNumber_sublink]
    simp [parity, cast_sign]
  simp [hp]

/-- The linking numbers of circles kept by a matching are kept. -/
theorem parity_eq {D D' : KirbyDiagram} (e : Fin D.numComponents ≃ Fin D'.numComponents)
    {k l : Fin D.numComponents} (hk : D'.link.toLink (e k) = D.link.toLink k)
    (hl : D'.link.toLink (e l) = D.link.toLink l) : parity D' (e k) (e l) = parity D k l := by
  rcases eq_or_ne k l with rfl | hkl
  · simp [parity]
  · rw [parity, Kirby.sphereLinkingNumber_eq_of_eq hkl hk hl, parity]

/-- Slides of framed circles keep the property. -/
theorem trivial_iff_of_isHandleSlideAt {D D' : KirbyDiagram}
    {e : Fin D.numComponents ≃ Fin D'.numComponents} {i j : Fin D.numComponents}
    (hd : ∀ k, e k ∈ D'.dotted ↔ k ∈ D.dotted) (hi : i ∉ D.dotted)
    (h : Kirby.IsHandleSlideAt e i j D.link D'.link) : Trivial D ↔ Trivial D' := by
  obtain ⟨hij, hkeep, ε, T, b, hfr, hbk, -, ⟨⟨hb, hbi, -, hb₁, hb₂⟩, -, hsub, h₁, h₂, -⟩, hc₁,
    hc₂, hfr'⟩ := h
  obtain ⟨s, t, hs, ht, -, hij', hik⟩ :=
    Kirby.exists_sign_slide e hij hkeep ε T hfr hbk hb hbi hb₁ hb₂ hsub h₁ h₂ hc₁ hc₂ hfr'
  classical
  refine trivial_iff_of_rows e hd fun y hy => ?_
  -- the new row of `i` on the dotted columns
  have hrow : ∀ d, y d * parity D' (e i) (e d) =
      y d * parity D i d + if j ∈ D.dotted then 0 else y d * parity D j d := by
    intro d
    by_cases hdd : d ∈ D.dotted
    swap
    · simp [hy d hdd]
    have hdi : d ≠ i := fun he => hi (he ▸ hdd)
    rcases eq_or_ne d j with rfl | hdj
    · rw [if_pos hdd]
      simp [parity, hij', cast_unit hs, D.framing_dotted d hdd]
    · have e1 : parity D' (e i) (e d) = parity D i d + parity D j d := by
        simp [parity, hik d hdi hdj, cast_unit hs, cast_unit ht]
      rw [e1, mul_add]
      split_ifs with hjd
      · simp [parity, D.sphereLinkingNumber_eq_zero_of_mem_dotted hjd hdd]
      · rfl
  have hother : ∀ k, k ≠ i → ∀ d, y d * parity D' (e k) (e d) = y d * parity D k d := by
    intro k hk d
    by_cases hdd : d ∈ D.dotted
    · rw [parity_eq e (hkeep k hk).1 (hkeep d fun he => hi (he ▸ hdd)).1]
    · simp [hy d hdd]
  constructor
  · intro hk k hk'
    rcases eq_or_ne k i with rfl | hki
    · have := hk k hk'
      simp only [hrow, Finset.sum_add_distrib] at this
      by_cases hjd : j ∈ D.dotted
      · simpa [hjd] using this
      · have hj := hk j hjd
        simp only [hother j (Ne.symm hij)] at hj
        simpa [hjd, hj] using this
    · simpa [hother k hki] using hk k hk'
  · intro hk k hk'
    rcases eq_or_ne k i with rfl | hki
    · simp only [hrow, Finset.sum_add_distrib]
      by_cases hjd : j ∈ D.dotted <;> simp [hjd, hk k hk', hk]
    · simpa [hother k hki] using hk k hk'

/-- A dotted slide adds linking numbers modulo 2. -/
theorem parity_dottedSlide {D D' : KirbyDiagram}
    {e : Fin D.numComponents ≃ Fin D'.numComponents} {i j : Fin D.numComponents}
    (h : D.IsDottedSlideAt D' e i j) {k : Fin D.numComponents} (hk : k ∉ D.dotted) :
    parity D' (e k) (e i) = parity D k i + parity D k j := by
  obtain ⟨-, hi, hj, hkeep, T, b, Δ, -, -, hbk, -, -, -, hsum⟩ := h
  obtain ⟨⟨hb, hbi, -, hb₁, hb₂⟩, hdisj, hsub, h₁, h₂, hne⟩ := hsum
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  simp only [Knot.Link.carrier_component, Kirby.carrier_eq_range_zero (T.parallel j)]
    at hb₁ hb₂ hdisj hsub h₁ h₂ hne
  set K := D'.link.toLink (e i) with hK
  set K₁ := D.link.toLink i with hK₁
  set K₂ := T.parallel j 0 with hK₂
  have hki : k ≠ i := fun he => hk (he ▸ hi)
  have hkj : k ≠ j := fun he => hk (he ▸ hj)
  have hbC : ContDiff ℝ 1 fun q => (b q : EuclideanSpace ℝ (Fin 4)) :=
    (contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp hb)).of_le (by simp)
  have hQ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ Icc (0 : ℝ × ℝ) 1 :=
    fun x hx t ht => ⟨⟨hx.1, ht.1⟩, ⟨hx.2, ht.2⟩⟩
  have hb0 : ∀ t ∈ Icc (0 : ℝ) 1, b (0, t) ∈ range K₁ := fun t ht =>
    (hb₁ (0, t) (hQ 0 (by simp) t ht)).2 rfl
  have hb1 : ∀ t ∈ Icc (0 : ℝ) 1, b (1, t) ∈ range K₂ := fun t ht =>
    (hb₂ (1, t) (hQ 1 (by simp) t ht)).2 rfl
  have hedge : ∀ x : ℝ,
      b '' {p | p.1 = x ∧ p.2 ∈ Ioo (0 : ℝ) 1} = (fun t => b (x, t)) '' Ioo 0 1 := fun x => by
    ext y
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      exact ⟨q.2, hq2, by rw [← hq1]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(x, t), ⟨rfl, ht⟩, rfl⟩
  -- the two directions
  have hflip : ∀ (x : ℝ) (C : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      x = 0 ∨ x = 1 → Continuous C → Function.Periodic C (2 * Real.pi) →
      (∀ s t, C s = C t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) →
      (∀ t ∈ Icc (0 : ℝ) 1, b (x, t) ∈ range C) →
      range C \ b '' {p | p.1 = x ∧ p.2 ∈ Ioo 0 1} ⊆ range K →
      ∃ δ : Bool, ∀ μ ν : ℝ → ℝ, ContinuousOn μ (Icc 0 1) → ContinuousOn ν (Icc 0 1) →
        StrictMonoOn ν (Icc 0 1) →
        (∀ t ∈ Icc (0 : ℝ) 1, K (μ t) = C (Knot.Link.flip δ (ν t))) → μ 0 ≤ μ 1 := by
    intro x C hx hC hCp hCi hxC hCK
    have hx' : x ∈ Icc (0 : ℝ) 1 := by rcases hx with rfl | rfl <;> simp
    rw [hedge] at hCK
    refine BandDirection.exists_flip (D'.link.toLink.contMDiff (e i)).continuous
      (D'.link.toLink.periodic _) (fun s t h => (D'.link.toLink.injective h).2) hC hCp hCi
      ((hb.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
      (fun t ht t' ht' he => (Prod.mk.inj (hbi (hQ x hx' t ht) (hQ x hx' t' ht') he)).2)
      hxC hCK (hne.mono_right ?_)
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨(x, t), ⟨hx, ht⟩, rfl⟩
  obtain ⟨δ₁, hd₁⟩ := hflip 0 K₁ (Or.inl rfl) (D.link.toLink.contMDiff i).continuous
    (D.link.toLink.periodic i) (fun s t h => (D.link.toLink.injective h).2) hb0 h₁
  obtain ⟨δ₂, hd₂⟩ := hflip 1 K₂ (Or.inr rfl) ((T.parallel j).contMDiff 0).continuous
    ((T.parallel j).periodic 0) (fun s t h => ((T.parallel j).injective h).2) hb1 h₂
  have hrange : ∀ {δ : Bool} {C : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1},
      range (fun t => C (Knot.Link.flip δ t)) = range C := fun {δ} {C} =>
    Function.Surjective.range_comp (fun t => ⟨_, Knot.Link.flip_flip δ t⟩) C
  -- the two summands with the circle `k`
  set ε₁ : Fin D.numComponents → Bool := Function.update (fun _ => false) i δ₁ with hε₁
  set ε₂ : Fin D.numComponents → Bool := Function.update (fun _ => false) j δ₂ with hε₂
  set w : Fin D.numComponents → ℂ := fun a => if a = j then 1 else 0 with hw
  have hL₁i : D.link.toLink.reorient ε₁ i = fun t => K₁ (Knot.Link.flip δ₁ t) := funext fun t => by
    simp [Knot.Link.reorient_apply, hε₁, hK₁]
  have hL₂j : (T.sectionLink w).reorient ε₂ j = fun t => K₂ (Knot.Link.flip δ₂ t) :=
    funext fun t => by
      simp [Knot.Link.reorient_apply, hε₂, hK₂, hw, Knot.Tube.sectionLink_apply,
        Knot.Tube.parallel]
  have hC₁ : D.link.toLink.reorient ε₁ k = D'.link.toLink (e k) := funext fun t => by
    rw [Knot.Link.reorient_apply, hε₁, Function.update_of_ne hki, Knot.Link.flip_false,
      (hkeep k hki).1]
  have hC₂ : (T.sectionLink w).reorient ε₂ k = D'.link.toLink (e k) := funext fun t => by
    rw [Knot.Link.reorient_apply, hε₂, Function.update_of_ne hkj, Knot.Link.flip_false,
      Knot.Tube.sectionLink_apply, show w k = 0 from if_neg hkj, T.core, (hkeep k hki).1]
  have hCb : ∀ u, D'.link.toLink (e k) u ∉ b '' Icc 0 1 := by
    rintro u ⟨p, hp, hpu⟩
    exact hbk p hp k hki ⟨u, (congrFun (hkeep k hki).1 u).symm.trans hpu.symm⟩
  have h := Kirby.sphereLinkingNumber_bandSum_of_ne (L := D'.link.toLink)
    (L₁ := D.link.toLink.reorient ε₁) (L₂ := (T.sectionLink w).reorient ε₂) (a := e i) (c := e k)
    (a₁ := i) (c₁ := k) (a₂ := j) (c₂ := k) (e.injective.ne (Ne.symm hki)) (Ne.symm hki)
    (Ne.symm hkj) hC₁ hC₂ hbC hbi (by rw [hL₁i, hrange]; exact hb0)
    (by rw [hL₂j, hrange]; exact hb1) (by rw [hL₁i, hL₂j, hrange, hrange]; exact hdisj)
    (by rw [hL₁i, hL₂j, hrange, hrange]; exact hsub) (by rw [hL₁i, hrange]; exact h₁)
    (by rw [hL₂j, hrange]; exact h₂) (by rw [hL₁i]; exact hd₁) (by rw [hL₂j]; exact hd₂) hCb
  rw [parity, Knot.Link.sphereLinkingNumber_symm, h, Knot.Link.sphereLinkingNumber_reorient,
    Knot.Link.sphereLinkingNumber_reorient, ← (T.isotopic_sectionLink w).sphereLinkingNumber_eq,
    D.link.toLink.sphereLinkingNumber_symm i k, D.link.toLink.sphereLinkingNumber_symm j k]
  simp [parity, cast_sign]

/-- Slides of dotted circles keep the property. -/
theorem trivial_iff_of_isDottedSlideAt {D D' : KirbyDiagram}
    {e : Fin D.numComponents ≃ Fin D'.numComponents} {i j : Fin D.numComponents}
    (hd : ∀ k, e k ∈ D'.dotted ↔ k ∈ D.dotted) (h : D.IsDottedSlideAt D' e i j) :
    Trivial D ↔ Trivial D' := by
  obtain ⟨hij, hi, hj, hkeep, -⟩ := id h
  classical
  -- the old coefficients from the new ones, and conversely
  let f : (Fin D.numComponents → ZMod 2) → Fin D.numComponents → ZMod 2 :=
    fun y => Function.update y j (y j + y i)
  have hff : ∀ y, f (f y) = y := fun y => by
    funext k
    rcases eq_or_ne k j with rfl | hk
    · simp [f, Function.update_of_ne hij, add_assoc, CharTwo.add_self_eq_zero]
    · simp [f, hk]
  have hf0 : ∀ y, (∀ k, k ∉ D.dotted → y k = 0) → ∀ k, k ∉ D.dotted → f y k = 0 :=
    fun y hy k hk => by
      have : k ≠ j := fun he => hk (he ▸ hj)
      simp [f, this, hy k hk]
  have hsum : ∀ y, (∀ k, k ∉ D.dotted → y k = 0) → ∀ k, k ∉ D.dotted →
      ∑ d, y d * parity D' (e k) (e d) = ∑ d, f y d * parity D k d := by
    intro y hy k hk
    have hki : k ≠ i := fun he => hk (he ▸ hi)
    have h1 : ∀ d, y d * parity D' (e k) (e d) =
        y d * parity D k d + if d = i then y i * parity D k j else 0 := fun d => by
      rcases eq_or_ne d i with rfl | hdi
      · rw [if_pos rfl, parity_dottedSlide h hk, mul_add]
      · rw [if_neg hdi, add_zero, parity_eq e (hkeep k hki).1 (hkeep d hdi).1]
    have h2 : ∀ d, f y d * parity D k d =
        y d * parity D k d + if d = j then y i * parity D k j else 0 := fun d => by
      rcases eq_or_ne d j with rfl | hdj
      · simp [f, add_mul]
      · simp [f, hdj]
    simp only [h1, h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hiff : ∀ y, IsEven D' (y ∘ e.symm) ↔ IsEven D (f y) := fun y => by
    constructor
    · rintro ⟨h0, hk⟩
      have h0' : ∀ k, k ∉ D.dotted → y k = 0 := fun k hk' => by
        simpa using h0 (e k) fun he => hk' ((hd k).1 he)
      refine ⟨hf0 y h0', fun k hk' => ?_⟩
      rw [← hsum y h0' k hk']
      have := hk (e k) fun he => hk' ((hd k).1 he)
      rw [← e.sum_comp] at this
      simpa using this
    · rintro ⟨h0, hk⟩
      have h0' : ∀ k, k ∉ D.dotted → y k = 0 := fun k hk' => by
        have := hf0 (f y) h0 k hk'
        rwa [hff] at this
      refine ⟨fun k hk' => ?_, fun k hk' => ?_⟩ <;>
        obtain ⟨l, rfl⟩ := e.surjective k <;>
        have hl : l ∉ D.dotted := fun he => hk' ((hd l).2 he)
      · simpa using h0' l hl
      · rw [← e.sum_comp]
        simpa [hsum y h0' l hl] using hk l hl
  have hzero : f 0 = 0 := by funext k; rcases eq_or_ne k j with rfl | hk <;> simp [f, *]
  constructor
  · intro ht y hy
    have h1 := ht _ ((hiff (y ∘ e)).1 (by simpa [Function.comp_assoc] using hy))
    have h2 := congrArg f h1
    rw [hff, hzero] at h2
    exact funext fun k => by simpa using congrFun h2 (e.symm k)
  · intro ht y hy
    have h1 := ht _ ((hiff (f y)).2 (by rwa [hff]))
    have h2 : f y = 0 := funext fun k => by simpa using congrFun h1 (e k)
    rw [← hff y, h2, hzero]

/-- Slides keep the property. -/
theorem trivial_iff_of_isSlide {D D' : KirbyDiagram} (h : D.IsSlide D') :
    Trivial D ↔ Trivial D' := by
  obtain ⟨e, i, j, hd, h⟩ := h
  have hd' : ∀ k, e k ∈ D'.dotted ↔ k ∈ D.dotted := fun k => by
    rw [hd, e.injective.mem_set_image]
  rcases h with ⟨hi, h⟩ | h
  · exact trivial_iff_of_isHandleSlideAt hd' hi h
  · exact trivial_iff_of_isDottedSlideAt hd' h

/-- Cancelling pairs keep the property. -/
theorem trivial_iff_of_isCancellingPair {D D' : KirbyDiagram} (h : D.IsCancellingPair D') :
    Trivial D ↔ Trivial D' := by
  obtain ⟨a, b, ι, hab, ha, hb, hι, hlink, -, hd, Δ, hΔ, hmiss, z, hz, s, hs, honly, htr⟩ := h
  classical
  obtain ⟨hsm, -, himm, hbd⟩ := hΔ
  have hιa : ∀ k, ι k ≠ a ∧ ι k ≠ b := fun k => by
    have : ι k ∈ ({a, b} : Set _)ᶜ := hι ▸ mem_range_self k
    exact ⟨fun he => this (Or.inl he), fun he => this (Or.inr he)⟩
  have hcases : ∀ k, k = a ∨ k = b ∨ ∃ l, ι l = k := fun k => by
    by_cases hk : k ∈ range ι
    · exact Or.inr (Or.inr hk)
    · rw [hι, notMem_compl_iff] at hk
      rcases hk with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  have hp : ∀ k l, parity D' (ι k) (ι l) = parity D k l := fun k l => by
    rw [parity, ← Knot.Link.sphereLinkingNumber_sublink, hlink, parity]
  have hpa : ∀ k, parity D' (ι k) a = 0 := fun k => by
    rw [parity, D'.link.toLink.sphereLinkingNumber_eq_zero_of_disc (ι k) a hsm hbd
      fun w hw ⟨t, ht⟩ => hmiss _ (hιa k).1 (hιa k).2 t ⟨w, hw, ht.symm⟩]
    simp
  have hba : parity D' b a = 1 := by
    rw [parity]
    exact cast_unit (DiscCrossing.sphereLinkingNumber_eq_one_or_neg_one D'.link.toLink hab.symm
      hsm himm hbd hz hs honly htr)
  have hsum : ∀ g : Fin D'.numComponents → ZMod 2, ∑ d, g d = g a + g b + ∑ l, g (ι l) := by
    intro g
    rw [← Finset.sum_add_sum_compl ({a, b} : Finset _) g, Finset.sum_pair hab,
      show ({a, b} : Finset _)ᶜ = Finset.univ.map ι by
        ext x
        rcases hcases x with rfl | rfl | ⟨l, rfl⟩ <;> simp [hιa],
      Finset.sum_map]
  constructor
  · intro ht y ⟨h0, hk⟩
    have h1 : y ∘ ι = 0 := ht _ ⟨fun k hk' => h0 _ fun he => hk' ((hd k).1 he), fun k hk' => by
      have := hk (ι k) fun he => hk' ((hd k).1 he)
      rw [hsum, hpa, h0 b hb] at this
      simpa [hp] using this⟩
    have h2 := hk b hb
    rw [hsum, h0 b hb, hba] at h2
    have h3 : ∀ l, y (ι l) = 0 := congrFun h1
    simp [h3] at h2
    funext k
    rcases hcases k with rfl | rfl | ⟨l, rfl⟩
    · exact h2
    · exact h0 _ hb
    · exact h3 l
  · intro ht y ⟨h0, hk⟩
    -- extend by the coefficient of the new dot that makes the new framed circle even
    let y' : Fin D'.numComponents → ZMod 2 :=
      Function.update (Function.extend ι y 0) a (∑ l, y l * parity D' b (ι l))
    have hy' : ∀ l, y' (ι l) = y l := fun l => by
      simp [y', (hιa l).1, ι.injective.extend_apply]
    have hy'b : y' b = 0 := by
      simp only [y', Function.update_of_ne hab.symm]
      rw [Function.extend_apply' _ _ _ fun ⟨l, hl⟩ => (hιa l).2 hl]
      rfl
    have hev : IsEven D' y' := by
      refine ⟨fun k hk' => ?_, fun k hk' => ?_⟩ <;> rcases hcases k with rfl | rfl | ⟨l, rfl⟩
      · exact absurd ha hk'
      · exact hy'b
      · rw [hy']
        exact h0 l fun he => hk' ((hd l).2 he)
      · exact absurd ha hk'
      · rw [hsum, hy'b, hba]
        simp [hy', y', CharTwo.add_self_eq_zero]
      · have := hk l fun he => hk' ((hd l).2 he)
        rw [hsum, hy'b, hpa]
        simpa [hp, hy'] using this
    exact funext fun l => by rw [← hy', ht y' hev]; rfl

/-- Unknot additions keep the property. -/
theorem trivial_iff_of_isUnknotAddition {D D' : KirbyDiagram} (h : D.IsUnknotAddition D') :
    Trivial D ↔ Trivial D' := by
  obtain ⟨a, ι, ha, hι, hlink, -, hd, -, Δ, hsm, -, -, hbd, hmiss⟩ := h
  classical
  have hιa : ∀ k, ι k ≠ a := fun k he => by
    have : ι k ∈ ({a} : Set _)ᶜ := hι ▸ mem_range_self k
    exact this he
  have hcases : ∀ k, k = a ∨ ∃ l, ι l = k := fun k => by
    by_cases hk : k ∈ range ι
    · exact Or.inr hk
    · rw [hι, notMem_compl_iff] at hk
      exact Or.inl hk
  have hp : ∀ k l, parity D' (ι k) (ι l) = parity D k l := fun k l => by
    rw [parity, ← Knot.Link.sphereLinkingNumber_sublink, hlink, parity]
  have hpa : ∀ k, parity D' a (ι k) = 0 := fun k => by
    rw [parity, Knot.Link.sphereLinkingNumber_symm,
      D'.link.toLink.sphereLinkingNumber_eq_zero_of_disc (ι k) a hsm hbd
        fun w hw ⟨t, ht⟩ => hmiss _ (hιa k) t ⟨w, hw, ht.symm⟩]
    simp
  have hsum : ∀ g : Fin D'.numComponents → ZMod 2, ∑ d, g d = g a + ∑ l, g (ι l) := by
    intro g
    rw [← Finset.sum_add_sum_compl ({a} : Finset _) g, Finset.sum_singleton,
      show ({a} : Finset _)ᶜ = Finset.univ.map ι by
        ext x
        rcases hcases x with rfl | ⟨l, rfl⟩ <;> simp [hιa],
      Finset.sum_map]
  constructor
  · intro ht y ⟨h0, hk⟩
    have h1 : y ∘ ι = 0 := ht _ ⟨fun k hk' => h0 _ fun he => hk' ((hd k).1 he), fun k hk' => by
      have := hk (ι k) fun he => hk' ((hd k).1 he)
      rw [hsum, h0 a ha] at this
      simpa [hp] using this⟩
    funext k
    rcases hcases k with rfl | ⟨l, rfl⟩
    · exact h0 _ ha
    · exact congrFun h1 l
  · intro ht y ⟨h0, hk⟩
    let y' : Fin D'.numComponents → ZMod 2 := Function.extend ι y 0
    have hy' : ∀ l, y' (ι l) = y l := fun l => ι.injective.extend_apply _ _ l
    have hy'a : y' a = 0 := by
      rw [show y' a = _ from Function.extend_apply' _ _ _ fun ⟨l, hl⟩ => hιa l hl]
      rfl
    have hev : IsEven D' y' := by
      refine ⟨fun k hk' => ?_, fun k hk' => ?_⟩ <;> rcases hcases k with rfl | ⟨l, rfl⟩
      · exact hy'a
      · rw [hy']
        exact h0 l fun he => hk' ((hd l).2 he)
      · rw [hsum, hy'a]
        simp [hpa]
      · rw [hsum, hy'a]
        simpa [hp, hy'] using hk l fun he => hk' ((hd l).2 he)
    exact funext fun l => by rw [← hy', ht y' hev]; rfl

/-- **The moves keep the vanishing of the mod 2 first homology.** -/
theorem trivial_iff_of_moveEquivalent {D D' : KirbyDiagram} (h : MoveEquivalent D D') :
    Trivial D ↔ Trivial D' := by
  induction h with
  | rel _ _ h =>
    rcases h with h | h | h | h
    exacts [trivial_iff_of_isIsotopic h, trivial_iff_of_isSlide h,
      trivial_iff_of_isCancellingPair h, trivial_iff_of_isUnknotAddition h]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end HandleCalculus.DotInvariant
