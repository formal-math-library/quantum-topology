/-
A surface in a slice slides past torus ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Words

/-!
# Surfaces which slide past ends

Let the slices of a part of a twisted space be compact up to torus ends.  The surface where a map to
the circle is `-1` in one slice can be moved to that in another slice and some tori far out on the
ends.  So if insertions far out on the ends give zero, the insertions in the two slices agree.

## Main definitions

* `FurtherProofs.PropertyP.VanishesOnEnds n`: insertions far out on the torus ends give zero.

## Main results

* `FurtherProofs.PropertyP.IsInvariant.eq_of_vanishesOnEnds`: one surface.
* `FurtherProofs.PropertyP.IsInvariant.places_eq_of_vanishesOnEnds`: copies of a surface.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Topology

noncomputable section

namespace FurtherProofs.PropertyP

namespace Place

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q} {p p' : Place X} {U : Set X}

/-- Places with the same function next to their surfaces can be moved to each other. -/
theorem isMove_of_eqOn (hU : IsOpen U) (hUg : ∀ (g : G), ∀ x ∈ U, g • x ∈ U)
    (hUp : U ⊆ p.region ∩ p'.region) (hz : p.zeros ∪ p'.zeros ⊆ U)
    (h : ∀ x ∈ U, p.toFun x = p'.toFun x) : p.IsMove p' := by
  refine ⟨U, fun z => p.toFun z.2, fun _ => 1, hU, hUg, ⟨hUp, hz⟩,
    (p.contMDiffOn.mono fun x hx => (hUp hx).1).comp contMDiffOn_snd fun z hz => hz.2,
    contMDiffOn_const, fun g x hx => ⟨rfl, fun _ => p.apply_smul g (hUp hx).1⟩,
    fun x hx => ⟨rfl, one_ne_zero, (h x hx).trans (one_mul _).symm⟩, ?_⟩
  have h1 : {z : ℝ × X | z.1 ∈ Icc 0 1 ∧ z.2 ∈ U ∧ p.toFun z.2 = 0} = Icc 0 1 ×ˢ p.zeros := by
    ext z
    exact ⟨fun hz => ⟨hz.1, (hUp hz.2.1).1, hz.2.2⟩, fun hz' => ⟨hz'.1, hz (.inl hz'.2), hz'.2.2⟩⟩
  rw [h1]
  exact isCompact_Icc.prod p.isCompact

/-- The surface where a map to the circle is `-1` and a step is in the middle. -/
theorem exists_of_step {E : X → ℂ} {σ : X → ℝ} {K : Set X} (hU : IsOpen U)
    (hUg : ∀ (g : G), ∀ x ∈ U, g • x ∈ U) (hE : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ E U)
    (hE1 : ∀ x ∈ U, ‖E x‖ = 1) (hσ : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ σ U)
    (hg : ∀ (g : G), ∀ x ∈ U, E (g • x) = E x ∧ σ (g • x) = σ x) (hK : IsCompact K) (hKU : K ⊆ U)
    (hσK : ∀ x ∈ U, σ x = 1 / 2 → x ∈ K) :
    ∃ p : Place X, p.region = U ∧ ∀ x, p.toFun x = σ x + (1 - σ x) * E x := by
  have hσ' : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun x => (σ x : ℂ)) U :=
    Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn hσ
  have hF : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun x => σ x + (1 - σ x) * E x) U :=
    hσ'.add (contMDiffOn_complex_mul (contMDiffOn_const.sub hσ') hE)
  refine ⟨⟨U, fun x => σ x + (1 - σ x) * E x, hU, fun g x hx => hUg g x hx,
    fun g x hx => by rw [(hg g x hx).1, (hg g x hx).2], hF, ?_⟩, rfl, fun _ => rfl⟩
  have h1 : {x | x ∈ U ∧ (σ x : ℂ) + (1 - σ x) * E x = 0} =
      K ∩ (fun x => (σ x : ℂ) + (1 - σ x) * E x) ⁻¹' {0} := by
    ext x
    exact ⟨fun hx => ⟨hσK x hx.1 (eq_half_of_add_eq_zero (hE1 x hx.1) hx.2), hx.2⟩,
      fun hx => ⟨hKU hx.1, hx.2⟩⟩
  rw [h1]
  exact hK.of_isClosed_subset ((hF.continuousOn.mono hKU).preimage_isClosed_of_isClosed hK.isClosed
    isClosed_singleton) inter_subset_left

/-- The surfaces where a map to the circle is `-1` and a step is in the middle can be moved to each
other by a family of steps. -/
theorem isMove_of_step {E : X → ℂ} {σ σ' : X → ℝ} {K : Set X} (hp : p.region = U)
    (hp' : p'.region = U) (hE : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ E U) (hE1 : ∀ x ∈ U, ‖E x‖ = 1)
    (hσ : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ σ U) (hσ' : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ σ' U)
    (hg : ∀ (g : G), ∀ x ∈ U, E (g • x) = E x ∧ σ (g • x) = σ x ∧ σ' (g • x) = σ' x)
    (h : ∀ x ∈ U, p.toFun x = σ x + (1 - σ x) * E x)
    (h' : ∀ x ∈ U, p'.toFun x = σ' x + (1 - σ' x) * E x) (hK : IsCompact K) (hKU : K ⊆ U)
    (hσK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, (1 - t) * σ x + t * σ' x = 1 / 2 → x ∈ K) :
    p.IsMove p' := by
  have c2 : ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ (Prod.snd : ℝ × X → X) (univ ×ˢ U) :=
    contMDiffOn_snd
  have m2 : MapsTo (Prod.snd : ℝ × X → X) (univ ×ˢ U) U := fun z hz => hz.2
  let s : ℝ × X → ℝ := fun z => (1 - z.1) * σ z.2 + z.1 * σ' z.2
  have hs : ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ s (univ ×ˢ U) := by
    have h5 : ContDiff ℝ ∞ fun w : ℝ × ℝ × ℝ => (1 - w.1) * w.2.1 + w.1 * w.2.2 := by fun_prop
    exact h5.contMDiff.comp_contMDiffOn (contMDiffOn_fst.prodMk_space
      ((hσ.comp c2 m2).prodMk_space (hσ'.comp c2 m2)))
  have hs' : ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℂ) ∞ (fun z => (s z : ℂ)) (univ ×ˢ U) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn hs
  have hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℂ) ∞ (fun z => s z + (1 - s z) * E z.2)
      (univ ×ˢ U) :=
    hs'.add (contMDiffOn_complex_mul (contMDiffOn_const.sub hs') (hE.comp c2 m2))
  refine ⟨U, fun z => s z + (1 - s z) * E z.2, fun _ => 1, hp ▸ p.isOpen_region,
    fun g x hx => hp ▸ p.smul_mem g (hp.symm ▸ hx), ⟨subset_inter hp.ge hp'.ge,
      union_subset (fun x hx => hp ▸ hx.1) fun x hx => hp' ▸ hx.1⟩, hF, contMDiffOn_const,
    fun g x hx => ⟨rfl, fun t => ?_⟩, fun x hx => ⟨?_, one_ne_zero, ?_⟩, ?_⟩
  · simp only [s, hg g x hx]
  · simp [s, h x hx]
  · simp [s, h' x hx]
  · have h1 : {z : ℝ × X | z.1 ∈ Icc 0 1 ∧ z.2 ∈ U ∧ s z + (1 - s z) * E z.2 = 0} =
        (Icc (0 : ℝ) 1 ×ˢ K) ∩ (fun z => s z + (1 - s z) * E z.2) ⁻¹' {0} := by
      ext z
      exact ⟨fun hz => ⟨⟨hz.1, hσK z.1 hz.1 z.2 hz.2.1
        (eq_half_of_add_eq_zero (hE1 _ hz.2.1) hz.2.2)⟩, hz.2.2⟩,
        fun hz => ⟨hz.1.1, hKU hz.1.2, hz.2⟩⟩
    rw [h1]
    exact (isCompact_Icc.prod hK).of_isClosed_subset ((hF.continuousOn.mono
      (prod_mono (subset_univ _) hKU)).preimage_isClosed_of_isClosed
        (isCompact_Icc.prod hK).isClosed isClosed_singleton) inter_subset_left

end Place

/-- Insertions far out on the torus ends give zero. -/
def VanishesOnEnds (n : Counting) : Prop :=
  ∀ (X : TwistedSpace) (r : ℝ) (p : Place X.toPiece) (l : List (Place X.toPiece)),
    X.IsConnected → 0 ≤ r → IsSeparated (p :: l) → p.region ⊆ {x | r < X.time x} →
    (∀ p' ∈ l, ∀ x ∈ p'.zeros, X.time x ≤ r) → n X (p :: l) = 0

/-- **A surface slides from one slice to another**, past torus ends.  The slices are given by two
steps `σ` and `σ'`. -/
theorem IsInvariant.eq_of_vanishesOnEnds {n : Counting} (hn : IsInvariant n)
    (hn0 : VanishesOnEnds n) {X : TwistedSpace} (hX : X.IsConnected) {U : Set X.toPiece}
    {E : X.toPiece → ℂ} {σ σ' : X.toPiece → ℝ} (hU : IsOpen U)
    (hUg : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U,
      g • x ∈ U ∧ E (g • x) = E x ∧ σ (g • x) = σ x ∧ σ' (g • x) = σ' x)
    (hE : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ E U) (hE1 : ∀ x ∈ U, ‖E x‖ = 1)
    (hσ : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ σ U) (hσ' : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ σ' U) {r : ℝ}
    (hr : ∀ x ∈ U, σ x = 1 / 2 ∨ σ' x = 1 / 2 → X.time x ≤ r)
    (hc : ∀ r, IsCompact {x | x ∈ U ∧ 1 / 2 ∈ uIcc (σ x) (σ' x) ∧ X.time x ≤ r})
    {p p' : Place X.toPiece} (hp : p.region ⊆ U) (hp' : p'.region ⊆ U)
    (hpσ : ∀ x ∈ p.region, p.toFun x = σ x + (1 - σ x) * E x)
    (hpσ' : ∀ x ∈ p'.region, p'.toFun x = σ' x + (1 - σ' x) * E x)
    (hpU : ∀ x ∈ U, σ x = 1 / 2 → x ∈ p.region) (hpU' : ∀ x ∈ U, σ' x = 1 / 2 → x ∈ p'.region)
    {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hlU : ∀ p ∈ l, ∀ x ∈ p.zeros, x ∈ U → 1 / 2 ∉ uIcc (σ x) (σ' x)) :
    n X (p :: l) = n X (p' :: l) := by
  have hT := X.isEndSystem.contMDiff
  have hTg : ∀ (g : Fin 2 → ℤˣ) (x : X.toPiece), X.time (g • x) = X.time x := X.isEndSystem.smul
  -- a time after the other surfaces
  obtain ⟨R, hR0, hrR, hR⟩ : ∃ R, 0 ≤ R ∧ r ≤ R ∧ ∀ p ∈ l, ∀ x ∈ p.zeros, X.time x ≤ R := by
    clear hl hlU
    induction l with
    | nil => exact ⟨max 0 r, le_max_left _ _, le_max_right _ _, by simp⟩
    | cons p l ih =>
      obtain ⟨R, hR0, hrR, hR⟩ := ih
      obtain ⟨C, hC⟩ := (p.isCompact.image hT.continuous).bddAbove
      refine ⟨max R C, hR0.trans (le_max_left _ _), hrR.trans (le_max_left _ _),
        fun p' hp' x hx => ?_⟩
      rcases List.mem_cons.1 hp' with rfl | hp'
      · exact (hC (mem_image_of_mem _ hx)).trans (le_max_right _ _)
      · exact (hR p' hp' x hx).trans (le_max_left _ _)
  -- far out on the ends the second step is changed to the first one
  let η : X.toPiece → ℝ := fun x => stepBetween (R + 2) (R + 3) (X.time x)
  let σ₁ : X.toPiece → ℝ := fun x => (1 - η x) * σ' x + η x * σ x
  let K : Set X.toPiece := {x | x ∈ U ∧ 1 / 2 ∈ uIcc (σ x) (σ' x) ∧ X.time x ≤ R + 3}
  have hK : IsCompact K := hc _
  have hKU : K ⊆ U := fun x hx => hx.1
  have hσ₁ : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ σ₁ U := by
    have h5 : ContDiff ℝ ∞ fun w : ℝ × ℝ × ℝ => (1 - w.1) * w.2.1 + w.1 * w.2.2 := by fun_prop
    exact h5.contMDiff.comp_contMDiffOn ((contDiff_stepBetween.contMDiff.comp hT).contMDiffOn
      |>.prodMk_space (hσ'.prodMk_space hσ))
  have hg : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, E (g • x) = E x ∧ σ (g • x) = σ x ∧ σ₁ (g • x) = σ₁ x :=
    fun g x hx => by
      obtain ⟨-, h1, h2, h3⟩ := hUg g x hx
      exact ⟨h1, h2, by simp only [σ₁, η, h2, h3, hTg]⟩
  have hη0 : ∀ x, X.time x ≤ R + 2 → σ₁ x = σ' x := fun x hx => by
    simp only [σ₁, η, stepBetween_of_le (by linarith : R + 2 < R + 3) hx]
    ring
  have hη1 : ∀ x, R + 3 ≤ X.time x → σ₁ x = σ x := fun x hx => by
    simp only [σ₁, η, stepBetween_of_ge (by linarith : R + 2 < R + 3) hx]
    ring
  have hσK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, (1 - t) * σ x + t * σ₁ x = 1 / 2 → x ∈ K :=
    fun t ht x hx h0 => by
      refine ⟨hx, ?_, ?_⟩
      · have h1 : η x ∈ Icc (0 : ℝ) 1 := stepBetween_mem
        rw [← h0, ← segment_eq_uIcc]
        have h2 : σ₁ x ∈ segment ℝ (σ x) (σ' x) :=
          ⟨η x, 1 - η x, h1.1, sub_nonneg.2 h1.2, by ring, by simp [σ₁]; ring⟩
        exact convex_segment _ _ (left_mem_segment ℝ _ _) h2 (sub_nonneg.2 ht.2) ht.1 (by ring)
      · by_contra h1
        rw [hη1 x (not_le.1 h1).le, ← add_mul, sub_add_cancel, one_mul] at h0
        linarith [hr x hx (.inl h0)]
  -- the two places and the division of the second one
  obtain ⟨p₀, hp₀, hf₀⟩ := Place.exists_of_step hU (fun g x hx => (hUg g x hx).1) hE hE1 hσ
    (fun g x hx => ⟨(hg g x hx).1, (hg g x hx).2.1⟩) hK hKU fun x hx h0 =>
      hσK 0 ⟨le_rfl, zero_le_one⟩ x hx (by simpa using h0)
  obtain ⟨p₁, hp₁, hf₁⟩ := Place.exists_of_step hU (fun g x hx => (hUg g x hx).1) hE hE1 hσ₁
    (fun g x hx => ⟨(hg g x hx).1, (hg g x hx).2.2⟩) hK hKU fun x hx h0 =>
      hσK 1 ⟨zero_le_one, le_rfl⟩ x hx (by simpa using h0)
  have hz₀ : ∀ x ∈ p₀.zeros, x ∈ U ∧ σ x = 1 / 2 := fun x hx =>
    ⟨hp₀ ▸ hx.1, eq_half_of_add_eq_zero (hE1 x (hp₀ ▸ hx.1)) ((hf₀ x).symm.trans hx.2)⟩
  have hz₁ : ∀ x ∈ p₁.zeros, x ∈ U ∧ σ₁ x = 1 / 2 := fun x hx =>
    ⟨hp₁ ▸ hx.1, eq_half_of_add_eq_zero (hE1 x (hp₁ ▸ hx.1)) ((hf₁ x).symm.trans hx.2)⟩
  have hzR : ∀ x ∈ p₁.zeros, X.time x ≤ R + 1 → X.time x < R + 1 := fun x hx hxR => by
    obtain ⟨h1, h2⟩ := hz₁ x hx
    rw [hη0 x (by linarith)] at h2
    linarith [hr x h1 (.inr h2)]
  let U₁ : Set X.toPiece := U ∩ X.time ⁻¹' Iio (R + 1)
  let U₂ : Set X.toPiece := U ∩ X.time ⁻¹' Ioi (R + 1)
  let q₁ := Slab.restrictPlace p₁ (U := U₁) (hU.inter (isOpen_Iio.preimage hT.continuous))
    (fun g x hx => ⟨(hUg g x hx.1).1, (hTg g x).trans_lt hx.2⟩) (fun x hx => hp₁.symm ▸ hx.1) (by
      have h1 : {x | x ∈ U₁ ∧ p₁.toFun x = 0} = p₁.zeros ∩ X.time ⁻¹' Iic (R + 1) := by
        ext x
        exact ⟨fun hx => ⟨⟨hp₁.symm ▸ hx.1.1, hx.2⟩, show X.time x ≤ R + 1 from le_of_lt hx.1.2⟩,
          fun hx => ⟨⟨hp₁ ▸ hx.1.1, hzR x hx.1 hx.2⟩, hx.1.2⟩⟩
      rw [h1]
      exact p₁.isCompact.inter_right (isClosed_Iic.preimage hT.continuous))
  let q₂ := Slab.restrictPlace p₁ (U := U₂) (hU.inter (isOpen_Ioi.preimage hT.continuous))
    (fun g x hx => ⟨(hUg g x hx.1).1, hx.2.trans_eq (hTg g x).symm⟩)
    (fun x hx => hp₁.symm ▸ hx.1) (by
      have h1 : {x | x ∈ U₂ ∧ p₁.toFun x = 0} = p₁.zeros ∩ X.time ⁻¹' Ici (R + 1) := by
        ext x
        exact ⟨fun hx => ⟨⟨hp₁.symm ▸ hx.1.1, hx.2⟩, show R + 1 ≤ X.time x from le_of_lt hx.1.2⟩,
          fun hx => ⟨⟨hp₁ ▸ hx.1.1, lt_of_le_of_ne hx.2 fun h1 =>
            (hzR x hx.1 h1.ge).ne h1.symm⟩, hx.1.2⟩⟩
      rw [h1]
      exact p₁.isCompact.inter_right (isClosed_Ici.preimage hT.continuous))
  have hpart : p₁.IsPartition q₁ q₂ := by
    refine ⟨disjoint_left.2 fun x hx hx' => lt_asymm (show X.time x < R + 1 from hx.2) hx'.2,
      fun x hx => hp₁.symm ▸ hx.1, fun x hx => hp₁.symm ▸ hx.1, fun _ _ => rfl, fun _ _ => rfl,
      fun x hx => ?_⟩
    rcases le_or_gt (X.time x) (R + 1) with h1 | h1
    exacts [.inl ⟨hp₁ ▸ hx.1, hzR x hx h1⟩, .inr ⟨hp₁ ▸ hx.1, h1⟩]
  -- all lists are separated
  have hsep : ∀ p : Place X.toPiece, (∀ x ∈ p.zeros, x ∈ K) → IsSeparated (p :: l) := fun p hp =>
    List.pairwise_cons.2 ⟨fun r hr => disjoint_left.2 fun x hx hxr =>
      hlU r hr x hxr (hp x hx).1 (hp x hx).2.1, hl⟩
  have k₀ : ∀ x ∈ p₀.zeros, x ∈ K := fun x hx => hσK 0 ⟨le_rfl, zero_le_one⟩ x (hz₀ x hx).1 (by
    rw [sub_zero, one_mul, zero_mul, add_zero, (hz₀ x hx).2])
  have k₁ : ∀ x ∈ p₁.zeros, x ∈ K := fun x hx => hσK 1 ⟨zero_le_one, le_rfl⟩ x (hz₁ x hx).1 (by
    rw [sub_self, zero_mul, one_mul, zero_add, (hz₁ x hx).2])
  have hz : ∀ x ∈ p.zeros, x ∈ p₀.zeros := fun x hx =>
    ⟨hp₀ ▸ hp hx.1, (hf₀ x).trans ((hpσ x hx.1).symm.trans hx.2)⟩
  have hz' : ∀ x ∈ p'.zeros, σ' x = 1 / 2 ∧ X.time x ≤ R := fun x hx => by
    have h1 := eq_half_of_add_eq_zero (hE1 x (hp' hx.1)) ((hpσ' x hx.1).symm.trans hx.2)
    exact ⟨h1, (hr x (hp' hx.1) (.inr h1)).trans hrR⟩
  have hzp : ∀ x ∈ p'.zeros, x ∈ p₁.zeros := fun x hx =>
    ⟨hp₁ ▸ hp' hx.1, (hf₁ x).trans (by
      rw [hη0 x (by linarith [(hz' x hx).2]), ← hpσ' x hx.1, hx.2])⟩
  have M₀ : p.IsMove p₀ := Place.isMove_of_eqOn p.isOpen_region (fun g x hx => p.smul_mem g hx)
    (subset_inter subset_rfl (hp.trans hp₀.ge)) (union_subset (fun x hx => hx.1) fun x hx =>
      hpU x (hz₀ x hx).1 (hz₀ x hx).2) fun x hx => (hpσ x hx).trans (hf₀ x).symm
  have M₁ : p₀.IsMove p₁ := Place.isMove_of_step hp₀ hp₁ hE hE1 hσ hσ₁ hg (fun x _ => hf₀ x)
    (fun x _ => hf₁ x) hK hKU hσK
  have hq : ∀ x ∈ q₁.zeros, x ∈ p₁.zeros := fun x hx => ⟨hp₁.ge hx.1.1, hx.2⟩
  have M₂ : q₁.IsMove p' := by
    refine Place.isMove_of_eqOn (U := p'.region ∩ X.time ⁻¹' Iio (R + 1))
      (p'.isOpen_region.inter (isOpen_Iio.preimage hT.continuous))
      (fun g x hx => ⟨p'.smul_mem g hx.1, (hTg g x).trans_lt hx.2⟩)
      (subset_inter (fun x hx => ⟨hp' hx.1, hx.2⟩) fun x hx => hx.1)
      (union_subset (fun x hx => ?_) fun x hx => ⟨hx.1, ?_⟩) fun x hx => ?_
    · have h1 : X.time x < R + 1 := hx.1.2
      have h2 := hz₁ x (hq x hx)
      exact ⟨hpU' x h2.1 (by rw [← hη0 x (by linarith), h2.2]), h1⟩
    · exact (hz' x hx).2.trans_lt (lt_add_one R)
    · have h1 : X.time x < R + 1 := hx.2
      show p₁.toFun x = _
      rw [hf₁, hη0 x (by linarith), hpσ' x hx.1]
  rw [hn.move hX (hsep p fun x hx => k₀ x (hz x hx)) (hsep p₀ k₀) M₀,
    hn.move hX (hsep p₀ k₀) (hsep p₁ k₁) M₁, hn.partition hX (hsep p₁ k₁) hpart,
    hn0 X R q₂ l hX hR0 (hsep _ fun x hx => k₁ x ⟨hp₁.ge hx.1.1, hx.2⟩)
      (fun x hx => (lt_add_one R).trans hx.2) hR, add_zero,
    hn.move hX (hsep _ fun x hx => k₁ x (hq x hx)) (hsep _ fun x hx => k₁ x (hzp x hx)) M₂]

/-- **Copies of a surface in a later slab** slide to an earlier one, past torus ends. -/
theorem IsInvariant.places_eq_of_vanishesOnEnds {n : Counting} (hn : IsInvariant n)
    (hn0 : VanishesOnEnds n) {X : TwistedSpace} (hX : X.IsConnected) {U : Set X.toPiece}
    {E : X.toPiece → ℂ} {τ τ' : X.toPiece → ℝ} (hU : IsOpen U)
    (hUg : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U,
      g • x ∈ U ∧ E (g • x) = E x ∧ τ (g • x) = τ x ∧ τ' (g • x) = τ' x)
    (hE : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ E U) (hE1 : ∀ x ∈ U, ‖E x‖ = 1)
    (hτ : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ τ U) (hτ' : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ τ' U)
    (hττ' : ∀ x ∈ U, 0 < τ x → 1 ≤ τ' x)
    (hc : ∀ a b r, 0 < a → b < 1 → IsCompact {x | x ∈ U ∧ a ≤ τ' x ∧ τ x ≤ b ∧ X.time x ≤ r})
    {S S' : Slab X.toPiece} (hS : S.region = {x | x ∈ U ∧ τ x ∈ Ioo 0 1})
    (hS' : S'.region = {x | x ∈ U ∧ τ' x ∈ Ioo 0 1}) (hSt : ∀ x ∈ S.region, S.time x = τ x)
    (hSt' : ∀ x ∈ S'.region, S'.time x = τ' x) (hES : S.IsAngle E) (hES' : S'.IsAngle E) (m k : ℕ)
    {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hlU : ∀ p ∈ l, ∀ x ∈ p.zeros, x ∈ U → τ' x < slotTime (4 * k)) :
    n X (S.places k (List.replicate m ⟨E, hES⟩) ++ l) =
      n X (S'.places k (List.replicate m ⟨E, hES'⟩) ++ l) := by
  induction m generalizing k l with
  | zero => rfl
  | succ m ih =>
    have hst := slot_mem (Nat.lt_succ_self (4 * k))
    have hst' : slotTime (4 * k + 1) < slotTime (4 * (k + 1)) := slotTime_lt (by lia)
    set s := slotTime (4 * k)
    set t := slotTime (4 * k + 1)
    -- the surfaces of a list with others
    have hτ0 : ∀ x ∈ U, τ' x < 1 → τ x ≤ 0 := fun x hx h => not_lt.1 fun h1 =>
      (hττ' x hx h1).not_gt h
    have hfree : ∀ {l : List (Place X.toPiece)} {k}, (∀ p ∈ l, ∀ x ∈ p.zeros, x ∈ U →
        τ' x < slotTime (4 * k)) → S.IsFree l (slotTime (4 * k)) 1 := fun hl p hp x hx hxS ht => by
      have h1 := hSt x hxS
      rw [hS] at hxS
      have h2 := hl p hp x hx hxS.1
      linarith [hττ' x hxS.1 hxS.2.1, (slotTime_mem (4 * ‹ℕ›)).2]
    have hfree' : ∀ {l : List (Place X.toPiece)} {k}, (∀ p ∈ l, ∀ x ∈ p.zeros, x ∈ U →
        τ' x < slotTime (4 * k)) → S'.IsFree l (slotTime (4 * k)) 1 := fun hl p hp x hx hxS ht => by
      have h1 := hSt' x hxS
      rw [hS'] at hxS
      exact (hl p hp x hx hxS.1).not_ge (h1 ▸ ht.1)
    let p := S.place hES hst
    let p' := S'.place hES' hst
    let w := S.places (k + 1) (List.replicate m ⟨E, hES⟩)
    have hp' : ∀ x ∈ p'.zeros, x ∈ U ∧ τ' x ∈ Icc s t := fun x hx => by
      obtain ⟨h1, h2⟩ := Slab.time_mem_of_mem_zeros hES' hst hx
      rw [hSt' x h1] at h2
      rw [hS'] at h1
      exact ⟨h1.1, h2⟩
    have hlp : ∀ q ∈ p' :: l, ∀ x ∈ q.zeros, x ∈ U → τ' x < slotTime (4 * (k + 1)) :=
      fun q hq x hx hxU => by
        rcases List.mem_cons.1 hq with rfl | hq
        · exact (hp' x hx).2.2.trans_lt hst'
        · exact (hlU q hq x hx hxU).trans (slotTime_lt (by lia))
    have hsl : IsSeparated (p' :: l) := List.pairwise_cons.2
      ⟨((hfree' hlU).mono le_rfl hst.2.2.le).disjoint fun _ =>
        Slab.time_mem_of_mem_zeros hES' hst, hl⟩
    have hw : ∀ q ∈ w, ∀ x ∈ q.zeros, x ∈ U ∧ slotTime (4 * (k + 1)) ≤ τ x := fun q hq x hx => by
      have h1 : x ∈ S.region := Slab.region_of_mem_places hq ▸ hx.1
      refine ⟨(hS ▸ h1).1, not_lt.1 fun h2 => ?_⟩
      exact (Slab.IsFree.places_append (w := List.replicate m ⟨E, hES⟩) (l := []) (a := τ x)
        (fun _ h => by simp at h) h2) q (by simpa using hq) x hx h1 (by simp [hSt x h1])
    have hwl : IsSeparated (w ++ l) :=
      Slab.isSeparated_places hl ((hfree hlU).mono (monotone_slotTime (by lia)) le_rfl)
    have h1 : n X (p :: (w ++ l)) = n X (p' :: (w ++ l)) := by
      -- the two steps
      let σ : X.toPiece → ℝ := fun x => stepBetween s t (τ x)
      let σ' : X.toPiece → ℝ := fun x => stepBetween s t (τ' x)
      have hσ : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ σ U :=
        contDiff_stepBetween.contMDiff.comp_contMDiffOn hτ
      have hσ' : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ σ' U :=
        contDiff_stepBetween.contMDiff.comp_contMDiffOn hτ'
      have half : ∀ {u : ℝ}, stepBetween s t u = 1 / 2 → u ∈ Ioo s t := fun {u} h => by
        constructor <;> by_contra h1
        · rw [stepBetween_of_le hst.2.1 (not_lt.1 h1)] at h
          norm_num at h
        · rw [stepBetween_of_ge hst.2.1 (not_lt.1 h1)] at h
          norm_num at h
      have hmem : ∀ x ∈ U, 1 / 2 ∈ uIcc (σ x) (σ' x) → s ≤ τ' x ∧ τ x ≤ t := fun x hx h => by
        constructor <;> by_contra! h1
        · simp only [σ, σ', stepBetween_of_le hst.2.1 h1.le, stepBetween_of_le hst.2.1
            ((hτ0 x hx (h1.trans (hst.2.1.trans hst.2.2))).trans hst.1.le)] at h
          norm_num at h
        · simp only [σ, σ', stepBetween_of_ge hst.2.1 h1.le, stepBetween_of_ge hst.2.1
            (hst.2.2.le.trans (hττ' x hx (hst.1.trans (hst.2.1.trans h1))))] at h
          norm_num at h
      have hT := X.isEndSystem.contMDiff
      obtain ⟨r₁, hr₁⟩ := ((S.isCompact hst.1 hst.2.2).image hT.continuous).bddAbove
      obtain ⟨r₂, hr₂⟩ := ((S'.isCompact hst.1 hst.2.2).image hT.continuous).bddAbove
      have hin : ∀ x ∈ U, σ x = 1 / 2 → x ∈ S.region ∧ S.time x ∈ Icc s t := fun x hx h => by
        have h1 := half h
        have h2 : x ∈ S.region := by
          rw [hS]
          exact ⟨hx, hst.1.trans h1.1, h1.2.trans hst.2.2⟩
        exact ⟨h2, hSt x h2 ▸ Ioo_subset_Icc_self h1⟩
      have hin' : ∀ x ∈ U, σ' x = 1 / 2 → x ∈ S'.region ∧ S'.time x ∈ Icc s t := fun x hx h => by
        have h1 := half h
        have h2 : x ∈ S'.region := by
          rw [hS']
          exact ⟨hx, hst.1.trans h1.1, h1.2.trans hst.2.2⟩
        exact ⟨h2, hSt' x h2 ▸ Ioo_subset_Icc_self h1⟩
      refine hn.eq_of_vanishesOnEnds hn0 hX (σ := σ) (σ' := σ') (r := max r₁ r₂) hU
        (fun g x hx => ?_) hE hE1 hσ hσ' (fun x hx h => ?_) (fun r => ?_)
        (fun x hx => (hS.subset hx).1) (fun x hx => (hS'.subset hx).1) (fun x hx => ?_)
        (fun x hx => ?_) (fun x hx h => (hin x hx h).1) (fun x hx h => (hin' x hx h).1) ?_ ?_
      · obtain ⟨h1, h2, h3, h4⟩ := hUg g x hx
        exact ⟨h1, h2, by simp only [σ, h3], by simp only [σ', h4]⟩
      · rcases h with h | h
        · exact (hr₁ (mem_image_of_mem _ (hin x hx h))).trans (le_max_left _ _)
        · exact (hr₂ (mem_image_of_mem _ (hin' x hx h))).trans (le_max_right _ _)
      · have hK := hc s t r hst.1 hst.2.2
        have h1 : {x | x ∈ U ∧ 1 / 2 ∈ uIcc (σ x) (σ' x) ∧ X.time x ≤ r} =
            {x | x ∈ U ∧ s ≤ τ' x ∧ τ x ≤ t ∧ X.time x ≤ r} ∩
              (fun x => (σ x, σ' x)) ⁻¹' {w | min w.1 w.2 ≤ 1 / 2 ∧ 1 / 2 ≤ max w.1 w.2} := by
          ext x
          exact ⟨fun h => ⟨⟨h.1, (hmem x h.1 h.2.1).1, (hmem x h.1 h.2.1).2, h.2.2⟩, h.2.1⟩,
            fun h => ⟨h.1.1, h.2, h.1.2.2.2⟩⟩
        rw [h1]
        refine hK.of_isClosed_subset (((hσ.continuousOn.prodMk hσ'.continuousOn).mono fun x hx =>
          hx.1).preimage_isClosed_of_isClosed hK.isClosed ?_) inter_subset_left
        exact (isClosed_le (continuous_fst.min continuous_snd) continuous_const).inter
          (isClosed_le continuous_const (continuous_fst.max continuous_snd))
      · show S.placeFun E s t x = _
        rw [Slab.placeFun, hSt x hx]
      · show S'.placeFun E s t x = _
        rw [Slab.placeFun, hSt' x hx]
      · exact hwl
      · intro q hq x hx hxU h
        obtain ⟨h1, h2⟩ := hmem x hxU h
        rcases List.mem_append.1 hq with hq | hq
        · exact h2.not_gt (hst'.trans_le (hw q hq x hx).2)
        · exact (hlU q hq x hx hxU).not_ge h1
    have hsp : IsSeparated (p' :: (w ++ l)) := by
      refine List.pairwise_cons.2 ⟨fun q hq => ?_, hwl⟩
      rcases List.mem_append.1 hq with hq | hq
      · refine disjoint_left.2 fun x hx hxq => ?_
        obtain ⟨h1, h2⟩ := hw q hq x hxq
        linarith [(hp' x hx).2.2, hττ' x h1 ((slotTime_mem _).1.trans_le h2)]
      · exact (List.pairwise_cons.1 hsl).1 q hq
    calc n X (S.places k (List.replicate (m + 1) ⟨E, hES⟩) ++ l)
        = n X (p' :: (w ++ l)) := h1
      _ = n X (w ++ p' :: l) := hn.perm hX hsp List.perm_middle.symm
      _ = n X (S'.places (k + 1) (List.replicate m ⟨E, hES'⟩) ++ p' :: l) := ih _ hsl hlp
      _ = _ := hn.perm hX (Slab.isSeparated_places hsl (hfree' hlp)) List.perm_middle

end FurtherProofs.PropertyP
