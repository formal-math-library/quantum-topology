/-
Webs drawn with straight segments are labelled plane graphs in a strip.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Ladders
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.StraightWebs
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.Words
import Canon.Lemmas.Skein.Spider.PlaneGraph.BentGraph

/-!
# Webs drawn with straight segments in a strip

* `FoamCat.Sl2.exists_chart`: the chart of the strip.
* `FoamCat.Sl2.ThickSegments.HasEnds.hasUprights`: the ends of the web.
* `FoamCat.Sl2.ThickSegments.IsWebBetween.exists_isStripGraph`: **webs drawn with straight segments
  are labelled plane graphs in a strip.**
-/

open Set Filter Topology Jordan Skein Skein.PlanarWebSignature Skein.WebDrawing

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {ℓ ℓ₁ : Labels m} {X : ℤ → ℤ}

/-- A homeomorphism from the plane to the complex numbers that keeps the order of the heights and of
the points on horizontal lines. Far above it is `θ` on these lines, far below `η`, and in between it
moves the points to the right. -/
theorem exists_chart (η θ : ℝ ≃o ℝ) (B : ℝ) {r R : ℝ} (hr : r < R) :
    ∃ (Λ : (ℝ × ℝ) ≃ₜ ℂ) (a b : ℝ), 0 < a ∧ a * r + b = -5 / 4 ∧ a * R + b = -3 / 4 ∧
      (∀ z, (Λ z).im = a * z.2 + b) ∧ (∀ z w, z.2 = w.2 → z.1 < w.1 → (Λ z).re < (Λ w).re) ∧
      (∀ z, -1 / 2 ≤ (Λ z).im → (Λ z).re = θ z.1) ∧
      (∀ z, (Λ z).im ≤ -3 / 2 → (Λ z).re = η z.1) ∧
      ∀ z, B ≤ z.1 → (R ≤ z.2 → 0 ≤ θ z.1) → (z.2 ≤ r → 0 ≤ η z.1) → 0 ≤ (Λ z).re := by
  obtain ⟨Λ, hΛ⟩ := exists_blend η θ
  have hR := sub_pos.2 hr
  obtain ⟨C, hC₀, hC₁, hC₂⟩ : ∃ C, 0 ≤ C ∧ 0 ≤ η B + C ∧ 0 ≤ θ B + C :=
    ⟨|η B| + |θ B|, by positivity, by linarith [neg_abs_le (η B), abs_nonneg (θ B)],
      by linarith [neg_abs_le (θ B), abs_nonneg (η B)]⟩
  -- the shift to the right at a height of the strip between `-2` and `0`
  let β (y : ℝ) : ℝ := C * max 0 (min 1 (min (y + 3) (1 - y)))
  have hβ : Continuous β := by fun_prop
  let a : ℝ := 1 / (2 * (R - r))
  let b : ℝ := -3 / 4 - a * R
  have ha : 0 < a := by positivity
  have har : a * (R - r) = 1 / 2 := by
    simp only [a]
    field_simp
  let y (z : ℝ × ℝ) : ℝ := 4 * (a * z.2 + b) + 3
  have hmk {X : Type} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
      Continuous fun x => (⟨f x, g x⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
  have hy : Continuous y := by fun_prop
  let Φ : (ℝ × ℝ) ≃ₜ ℂ :=
    { toFun := fun z => ⟨(Λ ⟨z.1, y z⟩).re + β (y z), a * z.2 + b⟩
      invFun := fun w => ((Λ.symm ⟨w.re - β (4 * w.im + 3), 4 * w.im + 3⟩).re, (w.im - b) / a)
      left_inv := fun z => by
        have : Λ.symm ⟨(Λ ⟨z.1, y z⟩).re, y z⟩ = ⟨z.1, y z⟩ := by
          rw [Λ.symm_apply_eq, hΛ]
        simp only [add_sub_cancel_right]
        change ((Λ.symm ⟨(Λ ⟨z.1, y z⟩).re + β (y z) - β (y z), y z⟩).re, _) = z
        rw [add_sub_cancel_right, this, mul_div_cancel_left₀ _ ha.ne']
      right_inv := fun w => by
        obtain ⟨u, hu⟩ := Λ.surjective ⟨w.re - β (4 * w.im + 3), 4 * w.im + 3⟩
        have hw : a * ((w.im - b) / a) + b = w.im := by
          rw [mul_div_cancel₀ _ ha.ne', sub_add_cancel]
        have hu' : u.im = 4 * w.im + 3 := by
          have := congrArg Complex.im hu
          rwa [hΛ] at this
        simp only [← hu, Λ.symm_apply_apply, y, hw]
        rw [← hu', show (⟨u.re, u.im⟩ : ℂ) = u from rfl, hu, hu', sub_add_cancel]
      continuous_toFun := hmk (((Complex.continuous_re.comp (Λ.continuous.comp
        (hmk continuous_fst hy)))).add (hβ.comp hy)) (by fun_prop)
      continuous_invFun := ((Complex.continuous_re.comp (Λ.symm.continuous.comp
        (hmk (by fun_prop) (by fun_prop))))).prodMk (by fun_prop) }
  have hΦ (z : ℝ × ℝ) : Φ z = ⟨(1 - ramp (-2) (y z)) * η z.1 + ramp (-2) (y z) * θ z.1 + β (y z),
      a * z.2 + b⟩ := by
    change (⟨(Λ _).re + _, _⟩ : ℂ) = _
    rw [hΛ]
  have hβ₀ (z : ℝ × ℝ) : 0 ≤ β (y z) := mul_nonneg hC₀ (le_max_left _ _)
  have hβ₁ {y : ℝ} (hy : y ≤ -3 ∨ 1 ≤ y) : β y = 0 := by
    have : min (y + 3) (1 - y) ≤ 0 := by
      rcases hy with hy | hy
      exacts [(min_le_left _ _).trans (by linarith), (min_le_right _ _).trans (by linarith)]
    simp only [β]
    rw [max_eq_left ((min_le_right _ _).trans this), mul_zero]
  have hge (z : ℝ × ℝ) (hz : R ≤ z.2) : (Φ z).re = θ z.1 + β (y z) := by
    have := mul_le_mul_of_nonneg_left hz ha.le
    rw [hΦ, ramp_of_ge (by simp only [y, b]; linarith)]
    ring
  have hle (z : ℝ × ℝ) (hz : z.2 ≤ r) : (Φ z).re = η z.1 + β (y z) := by
    have := mul_le_mul_of_nonneg_left hz ha.le
    rw [hΦ, ramp_of_le (by simp only [y, b]; linarith)]
    ring
  refine ⟨Φ, a, b, ha, by simp only [b]; linarith, by simp only [b]; linarith, fun z => rfl,
    fun z w h h' => ?_, fun z hz => ?_, fun z hz => ?_, fun z h₁ h₂ h₃ => ?_⟩
  · have h₁ := η.lt_iff_lt.2 h'
    have h₂ := θ.lt_iff_lt.2 h'
    have hy' : y z = y w := by simp only [y, h]
    obtain ⟨h₃, h₄⟩ := ramp_mem (-2) (y w)
    rw [hΦ, hΦ, hy']
    refine add_lt_add_left ?_ _
    rcases h₃.eq_or_lt with h | h
    · rw [← h]
      linarith
    · nlinarith
  · have hz : -1 / 2 ≤ a * z.2 + b := hz
    rw [hge z (le_of_mul_le_mul_left (by simp only [b] at hz; linarith) ha), hβ₁ (.inr ?_),
      add_zero]
    simp only [y]
    linarith
  · have hz : a * z.2 + b ≤ -3 / 2 := hz
    rw [hle z (le_of_mul_le_mul_left (by simp only [b] at hz; linarith) ha), hβ₁ (.inl ?_),
      add_zero]
    simp only [y]
    linarith
  · rcases le_or_gt R z.2 with h | h
    · rw [hge z h]
      exact add_nonneg (h₂ h) (hβ₀ z)
    rcases le_or_gt z.2 r with h' | h'
    · rw [hle z h']
      exact add_nonneg (h₃ h') (hβ₀ z)
    have h₄ := mul_lt_mul_of_pos_left h ha
    have h₅ := mul_lt_mul_of_pos_left h' ha
    have hC : β (y z) = C := by
      have h₆ : 1 ≤ min (y z + 3) (1 - y z) := by
        simp only [y, b]
        exact le_min (by linarith) (by linarith)
      simp only [β]
      rw [min_eq_left h₆, max_eq_right zero_le_one, mul_one]
    have h₆ := η.monotone h₁
    have h₇ := θ.monotone h₁
    obtain ⟨h₈, h₉⟩ := ramp_mem (-2) (y z)
    rw [hΦ, hC]
    simp only
    nlinarith

/-- The strands of a sequence of labels are at the places of the labels that are not zero. -/
theorem exists_place_iff (hX : StrictMono X)
    (h : level X (wordLabels (ladderWord ℓ)) = AllWebs.labelLevel ℓ) {x : ℝ} :
    (∃ s : Fin m, ℓ s ≠ 0 ∧ x = s + 1) ↔ ∃ k < (ladderWord ℓ).length, x = X (k : ℕ) := by
  have key (i : ℤ) : (∃ s : Fin m, ℓ s ≠ 0 ∧ i = s + 1) ↔
      ∃ k < (ladderWord ℓ).length, i = X (k : ℕ) := by
    have h₁ := level_ne_iff (t := wordLabels (ladderWord ℓ)) (i := i) hX (by
      simp [wordLabels_ladderWord])
    rw [length_wordLabels, h] at h₁
    rw [← h₁]
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
    rw [add_sub_cancel_right]
    constructor
    · rintro ⟨s, hs, hi⟩
      obtain rfl : i = s := by omega
      rw [AllWebs.labelLevel_succ]
      simpa [eq_comm] using hs
    · intro hi
      obtain ⟨s, rfl⟩ | hi' := AllWebs.upright_cases m i
      · rw [AllWebs.labelLevel_succ] at hi
        exact ⟨s, by simpa [eq_comm] using hi, rfl⟩
      · exact absurd (AllWebs.labelLevel_succ_of_notMem ℓ hi').symm hi
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨k, hk, h⟩ := (key (s + 1)).1 ⟨s, hs, rfl⟩
    exact ⟨k, hk, by exact_mod_cast h⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨s, hs, h⟩ := (key (X k)).2 ⟨k, hk, rfl⟩
    exact ⟨s, hs, by exact_mod_cast h⟩

/-- The colour of a strand is its label. -/
theorem label_eq (hX : StrictMono X)
    (h : level X (wordLabels (ladderWord ℓ)) = AllWebs.labelLevel ℓ) {k : ℕ}
    {c : webSignature.Colour} (hc : (ladderWord ℓ)[k]? = some c) {s : Fin m} (hs : X k = s + 1) :
    c.1 = (ℓ s : ℕ) := by
  have := level_sub hX (t := wordLabels (ladderWord ℓ)) (k := k) (c := c.1)
    (List.getElem?_map.trans (congrArg (Option.map Subtype.val) hc))
  rw [h, hs, add_sub_cancel_right, AllWebs.labelLevel_succ] at this
  rw [← this]
  ring

namespace ThickSegments

variable {S : ThickSegments} {A : Set ℝ}

/-- Uprights of a web are carried onto uprights of a labelled plane graph. -/
theorem HasEnds.hasUprights (hS : S.IsWebBetween ℓ ℓ₁) {ℓ' : Labels m} (h : S.HasEnds ℓ' A)
    (hA : A.OrdConnected) (hX : StrictMono X)
    (hℓ : level X (wordLabels (ladderWord ℓ')) = AllWebs.labelLevel ℓ') {ζ : ℝ ≃o ℝ}
    (hζ : ∀ k : ℤ, ζ (X k) = k) {Λ : (ℝ × ℝ) ≃ₜ ℂ} {a b : ℝ} (ha : 0 < a)
    (him : ∀ z, (Λ z).im = a * z.2 + b)
    {ν : ℂ → ℂ → Set (webSignature.Colour ⊕ webSignature.Vertex)}
    (h₁ : ∀ p q c, .inl c ∈ ν (Λ p) (Λ q) ↔ ∃ e, ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
      S.point e s = p ∧ S.point e t = q ∧
        (s < t ∧ c = hS.colour e ∨ t < s ∧ c = webSignature.dual (hS.colour e)))
    (h₂ : ∀ p q v, .inr v ∈ ν (Λ p) (Λ q) →
      ∃ e f, p ∈ S.carrier e ∧ p ∈ S.carrier f ∧ S.thickness e ≠ S.thickness f)
    {A' : Set ℝ} (hre : ∀ z, (Λ z).im ∈ A' → (Λ z).re = ζ z.1)
    (hA' : ∀ z, (Λ z).im ∈ A' → ∀ᶠ y in 𝓝 z.2, y ∈ A) :
    HasUprights (ladderWord ℓ') (Λ '' S.support) ν A' := by
  have hmem (p : ℝ × ℝ) (hp : (Λ p).im ∈ A') :
      p ∈ S.support ↔ ∃ k < (ladderWord ℓ').length, (Λ p).re = (k : ℕ) := by
    rw [h.mem_support_iff (hA' p hp).self_of_nhds, exists_place_iff hX hℓ, hre p hp]
    refine exists_congr fun k => and_congr_right fun _ => ?_
    rw [← ζ.injective.eq_iff, hζ, Int.cast_natCast]
  refine ⟨fun z hz => ?_, fun k c hc z hk hz => ?_⟩
  · obtain ⟨p, rfl⟩ := Λ.surjective z
    rw [Λ.injective.mem_set_image, hmem p hz]
  obtain ⟨p, rfl⟩ := Λ.surjective z
  have hp : p.1 = X k := ζ.injective (by rw [← hre p hz, hk, hζ, Int.cast_natCast])
  have hpA := hA' p hz
  have hcol (e : S.Index) (he : p ∈ S.carrier e) : hS.colour e = webSignature.dual c := by
    obtain ⟨u, hu, rfl⟩ := mem_carrier.1 he
    obtain ⟨-, s, hs, h₃, -⟩ :=
      h.exists_label hA hu.1 le_rfl hu.2 hpA.self_of_nhds hpA.self_of_nhds
    have := label_eq hX hℓ hc (s := s) (by exact_mod_cast hp.symm.trans h₃)
    rw [hs] at this
    exact Subtype.ext (congrArg Neg.neg this.symm)
  have h₃ : ∀ᶠ q in 𝓝 p, q.2 ∈ A ∧ {e | q ∈ S.carrier e} ⊆ {e | p ∈ S.carrier e} :=
    ((continuous_snd.tendsto p).eventually hpA).and
      (hS.isEmbedded.locallyFinite.eventually_subset isClosed_carrier p)
  have h₄ := (Λ.symm.continuous.tendsto (Λ p)).eventually (by rwa [Λ.symm_apply_apply])
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h₄] with w hw hw'
  obtain ⟨q, hq, rfl⟩ := hw
  rw [Λ.symm_apply_apply] at hw'
  have hlt {x y : ℝ × ℝ} : (Λ x).im < (Λ y).im ↔ x.2 < y.2 := by
    rw [him, him, add_lt_add_iff_right, mul_lt_mul_iff_right₀ ha]
  ext (c' | v)
  · rw [h₁]
    simp only [mem_ofPred_eq, hlt, Sum.inl.injEq]
    constructor
    · rintro ⟨e, u, hu, v, hv, rfl, rfl, ⟨huv, rfl⟩ | ⟨huv, rfl⟩⟩
      · exact .inr ⟨h.snd_lt hA hS.isEmbedded hu.1 huv hv.2 hpA.self_of_nhds hw'.1,
          hcol e (mem_carrier.2 ⟨u, hu, rfl⟩)⟩
      · refine .inl ⟨h.snd_lt hA hS.isEmbedded hv.1 huv hu.2 hw'.1 hpA.self_of_nhds, ?_⟩
        rw [hcol e (mem_carrier.2 ⟨u, hu, rfl⟩), webSignature.dual_dual]
    · intro h₅
      obtain ⟨e, he⟩ := mem_iUnion.1 hq
      have he' := hw'.2 he
      obtain ⟨v, hv, rfl⟩ := mem_carrier.1 he
      obtain ⟨u, hu, rfl⟩ := mem_carrier.1 he'
      refine ⟨e, u, hu, v, hv, rfl, rfl, ?_⟩
      rw [hcol e he', webSignature.dual_dual]
      rcases lt_trichotomy u v with huv | rfl | huv
      · have h₆ := h.snd_lt hA hS.isEmbedded hu.1 huv hv.2 hpA.self_of_nhds hw'.1
        exact .inl ⟨huv, (h₅.resolve_left fun h => h₆.not_gt h.1).2⟩
      · simp at h₅
      · have h₆ := h.snd_lt hA hS.isEmbedded hv.1 huv hu.2 hw'.1 hpA.self_of_nhds
        exact .inr ⟨huv, (h₅.resolve_right fun h => h₆.not_gt h.1).2⟩
  · simp only [mem_ofPred_eq, reduceCtorEq, and_false, or_false, iff_false]
    intro h₅
    obtain ⟨e, f, he, hf, hef⟩ := h₂ _ _ _ h₅
    have := congrArg Subtype.val ((hcol e he).trans (hcol f hf).symm)
    exact hef (by simpa [IsWebBetween.colour] using this)

/-- **A web drawn with straight segments is a labelled plane graph in a strip.** The chart keeps the
order of the heights. Far above it carries the upright lines onto each other by `θ`, and far below
by `η`, which carry the places of the strands to their numbers. -/
theorem IsWebBetween.exists_isStripGraph (h : S.IsWebBetween ℓ ℓ₁) {Y : ℤ → ℤ} (hX : StrictMono X)
    (hY : StrictMono Y) (hℓ : level X (wordLabels (ladderWord ℓ)) = AllWebs.labelLevel ℓ)
    (hℓ₁ : level Y (wordLabels (ladderWord ℓ₁)) = AllWebs.labelLevel ℓ₁) {θ η : ℝ ≃o ℝ}
    (hθ : ∀ k : ℤ, θ (X k) = k) (hη : ∀ k : ℤ, η (Y k) = k) :
    ∃ (Λ : (ℝ × ℝ) ≃ₜ ℂ) (a b : ℝ) (ν : ℂ → ℂ → Set (webSignature.Colour ⊕ webSignature.Vertex)),
      0 < a ∧ (∀ z, (Λ z).im = a * z.2 + b) ∧ (∀ z, -1 / 2 ≤ (Λ z).im → (Λ z).re = θ z.1) ∧
      (∀ z, (Λ z).im ≤ -3 / 2 → (Λ z).re = η z.1) ∧
      IsStripGraph (ladderWord ℓ₁) (ladderWord ℓ) (Λ '' S.support) ν ∧
      ∀ e u v, 0 ≤ u → u < v → v ≤ 1 →
        .inl (h.colour e) ∈ ν (Λ (S.point e u)) (Λ (S.point e v)) := by
  obtain ⟨B, hB⟩ := h.bounded
  obtain ⟨R₁, h₁⟩ := h.above
  obtain ⟨r, h₂⟩ := h.below
  obtain ⟨Λ, a, b, ha, har, haR, him, hre, htop, hbot, hpos⟩ :=
    exists_chart η θ (-B) ((lt_add_one r).trans_le (le_max_right R₁ _))
  obtain ⟨ν, h₃, h₄, h₅⟩ := h.exists_isWebPoint ha him hre
  have hpl {ℓ' : Labels m} {A : Set ℝ} (h' : S.HasEnds ℓ' A) {Z : ℤ → ℤ} (hZ : StrictMono Z)
      (hℓ' : level Z (wordLabels (ladderWord ℓ')) = AllWebs.labelLevel ℓ') {ζ : ℝ ≃o ℝ}
      (hζ : ∀ k : ℤ, ζ (Z k) = k) {z : ℝ × ℝ} (hz : z ∈ S.support) (hz' : z.2 ∈ A) :
      0 ≤ ζ z.1 := by
    obtain ⟨k, -, hk⟩ := (exists_place_iff hZ hℓ').1 ((h'.mem_support_iff hz').1 hz)
    rw [hk, hζ]
    exact_mod_cast k.zero_le
  refine ⟨Λ, a, b, ν, ha, him, htop, hbot, ⟨?_, ?_, ?_, ?_, ?_⟩, fun e u v h0 huv h1 =>
    (h₃ _ _ _).2 ⟨e, u, ⟨h0, huv.le.trans h1⟩, v, ⟨h0.trans huv.le, h1⟩, rfl, rfl,
      .inl ⟨huv, rfl⟩⟩⟩
  · have hcl : IsClosed S.support :=
      h.isEmbedded.locallyFinite.isClosed_iUnion isClosed_carrier
    refine ((isCompact_Icc (a := (-B, (-2 - b) / a)) (b := (B, -b / a))).image
      Λ.continuous).of_isClosed_subset ((Λ.isClosedMap _ hcl).inter
        (isClosed_Icc.preimage Complex.continuous_im)) ?_
    rintro _ ⟨⟨z, hz, rfl⟩, hz'⟩
    obtain ⟨h₆, h₇⟩ := abs_le.1 (hB z hz)
    rw [mem_ofPred_eq, him] at hz'
    refine mem_image_of_mem _ ⟨⟨h₆, ?_⟩, ⟨h₇, ?_⟩⟩
    · exact (div_le_iff₀ ha).2 (by linarith [hz'.1])
    · exact (le_div_iff₀ ha).2 (by linarith [hz'.2])
  · rintro _ ⟨z, hz, rfl⟩
    refine (by norm_num : (-1 / 2 : ℝ) ≤ 0).trans (hpos z (abs_le.1 (hB z hz)).1 (fun h' => ?_)
      fun h' => hpl h₂ hY hℓ₁ hη hz h')
    exact hpl h₁ hX hℓ hθ hz ((le_max_left _ _).trans h')
  · rintro _ ⟨z, hz, rfl⟩ hz'
    exact h₅ z hz hz'.2
  · refine h₁.hasUprights h ordConnected_Ici hX hℓ hθ ha him h₃ h₄ htop fun z hz => ?_
    have hz : -1 / 2 ≤ a * z.2 + b := him z ▸ hz
    exact Ici_mem_nhds ((le_max_left _ _).trans_lt
      (lt_of_mul_lt_mul_left (by linarith : a * max R₁ (r + 1) < _) ha.le))
  · refine h₂.hasUprights h ordConnected_Iic hY hℓ₁ hη ha him h₃ h₄ hbot fun z hz => ?_
    have hz : a * z.2 + b ≤ -3 / 2 := him z ▸ hz
    exact Iic_mem_nhds (lt_of_mul_lt_mul_left (by linarith : _ < a * r) ha.le)

end ThickSegments

end FoamCat.Sl2
