/-
Webs drawn with straight segments between two sequences of labels.
-/
import Canon.FoamCategories.Sl2.LadderWeb
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.CarriedStrands
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.Signature
import Canon.Lemmas.Skein.Spider.PlaneGraph.Levels
import Canon.Lemmas.Skein.Spider.PlaneGraph.Segments
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Webs drawn with straight segments

* `FoamCat.Sl2.ThickSegments.IsWebBetween`: webs drawn with straight segments between two sequences
  of labels.
* `FoamCat.Sl2.ThickSegments.IsWebBetween.exists_isWebPoint`: **they are labelled plane graphs.**
-/

open Set Filter Topology Skein Skein.PlanarWebSignature

namespace FoamCat.Sl2

/-- Three labels that add up to zero are those of a vertex. -/
theorem exists_legs_eq {c₀ c₁ c₂ : webSignature.Colour} (h : c₀.1 + c₁.1 + c₂.1 = 0) :
    ∃ v, webSignature.legs v = [c₀, c₁, c₂] := by
  have key (c : webSignature.Colour) : c.1 = -2 ∨ c.1 = -1 ∨ c.1 = 1 ∨ c.1 = 2 := by
    have h₁ := abs_le.1 c.2.2
    have h₂ := c.2.1
    generalize c.1 = x at *
    omega
  obtain ⟨x, hx⟩ := c₀
  obtain ⟨y, hy⟩ := c₁
  obtain ⟨z, hz⟩ := c₂
  obtain rfl : z = -(x + y) := by
    have h : x + y + z = 0 := h
    omega
  rcases key ⟨x, hx⟩ with rfl | rfl | rfl | rfl <;>
    rcases key ⟨y, hy⟩ with rfl | rfl | rfl | rfl <;>
      first | exact absurd hz (by decide) | exact ⟨(1, 0), rfl⟩ | exact ⟨(1, 1), rfl⟩ |
        exact ⟨(1, 2), rfl⟩ | exact ⟨(-1, 0), rfl⟩ | exact ⟨(-1, 1), rfl⟩ | exact ⟨(-1, 2), rfl⟩

namespace ThickSegments

variable {m : ℕ}

/-- In the heights `A` the segments are uprights with the labels `ℓ`, directed downwards. The
upright number `s` is at the place `s + 1`; there is none if its label is `0`. -/
def HasEnds (S : ThickSegments) (ℓ : Labels m) (A : Set ℝ) : Prop :=
  ∀ k p q, S.Leads k {z | z.2 ∈ A} p q ↔ p.2 ∈ A ∧ q.2 ∈ A ∧ q.2 ≤ p.2 ∧
    ∃ s : Fin m, ℓ s ≠ 0 ∧ (ℓ s : ℕ) = k ∧ p.1 = s + 1 ∧ q.1 = s + 1

/-- **Webs drawn with straight segments** between two sequences of labels: directed segments
labelled `1` or `2` that meet only in common ends. Two or three segments meet at every end, and what
comes in goes out. Far above and far below there are only the uprights with the given labels. -/
structure IsWebBetween (S : ThickSegments) (ℓ ℓ₁ : Labels m) : Prop where
  /-- The segments meet only in common ends. -/
  isEmbedded : S.IsEmbedded
  /-- The labels are `1` and `2`. -/
  thickness_eq : ∀ e, S.thickness e = 1 ∨ S.thickness e = 2
  /-- Two or three segments meet at every end. -/
  degree : ∀ z ∈ range S.tail ∪ range S.head,
    {e | S.tail e = z ∨ S.head e = z}.ncard = 2 ∨ {e | S.tail e = z ∨ S.head e = z}.ncard = 3
  /-- What comes in goes out. -/
  flow : ∀ z, ∑ᶠ e ∈ {e | S.head e = z}, S.thickness e = ∑ᶠ e ∈ {e | S.tail e = z}, S.thickness e
  /-- The web does not go on to the left or to the right. -/
  bounded : ∃ R, ∀ z ∈ S.support, |z.1| ≤ R
  /-- Far above there are the uprights of the first sequence. -/
  above : ∃ R, S.HasEnds ℓ (Ici R)
  /-- Far below there are the uprights of the second sequence. -/
  below : ∃ R, S.HasEnds ℓ₁ (Iic R)

variable {S : ThickSegments} {ℓ ℓ₁ : Labels m} {A : Set ℝ} {e : S.Index} {u v : ℝ}

/-- The points of uprights. -/
theorem HasEnds.mem_support_iff (h : S.HasEnds ℓ A) {z : ℝ × ℝ} (hz : z.2 ∈ A) :
    z ∈ S.support ↔ ∃ s : Fin m, ℓ s ≠ 0 ∧ z.1 = s + 1 := by
  constructor
  · intro hz'
    obtain ⟨e, he⟩ := mem_iUnion.1 hz'
    obtain ⟨s, hs, rfl⟩ := mem_carrier.1 he
    obtain ⟨-, -, -, s', h₁, -, h₂, -⟩ := (h _ _ _).1 (.single ⟨e, s, s, rfl, hs.1, le_rfl, hs.2,
      rfl, rfl, fun u hu => by rwa [le_antisymm hu.2 hu.1]⟩)
    exact ⟨s', h₁, h₂⟩
  · rintro ⟨s, h₁, h₂⟩
    obtain ⟨w, ⟨e, u, v, -, h₃, h₄, h₅, rfl, -, -⟩, -⟩ :=
      Relation.TransGen.head'_iff.1 ((h (ℓ s) z z).2 ⟨hz, hz, le_rfl, s, h₁, rfl, h₂, h₂⟩)
    exact mem_iUnion.2 ⟨e, mem_carrier.2 ⟨u, ⟨h₃, h₄.trans h₅⟩, rfl⟩⟩

/-- The segments of uprights are directed downwards and have the label of the upright. -/
theorem HasEnds.exists_label (h : S.HasEnds ℓ A) (hA : A.OrdConnected) (h0 : 0 ≤ u) (huv : u ≤ v)
    (h1 : v ≤ 1) (hu : (S.point e u).2 ∈ A) (hv : (S.point e v).2 ∈ A) :
    (S.point e v).2 ≤ (S.point e u).2 ∧ ∃ s : Fin m, (ℓ s : ℕ) = S.thickness e ∧
      (S.point e u).1 = s + 1 ∧ (S.point e v).1 = s + 1 := by
  have hw (w : ℝ) (hw : w ∈ Icc u v) : (S.point e w).2 ∈ A := by
    refine hA.uIcc_subset hu hv ?_
    simp only [point, AffineMap.snd_lineMap, AffineMap.lineMap_apply_ring']
    rcases le_total (S.tail e).2 (S.head e).2 with h' | h'
    · exact mem_uIcc_of_le (by nlinarith [hw.1]) (by nlinarith [hw.2])
    · exact mem_uIcc_of_ge (by nlinarith [hw.2]) (by nlinarith [hw.1])
  obtain ⟨-, -, h₁, s, -, h₂⟩ := (h _ _ _).1 (.single ⟨e, u, v, rfl, h0, huv, h1, rfl, rfl, hw⟩)
  exact ⟨h₁, s, h₂⟩

/-- They are not horizontal. -/
theorem HasEnds.snd_lt (h : S.HasEnds ℓ A) (hA : A.OrdConnected) (hS : S.IsEmbedded) (h0 : 0 ≤ u)
    (huv : u < v) (h1 : v ≤ 1) (hu : (S.point e u).2 ∈ A) (hv : (S.point e v).2 ∈ A) :
    (S.point e v).2 < (S.point e u).2 := by
  obtain ⟨h₁, s, -, h₂, h₃⟩ := h.exists_label hA h0 huv.le h1 hu hv
  exact h₁.lt_of_ne fun h₄ => huv.ne (hS.point_injective e (Prod.ext (h₂.trans h₃.symm) h₄.symm))

/-- A segment that contains an end of a segment ends there. -/
theorem IsEmbedded.eq_or_eq (h : S.IsEmbedded) {z : ℝ × ℝ} (hz : z ∈ range S.tail ∪ range S.head)
    (he : z ∈ S.carrier e) : S.tail e = z ∨ S.head e = z := by
  obtain ⟨f, hf⟩ : ∃ f, S.tail f = z ∨ S.head f = z := by
    rcases hz with ⟨f, hf⟩ | ⟨f, hf⟩
    exacts [⟨f, .inl hf⟩, ⟨f, .inr hf⟩]
  by_cases hef : e = f
  · exact hef ▸ hf
  · have hf' : z ∈ S.carrier f := by
      rcases hf with rfl | rfl
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    exact (h.meet e f hef ⟨he, hf'⟩).1.imp Eq.symm Eq.symm

namespace IsWebBetween

variable (h : S.IsWebBetween ℓ ℓ₁)
include h

/-- The colour of a segment, read in its direction. -/
def colour (e : S.Index) : webSignature.Colour :=
  ⟨-S.thickness e, by rcases h.thickness_eq e with h | h <;> simp [h]⟩

/-- The legs at an end: two or three, and their labels read away from the end add up to zero. -/
theorem exists_legs {z : ℝ × ℝ} (hz : z ∈ range S.tail ∪ range S.head) :
    ∃ (F : Finset S.Index) (σ : S.Index → Bool), (F.card = 2 ∨ F.card = 3) ∧
      (∀ m : S.Index × Bool, z ∈ S.carrier m.1 ∧ (bif m.2 then S.head m.1 else S.tail m.1) ≠ z ↔
        ∃ e ∈ F, (e, σ e) = m) ∧
      ∑ e ∈ F, (tint h.colour (e, σ e)).1 = 0 := by
  classical
  have hF : {e | S.tail e = z ∨ S.head e = z}.Finite :=
    finite_of_ncard_ne_zero (by have := h.degree z hz; omega)
  have hth (e : S.Index) := h.isEmbedded.tail_ne_head e
  refine ⟨hF.toFinset, fun e => decide (S.tail e = z), ?_, fun m => ?_, ?_⟩
  · rw [← ncard_eq_toFinset_card _ hF]
    exact h.degree z hz
  · obtain ⟨e, σ⟩ := m
    simp only [Finite.mem_toFinset, mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨he, hne⟩
      have := h.isEmbedded.eq_or_eq hz he
      refine ⟨e, this, rfl, ?_⟩
      cases σ
      · exact decide_eq_false hne
      · exact decide_eq_true (this.resolve_right hne)
    · rintro ⟨e, he, rfl, rfl⟩
      by_cases ht : S.tail e = z
      · exact ⟨ht ▸ left_mem_segment ℝ _ _, by simpa [ht] using fun h => hth e (ht.trans h.symm)⟩
      · exact ⟨he.resolve_left ht ▸ right_mem_segment ℝ _ _, by simp [ht]⟩
  · have key (f : S.Index → ℝ × ℝ) (hf : ∀ e, f e = z → S.tail e = z ∨ S.head e = z) :
        (∑ᶠ e ∈ {e | f e = z}, S.thickness e : ℕ) =
          ∑ e ∈ hF.toFinset, (if f e = z then S.thickness e else 0 : ℤ) := by
      rw [finsum_mem_eq_sum_of_subset (t := hF.toFinset.filter (f · = z)) _
        (fun e he => by simpa using ⟨hf e he.1, he.1⟩) (fun e he => by simp at he; exact he.2),
        Finset.sum_filter]
      push_cast
      rfl
    have := congrArg (Nat.cast : ℕ → ℤ) (h.flow z)
    rw [key _ fun _ => .inr, key _ fun _ => .inl, ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
    refine (Finset.sum_congr rfl fun e he => ?_).trans this
    have he : S.tail e = z ∨ S.head e = z := by simpa using he
    by_cases ht : S.tail e = z
    · rw [if_pos ht, if_neg fun h => hth e (ht.trans h.symm), zero_sub]
      exact congrArg (fun b => (tint h.colour (e, b)).1) (decide_eq_true ht)
    · rw [if_neg ht, if_pos (he.resolve_left ht), sub_zero]
      exact (congrArg (fun b => (tint h.colour (e, b)).1) (decide_eq_false ht)).trans (neg_neg _)

/-- Every point is a point of a strand or a vertex. -/
theorem strand_or_vertex (κ : (ℝ × ℝ) ≃ᵃ[ℝ] ℂ) {z : ℝ × ℝ} (hz : z ∈ S.support) :
    (∃ l₀ l₁ : S.Index × Bool, l₀ ≠ l₁ ∧
      tint h.colour l₁ = webSignature.dual (tint h.colour l₀) ∧
      ∀ m : S.Index × Bool, z ∈ S.carrier m.1 ∧
        tip (fun e => κ (S.tail e)) (fun e => κ (S.head e)) m ≠ κ z ↔ m = l₀ ∨ m = l₁) ∨
      ∃ l : Fin 3 → S.Index × Bool, Function.Injective l ∧
        (∀ σ : Equiv.Perm (Fin 3), ∃ v,
          webSignature.legs v = List.ofFn fun k => tint h.colour (l (σ k))) ∧
        ∀ m : S.Index × Bool, z ∈ S.carrier m.1 ∧
          tip (fun e => κ (S.tail e)) (fun e => κ (S.head e)) m ≠ κ z ↔ ∃ k, l k = m := by
  classical
  have htip (m : S.Index × Bool) : tip (fun e => κ (S.tail e)) (fun e => κ (S.head e)) m ≠ κ z ↔
      (bif m.2 then S.head m.1 else S.tail m.1) ≠ z := by
    rcases m with ⟨e, - | -⟩ <;> exact κ.injective.ne_iff
  simp only [htip]
  by_cases he : z ∈ range S.tail ∪ range S.head
  · obtain ⟨F, τ, hF, hl, hs⟩ := h.exists_legs he
    rcases hF with hF | hF
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hF
      rw [Finset.sum_pair hxy] at hs
      refine .inl ⟨(x, τ x), (y, τ y), fun h' => hxy (congrArg Prod.fst h'), Subtype.ext ?_,
        fun m => ?_⟩
      · exact eq_neg_of_add_eq_zero_right hs
      · rw [hl]
        simp [eq_comm]
    · obtain ⟨x, y, w, hxy, hxw, hyw, rfl⟩ := Finset.card_eq_three.1 hF
      let e : Fin 3 → S.Index := ![x, y, w]
      have he : Function.Injective e := by
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          first | rfl | exact absurd hij ‹_› | exact absurd hij.symm ‹_›
      refine .inr ⟨fun k => (e k, τ (e k)), fun i j hij => he (congrArg Prod.fst hij), fun σ => ?_,
        fun m => ?_⟩
      · have hs : ∑ k, (tint h.colour (e (σ k), τ (e (σ k)))).1 = 0 := by
          rw [Equiv.sum_comp σ fun k => (tint h.colour (e k, τ (e k))).1, Fin.sum_univ_three]
          simpa [hxy, hxw, hyw, add_assoc, e] using hs
        rw [Fin.sum_univ_three] at hs
        obtain ⟨v, hv⟩ := exists_legs_eq hs
        exact ⟨v, hv⟩
      · rw [hl]
        simp [Fin.exists_fin_succ, e]
  · obtain ⟨e, he'⟩ := mem_iUnion.1 hz
    have hne (f : S.Index) : S.tail f ≠ z ∧ S.head f ≠ z :=
      ⟨fun h' => he (.inl ⟨f, h'⟩), fun h' => he (.inr ⟨f, h'⟩)⟩
    refine .inl ⟨(e, true), (e, false), by simp, rfl, fun m => ?_⟩
    constructor
    · rintro ⟨hm, -⟩
      obtain rfl : m.1 = e := by_contra fun h' => by
        rcases (h.isEmbedded.meet _ _ h' ⟨hm, he'⟩).2 with h' | h'
        exacts [(hne e).1 h'.symm, (hne e).2 h'.symm]
      rcases m with ⟨e, - | -⟩
      exacts [.inr rfl, .inl rfl]
    · rintro (rfl | rfl)
      exacts [⟨he', (hne e).2⟩, ⟨he', (hne e).1⟩]

/-- **A web drawn with straight segments is a labelled plane graph** below the real line, for every
homeomorphism to the complex numbers that respects the order on horizontal lines and changes the
heights by an affine function. -/
theorem exists_isWebPoint {Λ : (ℝ × ℝ) ≃ₜ ℂ} {a b : ℝ} (ha : 0 < a)
    (him : ∀ z, (Λ z).im = a * z.2 + b)
    (hre : ∀ z w, z.2 = w.2 → z.1 < w.1 → (Λ z).re < (Λ w).re) :
    ∃ ν : ℂ → ℂ → Set (webSignature.Colour ⊕ webSignature.Vertex),
      (∀ p q c, .inl c ∈ ν (Λ p) (Λ q) ↔ ∃ e, ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
        S.point e s = p ∧ S.point e t = q ∧
          (s < t ∧ c = h.colour e ∨ t < s ∧ c = webSignature.dual (h.colour e))) ∧
      (∀ p q v, .inr v ∈ ν (Λ p) (Λ q) →
        ∃ e f, p ∈ S.carrier e ∧ p ∈ S.carrier f ∧ S.thickness e ≠ S.thickness f) ∧
      ∀ z ∈ S.support, (Λ z).im < 0 → IsWebPoint (Λ '' S.support) ν (Λ z) := by
  classical
  obtain ⟨κ, hκ⟩ : ∃ κ : (ℝ × ℝ) ≃ᵃ[ℝ] ℂ, ∀ z, κ z = ⟨z.1, a * z.2 + b⟩ := by
    refine ⟨(((LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.smulOfNeZero ℝ ℝ a ha.ne')).trans
      Complex.equivRealProdLm.symm).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ ℂ (b * Complex.I)),
      fun z => ?_⟩
    apply Complex.ext <;> simp [add_comm]
  have hpoint (e : S.Index) (s : ℝ) :
      AffineMap.lineMap (κ (S.tail e)) (κ (S.head e)) s = κ (S.point e s) :=
    (AffineMap.apply_lineMap (κ : (ℝ × ℝ) →ᵃ[ℝ] ℂ) _ _ _).symm
  have hseg (e : S.Index) : segment ℝ (κ (S.tail e)) (κ (S.head e)) = κ '' S.carrier e :=
    (image_segment ℝ (κ : (ℝ × ℝ) →ᵃ[ℝ] ℂ) _ _).symm
  have hmem (z : ℝ × ℝ) (e : S.Index) :
      κ z ∈ segment ℝ (κ (S.tail e)) (κ (S.head e)) ↔ z ∈ S.carrier e := by
    rw [hseg, κ.injective.mem_set_image]
  have hsup : ⋃ e, segment ℝ (κ (S.tail e)) (κ (S.head e)) = κ '' S.support := by
    simp only [hseg, support, image_iUnion]
  have hfin (z : ℂ) : ∀ᶠ w in 𝓝 z, ∀ e, w ∈ segment ℝ (κ (S.tail e)) (κ (S.head e)) →
      z ∈ segment ℝ (κ (S.tail e)) (κ (S.head e)) := by
    have := (κ.symm.continuous_of_finiteDimensional.tendsto z).eventually
      (h.isEmbedded.locallyFinite.eventually_subset isClosed_carrier _)
    filter_upwards [this] with w hw e
    rw [← κ.apply_symm_apply w, ← κ.apply_symm_apply z, hmem, hmem]
    exact @hw e
  obtain ⟨ν, h₁, h₂, h₃⟩ := PlanarWebSignature.exists_isWebPoint (S := webSignature)
    (a := fun e => κ (S.tail e)) (b := fun e => κ (S.head e)) (c := h.colour)
    (A := {z | z.im < 0}) (fun e => κ.injective.ne (h.isEmbedded.tail_ne_head e)) hfin
    (fun e f z w hzw h₁ h₂ h₃ h₄ => by
      obtain ⟨z, rfl⟩ := κ.surjective z
      obtain ⟨w, rfl⟩ := κ.surjective w
      rw [hmem] at h₁ h₂ h₃ h₄
      exact h.isEmbedded.eq_of_mem (fun h => hzw (congrArg κ h)) h₁ h₂ h₃ h₄)
    (fun _ => id) (fun z _ hz => by
      obtain ⟨z, rfl⟩ := κ.surjective z
      rw [hsup, κ.injective.mem_set_image] at hz
      simp only [hmem]
      exact h.strand_or_vertex κ hz)
  refine ⟨fun w w' => ν (κ (Λ.symm w)) (κ (Λ.symm w')), fun p q c => ?_, fun p q v hv => ?_,
    fun z hz hz' => ?_⟩
  · simp only [Λ.symm_apply_apply, h₁, segmentColours, hpoint, κ.injective.eq_iff]
    rfl
  · obtain ⟨⟨ε, i⟩, hl⟩ := h₂ _ _ _ hv
    rw [Λ.symm_apply_apply] at hl
    have key (n : ℕ) (hn : ∃ c ∈ vertexLegs ε, c.1.natAbs = n) :
        ∃ e, p ∈ S.carrier e ∧ S.thickness e = n := by
      obtain ⟨c, hc, rfl⟩ := hn
      obtain ⟨⟨e, σ⟩, rfl, hp⟩ := hl c (List.mem_rotate.2 hc)
      exact ⟨e, (hmem p e).1 hp, by cases σ <;> simp [tint, colour, webSignature]⟩
    obtain ⟨e, he, he'⟩ := key 1 ⟨_, List.mem_cons_self, Int.units_natAbs ε⟩
    obtain ⟨f, hf, hf'⟩ := key 2 ⟨_, .tail _ (.tail _ (.head _)), by
      simp [Int.natAbs_mul]⟩
    exact ⟨e, f, he, hf, by omega⟩
  · let κ' : (ℝ × ℝ) ≃ₜ ℂ := (AffineEquiv.toContinuousAffineEquiv κ).toHomeomorph
    have hκ' (w : ℂ) : ((κ'.symm w).1 = w.re) ∧ a * (κ'.symm w).2 + b = w.im := by
      have := (hκ (κ'.symm w)).symm.trans (κ'.apply_symm_apply w)
      exact ⟨congrArg Complex.re this, congrArg Complex.im this⟩
    have hz₀ : (κ z).im < 0 := by
      rw [hκ]
      exact (him z).symm.trans_lt hz'
    have := (h₃ (κ z) hz₀ (by rw [hsup]; exact mem_image_of_mem κ hz)).image_of_im_eq hz₀
      (Λ := κ'.symm.trans Λ) (fun w => (him _).trans (hκ' w).2) fun w w' h₄ h₅ => hre _ _ ?_ ?_
    · convert this using 1
      · rw [hsup, image_image]
        exact image_congr fun w _ => congrArg Λ (κ'.symm_apply_apply w).symm
      · rfl
      · exact congrArg Λ (κ'.symm_apply_apply z).symm
    · rw [← (hκ' w).2, ← (hκ' w').2] at h₄
      exact mul_left_cancel₀ ha.ne' (add_right_cancel h₄)
    · exact (hκ' w).1.trans_lt (h₅.trans_eq (hκ' w').1.symm)

end IsWebBetween

end ThickSegments

end FoamCat.Sl2
