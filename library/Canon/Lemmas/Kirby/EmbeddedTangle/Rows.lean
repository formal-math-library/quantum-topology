/-
Vertical strands with a flat disk are in the class of a ring.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.HasClass
import Canon.Lemmas.Kirby.EmbeddedTangle.Ovals

/-!
# The classes of rings

Vertical strands with one flat round disk are in the class of a diagram with one ring.

## Main results

* `Kirby.CubeTangle.hasClass_of_isRow`: some of the strands pass through the disk.
* `Kirby.CubeTangle.hasClass_ring`: all strands pass through the disk.
-/

open CategoryTheory Function Metric Set TangleB FurtherNotions.KirbyHandles
open FurtherNotions.KirbyHandles.Undotted

noncomputable section

namespace Kirby.CubeTangle

open Ends

variable {X X' : Finset ℝ} {Δ Δ' : Set (ℝ × ℝ × ℝ)} {α β α' β' x r z z' : ℝ} {a b n : ℕ}

/-- **Vertical strands with an oval** are in the same classes as all others with the same numbers of
strands on the left of the oval, through it and on its right. -/
theorem HasClass.of_isOval {f : KirbyDiagram a b} {K : CubeTangle X X} {K' : CubeTangle X' X'}
    (hK : HasClass f K) (hu : K.undotted = {p | p.1 ∈ X ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc 0 1})
    (hu' : K'.undotted = {p | p.1 ∈ X' ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc 0 1}) (hd : K.disks = {Δ})
    (hd' : K'.disks = {Δ'}) (hΔ : IsOval Δ α β z) (hΔ' : IsOval Δ' α' β' z')
    (h : X.card = X'.card) (ha : {x ∈ X | x < α}.card = {x ∈ X' | x < α'}.card)
    (hb : {x ∈ X | β < x}.card = {x ∈ X' | β' < x}.card) : HasClass f K' := by
  obtain ⟨hX, hY, e⟩ := hK
  obtain ⟨S, hS, e'⟩ := exists_classOf_eq_spacer (X := K.bottom) (Y := K'.bottom) h
  obtain ⟨L, hL⟩ := exists_isStack S K'
  obtain ⟨L', hL'⟩ := exists_isStack K S
  have h1 := (classOf_eq_comp (X := K.bottom) (Y := K'.bottom) (Z := K'.top) hL).symm.trans
    ((classOf_eq_iff.2 (isIsotopic_of_strands_isOval hu hu' hd hd' hΔ hΔ' ha hb hS hS hL
      hL').twoEquivalent).trans (classOf_eq_comp (X := K.bottom) (Y := K.top) (Z := K'.bottom) hL'))
  refine ⟨h.symm.trans hX, h.symm.trans hY, ?_⟩
  have h2 := congrArg (spacer (X := K'.bottom) (Y := K.bottom) h.symm ≫ ·) h1
  simpa [e, e'] using h2

/-- A flat round disk is an oval. -/
theorem IsRow.isOval {K : CubeTangle X X} (h : K.IsRow x r z) :
    IsOval (flatDisk x r z) (x - |r|) (x + |r|) z := by
  have hr : r ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ : flatDisk x 0 z ∈ K.disks := h.2 ▸ mem_singleton _
    have key : ∀ w ∈ closedBall (0 : ℂ) 1, K.toKirbyTangle.disk i w = (x, 0, z) := fun w hw => by
      obtain ⟨h1, h2⟩ := hi.subset (mem_image_of_mem _ hw)
      have h3 : (K.toKirbyTangle.disk i w).1 - x = 0 := by nlinarith
      have h4 : (K.toKirbyTangle.disk i w).2.1 = 0 := by nlinarith
      exact Prod.ext (sub_eq_zero.1 h3) (Prod.ext h4 h2)
    have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    exact zero_ne_one (K.toKirbyTangle.areSpanningDisks.2.1 i i 0 h0 1 h1
      ((key 0 h0).trans (key 1 h1).symm)).2
  refine ⟨_, isIncrDiffeo_id, x, |r|, abs_pos.2 hr, rfl, rfl, ?_⟩
  rw [flatDisk, flatDisk, sq_abs, image_id']

/-- **Vertical strands that all pass through a flat round disk** are in the class of the ring. -/
theorem hasClass_ring {K : CubeTangle X X} (h : K.IsRow x r z) (hr : ∀ e ∈ X, |e - x| < r)
    (hn : X.card = n) : HasClass (.ring n) K := by
  obtain ⟨x', r', z', h', hr'⟩ := (exists_isRow_endPoints n).choose_spec
  have key : ∀ {A : Finset ℝ} {x r : ℝ}, (∀ e ∈ A, |e - x| < r) →
      {e ∈ A | e < x - |r|} = ∅ ∧ {e ∈ A | x + |r| < e} = ∅ := fun h => by
    constructor <;> refine Finset.filter_eq_empty_iff.2 fun e he h' => ?_ <;>
      have h1 := abs_lt.1 ((h e he).trans_le (le_abs_self _)) <;> linarith [h1.1, h1.2]
  refine HasClass.of_isOval (K := (exists_isRow_endPoints n).choose)
    ⟨card_standard n, card_standard n, ?_⟩ h'.1 h.1 h'.2 h.2 h'.isOval h.isOval
    ((card_standard n).trans hn.symm) ?_ ?_
  · change _ = spacer (X := standard n) (Y := standard n) rfl ≫ _ ≫
      spacer (X := standard n) (Y := standard n) rfl
    rw [spacer_self, Category.id_comp, Category.comp_id]
    rfl
  · rw [(key hr').1, (key hr).1]
  · rw [(key hr').2, (key hr).2]

/-- **Vertical strands with a flat round disk** are in the class of a diagram with one ring. -/
theorem hasClass_of_isRow {K : CubeTangle X X} (h : K.IsRow x r z)
    (ha : {e ∈ X | e < x - |r|}.card = a) (hn : {e ∈ X | |e - x| < |r|}.card = n)
    (hb : {e ∈ X | x + |r| < e}.card = b) :
    HasClass (((KirbyDiagram.id a).tensor (.ring n)).tensor (.id b)) K := by
  have hX : a + n + b = X.card := by
    obtain ⟨⟨-, h1, -⟩, h2, h3⟩ := h.isOval.interval h.1 (h.2 ▸ mem_singleton _)
    rw [← ha, ← hn, ← hb, ← Finset.card_filter_add_card_filter_not (s := X) (· < x + |r|),
      ← Finset.card_filter_add_card_filter_not (s := {e ∈ X | e < x + |r|}) (· < x - |r|),
      Finset.filter_filter, Finset.filter_filter]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
      refine congrArg _ (Finset.filter_congr fun e he => ?_)
    · exact ⟨fun h => ⟨h.trans h1, h⟩, And.right⟩
    · rw [abs_sub_lt_iff, not_lt]
      have h4 : e ≠ x - |r| := fun h => h2 (h ▸ he)
      exact ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩, fun h => ⟨by linarith [h.1], by
        linarith [lt_of_le_of_ne h.2 h4.symm]⟩⟩
    · exact ⟨fun h => h.not_gt, fun h => lt_of_le_of_ne (not_lt.1 h) fun e' => h3 (e' ▸ he)⟩
  obtain ⟨S, hS, hS'⟩ := exists_isPlain_strands (standard a).mem_Ioo (card_standard a)
  obtain ⟨T, hT, hT'⟩ := exists_isPlain_strands (standard b).mem_Ioo (card_standard b)
  obtain ⟨R, x₀, r₀, z₀, hR, hR'⟩ := exists_isRow_endPoints n
  obtain ⟨H₁, h₁⟩ := exists_isHalves S R (fun _ => mem_endHalves) fun _ => mem_endHalves
  obtain ⟨H, h₂⟩ := exists_isHalves H₁ T (fun _ => mem_endHalves) fun _ => mem_endHalves
  have hf : IsIncrDiffeo fun t : ℝ => (t + 1) / 2 / 2 := by
    convert isIncrDiffeo_mul_sub (κ := 1 / 4) (by norm_num) (-1) using 2
    ring
  have hHd : H.disks = {(fun q => ((q.1 + 1) / 2 / 2, q.2)) '' flatDisk x₀ r₀ z₀} := by
    rw [h₂.2, h₁.2, hS.1, hT.1, hR.2]
    simp [image_image]
  have hHu : H.undotted = {p | p.1 ∈ endHalves (endHalves (endPoints a) (endPoints n))
      (endPoints b) ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc 0 1} := by
    ext ⟨x, y, z⟩
    rw [h₂.mem_undotted_iff, h₁.mem_undotted_iff, hS', hT', hR.1]
    simp only [mem_ofPred_eq, mem_endHalves, standard]
    tauto
  obtain ⟨h1, h2⟩ := hR.isOval.interval hR.1 (hR.2 ▸ mem_singleton _)
  refine (((hasClass_of_isPlain (w := .id a) hS).halves (hasClass_ring hR hR' (card_standard n))
    h₁).halves (hasClass_of_isPlain (w := .id b) hT) h₂).of_isOval hHu h.1 hHd h.2
      (hR.isOval.image hf) h.isOval ?_ ?_ ?_
  · rw [card_endHalves, card_endHalves, ← hX]
    exacts [congrArg₂ (· + ·) (congrArg₂ (· + ·) (card_standard a) (card_standard n))
      (card_standard b), (standard a).mem_Ioo, (standard n).mem_Ioo,
        fun _ => mem_Ioo_of_mem_endHalves (standard a).mem_Ioo (standard n).mem_Ioo,
          (standard b).mem_Ioo]
  · refine Eq.trans (congrArg _ (Finset.ext fun t => ?_)) ((Finset.card_image_of_injective
      (endPoints a) (f := fun t : ℝ => t / 2 / 2) fun s t e => by simpa using e).trans
        ((card_standard a).trans ha.symm))
    simp only [Finset.mem_filter, mem_endHalves, Finset.mem_image]
    constructor
    · rintro ⟨(h | h) | h, h'⟩
      · exact ⟨_, h, by ring⟩
      · linarith [(abs_lt.1 ((hR' _ h).trans_le (le_abs_self r₀))).1]
      · linarith [((standard b).mem_Ioo _ h).1]
    · rintro ⟨t, h, rfl⟩
      refine ⟨Or.inl (Or.inl ?_), by linarith [((standard a).mem_Ioo _ h).2]⟩
      rwa [mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ two_ne_zero]
  · refine Eq.trans (congrArg _ (Finset.ext fun t => ?_)) ((Finset.card_image_of_injective
      (endPoints b) (f := fun t : ℝ => (t + 1) / 2) fun s t e => by simpa using e).trans
        ((card_standard b).trans hb.symm))
    simp only [Finset.mem_filter, mem_endHalves, Finset.mem_image]
    constructor
    · rintro ⟨(h | h) | h, h'⟩
      · linarith [((standard a).mem_Ioo _ h).2]
      · linarith [(abs_lt.1 ((hR' _ h).trans_le (le_abs_self r₀))).2]
      · exact ⟨_, h, by ring⟩
    · rintro ⟨t, h, rfl⟩
      refine ⟨Or.inr ?_, by linarith [((standard b).mem_Ioo _ h).1]⟩
      rwa [mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right]

end Kirby.CubeTangle

end
