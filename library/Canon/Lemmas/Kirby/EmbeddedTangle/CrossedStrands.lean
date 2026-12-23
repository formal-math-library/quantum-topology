/-
Two bundles of strands in the cube that pass each other.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Exchange
import Canon.Lemmas.Kirby.EmbeddedTangle.Plain
import Canon.Lemmas.FurtherNotions.KirbySlideOff.CrossedSlab

/-!
# Two bundles of strands that pass each other

The strands in the left half of the cube come to the front, run to the right, and go back, while
those in the right half run behind them to the left.  They are drawn by the crossing of the two
bundles.

## Main results

* `Kirby.CubeTangle.exists_isPlain_exchange`: the Kirby tangle of these strands.
-/

open CategoryTheory MonoidalCategory Set TangleB FurtherNotions.KirbyHandles
open FurtherNotions.KirbyHandles.Undotted FurtherNotions.KirbySteps
open scoped ContDiff

noncomputable section

namespace Kirby.CubeTangle

variable {Y Y' B B' : Finset ℝ} {w : ℝ → ℝ}

/-- The places over the points of `Y` in the left half (`c = 0`) or in the right half (`c = 1`) of
the unit interval. -/
def halfPlaces (Y : Finset ℝ) (c : ℝ) : List (ℝ × Bool) :=
  (Y.sort (· ≤ ·)).map fun y => ((y + c) / 2, true)

theorem mem_halfPlaces {c : ℝ} {a : ℝ × Bool} :
    a ∈ halfPlaces Y c ↔ ∃ y ∈ Y, ((y + c) / 2, true) = a := by
  simp [halfPlaces]

theorem pairwise_halfPlaces (c : ℝ) : (halfPlaces Y c).Pairwise fun a b => a.1 < b.1 :=
  List.pairwise_map.2 (Y.sortedLT_sort.pairwise.imp fun h => by simp only; linarith)

/-- Bundles that pass each other, with no strands beside them. -/
theorem drawsClass_braiding {n q n' q' : ℕ} (hn : n' = n) (hq : q' = q) {v u : FT} {f : v ⟶ u}
    (h : DrawsClass (bundle 0 ◁ (β_ (bundle n') (bundle q')).hom ▷ bundle 0) f) :
    DrawsClass (β_ (bundle n) (bundle q)).hom f := by
  have hl : ∀ A : Undotted, 𝟙_ Undotted ⊗ A = A := fun A =>
    PROB.Presented.ext (Nat.zero_add A.rank)
  have h1 := FurtherNotions.KirbySlideOff.drawsClass_whiskerLeft_braiding rfl hn hq h
  refine (drawsClass_congr (hl _) (hl _) ?_).1 h1
  change HEq (𝟙_ Undotted ◁ (β_ (bundle n) (bundle q)).hom) _
  rw [MonoidalCategory.id_whiskerLeft, PROB.Presented.leftUnitor_eq, PROB.Presented.leftUnitor_eq,
    eqToIso.hom, eqToIso.inv]
  exact (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl)

/-- **Two bundles of strands that pass each other.**  Those from the left half run in front of those
from the right half; `w` says how far they have gone at which height. -/
theorem exists_isPlain_exchange (hY : ∀ y ∈ Y, y ∈ Ioo (0 : ℝ) 1)
    (hY' : ∀ y ∈ Y', y ∈ Ioo (0 : ℝ) 1) (hB : ∀ x, x ∈ B ↔ 2 * x ∈ Y ∨ 2 * x - 1 ∈ Y')
    (hB' : ∀ x, x ∈ B' ↔ 2 * x ∈ Y' ∨ 2 * x - 1 ∈ Y)
    (hw : ContDiff ℝ ∞ w) (h0 : ∀ z ≤ 1 / 4, w z = 0) (h1 : ∀ z, 3 / 4 ≤ z → w z = 1) :
    ∃ S : CubeTangle B B', S.IsPlain (β_ (bundle Y.card) (bundle Y'.card)).hom ∧
      ∀ p, p ∈ S.undotted ↔
        p.2.2 ∈ Icc 0 1 ∧ ∃ b ∈ B, (p.1, p.2.1) = exchange (w p.2.2) (b, 0) := by
  let P : ℝ × Bool → ℝ → ℝ × ℝ := fun a z => exchange (w z) (a.1, 0)
  have hl : ∀ a ∈ halfPlaces Y 0, a.1 ∈ Ioo (0 : ℝ) (1 / 2) ∧ ∀ z, P a z =
      (a.1 + exchangeShift (w z) / 2, -(exchangeDepth (w z) / 2)) := fun a ha => by
    obtain ⟨y, hy, rfl⟩ := mem_halfPlaces.1 ha
    have h := hY y hy
    refine ⟨⟨by simp only; linarith [h.1], by simp only; linarith [h.2]⟩, fun z => ?_⟩
    simp only [P, exchange]
    rw [if_pos (by linarith [h.2]), mul_zero, zero_sub]
  have hr : ∀ a ∈ halfPlaces Y' 1, a.1 ∈ Ioo (1 / 2 : ℝ) 1 ∧ ∀ z, P a z =
      (a.1 - exchangeShift (w z) / 2, exchangeDepth (w z) / 2) := fun a ha => by
    obtain ⟨y, hy, rfl⟩ := mem_halfPlaces.1 ha
    have h := hY' y hy
    refine ⟨⟨by simp only; linarith [h.1], by simp only; linarith [h.2]⟩, fun z => ?_⟩
    simp only [P, exchange]
    rw [if_neg (by linarith [h.1]), mul_zero, zero_add]
  have hall : ∀ {r : ℝ × Bool → Prop}, (∀ a ∈ halfPlaces Y 0, r a) → (∀ a ∈ halfPlaces Y' 1, r a) →
      ∀ a ∈ halfPlaces Y 0 ++ ([] ++ (halfPlaces Y' 1 ++ [])), r a := fun h h' a ha => by
    simp only [List.append_nil, List.nil_append, List.mem_append] at ha
    exact ha.elim (h a) (h' a)
  have hpw : ∀ {r : ℝ × Bool → ℝ × Bool → Prop} {l l' : List (ℝ × Bool)}, l.Pairwise r →
      l'.Pairwise r → (∀ a ∈ l, ∀ b ∈ l', r a b) → (l ++ (l' ++ [])).Pairwise r := fun h h' k => by
    rw [List.append_nil, List.pairwise_append]
    exact ⟨h, h', k⟩
  have hP0 : ∀ a, ∀ z ≤ 1 / 4, P a z = (a.1, 0) := fun a z hz => by
    simp only [P, h0 z hz, exchange_zero]
  have hP1 : ∀ z, 3 / 4 ≤ z → (∀ a ∈ halfPlaces Y 0, P a z = (a.1 + 1 / 2, 0)) ∧
      ∀ a ∈ halfPlaces Y' 1, P a z = (a.1 - 1 / 2, 0) := fun z hz => by
    simp only [P, h1 z hz, exchange_one]
    exact ⟨fun a ha => if_pos (hl a ha).1.2, fun a ha => if_neg (hr a ha).1.1.not_gt⟩
  have hs := fun z => exchangeShift_mem (w z)
  have hd := fun z => exchangeDepth_mem (w z)
  have hL : IsLayered 1 1 (halfPlaces Y 0 ++ ([] ++ (halfPlaces Y' 1 ++ []))) P := by
    refine ⟨one_pos, one_pos, hall (fun a ha => ?_) fun a ha => ?_, hall (fun a ha z _ => ?_)
      fun a ha z _ => ?_, fun a _ => by rw [hP0 a 0 (by norm_num)],
      hall (fun a ha => by rw [(hP1 1 (by norm_num)).1 a ha])
        fun a ha => by rw [(hP1 1 (by norm_num)).2 a ha],
      fun z _ => hpw ((pairwise_halfPlaces 0).imp_of_mem fun ha hb h e => ?_)
        ((pairwise_halfPlaces 1).imp_of_mem fun ha hb h e => ?_) fun a ha b hb e => ?_⟩
    · rw [funext (hl a ha).2]
      exact (contDiff_const.add ((contDiff_exchangeShift.comp hw).div_const 2)).prodMk
        ((contDiff_exchangeDepth.comp hw).div_const 2).neg
    · rw [funext (hr a ha).2]
      exact (contDiff_const.sub ((contDiff_exchangeShift.comp hw).div_const 2)).prodMk
        ((contDiff_exchangeDepth.comp hw).div_const 2)
    · have h := (hl a ha).1
      rw [(hl a ha).2]
      exact ⟨by linarith [h.1, (hs z).1], by linarith [h.2, (hs z).2], by linarith [(hd z).2],
        by linarith [(hd z).1]⟩
    · have h := (hr a ha).1
      rw [(hr a ha).2]
      exact ⟨by linarith [h.1, (hs z).2], by linarith [h.2, (hs z).1], by linarith [(hd z).1],
        by linarith [(hd z).2]⟩
    · rw [(hl _ ha).2, (hl _ hb).2] at e
      exact absurd (add_right_cancel e) h.ne
    · rw [(hr _ ha).2, (hr _ hb).2] at e
      exact absurd (sub_left_injective e) h.ne
    · have ha' := (hl a ha).1
      have hb' := (hr b hb).1
      rw [(hl a ha).2, (hr b hb).2] at e ⊢
      simp only at e ⊢
      rcases exchangeShift_or (w z) with h | h | h
      · rw [h] at e
        linarith [ha'.2, hb'.1]
      · rw [h] at e
        linarith [ha'.1, hb'.2]
      · rw [h]
        norm_num
  have hbot : ([] ++ (halfPlaces Y 0 ++ (halfPlaces Y' 1 ++ []))).Pairwise
      fun a b => (P a 0).1 < (P b 0).1 := by
    simp only [hP0 _ 0 (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    exact hpw (pairwise_halfPlaces 0) (pairwise_halfPlaces 1)
      fun a ha b hb => (hl a ha).1.2.trans (hr b hb).1.1
  obtain ⟨hPl, hPr⟩ := hP1 1 (by norm_num)
  have htop : ([] ++ (halfPlaces Y' 1 ++ (halfPlaces Y 0 ++ []))).Pairwise
      fun a b => (P a 1).1 < (P b 1).1 := by
    refine hpw ((pairwise_halfPlaces 1).imp_of_mem fun ha hb h => ?_)
      ((pairwise_halfPlaces 0).imp_of_mem fun ha hb h => ?_) fun a ha b hb => ?_
    · rw [hPr _ ha, hPr _ hb]
      exact sub_lt_sub_right h _
    · rw [hPl _ ha, hPl _ hb]
      exact add_lt_add_left h _
    · rw [hPr a ha, hPl b hb]
      simp only
      linarith [(hr a ha).1.2, (hl b hb).1.1]
  obtain ⟨a, c, S, ⟨v, u, f, hf, hm⟩, hwS, hhS, hv, -, hS⟩ := hL.exists_draws hbot htop
    (ε := 1 / 4) (by norm_num) (fun a _ z hz => by rw [hP0 a z hz.le, hP0 a 0 (by norm_num)])
    (hall (fun a ha z hz => by rw [hPl a ha, (hP1 z (by linarith)).1 a ha])
      fun a ha z hz => by rw [hPr a ha, (hP1 z (by linarith)).2 a ha])
  have hb : S.IsBlackboard := FramedTangleB.isBlackboard_iff_forall_mem_framing.2 fun q hq => by
    rw [hS] at hq
    exact hq.1
  have hn : ∀ {Z : Finset ℝ} (c : ℝ), (halfPlaces Z c).length = Z.card := fun c => by
    simp [halfPlaces]
  obtain ⟨X₀, Y₀, K, hK, hKS⟩ := exists_isPlain_of_draws
    ⟨v, u, f, drawsClass_braiding (hn 0) (hn 1) hf, hm⟩ hb hv
  have hab : ∀ b, b ∈ B ↔ ∃ a ∈ halfPlaces Y 0 ++ ([] ++ (halfPlaces Y' 1 ++ [])), a.1 = b := by
    intro b
    simp only [List.append_nil, List.nil_append, List.mem_append, mem_halfPlaces, hB]
    constructor
    · rintro (h | h)
      · exact ⟨_, Or.inl ⟨_, h, rfl⟩, by simp only; ring⟩
      · exact ⟨_, Or.inr ⟨_, h, rfl⟩, by simp only; ring⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩, rfl⟩
      · exact Or.inl (by rwa [show 2 * ((y + 0) / 2) = y by ring])
      · exact Or.inr (by rwa [show 2 * ((y + 1) / 2) - 1 = y by ring])
  have hp : ∀ p, p ∈ K.undotted ↔
      p.2.2 ∈ Icc 0 1 ∧ ∃ b ∈ B, (p.1, p.2.1) = exchange (w p.2.2) (b, 0) := fun p => by
    have h2 : p ∈ S.carrier ↔ ∃ ν, (p, ν) ∈ S.framing := by
      rw [exists_mem_framing_iff, ← image_fst_orientedCarrier]
      simp
    simp only [hKS, hwS, hhS, div_one, Prod.mk.eta, image_id', h2, hS, mem_ofPred_eq]
    constructor
    · rintro ⟨ν, -, hz, a, ha, e⟩
      exact ⟨hz, a.1, (hab _).2 ⟨a, ha, rfl⟩, e⟩
    · rintro ⟨hz, b, hb, e⟩
      obtain ⟨a, ha, rfl⟩ := (hab b).1 hb
      exact ⟨_, rfl, hz, a, ha, e⟩
  obtain rfl : X₀ = B := by
    ext x
    rw [K.mem_source_iff, hp]
    simp [h0 0 (by norm_num), exchange_zero]
  obtain rfl : Y₀ = B' := by
    ext x
    rw [K.mem_target_iff, hp, hB']
    simp only [h1 1 (by norm_num), exchange_one]
    constructor
    · rintro ⟨-, b, hb, e⟩
      rcases (hB b).1 hb with h | h
      · rw [if_pos (by linarith [(hY _ h).2])] at e
        exact Or.inr (by rwa [(Prod.mk.inj e).1, show 2 * (b + 1 / 2) - 1 = 2 * b by ring])
      · rw [if_neg (by linarith [(hY' _ h).1])] at e
        exact Or.inl (by rwa [(Prod.mk.inj e).1, show 2 * (b - 1 / 2) = 2 * b - 1 by ring])
    · rintro (h | h)
      · refine ⟨⟨zero_le_one, le_rfl⟩, x + 1 / 2, (hB _).2 (Or.inr ?_), ?_⟩
        · rwa [show 2 * (x + 1 / 2) - 1 = 2 * x by ring]
        · rw [if_neg (by linarith [(hY' _ h).1]), add_sub_cancel_right]
      · refine ⟨⟨zero_le_one, le_rfl⟩, x - 1 / 2, (hB _).2 (Or.inl ?_), ?_⟩
        · rwa [show 2 * (x - 1 / 2) = 2 * x - 1 by ring]
        · rw [if_pos (by linarith [(hY _ h).2]), sub_add_cancel]
  exact ⟨K, hK, hp⟩

end Kirby.CubeTangle

end
