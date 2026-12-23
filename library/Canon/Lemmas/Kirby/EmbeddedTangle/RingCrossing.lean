/-
A dotted unknot round a row of strands passes a crossing of the strands.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.BraidTube
import Canon.Lemmas.Kirby.EmbeddedTangle.PartMoves
import Canon.Lemmas.Kirby.EmbeddedTangle.Plain
import Canon.Lemmas.Kirby.EmbeddedTangle.Rows
import Canon.Lemmas.Kirby.EmbeddedTangle.StackLaws
import Canon.Lemmas.FurtherNotions.KirbyHandles.TurnedDraws
import Canon.Lemmas.FurtherNotions.KirbySlideOff.CrossedSlab

/-!
# Dotted unknots and crossings

A flat round disk that all strands of a braid pierce is moved along the strands.  So a dotted unknot
round a row of strands passes a crossing of two neighbours.

## Main results

* `Kirby.CubeTangle.isIsotopic_of_graphs`: a disk is moved along a braid.
* `Kirby.CubeTangle.exists_isPlain_swap`: two neighbours in a row of strands cross.
* `Kirby.CubeTangle.related_ring_crossing`: a dotted unknot round a row of strands passes the
  crossing.
-/

open CategoryTheory MonoidalCategory Function Set TangleB
open FurtherNotions.KirbyHandles FurtherNotions.KirbyHandles.Undotted FurtherNotions.KirbySteps
open scoped ContDiff

noncomputable section

namespace Kirby.CubeTangle

variable {X Y : Finset ℝ} {a b : ℕ}

/-- **A disk that is pierced by all strands of a braid is moved along the braid.** -/
theorem isIsotopic_of_graphs {ι : Type*} [Finite ι] {P : ι → ℝ → ℝ × ℝ}
    (hP : ∀ i, ContDiff ℝ ∞ (P i)) {x r s t : ℝ} (hr : 0 < r ∧ r < 1) (hx : 0 < x - r ∧ x + r < 1)
    (hPr : ∀ i, ∀ z ∈ Icc (0 : ℝ) 1, ((P i z).1 - x) ^ 2 + (P i z).2 ^ 2 < r ^ 2)
    (hinj : ∀ z ∈ Icc (0 : ℝ) 1, Function.Injective fun i => P i z) (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) {K K' : CubeTangle X Y}
    (hK : ∀ p, p.2.2 ∈ Ioo (0 : ℝ) 1 → (p ∈ K.undotted ↔ ∃ i, (p.1, p.2.1) = P i p.2.2))
    (hu : K'.undotted = K.undotted) (hd : K.disks = {flatDisk x r s})
    (hd' : K'.disks = {flatDisk x r t}) : K.IsIsotopic K' := by
  have hc : Continuous fun w : ℝ × ℝ => (w.1 - x) ^ 2 + w.2 ^ 2 := by fun_prop
  obtain ⟨B, hB, hBD⟩ := exists_isTube_of_graphs hP (isOpen_lt hc continuous_const) hPr hinj hK
  let D : Set (ℝ × ℝ) := {w | (w.1 - x) ^ 2 + w.2 ^ 2 ≤ r ^ 2}
  let Q : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo (-1) 1
  have hDQ : D ⊆ Q := fun w hw => by
    have h1 := abs_le.1 (abs_le_of_sq_le_sq (a := w.1 - x) (by nlinarith [sq_nonneg w.2, hw.out])
      hr.1.le)
    have h2 := abs_le.1 (abs_le_of_sq_le_sq (a := w.2) (by nlinarith [sq_nonneg (w.1 - x), hw.out])
      hr.1.le)
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩
  have hVD : {w : ℝ × ℝ | (w.1 - x) ^ 2 + w.2 ^ 2 < r ^ 2} ⊆ D := fun w hw => le_of_lt hw.out
  have hDc : IsCompact D := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le hc continuous_const) ?_
    exact ((Metric.isBounded_Ioo 0 1).prod (Metric.isBounded_Ioo (-1) 1)).subset hDQ
  have hd2 : ∀ z, B '' ({z} ×ˢ D) = flatDisk x r z := fun z => hBD D hVD z
  refine (hB.mono (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))
    (prod_mono_right (subset_univ Q))).isIsotopic (fun q hq => ?_) hDc (s := s) (t := t)
    (prod_mono (ordConnected_Ioo.uIcc_subset hs ht) hDQ) (𝒟 := ∅) (by simp) hu
    (by rw [hd2, hd, insert_empty_eq]) (by rw [hd2, hd', insert_empty_eq])
  have h1 : B q ∈ {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ∈ Q ∧ p.2.2 = q.1} := by
    rw [← hBD Q (hVD.trans hDQ) q.1]
    exact mem_image_of_mem B ⟨rfl, hq.2⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := h1
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3 ▸ hq.1.1, h3 ▸ hq.1.2⟩

/-- The strands over `u` and `v` change places, the first one in front of the other: the place and
the depth of the strand that starts over `x`. -/
def exchanged (u v x t : ℝ) : ℝ × ℝ :=
  let s := Curve.smoothStep t
  if x = u then (u + s * (v - u), -(s * (1 - s)))
  else if x = v then (v + s * (u - v), s * (1 - s)) else (x, 0)

section Exchanged

variable {u v : ℝ}

theorem contDiff_exchanged (x : ℝ) : ContDiff ℝ ∞ (exchanged u v x) := by
  have h := Curve.smoothStep_contDiff
  unfold exchanged
  split_ifs
  · exact (contDiff_const.add (h.mul contDiff_const)).prodMk (h.mul (contDiff_const.sub h)).neg
  · exact (contDiff_const.add (h.mul contDiff_const)).prodMk (h.mul (contDiff_const.sub h))
  · exact contDiff_const

theorem exchanged_of_le {x t : ℝ} (ht : t ≤ 1 / 3) : exchanged u v x t = (x, 0) := by
  unfold exchanged
  rw [Curve.smoothStep_of_le ht]
  split_ifs with h h <;> simp [h]

theorem exchanged_of_ge {x t : ℝ} (ht : 2 / 3 ≤ t) :
    exchanged u v x t = (Equiv.swap u v x, 0) := by
  unfold exchanged
  rw [Curve.smoothStep_of_ge ht, Equiv.swap_apply_def]
  split_ifs with h h <;> simp

/-- The strands stay over the interval and near the plane of the diagram. -/
theorem exchanged_mem (huv : u < v) {l m x : ℝ} (hl : l ≤ u) (hm : v ≤ m) (hx : x ∈ Icc l m)
    (t : ℝ) : (exchanged u v x t).1 ∈ Icc l m ∧ (exchanged u v x t).2 ∈ Icc (-(1 / 4)) (1 / 4) := by
  have h0 := Curve.smoothStep_nonneg t
  have h1 := Curve.smoothStep_le_one t
  have h2 := mul_nonneg h0 (sub_pos.2 huv).le
  have h3 := mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 huv).le
  have h4 := sq_nonneg (2 * Curve.smoothStep t - 1)
  have h5 := mul_nonneg h0 (sub_nonneg.2 h1)
  unfold exchanged
  split_ifs
  · exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · exact ⟨hx, by norm_num, by norm_num⟩

/-- Only the two strands that change places cross, the first one in front. -/
theorem exchanged_front (huv : u < v) {x y t : ℝ} (hx : x ∉ Ioo u v) (hy : y ∉ Ioo u v)
    (hxy : x < y) (h : (exchanged u v x t).1 = (exchanged u v y t).1) :
    x = u ∧ y = v ∧ (exchanged u v x t).2 < (exchanged u v y t).2 := by
  have h0 := Curve.smoothStep_nonneg t
  have h1 := Curve.smoothStep_le_one t
  have h2 := mul_nonneg h0 (sub_pos.2 huv).le
  have h3 := mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 huv).le
  by_cases hxu : x = u
  · subst hxu
    by_cases hyv : y = v
    · subst hyv
      refine ⟨rfl, rfl, ?_⟩
      simp only [exchanged, if_true, huv.ne', if_false] at h ⊢
      have h4 : (1 - 2 * Curve.smoothStep t) * (y - x) = 0 := by linarith
      have h5 := (mul_eq_zero.1 h4).resolve_right (sub_pos.2 huv).ne'
      rw [show Curve.smoothStep t = 1 / 2 by linarith]
      norm_num
    · have h4 : v < y := lt_of_le_of_ne (not_lt.1 fun h => hy ⟨hxy, h⟩) (Ne.symm hyv)
      simp only [exchanged, if_true, hxy.ne', hyv, if_false] at h
      linarith
  exfalso
  by_cases hxv : x = v
  · subst hxv
    simp only [exchanged, huv.ne', (huv.trans hxy).ne', hxy.ne', if_true, if_false] at h
    linarith
  have hx' : (exchanged u v x t).1 = x := by simp [exchanged, hxu, hxv]
  rw [hx'] at h
  by_cases hyu : y = u
  · subst hyu
    simp only [exchanged, if_true] at h
    linarith
  by_cases hyv : y = v
  · subst hyv
    have h4 : x < u := lt_of_le_of_ne (not_lt.1 fun h => hx ⟨h, hxy⟩) hxu
    simp only [exchanged, huv.ne', if_true, if_false] at h
    linarith
  · simp only [exchanged, hyu, hyv, if_false] at h
    exact hxy.ne h

/-- **Two neighbours in a row of strands cross.** -/
theorem exists_isPlain_swap (huv : u < v) {A B : Finset ℝ} {X : Finset ℝ}
    (hX : ∀ x, x ∈ X ↔ x = u ∨ x ∈ A ∨ x = v ∨ x ∈ B) (hA : ∀ x ∈ A, x < u) (hB : ∀ x ∈ B, v < x)
    (h01 : ∀ x ∈ X, x ∈ Ioo (0 : ℝ) 1) :
    ∃ C : CubeTangle X X, C.IsPlain ((𝟙 (bundle A.card) ⊗ₘ (β_ (bundle 1) (bundle 1)).hom) ⊗ₘ
        𝟙 (bundle B.card)) ∧
      C.undotted = {p | p.2.2 ∈ Icc (0 : ℝ) 1 ∧ ∃ x ∈ X, (p.1, p.2.1) = exchanged u v x p.2.2} := by
  let l : Finset ℝ → List (ℝ × Bool) := fun A => (A.sort (· ≤ ·)).map fun x => (x, true)
  have hl : ∀ {A : Finset ℝ} {a : ℝ × Bool}, a ∈ l A ↔ a.1 ∈ A ∧ a.2 = true := fun {A a} => by
    rw [List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(Finset.mem_sort _).1 hx, rfl⟩
    · exact fun h => ⟨a.1, (Finset.mem_sort _).2 h.1, Prod.ext rfl h.2.symm⟩
  have hlA : ∀ A, (l A).Pairwise fun a b => a.1 < b.1 := fun A =>
    List.pairwise_map.2 A.sortedLT_sort.pairwise
  have hs : ∀ {a : ℝ × Bool}, a ∈ [(u, true)] ++ (l A ++ ([(v, true)] ++ l B)) ↔
      a.1 ∈ X ∧ a.2 = true := fun {a} => by
    simp only [List.mem_append, List.mem_singleton, hl, hX, Prod.ext_iff]
    tauto
  let P : ℝ × Bool → ℝ → ℝ × ℝ := fun a => exchanged u v a.1
  have hv : v ∈ X := (hX v).2 (by simp)
  have hu : u ∈ X := (hX u).2 (by simp)
  have hout : ∀ x ∈ X, x ∉ Ioo u v := fun x hx h => by
    obtain rfl | hx | rfl | hx := (hX x).1 hx
    exacts [h.1.false, (hA x hx).not_gt h.1, h.2.false, (hB x hx).not_gt h.2]
  have hAX : ∀ {a}, a ∈ l A → a.1 ∈ X ∧ a.1 < u := fun ha =>
    ⟨(hX _).2 (Or.inr (Or.inl (hl.1 ha).1)), hA _ (hl.1 ha).1⟩
  have hBX : ∀ {a}, a ∈ l B → a.1 ∈ X ∧ v < a.1 := fun ha =>
    ⟨(hX _).2 (Or.inr (Or.inr (Or.inr (hl.1 ha).1))), hB _ (hl.1 ha).1⟩
  have h : IsLayered 1 1 ([(u, true)] ++ (l A ++ ([(v, true)] ++ l B))) P := by
    refine ⟨one_pos, one_pos, fun a _ => contDiff_exchanged _, fun a ha z _ => ?_, fun a _ => ?_,
      fun a _ => ?_, fun z _ => ?_⟩
    · have h1 := (hs.1 ha).1
      obtain ⟨h2, h3⟩ := exchanged_mem huv (min_le_left u a.1) (le_max_left v a.1)
        ⟨min_le_right u a.1, le_max_right v a.1⟩ z
      exact ⟨(lt_min (h01 u hu).1 (h01 _ h1).1).trans_le h2.1,
        h2.2.trans_lt (max_lt (h01 v hv).2 (h01 _ h1).2), by linarith [h3.1], by linarith [h3.2]⟩
    · exact congrArg Prod.snd (exchanged_of_le (by norm_num))
    · exact congrArg Prod.snd (exchanged_of_ge (by norm_num))
    · have hf : ∀ {x y}, x ∈ X → y ∈ X → x < y → (exchanged u v x z).1 = (exchanged u v y z).1 →
          x = u ∧ y = v ∧ (exchanged u v x z).2 < (exchanged u v y z).2 := fun hx hy hxy =>
        exchanged_front huv (hout _ hx) (hout _ hy) hxy
      simp only [List.pairwise_append, List.pairwise_singleton, List.mem_append,
        List.mem_singleton, forall_eq, true_and, P]
      refine ⟨⟨(hlA A).imp_of_mem fun ha hb hab e => (hf (hAX ha).1 (hAX hb).1 hab e).2.2,
        ⟨(hlA B).imp_of_mem fun ha hb hab e => (hf (hBX ha).1 (hBX hb).1 hab e).2.2,
          fun b hb e => (hf hv (hBX hb).1 (hBX hb).2 e).2.2⟩, ?_⟩, ?_⟩
      · rintro a ha b (rfl | hb) e
        · exact (hf (hAX ha).1 hv ((hAX ha).2.trans huv) e).2.2
        · exact (hf (hAX ha).1 (hBX hb).1 ((hAX ha).2.trans (huv.trans (hBX hb).2)) e).2.2
      · rintro b (hb | rfl | hb) e
        · exact absurd (hf (hAX hb).1 hu (hAX hb).2 e.symm).2.1 huv.ne
        · exact (hf hu hv huv e).2.2
        · exact (hf hu (hBX hb).1 (huv.trans (hBX hb).2) e).2.2
  have h0 : ∀ a, ∀ z < (1 / 3 : ℝ), P a z = (a.1, 0) := fun a z hz => exchanged_of_le hz.le
  have h1 : ∀ a, ∀ z, 1 - 1 / 3 < z → P a z = (Equiv.swap u v a.1, 0) := fun a z hz =>
    exchanged_of_ge (by linarith)
  have hne : ∀ {a}, a ∈ l A ∨ a ∈ l B → Equiv.swap u v a.1 = a.1 := by
    rintro a (ha | ha)
    · exact Equiv.swap_apply_of_ne_of_ne (hAX ha).2.ne ((hAX ha).2.trans huv).ne
    · exact Equiv.swap_apply_of_ne_of_ne (huv.trans (hBX ha).2).ne' (hBX ha).2.ne'
  have hbot : (l A ++ ([(u, true)] ++ ([(v, true)] ++ l B))).Pairwise fun a b =>
      (P a 0).1 < (P b 0).1 := by
    simp only [h0 _ 0 (by norm_num), List.pairwise_append, List.pairwise_singleton,
      List.mem_append, List.mem_singleton, forall_eq, true_and]
    refine ⟨hlA A, ⟨⟨hlA B, fun b hb => (hBX hb).2⟩, ?_⟩, ?_⟩
    · rintro b (rfl | hb)
      exacts [huv, huv.trans (hBX hb).2]
    · rintro a ha b (rfl | rfl | hb)
      exacts [(hAX ha).2, (hAX ha).2.trans huv, (hAX ha).2.trans (huv.trans (hBX hb).2)]
  have htop : (l A ++ ([(v, true)] ++ ([(u, true)] ++ l B))).Pairwise fun a b =>
      (P a 1).1 < (P b 1).1 := by
    simp only [h1 _ 1 (by norm_num), List.pairwise_append, List.pairwise_singleton, List.mem_append,
      List.mem_singleton, forall_eq, true_and, Equiv.swap_apply_left, Equiv.swap_apply_right]
    refine ⟨(hlA A).imp_of_mem fun ha hb h => ?_, ⟨⟨(hlA B).imp_of_mem fun ha hb h => ?_,
      fun b hb => ?_⟩, ?_⟩, ?_⟩
    · rwa [hne (Or.inl ha), hne (Or.inl hb)]
    · rwa [hne (Or.inr ha), hne (Or.inr hb)]
    · rw [hne (Or.inr hb)]
      exact (hBX hb).2
    · rintro b (rfl | hb)
      · rwa [Equiv.swap_apply_left]
      · rw [hne (Or.inr hb)]
        exact huv.trans (hBX hb).2
    · rintro a ha b (rfl | rfl | hb)
      · rw [hne (Or.inl ha), Equiv.swap_apply_right]
        exact (hAX ha).2
      · rw [hne (Or.inl ha), Equiv.swap_apply_left]
        exact (hAX ha).2.trans huv
      · rw [hne (Or.inl ha), hne (Or.inr hb)]
        exact (hAX ha).2.trans (huv.trans (hBX hb).2)
  obtain ⟨a, c, S, hS, hw, hh, hv, hb, hf⟩ := h.exists_draws (ε := 1 / 3) hbot htop (by norm_num)
    (fun a _ z hz => by rw [h0 a z hz, h0 a 0 (by norm_num)])
    fun a _ z hz => by rw [h1 a z hz, h1 a 1 (by norm_num)]
  have hSb : S.IsBlackboard := FramedTangleB.isBlackboard_iff_forall_mem_framing.2 fun q hq =>
    (hf.subset hq).1
  obtain ⟨X', Y', C, hC, hCu⟩ := exists_isPlain_of_draws hS hSb hv
  have hc : ∀ p : ℝ × ℝ × ℝ, p ∈ C.undotted ↔ p.2.2 ∈ Icc (0 : ℝ) 1 ∧
      ∃ x ∈ X, (p.1, p.2.1) = exchanged u v x p.2.2 := fun p => by
    have h2 : C.undotted = S.carrier := by
      rw [hCu, hw, hh]
      simp
    rw [h2, FurtherNotions.RelativeHandlebody.mem_carrier_iff_exists_framing, hf]
    constructor
    · rintro ⟨ν, -, hp, a, ha, e⟩
      exact ⟨hp, a.1, (hs.1 ha).1, e⟩
    · rintro ⟨hp, x, hx, e⟩
      exact ⟨_, rfl, hp, (x, true), hs.2 ⟨hx, rfl⟩, e⟩
  obtain rfl : X' = X := by
    ext x
    rw [C.mem_source_iff, hc]
    constructor
    · rintro ⟨-, y, hy, e⟩
      rw [exchanged_of_le (by norm_num)] at e
      rwa [show x = y from (Prod.mk.inj e).1]
    · exact fun hx => ⟨⟨le_rfl, zero_le_one⟩, x, hx, (exchanged_of_le (by norm_num)).symm⟩
  have hsw : ∀ {x}, x ∈ X' → Equiv.swap u v x ∈ X' := fun {x} hx => by
    rw [Equiv.swap_apply_def]
    split_ifs
    exacts [‹v ∈ X'›, hu, hx]
  obtain rfl : Y' = X' := by
    ext x
    rw [C.mem_target_iff, hc]
    constructor
    · rintro ⟨-, y, hy, e⟩
      rw [exchanged_of_ge (by norm_num)] at e
      rw [show x = Equiv.swap u v y from (Prod.mk.inj e).1]
      exact hsw hy
    · exact fun hx => ⟨⟨zero_le_one, le_rfl⟩, _, hsw hx, by
        rw [exchanged_of_ge (by norm_num), Equiv.swap_apply_self]⟩
  refine ⟨C, ⟨hC.1, ?_⟩, Set.ext hc⟩
  have hCd : Draws (bundle A.card ◁ (β_ (bundle 1) (bundle 1)).hom ▷ bundle B.card)
      C.toKirbyTangle.toFramedTangleB := by
    have h2 := hC.2
    rwa [show (l A).length = A.card by simp [l], show (l B).length = B.card by simp [l]] at h2
  have e : (𝟙 (bundle A.card) ⊗ₘ (β_ (bundle 1) (bundle 1)).hom) ⊗ₘ 𝟙 (bundle B.card) =
      (α_ _ _ _).hom ≫ (bundle A.card ◁ (β_ (bundle 1) (bundle 1)).hom ▷ bundle B.card) ≫
        (α_ _ _ _).inv := by
    monoidal
  rw [e, PROB.Presented.associator_eq, eqToIso.hom, eqToIso.inv]
  exact hCd.conj _ _

end Exchanged

/-- A flat round disk in the lower half of the cube. -/
theorem image_lower_flatDisk (x r z : ℝ) :
    (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2 / 2)) '' flatDisk x r z = flatDisk x r (z / 2) := by
  ext ⟨u, v, w⟩
  constructor
  · rintro ⟨⟨u', v', w'⟩, ⟨h1, rfl⟩, e⟩
    obtain ⟨rfl, rfl, rfl⟩ : u' = u ∧ v' = v ∧ w' / 2 = w := by simpa using e
    exact ⟨h1, rfl⟩
  · rintro ⟨h1, rfl⟩
    exact ⟨(u, v, z), ⟨h1, rfl⟩, rfl⟩

/-- A flat round disk in the upper half of the cube. -/
theorem image_upper_flatDisk (x r z : ℝ) :
    (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, (q.2.2 + 1) / 2)) '' flatDisk x r z =
      flatDisk x r ((z + 1) / 2) := by
  ext ⟨u, v, w⟩
  constructor
  · rintro ⟨⟨u', v', w'⟩, ⟨h1, rfl⟩, e⟩
    obtain ⟨rfl, rfl, rfl⟩ : u' = u ∧ v' = v ∧ (w' + 1) / 2 = w := by simpa using e
    exact ⟨h1, rfl⟩
  · rintro ⟨h1, rfl⟩
    exact ⟨(u, v, z), ⟨h1, rfl⟩, rfl⟩

/-- **A dotted unknot round a row of strands passes a crossing of two neighbours.** -/
theorem related_ring_crossing (a b : ℕ) : Related
    ((KirbyDiagram.ring (a + 2 + b)).comp
      (((KirbyDiagram.id a).tensor (.crossing 1 1)).tensor (.id b)))
    ((((KirbyDiagram.id a).tensor (.crossing 1 1)).tensor (.id b)).comp (.ring (a + 2 + b))) := by
  -- the places
  obtain ⟨A, hA, rfl⟩ := (Ioo_infinite (by norm_num : (3 / 8 : ℝ) < 7 / 16)).exists_subset_card_eq a
  obtain ⟨B, hB, rfl⟩ := (Ioo_infinite (by norm_num : (9 / 16 : ℝ) < 5 / 8)).exists_subset_card_eq b
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 7 / 16 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 9 / 16 := ⟨_, rfl⟩
  have huv : u < v := by rw [hu, hv]; norm_num
  have hAu : ∀ x ∈ A, x < u := fun x hx => hu ▸ (hA hx).2
  have hBv : ∀ x ∈ B, v < x := fun x hx => hv ▸ (hB hx).1
  obtain ⟨X, hX⟩ : ∃ X, X = insert u (A ∪ insert v B) := ⟨_, rfl⟩
  have hXc : X.card = A.card + 2 + B.card := by
    rw [hX, Finset.card_insert_of_notMem, Finset.card_union_of_disjoint,
      Finset.card_insert_of_notMem fun h => (hBv v h).false]
    · ring
    · refine Finset.disjoint_left.2 fun x hx h => ?_
      obtain rfl | h := Finset.mem_insert.1 h
      exacts [(hAu _ hx).not_gt huv, (hAu _ hx).not_gt (huv.trans (hBv _ h))]
    · simp only [Finset.mem_union, Finset.mem_insert, not_or]
      exact ⟨fun h => (hAu u h).false, huv.ne, fun h => (hBv u h).not_gt huv⟩
  have hXm : ∀ x, x ∈ X ↔ x = u ∨ x ∈ A ∨ x = v ∨ x ∈ B := fun x => by
    simp only [hX, Finset.mem_insert, Finset.mem_union]
  have hXI : ∀ x ∈ X, x ∈ Icc (3 / 8 : ℝ) (5 / 8) := fun x hx => by
    obtain rfl | h | rfl | h := (hXm x).1 hx
    · constructor <;> linarith
    · have := hA h
      constructor <;> linarith [this.1, this.2]
    · constructor <;> linarith
    · have := hB h
      constructor <;> linarith [this.1, this.2]
  have h01 : ∀ x ∈ X, x ∈ Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨by linarith [(hXI x hx).1], by linarith [(hXI x hx).2]⟩
  have hXr : ∀ e ∈ X, |e - 1 / 2| < (1 / 3 : ℝ) := fun e he =>
    abs_lt.2 ⟨by linarith [(hXI e he).1], by linarith [(hXI e he).2]⟩
  -- the pieces
  obtain ⟨R, hR⟩ := exists_isRow h01 (x := 1 / 2) (r := 1 / 3) (z := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) fun e he => (hXr e he).ne
  obtain ⟨C, hC, hCu⟩ := exists_isPlain_swap huv hXm hAu hBv h01
  obtain ⟨V, hV, hVu⟩ := exists_isPlain_strands h01 rfl
  obtain ⟨K, hK⟩ := exists_isStack R C
  obtain ⟨K', hK'⟩ := exists_isStack C R
  have hC' := hasClass_of_isPlain
    (w := ((PROB.Word.id A.card).tensor (.braid 1 1)).tensor (.id B.card)) hC
  have hR' := hasClass_ring hR hXr hXc
  refine ⟨X, X, K, K', hR'.stack hC' hK, hC'.stack hR' hK', IsIsotopic.twoEquivalent ?_⟩
  obtain ⟨M, hM⟩ := exists_isStack C V
  obtain ⟨N, hN⟩ := exists_isStack K V
  obtain ⟨L, hL⟩ := exists_isStack R M
  obtain ⟨L', hL'⟩ := exists_isStack V K'
  refine ((hN.isIsotopic_of_strands_above hVu hV.1).trans (hK.assoc hN hM hL)).trans
    (IsIsotopic.trans ?_ (hL'.isIsotopic_of_strands_below hVu hV.1).symm)
  -- the braid
  have hu' : u ∈ X := (hXm u).2 (Or.inl rfl)
  have hv' : v ∈ X := (hXm v).2 (by simp)
  have hout : ∀ x ∈ X, x ∉ Ioo u v := fun x hx h => by
    obtain rfl | hx | rfl | hx := (hXm x).1 hx
    exacts [h.1.false, (hAu x hx).not_gt h.1, h.2.false, (hBv x hx).not_gt h.2]
  have hsw : ∀ {x}, x ∈ X → Equiv.swap u v x ∈ X := fun {x} hx => by
    rw [Equiv.swap_apply_def]
    split_ifs
    exacts [hv', hu', hx]
  refine isIsotopic_of_graphs (P := fun (e : X) t => exchanged u v e (4 * t - 2))
    (fun e => (contDiff_exchanged _).comp (by fun_prop)) (x := 1 / 2) (r := 1 / 3) (s := 1 / 2 / 2)
    (t := ((1 / 2 + 1) / 2 + 1) / 2) (by norm_num) (by norm_num) (fun e t _ => ?_)
    (fun t _ e e' h => ?_) (by norm_num) (by norm_num) (fun p hp => ?_) ?_ ?_ ?_
  · obtain ⟨h1, h2⟩ := exchanged_mem huv (by linarith : 3 / 8 ≤ u) (by linarith : v ≤ 5 / 8)
      (hXI e e.2) (4 * t - 2)
    have h3 := mul_nonneg (sub_nonneg.2 h1.1) (sub_nonneg.2 h1.2)
    have h4 := mul_nonneg (neg_le_iff_add_nonneg.1 h2.1) (sub_nonneg.2 h2.2)
    nlinarith
  · have key : ∀ {e e' : X}, exchanged u v e (4 * t - 2) = exchanged u v e' (4 * t - 2) →
        ¬ (e : ℝ) < e' := fun {e e'} h hlt => by
      have h1 := (exchanged_front huv (hout _ e.2) (hout _ e'.2) hlt (congrArg Prod.fst h)).2.2
      exact h1.ne (congrArg Prod.snd h)
    exact Subtype.ext (le_antisymm (not_lt.1 (key h.symm)) (not_lt.1 (key h)))
  · obtain ⟨x, y, z⟩ := p
    rw [hL.mem_undotted_iff, hM.mem_undotted_iff, hR.1, hVu, hCu]
    simp only [mem_ofPred_eq] at hp ⊢
    constructor
    · rintro (⟨h1, rfl, h2⟩ | ⟨h1, e, he, h2⟩ | ⟨h1, rfl, h2⟩)
      · exact ⟨⟨x, h1⟩, (exchanged_of_le (by linarith [h2.2])).symm⟩
      · exact ⟨⟨e, he⟩, h2.trans (congrArg _ (by ring))⟩
      · refine ⟨⟨Equiv.swap u v x, hsw h1⟩, ?_⟩
        rw [exchanged_of_ge (by linarith [h2.1]), Equiv.swap_apply_self]
    · rintro ⟨⟨e, he⟩, h⟩
      rcases le_total z (1 / 2) with hz | hz
      · rw [exchanged_of_le (by linarith)] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact Or.inl ⟨he, rfl, by linarith [hp.1], by linarith⟩
      rcases le_total z (3 / 4) with hz' | hz'
      · exact Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, e, he, h.trans (congrArg _ (by ring))⟩)
      · rw [exchanged_of_ge (by linarith)] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact Or.inr (Or.inr ⟨hsw he, rfl, by linarith, by linarith [hp.2]⟩)
  · ext ⟨x, y, z⟩
    rw [hL.mem_undotted_iff, hM.mem_undotted_iff, hL'.mem_undotted_iff, hK'.mem_undotted_iff, hR.1,
      hVu]
  · rw [hL.2, hM.2, hC.1, hV.1, hR.2]
    simp only [image_empty, union_empty, image_singleton, image_lower_flatDisk]
  · rw [hL'.2, hK'.2, hC.1, hV.1, hR.2]
    simp only [image_empty, empty_union, image_singleton, image_upper_flatDisk]

end Kirby.CubeTangle

end
