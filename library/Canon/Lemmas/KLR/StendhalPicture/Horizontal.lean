import Canon.Lemmas.KLR.StendhalPicture.LineMotions
import Canon.Lemmas.KLR.StendhalPicture.Reading
import Mathlib.Topology.Separation.Connected

/-!
# Horizontal isotopies of drawn Stendhal diagrams

Two pictures with the same order of the strands at every height are isotopic: the points of the
strip move horizontally.

## Main results

* `KLR.StendhalPicture.isotopic_of_lt_iff`
* `KLR.StendhalPicture.Reads.isotopic`: pictures with the same crossings and dots at the same
  heights and with the same order of the strands at the bottom are isotopic.
-/

universe u

open Filter Set Topology

namespace KLR.StendhalPicture

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}
  {P P' : StendhalPicture lam ν}

/-- The picture `P` with other curves that have the same order at every height. -/
def ofCurves (P : StendhalPicture lam ν) (c : Strand l ν → C(unitInterval, ℝ))
    (h : ∀ s t y, c s y < c t y ↔ P.curve s y < P.curve t y) : StendhalPicture lam ν where
  label := P.label
  curve := c
  dots := P.dots
  red_lt hm y := (h _ _ y).2 (P.red_lt hm y)
  black_lt hab := (h _ _ 0).2 (P.black_lt hab)
  crosses {s t} hst y hy := by
    have := P.crosses hst (y := y) (by simpa only [le_antisymm_iff, ← not_lt, h] using hy)
    simpa only [Crosses, h] using this
  eq_or_eq {s t r y} hst hy hy' := P.eq_or_eq (y := y) hst
    (by simpa only [le_antisymm_iff, ← not_lt, h] using hy)
    (by simpa only [le_antisymm_iff, ← not_lt, h] using hy')
  dot_free {a y} hy := by
    simpa only [ne_eq, le_antisymm_iff, ← not_lt, h] using P.dot_free hy

/-- A homeomorphism that keeps the heights takes a picture to another one, if it takes the points of
the strands to each other. -/
theorem isImage_of_forall {φ : Strip ≃ₜ Strip} (hl : P'.label = P.label) (hd : P'.dots = P.dots)
    (h : ∀ s y, φ (P.curve s y, y) = (P'.curve s y, y)) : IsImage φ P P' where
  label_eq := hl
  image_points s := by
    refine Subset.antisymm ?_ fun p hp =>
      ⟨(P.curve s p.2, p.2), rfl, (h s p.2).trans (Prod.ext (Eq.symm hp) rfl)⟩
    rintro _ ⟨⟨x, y⟩, hx : x = P.curve s y, rfl⟩
    rw [hx, h]
    exact rfl
  image_dotPoints a := by
    refine Subset.antisymm ?_ fun p hp =>
      ⟨(P.curve (Sum.inr a) p.2, p.2), ⟨hd ▸ hp.1, rfl⟩, (h _ p.2).trans (Prod.ext hp.2.symm rfl)⟩
    rintro _ ⟨⟨x, y⟩, ⟨hy, hx : x = P.curve (Sum.inr a) y⟩, rfl⟩
    rw [hx, h]
    exact ⟨hd ▸ hy, rfl⟩

/-- A weighted mean of two pairs of numbers in the same order has this order. -/
theorem mean_lt_mean_iff (t : unitInterval) {a b a' b' : ℝ} (h : a < b ↔ a' < b')
    (h' : b < a ↔ b' < a') : (1 - t) * a + t * a' < (1 - t) * b + t * b' ↔ a < b := by
  have key {a b a' b' : ℝ} (h : a < b) (h' : a' < b') :
      (1 - t) * a + t * a' < (1 - t) * b + t * b' := by
    obtain ht | ht := t.2.1.eq_or_lt
    · simpa [← ht] using h
    · nlinarith [mul_lt_mul_of_pos_left h' ht, t.2.2]
  obtain hab | rfl | hab := lt_trichotomy a b
  · exact iff_of_true (key hab (h.1 hab)) hab
  · obtain rfl : a' = b' := le_antisymm (not_lt.1 fun hb => (h'.2 hb).false)
      (not_lt.1 fun hb => (h.2 hb).false)
    simp
  · exact iff_of_false (key hab (h'.1 hab)).asymm hab.asymm

/-- Pictures with the same order of the strands at every height are isotopic. -/
theorem isotopic_of_lt_iff (hl : P'.label = P.label) (hd : P'.dots = P.dots)
    (h : ∀ s t y, P.curve s y < P.curve t y ↔ P'.curve s y < P'.curve t y) : P.Isotopic P' := by
  let c (s : Strand l ν) (z : unitInterval × unitInterval) : ℝ :=
    (1 - z.1) * P.curve s z.2 + z.1 * P'.curve s z.2
  have hc (s) : Continuous (c s) := by fun_prop
  have h' (s t u y) : c s (u, y) < c t (u, y) ↔ P.curve s y < P.curve t y :=
    mean_lt_mean_iff u (h s t y) (h t s y)
  obtain ⟨φ, hφ, h₀, -, h₁⟩ := exists_horizontal_isotopy hc fun s t u y =>
    (h' s t u y).trans (h' s t 0 y).symm
  have h₂ (s u y) : φ u (P.curve s y, y) = (c s (u, y), y) := by simpa [c] using h₁ s u y
  exact ⟨φ, hφ, h₀, fun u => ⟨P.ofCurves (fun s => ⟨fun y => c s (u, y), by fun_prop⟩)
    fun s t y => h' s t u y, isImage_of_forall rfl rfl fun s y => h₂ s u y⟩,
      isImage_of_forall hl hd fun s y => by simpa [c] using h₂ s 1 y⟩

/-- Two pairs of curves that cross at the same heights have the same order at every height, if they
have it at the bottom. -/
theorem lt_iff_of_crosses {f g f' g' : C(unitInterval, ℝ)} (h : ∀ y, f y = g y ↔ f' y = g' y)
    (hf : ∀ y, f y = g y → Crosses f g y) (hf' : ∀ y, f' y = g' y → Crosses f' g' y)
    (h0 : f 0 < g 0 ↔ f' 0 < g' 0) (y : unitInterval) : f y < g y ↔ f' y < g' y := by
  let D (y : unitInterval) : ℝ := (g y - f y) * (g' y - f' y)
  have hD : Continuous D := by fun_prop
  have hD₀ {y} (hy : f y ≠ g y) : D y ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 hy.symm) (sub_ne_zero.2 fun h' => hy ((h y).2 h'.symm))
  have hD₁ {y} (hy : f y ≠ g y) : 0 < D y ↔ (f y < g y ↔ f' y < g' y) := by
    have hy' : f' y ≠ g' y := fun h' => hy ((h y).2 h')
    obtain hy | hy := hy.lt_or_gt <;> obtain hy' | hy' := hy'.lt_or_gt <;>
      simp [D, mul_pos_iff, hy, hy', hy.asymm, hy'.asymm]
  have hAB (y) : (∀ᶠ z in 𝓝[≠] y, 0 < D z) ∨ ∀ᶠ z in 𝓝[≠] y, D z < 0 := by
    by_cases hy : f y = g y
    · rw [← nhdsLT_sup_nhdsGT, eventually_sup, eventually_sup]
      obtain ⟨-, -, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := hf y hy <;>
        obtain ⟨-, -, ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩⟩ := hf' y ((h y).1 hy)
      · exact .inl ⟨(h₁.and h₃).mono fun z h => mul_pos (sub_pos.2 h.1) (sub_pos.2 h.2),
          (h₂.and h₄).mono fun z h => mul_pos_of_neg_of_neg (sub_neg.2 h.1) (sub_neg.2 h.2)⟩
      · exact .inr
          ⟨(h₁.and h₃).mono fun z h => mul_neg_of_pos_of_neg (sub_pos.2 h.1) (sub_neg.2 h.2),
          (h₂.and h₄).mono fun z h => mul_neg_of_neg_of_pos (sub_neg.2 h.1) (sub_pos.2 h.2)⟩
      · exact .inr
          ⟨(h₁.and h₃).mono fun z h => mul_neg_of_neg_of_pos (sub_neg.2 h.1) (sub_pos.2 h.2),
          (h₂.and h₄).mono fun z h => mul_neg_of_pos_of_neg (sub_pos.2 h.1) (sub_neg.2 h.2)⟩
      · exact .inl
          ⟨(h₁.and h₃).mono fun z h => mul_pos_of_neg_of_neg (sub_neg.2 h.1) (sub_neg.2 h.2),
          (h₂.and h₄).mono fun z h => mul_pos (sub_pos.2 h.1) (sub_pos.2 h.2)⟩
    · obtain hy | hy := (hD₀ hy).lt_or_gt
      · exact .inr ((hD.continuousAt.eventually_lt_const hy).filter_mono nhdsWithin_le_nhds)
      · exact .inl ((hD.continuousAt.eventually_const_lt hy).filter_mono nhdsWithin_le_nhds)
  have hA : {y | ∀ᶠ z in 𝓝[≠] y, 0 < D z}ᶜ = {y | ∀ᶠ z in 𝓝[≠] y, D z < 0} := by
    ext y
    rw [mem_compl_iff, mem_ofPred_eq, mem_ofPred_eq]
    exact ⟨(hAB y).resolve_left, fun hB hA => (hA.and hB).exists.elim fun _ h => h.1.asymm h.2⟩
  have hA' : {y | ∀ᶠ z in 𝓝[≠] y, 0 < D z} = univ := IsClopen.eq_univ
    ⟨⟨hA ▸ isOpen_setOfPred_eventually_nhdsWithin⟩, isOpen_setOfPred_eventually_nhdsWithin⟩
    ⟨0, (hD.continuousAt.eventually_const_lt ((hD₁ fun h => (hf 0 h).1.false).2 h0)).filter_mono
      nhdsWithin_le_nhds⟩
  by_cases hy : f y = g y
  · simp [hy, (h y).1 hy]
  · have hA : ∀ᶠ z in 𝓝[≠] y, 0 < D z := eq_univ_iff_forall.1 hA' y
    exact (hD₁ hy).1 ((ge_of_tendsto (hD.continuousAt.mono_left nhdsWithin_le_nhds)
      (hA.mono fun _ => le_of_lt)).lt_of_ne (hD₀ hy).symm)

variable {L : List (unitInterval × Sym2 (Strand l ν))}

theorem Reads.curve_eq_iff (h : P.Reads L) {s t : Strand l ν} (hst : s ≠ t) (y : unitInterval) :
    P.curve s y = P.curve t y ↔ (y, s(s, t)) ∈ L := by
  rw [← h.2]
  refine ⟨fun hy => .inl ⟨s, t, hst, hy, rfl⟩, ?_⟩
  rintro (⟨s', t', -, hy, h⟩ | ⟨a, -, h⟩)
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 h
    exacts [hy, hy.symm]
  · exact absurd (by simpa using h) fun h : s = _ ∧ t = _ => hst (h.1.trans h.2.symm)

theorem Reads.mem_dots_iff (h : P.Reads L) (a : Fin (Multiset.card ν)) (y : unitInterval) :
    y ∈ P.dots a ↔ (y, s(Sum.inr a, Sum.inr a)) ∈ L := by
  rw [← h.2]
  refine ⟨fun hy => .inr ⟨a, hy, rfl⟩, ?_⟩
  rintro (⟨s', t', h', hy, h⟩ | ⟨b, hb, h⟩)
  · exact absurd (by simpa [eq_comm] using h) fun h : s' = _ ∧ t' = _ => h' (h.1.trans h.2.symm)
  · obtain rfl : a = b := by simpa using h
    exact hb

/-- Pictures with the same crossings and dots at the same heights and with the same order of the
strands at the bottom are isotopic. -/
theorem Reads.isotopic (h : P.Reads L) (h' : P'.Reads L) (hl : P'.label = P.label)
    (h0 : ∀ s t, P.curve s 0 < P.curve t 0 ↔ P'.curve s 0 < P'.curve t 0) : P.Isotopic P' := by
  refine isotopic_of_lt_iff hl (funext fun a => Finset.ext fun y =>
    (h'.mem_dots_iff a y).trans (h.mem_dots_iff a y).symm) fun s t => ?_
  obtain rfl | hst := eq_or_ne s t
  · simp
  · exact lt_iff_of_crosses (fun y => (h.curve_eq_iff hst y).trans (h'.curve_eq_iff hst y).symm)
      (fun y => P.crosses hst) (fun y => P'.crosses hst) (h0 s t)

end KLR.StendhalPicture
