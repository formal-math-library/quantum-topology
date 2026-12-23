/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.CrossRatioFlip.Coordinates

/-!
# The cross-ratio coordinates after a diagonal exchange

The four sides of a square may be glued to each other. So when its diagonal is exchanged, the
coordinate of an edge gets one factor for each side of the square which it is.

## Main statements

* `FurtherNotions.CrossRatioFlip.HasCrossRatios.diagonalExchange`: the cross-ratio coordinates of a
  framed local system after a diagonal exchange.
-/

open FockGoncharov Surface Surface.DiagonalExchange

noncomputable section

namespace FurtherNotions.CrossRatioFlip

universe u v

variable {K : Type v} [Field K] {F E : Type*} [DecidableEq F]

/-- The factor by which the exchange of the diagonal changes the cross-ratio at a side `q` of the
square. -/
def sideFactor (X : K) (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3) (q : F × Fin 3) : K :=
  ((if (f₁, k₁ + 1) = q then 1 + X else 1) * (if (f₂, k₂ + 1) = q then 1 + X else 1)) *
    ((if (f₁, k₁ + 2) = q then (1 + X⁻¹)⁻¹ else 1) * (if (f₂, k₂ + 2) = q then (1 + X⁻¹)⁻¹ else 1))

/-- A factor for an edge is a factor for each of its two sides. -/
theorem ite_side [DecidableEq E] {S : Type*} [TopologicalSpace S] {T : IdealTriangulation S F E}
    {q r : F × Fin 3} (hm : T.IsMate q r) (s : F × Fin 3) (c : K) :
    (if T.side s.1 s.2 = T.side q.1 q.2 then c else 1) =
      (if s = q then c else 1) * (if s = r then c else 1) := by
  by_cases h : T.side s.1 s.2 = T.side q.1 q.2
  · rw [if_pos h]
    rcases T.side_le_two s q r h hm.2 with rfl | h' | rfl
    · rw [if_pos rfl, if_neg hm.1, mul_one]
    · exact absurd h' hm.1
    · rw [if_pos rfl, if_neg (Ne.symm hm.1), one_mul]
  · rw [if_neg h, if_neg fun e => h (by rw [e]), if_neg fun e => h (by rw [e, hm.2]), one_mul]

variable {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M] {P : Finset M}
  {T : IdealTriangulation ↥((P : Set M)ᶜ) F E} {L : FramedLocalSystem K 2 P} {x : E → K}
  {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- The exchange of the diagonal at all the sides but the diagonal. -/
theorem isReplaced_diagonalExchange (hx : HasCrossRatios T L x) (hmate : ∀ q, ∃ r, T.IsMate q r)
    (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) (hX : x (T.side f₁ k₁) ≠ -1) {q : F × Fin 3}
    (h₁ : q ≠ (f₁, k₁)) (h₂ : q ≠ (f₂, k₂)) :
    IsReplaced T (T.diagonalExchange hf hd) L q (perm f₁ k₁ f₂ k₂ q)
      (sideFactor (x (T.side f₁ k₁)) f₁ k₁ f₂ k₂ (perm f₁ k₁ f₂ k₂ q)) := by
  have hm : T.IsMate (f₁, k₁) (f₂, k₂) := ⟨fun h => hf (congrArg Prod.fst h), hd⟩
  have hbd := (hx.opposite_ne_iff hm).2 hX
  have n1 : ∀ k l : Fin 3, ((f₁, k) : F × Fin 3) ≠ (f₂, l) := fun k l h => hf (congrArg Prod.fst h)
  have n2 : ∀ k l : Fin 3, ((f₂, k) : F × Fin 3) ≠ (f₁, l) := fun k l h => (n1 l k) h.symm
  have n3 : ∀ (f : F) (k : Fin 3), ((f, k + 1) : F × Fin 3) ≠ (f, k + 2) := fun f k h =>
    fin_three_add_two_ne_add_one k (congrArg Prod.snd h).symm
  have n4 : ∀ (f : F) (k : Fin 3), ((f, k + 2) : F × Fin 3) ≠ (f, k + 1) := fun f k h =>
    (n3 f k) h.symm
  by_cases h3 : q = (f₁, k₁ + 1)
  · rw [h3, perm_fst_add_one k₁ k₂ hf, sideFactor, if_neg (n3 _ _), if_neg (n2 _ _), if_pos rfl,
      if_neg (n2 _ _), one_mul, one_mul, mul_one]
    exact (isRecut_fst hf hd).isReplaced_add_one hx hm hbd
  by_cases h4 : q = (f₁, k₁ + 2)
  · rw [h4, perm_fst_add_two k₁ k₂ hf, sideFactor, if_neg (n1 _ _), if_pos rfl, if_neg (n1 _ _),
      if_neg (n4 _ _), one_mul, one_mul, mul_one]
    exact (isRecut_fst hf hd).isReplaced_add_two hx hm hbd
  by_cases h5 : q = (f₂, k₂ + 1)
  · rw [h5, perm_snd_add_one k₁ k₂ hf, sideFactor, if_neg (n1 _ _), if_neg (n3 _ _),
      if_neg (n1 _ _), if_pos rfl, one_mul, one_mul, one_mul, hd]
    exact (isRecut_snd hf hd).isReplaced_add_one hx hm.symm hbd.symm
  by_cases h6 : q = (f₂, k₂ + 2)
  · rw [h6, perm_snd_add_two k₁ k₂, sideFactor, if_pos rfl, if_neg (n2 _ _), if_neg (n4 _ _),
      if_neg (n2 _ _), mul_one, mul_one, mul_one, hd]
    exact (isRecut_snd hf hd).isReplaced_add_two hx hm.symm hbd.symm
  rw [perm_of_ne k₁ k₂ h3 h4 h5 h6, sideFactor, if_neg (Ne.symm h3), if_neg (Ne.symm h5),
    if_neg (Ne.symm h4), if_neg (Ne.symm h6), one_mul, one_mul]
  obtain ⟨f, k⟩ := q
  obtain ⟨r, hr⟩ := hmate (f, k)
  refine isReplaced_of_faceMap_eq (faceMap_diagonalExchange_of_ne hf hd ?_ ?_) hx hr
  · rintro rfl
    rcases fin_three_cases k₁ k with rfl | rfl | rfl
    exacts [h₁ rfl, h3 rfl, h4 rfl]
  · rintro rfl
    rcases fin_three_cases k₂ k with rfl | rfl | rfl
    exacts [h₂ rfl, h5 rfl, h6 rfl]

/-- **The cross-ratio coordinates after a diagonal exchange.** The coordinate `X` of the diagonal is
inverted. That of another edge is multiplied by `1 + X` for each side of the square which it is and
which follows the diagonal in a face, and by `(1 + X⁻¹)⁻¹` for each one that precedes it. -/
theorem HasCrossRatios.diagonalExchange [DecidableEq E] (hx : HasCrossRatios T L x)
    (hmate : ∀ q, ∃ r, T.IsMate q r) (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) {X : K}
    (hX : x (T.side f₁ k₁) = X) (hX' : X ≠ -1) {y : E → K} (hy : y (T.side f₁ k₁) = X⁻¹)
    (hy' : ∀ e, e ≠ T.side f₁ k₁ → y e = x e *
      ((if T.side f₁ (k₁ + 1) = e then 1 + X else 1) *
        (if T.side f₂ (k₂ + 1) = e then 1 + X else 1)) *
      ((if T.side f₁ (k₁ + 2) = e then (1 + X⁻¹)⁻¹ else 1) *
        (if T.side f₂ (k₂ + 2) = e then (1 + X⁻¹)⁻¹ else 1))) :
    HasCrossRatios (T.diagonalExchange hf hd) L y := by
  subst hX
  have hm : T.IsMate (f₁, k₁) (f₂, k₂) := ⟨fun h => hf (congrArg Prod.fst h), hd⟩
  have hR := fun {q : F × Fin 3} => isReplaced_diagonalExchange (q := q) hx hmate hf hd hX'
  refine hasCrossRatios_iff.2 fun q r hqr => ?_
  have hqr' := (isMate_diagonalExchange hf hd).1 hqr
  have hside : ∀ p : F × Fin 3, (T.diagonalExchange hf hd).side p.1 p.2 =
      T.side (perm f₁ k₁ f₂ k₂ p).1 (perm f₁ k₁ f₂ k₂ p).2 := flipSide_eq k₁ k₂ T.side hf
  obtain ⟨hfix₁, hfix₂⟩ := perm_diag (k₁ := k₁) (k₂ := k₂) hf
  have hdiag := isMate_diag hf hd
  have hbd := (hx.opposite_ne_iff hm).2 hX'
  by_cases h₁ : q = (f₁, k₁)
  · subst h₁
    obtain rfl := hdiag.unique hqr
    rw [hside (f₁, k₁), hfix₁, hy]
    exact (isRecut_fst hf hd).crossRatio_diag (isRecut_snd hf hd) hx hm hbd
  by_cases h₂ : q = (f₂, k₂)
  · subst h₂
    obtain rfl := hdiag.symm.unique hqr
    rw [hside (f₂, k₂), hfix₂, show T.side (f₂, k₂).1 (f₂, k₂).2 = T.side f₁ k₁ from hd.symm, hy,
      hd]
    exact (isRecut_snd hf hd).crossRatio_diag (isRecut_fst hf hd) hx hm.symm hbd.symm
  have h₃ : r ≠ (f₁, k₁) := by
    rintro rfl
    exact h₂ (hqr.symm.unique hdiag)
  have h₄ : r ≠ (f₂, k₂) := by
    rintro rfl
    exact h₁ (hqr.symm.unique hdiag.symm)
  have hq := hR h₁ h₂
  have hr := hR h₃ h₄
  obtain ⟨hX, -, h0⟩ := hx.square hqr'
  refine ⟨⟨by rwa [hq.1.1, hq.1.2], hq.2.1⟩, ?_⟩
  rw [hq.crossRatio_eq hr hqr', hside, hy' _ ?_, hX, ite_side hqr' (f₁, k₁ + 1),
    ite_side hqr' (f₂, k₂ + 1), ite_side hqr' (f₁, k₁ + 2), ite_side hqr' (f₂, k₂ + 2), sideFactor,
    sideFactor]
  · have alg : ∀ c a a' b b' d d' e e' : K, c * (a * a' * (b * b')) * (d * d' * (e * e')) =
        c * (a * b * (d * e)) * (a' * b' * (d' * e')) := fun _ _ _ _ _ _ _ _ _ => by ring
    exact alg _ _ _ _ _ _ _ _ _
  · intro e
    rcases T.side_le_two _ (f₁, k₁) (f₂, k₂) e hd with h | h | h
    · exact h₁ ((perm f₁ k₁ f₂ k₂).injective (h.trans hfix₁.symm))
    · exact hm.1 h
    · exact h₂ ((perm f₁ k₁ f₂ k₂).injective (h.trans hfix₂.symm))

end FurtherNotions.CrossRatioFlip
