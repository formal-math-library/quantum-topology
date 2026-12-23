import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.ProjectiveLine
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.Monodromy

/-!
# Reflections in two triangles glued along all their sides

Two triangles of the plane glued along their three sides give, at each corner of the first one, an
element `γ k` that fixes the flag there and carries the two neighbouring quadrilaterals into one
another.  Exchanging at some corners the flag with the other flag fixed by that element changes
the three edge functions by monomials.

## Main definitions and statements

* `GarsideBaxter.DonaldsonThomas.IsCornerTriple`: the configuration.
* `GarsideBaxter.DonaldsonThomas.reflectionExponent`: the exponents of the monomials.
* `GarsideBaxter.DonaldsonThomas.IsCornerTriple.reflection`: the new edge functions.
-/

open Matrix FockGoncharov
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

variable {K : Type*} [Field K]

/-- Three flags in the plane are generic when they are different. -/
theorem isGenericTriple_of_ne {G : Fin 3 → Flag K 2} (h : ∀ k, G k ≠ G (k + 1)) :
    IsGenericTriple G := by
  choose g hg using fun i => QuotientGroup.mk_surjective (G i)
  obtain rfl : G = fun i => (g i : Flag K 2) := funext fun i => (hg i).symm
  rw [← isGenericFrames_iff]
  have hd : ∀ i, (g i : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := fun i =>
    ((isUnit_iff_isUnit_det _).1 (g i).isUnit).ne_zero
  have hne : ∀ k, (g k : Matrix (Fin 2) (Fin 2) K) 0 0 *
        (g (k + 1) : Matrix (Fin 2) (Fin 2) K) 1 0 -
      (g k : Matrix (Fin 2) (Fin 2) K) 1 0 * (g (k + 1) : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0 :=
    fun k e => h k (flag_eq_iff_det.2 (sub_eq_zero.1 e))
  intro a b c habc
  have ha : a ≤ 2 := by omega
  have hb : b ≤ 2 := by omega
  obtain rfl : c = 2 - a - b := by omega
  have hrd : ∀ u v : Fin 2 → K, rowsDet [u, v] = u 0 * v 1 - u 1 * v 0 := fun u v => by
    simp [rowsDet, rowsMatrix, det_fin_two]
  interval_cases a <;> interval_cases b <;> first | omega |
    simp [frameMinor, prefixCols, colVec, List.range_succ, hrd]
  · simpa [det_fin_two, mul_comm] using hd 2
  · simpa using hne 1
  · simpa [det_fin_two, mul_comm] using hd 1
  · exact fun e => hne 2 (by simpa using by linear_combination -e)
  · simpa using hne 0
  · simpa [det_fin_two, mul_comm] using hd 0

/-- The element that turns the standard triple `∞, 0, -1` round. -/
def turnLine : PGL(2, K) :=
  ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero !![0, -1; 1, 1] (by simp [det_fin_two]))

/-- The turn of the line on a finite point. -/
theorem turnLine_lineFlag {z : K} (hz : z + 1 ≠ 0) :
    (turnLine : PGL(2, K)) • lineFlag z = lineFlag (-1 / (z + 1)) := by
  show ((_ * lineFrame z : GL (Fin 2) K) : Flag K 2) = _
  refine flag_eq_iff_det.2 ?_
  simp [lineFrame, mul_apply, Fin.sum_univ_two]
  field_simp

/-- The turn of the line sends infinity to zero. -/
theorem turnLine_infinity : (turnLine : PGL(2, K)) • infinityFlag K = lineFlag 0 := by
  show ((_ * 1 : GL (Fin 2) K) : Flag K 2) = _
  exact flag_eq_iff_det.2 (by simp [lineFrame])

/-- The turn of the line sends minus one to infinity. -/
theorem turnLine_neg_one : (turnLine : PGL(2, K)) • lineFlag (-1 : K) = infinityFlag K := by
  show ((_ * lineFrame (-1) : GL (Fin 2) K) : Flag K 2) = _
  exact flag_eq_iff_det.2 (by simp [lineFrame, mul_apply, Fin.sum_univ_two])

/-- The turn of the line sends zero to minus one. -/
theorem turnLine_zero : (turnLine : PGL(2, K)) • lineFlag (0 : K) = lineFlag (-1 : K) := by
  simpa using turnLine_lineFlag (z := (0 : K)) (by simp)

/-- The turn of the line has order three. -/
theorem turnLine_mul_three : (turnLine * turnLine * turnLine : PGL(2, K)) = 1 := by
  rw [turnLine, ← map_mul, ← map_mul]
  refine (frameMatrix_eq_smul (κ := -1) ?_ two_pos).trans (map_one _)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]

/-- Three turns are none. -/
theorem turnLine_three_smul (G : Flag K 2) :
    (turnLine : PGL(2, K)) • (turnLine : PGL(2, K)) • (turnLine : PGL(2, K)) • G = G := by
  rw [smul_smul, smul_smul, turnLine_mul_three, one_smul]

/-- The square of the turn of the line on a finite point. -/
theorem turnLine_turnLine_lineFlag {z : K} (hz : z ≠ 0) :
    (turnLine : PGL(2, K)) • (turnLine : PGL(2, K)) • lineFlag z = lineFlag (-(z + 1) / z) := by
  rcases eq_or_ne (z + 1) 0 with h | h
  · rw [eq_neg_of_add_eq_zero_left h, turnLine_neg_one, turnLine_infinity]
    simp
  · rw [turnLine_lineFlag h, turnLine_lineFlag]
    · congr 1
      field_simp
      simp [hz]
    · intro h'
      field_simp at h'
      exact hz (by linear_combination h')

/-- The corners of a triangle in their order. -/
theorem corner_facts : ∀ k : Fin 3, k + 1 + 2 = k ∧ k + 2 + 1 = k ∧ k + 2 + 2 = k + 1 ∧
    k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 2 ≠ k + 1 := by
  decide

/-- A coordinate change that puts the side `k` of a triple at `∞, 0` and its apex at `-1`. -/
def IsNormalFrame (F : Fin 3 → Flag K 2) (k : Fin 3) (Φ : PGL(2, K)) : Prop :=
  Φ • F k = infinityFlag K ∧ Φ • F (k + 1) = lineFlag 0 ∧ Φ • F (k + 2) = lineFlag (-1)

/-- A normal frame turns to that at the next corner. -/
theorem IsNormalFrame.turn {F : Fin 3 → Flag K 2} {k : Fin 3} {Φ : PGL(2, K)}
    (h : IsNormalFrame F k Φ) : IsNormalFrame F (k + 2) (turnLine * Φ) := by
  obtain ⟨-, e1, e2, -⟩ := corner_facts k
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_smul, h.2.2, turnLine_neg_one]
  · rw [e1, mul_smul, h.1, turnLine_infinity]
  · rw [e2, mul_smul, h.2.1, turnLine_zero]

/-- The flags of two triangles glued along their sides: `F` those of the first, `D k` the apex of
the neighbour across the side `k`, `γ k` the monodromy at the corner `k`, `ξ` the edge functions. -/
structure IsCornerTriple (F D : Fin 3 → Flag K 2) (γ : Fin 3 → PGL(2, K)) (ξ : Fin 3 → K) :
    Prop where
  /-- The first triangle is generic. -/
  generic : IsGenericTriple F
  /-- The edge functions are not zero. -/
  ne_zero : ∀ k, ξ k ≠ 0
  /-- They are the edge functions of the quadrilaterals. -/
  edge : ∀ k, edgeCoordinate ![F k, D k, F (k + 1), F (k + 2)] 1 = ξ k
  /-- The monodromy fixes the flag at its corner. -/
  fix : ∀ k, γ k • F k = F k
  /-- It carries one quadrilateral at the corner into the other. -/
  next : ∀ k, γ k • F (k + 1) = D (k + 2) ∧ γ k • D k = F (k + 2)

/-- The other fixed point in the normal frame of its corner. -/
def otherPoint (ξ : Fin 3 → K) (k : Fin 3) : K :=
  ξ k * (1 + ξ (k + 2)) / (1 - ξ k * ξ (k + 2))

/-- The points where every reflection is generic. -/
def IsReflectionGeneric (ξ : Fin 3 → K) : Prop :=
  (∀ k, ξ k ≠ 0 ∧ 1 + ξ k ≠ 0 ∧ 1 - ξ k * ξ (k + 2) ≠ 0) ∧ 1 + ξ 0 * ξ 1 * ξ 2 ≠ 0

/-- The exponent of `ξ j` in the new edge function of the side `k`, the flags at the corners where
`s` holds being exchanged. -/
def reflectionExponent (s : Fin 3 → Bool) (k j : Fin 3) : ℤ :=
  let σ : Fin 3 → ℤ := fun i => if s i then -1 else 1
  if j = k then (σ k + σ (k + 1)) / 2
  else if j = k + 1 then (σ (k + 1) - σ (k + 2)) / 2 else (σ k - σ (k + 2)) / 2

/-- The exponents form an involution. -/
theorem reflectionExponent_mul_self (s : Fin 3 → Bool) (i l : Fin 3) :
    ∑ j, reflectionExponent s i j * reflectionExponent s j l = if i = l then 1 else 0 := by
  revert s i l
  decide

namespace IsCornerTriple

variable {F D : Fin 3 → Flag K 2} {γ : Fin 3 → PGL(2, K)} {ξ : Fin 3 → K} {k : Fin 3}
  {Φ : PGL(2, K)}

/-- A corner triple has a normal frame at each corner. -/
theorem exists_normalFrame (h : IsCornerTriple F D γ ξ) (k : Fin 3) :
    ∃ Φ, IsNormalFrame F k Φ := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : PGL(2, K), ∀ i,
      Φ • F (k + i) = ![infinityFlag K, lineFlag 0, lineFlag (-1)] i :=
    exists_smul_eq_of_vertexCoordinate_eq (h.generic.rotate k) (isGenericTriple_of_ne fun i => by
      fin_cases i
      · exact (lineFlag_ne_infinity _).symm
      · exact lineFlag_injective.ne (neg_ne_zero.2 one_ne_zero).symm
      · exact lineFlag_ne_infinity _) fun a => by
        obtain ⟨hs, hpos⟩ := Finset.mem_filter.1 a.2
        rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at hs
        have := hpos 0; have := hpos 1; have := hpos 2
        omega
  exact ⟨Φ, by simpa using hΦ 0, hΦ 1, hΦ 2⟩

/-- The apex across the side of a normal frame. -/
theorem apex (h : IsCornerTriple F D γ ξ) (hΦ : IsNormalFrame F k Φ) :
    Φ • D k = lineFlag (ξ k) := by
  have e : edgeCoordinate ![Φ • F k, Φ • D k, Φ • F (k + 1), Φ • F (k + 2)] 1 = ξ k := by
    rw [← h.edge k, ← edgeCoordinate_smul Φ ![F k, D k, F (k + 1), F (k + 2)] 1]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [hΦ.1, hΦ.2.1, hΦ.2.2] at e
  rcases eq_infinity_or_lineFlag (Φ • D k) with hd | ⟨d, hd⟩
  · refine absurd ?_ (h.ne_zero k)
    rw [← e, hd, show edgeCoordinate ![infinityFlag K, infinityFlag K, lineFlag 0, lineFlag (-1)] 1
      = edgeCoordinate (fun i => ((![(1 : GL (Fin 2) K), 1, lineFrame 0, lineFrame (-1)] i :
        GL (Fin 2) K) : Flag K 2)) 1 by congr 1; funext i; fin_cases i <;> rfl,
      edgeCoordinate_two]
    simp
  · rw [hd, edgeCoordinate_infinity_lineFlag] at e
    rw [hd]
    congr 1
    simpa using e

/-- The monodromy in the normal frame of its corner, backwards. -/
theorem inv_smul_normal (h : IsCornerTriple F D γ ξ) (hΦ : IsNormalFrame F k Φ) (z : K) :
    (Φ * (γ k)⁻¹ * Φ⁻¹) • lineFlag z =
      lineFlag (ξ k * ξ (k + 2) * z + ξ k * (1 + ξ (k + 2))) := by
  have hfix : (Φ * γ k * Φ⁻¹) • infinityFlag K = infinityFlag K := by
    rw [← hΦ.1, mul_smul, mul_smul, inv_smul_smul, h.fix]
  obtain ⟨a, b, ha, hab⟩ := exists_affine_of_smul_eq hfix
  have h2 : Φ • D (k + 2) = lineFlag (-(ξ (k + 2) + 1) / ξ (k + 2)) := by
    rw [← turnLine_three_smul (Φ • D (k + 2)), ← mul_smul turnLine Φ, h.apex hΦ.turn,
      turnLine_turnLine_lineFlag (h.ne_zero _)]
  have e1 : lineFlag b = lineFlag (-(ξ (k + 2) + 1) / ξ (k + 2)) := by
    rw [← h2, ← (h.next k).1, ← show a * 0 + b = b by simp, ← hab, ← hΦ.2.1, mul_smul, mul_smul,
      inv_smul_smul]
  have e2 : lineFlag (a * ξ k + b) = lineFlag (-1) := by
    rw [← hab, ← h.apex hΦ, mul_smul, mul_smul, inv_smul_smul, (h.next k).2, hΦ.2.2]
  have hb := lineFlag_injective e1
  have ha' := lineFlag_injective e2
  have := h.ne_zero k
  have := h.ne_zero (k + 2)
  rw [show Φ * (γ k)⁻¹ * Φ⁻¹ = (Φ * γ k * Φ⁻¹)⁻¹ by group, inv_smul_eq_iff, hab]
  congr 1
  have ea : a * ξ k * ξ (k + 2) = 1 := by
    subst hb
    field_simp at ha'
    linear_combination ha'
  subst hb
  field_simp
  linear_combination -(ξ (k + 2) * z + (1 + ξ (k + 2))) * ea

/-- The other fixed point of the monodromy. -/
theorem eq_otherPoint (h : IsCornerTriple F D γ ξ) (hg : IsReflectionGeneric ξ)
    (hΦ : IsNormalFrame F k Φ) {G : Flag K 2} (hfix : γ k • G = G) (hne : G ≠ F k) :
    Φ • G = lineFlag (otherPoint ξ k) := by
  rcases eq_infinity_or_lineFlag (Φ • G) with e | ⟨z, e⟩
  · exact absurd (smul_left_cancel _ (e.trans hΦ.1.symm)) hne
  · have e' := h.inv_smul_normal hΦ z
    rw [← e, mul_smul, mul_smul, inv_smul_smul, inv_smul_eq_iff.2 hfix.symm, e] at e'
    rw [e]
    congr 1
    rw [otherPoint, eq_div_iff (hg.1 k).2.2]
    linear_combination lineFlag_injective e'

/-- **The new edge functions.** -/
theorem reflection (h : IsCornerTriple F D γ ξ) (hg : IsReflectionGeneric ξ) (s : Fin 3 → Bool)
    {F' : Fin 3 → Flag K 2} (hfix : ∀ i, γ i • F' i = F' i)
    (hF' : ∀ i, F' i = F i ↔ s i = false) :
    IsGenericTriple F' ∧ ∀ k,
      edgeCoordinate ![F' k, (γ k)⁻¹ • F' (k + 2), F' (k + 1), F' (k + 2)] 1 =
        ∏ j, ξ j ^ reflectionExponent s k j := by
  have key : ∀ k, F' k ≠ F' (k + 1) ∧
      edgeCoordinate ![F' k, (γ k)⁻¹ • F' (k + 2), F' (k + 1), F' (k + 2)] 1 =
        ∏ j, ξ j ^ reflectionExponent s k j := fun k => by
    obtain ⟨Φ, hΦ⟩ := h.exists_normalFrame k
    have hprod : ∀ f : Fin 3 → K, ∏ j, f j = f k * f (k + 1) * f (k + 2) := fun f => by
      rw [Fin.prod_univ_three]
      fin_cases k <;> simp <;> try ring
    have hsum : 1 + ξ k * ξ (k + 1) * ξ (k + 2) ≠ 0 := by
      rw [← hprod ξ, Fin.prod_univ_three]; exact hg.2
    obtain ⟨e12, -, e22, hk1, hk2, hk3⟩ := corner_facts k
    obtain ⟨ha, ha1, hac⟩ := hg.1 k
    obtain ⟨hb, hb1, hba⟩ := hg.1 (k + 1)
    obtain ⟨hc, hc1, hcb⟩ := hg.1 (k + 2)
    rw [e12] at hba
    rw [e22] at hcb
    set a := ξ k with hadef
    set b := ξ (k + 1) with hbdef
    set c := ξ (k + 2) with hcdef
    have hΦ1 := hΦ.turn.turn
    rw [e22] at hΦ1
    have v0 : Φ • F' k = if s k then lineFlag (a * (1 + c) / (1 - a * c)) else infinityFlag K := by
      cases hs : s k
      · simpa [(hF' k).2 hs] using hΦ.1
      · exact h.eq_otherPoint hg hΦ (hfix k) fun e => by simp [(hF' k).1 e] at hs
    have v1 : Φ • F' (k + 1) =
        lineFlag (if s (k + 1) then (a * b - 1) / (1 + b) else 0) := by
      cases hs : s (k + 1)
      · simpa [(hF' _).2 hs] using hΦ.2.1
      · rw [← turnLine_three_smul (Φ • F' (k + 1)), ← mul_smul turnLine Φ,
          ← mul_smul turnLine (turnLine * Φ),
          h.eq_otherPoint hg hΦ1 (hfix _) fun e => by simp [(hF' _).1 e] at hs]
        have he : otherPoint ξ (k + 1) + 1 = (1 + b) / (1 - b * a) := by
          rw [otherPoint, e12, div_add_one hba]
          congr 1
          ring
        rw [turnLine_lineFlag (he ▸ div_ne_zero hb1 hba), he]
        congr 1
        simp only [↓reduceIte]
        field_simp
        ring
    have v2 : Φ • F' (k + 2) =
        lineFlag (if s (k + 2) then -(1 + c) / (c * (1 + b)) else -1) := by
      cases hs : s (k + 2)
      · simpa [(hF' _).2 hs] using hΦ.2.2
      · have hd : otherPoint ξ (k + 2) = c * (1 + b) / (1 - c * b) := by
          rw [otherPoint, e22]
        rw [← turnLine_three_smul (Φ • F' (k + 2)), ← mul_smul turnLine Φ,
          h.eq_otherPoint hg hΦ.turn (hfix _) fun e => by simp [(hF' _).1 e] at hs,
          turnLine_turnLine_lineFlag (hd ▸ div_ne_zero (mul_ne_zero hc hb1) hcb), hd]
        congr 1
        simp only [↓reduceIte]
        field_simp
        ring
    have vD : Φ • (γ k)⁻¹ • F' (k + 2) =
        lineFlag (if s (k + 2) then a * b * (1 + c) / (1 + b) else a) := by
      have e := h.inv_smul_normal hΦ (if s (k + 2) then -(1 + c) / (c * (1 + b)) else -1)
      rw [← v2, mul_smul, mul_smul, inv_smul_smul] at e
      rw [e]
      congr 1
      split_ifs <;> field_simp <;> ring
    have he : edgeCoordinate ![F' k, (γ k)⁻¹ • F' (k + 2), F' (k + 1), F' (k + 2)] 1 =
        edgeCoordinate ![Φ • F' k, Φ • (γ k)⁻¹ • F' (k + 2), Φ • F' (k + 1), Φ • F' (k + 2)] 1 := by
      rw [← edgeCoordinate_smul Φ ![F' k, (γ k)⁻¹ • F' (k + 2), F' (k + 1), F' (k + 2)] 1]
      congr 1
      funext i
      fin_cases i <;> rfl
    rw [he, v0, v1, v2, vD, hprod]
    refine ⟨fun e => ?_, ?_⟩
    · have e' := congrArg (Φ • ·) e
      simp only [v0, v1] at e'
      cases hs0 : s k <;> cases hs1 : s (k + 1) <;>
        simp only [hs0, hs1, Bool.false_eq_true, if_true, if_false] at e'
      · exact lineFlag_ne_infinity _ e'.symm
      · exact lineFlag_ne_infinity _ e'.symm
      · have := lineFlag_injective e'
        field_simp at this
        exact mul_ne_zero ha hc1 (by linear_combination this)
      · have := lineFlag_injective e'
        field_simp at this
        exact mul_ne_zero ha1 hsum (by linear_combination this)
    · have d1 : a * (1 + c) / (1 - a * c) + 1 = (1 + a) / (1 - a * c) := by field_simp; ring
      have d2 : a * (1 + c) / (1 - a * c) - a = a * c * (1 + a) / (1 - a * c) := by field_simp; ring
      have d3 : (a * b - 1) / (1 + b) + 1 = b * (1 + a) / (1 + b) := by field_simp; ring
      have d4 : a - (a * b - 1) / (1 + b) = (1 + a) / (1 + b) := by field_simp; ring
      have d5 : a * b * (1 + c) / (1 + b) - (a * b - 1) / (1 + b) =
          (1 + a * b * c) / (1 + b) := by field_simp; ring
      have d6 : (a * b - 1) / (1 + b) - -(1 + c) / (c * (1 + b)) =
          (1 + a * b * c) / (c * (1 + b)) := by field_simp; ring
      have d7 : a * (1 + c) / (1 - a * c) - -(1 + c) / (c * (1 + b)) =
          (1 + c) * (1 + a * b * c) / (c * (1 + b) * (1 - a * c)) := by field_simp; ring
      have d8 : a * (1 + c) / (1 - a * c) - a * b * (1 + c) / (1 + b) =
          a * (1 + c) * (1 + a * b * c) / ((1 - a * c) * (1 + b)) := by field_simp; ring
      have d9 : (0 : K) - -(1 + c) / (c * (1 + b)) = (1 + c) / (c * (1 + b)) := by field_simp; ring
      have hsum' : 1 + c * a * b ≠ 0 := fun e => hsum (by linear_combination e)
      have hac' : 1 - c * a ≠ 0 := fun e => hac (by linear_combination e)
      cases hs0 : s k <;> cases hs1 : s (k + 1) <;> cases hs2 : s (k + 2) <;>
        simp only [reflectionExponent, hs0, hs1, hs2, hk1, hk2, hk3, Bool.false_eq_true,
          if_true, if_false, edgeCoordinate_infinity_lineFlag, edgeCoordinate_lineFlag,
          sub_neg_eq_add, sub_zero, d1, d2, d3, d4, d5, d6, d7, d8, d9] <;>
        norm_num [← hadef, ← hbdef, ← hcdef] <;> field_simp [hsum', hac']
  exact ⟨isGenericTriple_of_ne fun k => (key k).1, fun k => (key k).2⟩

end IsCornerTriple

end GarsideBaxter.DonaldsonThomas
