/-
The half turn of the last pair of lines.
-/
import Canon.Lemmas.Jacobi.Strands.BraidWord.Gathering
import Canon.Lemmas.Jacobi.Strands.BraidWord.ThreeLines

/-!
# The last pair

The half turn of the last two lines, seen from the feet where the lines are gathered in two steps,
is the half turn of two lines conjugated by the associator on three.

## Main results

* `Jacobi.Strands.segment_gathered_mul_halfTurn_last`

This file contains lemmas and auxiliary definitions only.
-/

open Braid BraidGroup Function StrandChord.BraidRep

noncomputable section

namespace Jacobi.Strands

variable {m : ℕ}

/-- The lines before the last pair, the last but one and the last, as three. -/
def clusterPair (m : ℕ) (x : Fin (m + 2)) : Fin 3 :=
  if x.val < m then 0 else if x.val = m then 1 else 2

/-- The three places as a cabling. -/
theorem cab_last : cab (m + 2) m = fun x => some (clusterPair m x) := by
  funext x
  have := x.isLt
  unfold cab clusterPair
  split_ifs <;> first | rfl | omega

/-- The letter at the last place. -/
def lastLetter (m : ℕ) (b : Bool) : Fin (m + 2 - 1) × Bool := (⟨m, Nat.lt_succ_self m⟩, b)

/-- The polygon of the last letter by places. -/
theorem polygon_lastLetter (b : Bool) (x : Fin (m + 2)) :
    (x.val < m → turnFeet (m + 2) (lastLetter m b) x = ![(x.val : ℝ), 0] ∧
      (lineFeet (m + 2) ∘ adjSwap (m + 2) (lastLetter m b).1) x = ![(x.val : ℝ), 0]) ∧
    (x.val = m → turnFeet (m + 2) (lastLetter m b) x = ![(m : ℝ) + 2⁻¹, cond b (-2⁻¹) 2⁻¹] ∧
      (lineFeet (m + 2) ∘ adjSwap (m + 2) (lastLetter m b).1) x = ![(m : ℝ) + 1, 0]) ∧
    (x.val = m + 1 → turnFeet (m + 2) (lastLetter m b) x = ![(m : ℝ) + 2⁻¹, cond b 2⁻¹ (-2⁻¹)] ∧
      (lineFeet (m + 2) ∘ adjSwap (m + 2) (lastLetter m b).1) x = ![(m : ℝ), 0]) := by
  have hv : (lastLetter m b).1.val = m := rfl
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    rw [lineFeet_comp_adjSwap (lastLetter m b)] <;>
    unfold turnFeet
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact ⟨rfl, rfl⟩
  · rw [if_pos (h.trans hv.symm), if_pos (h.trans hv.symm), hv]
    exact ⟨rfl, rfl⟩
  · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega), hv]
    exact ⟨rfl, rfl⟩

/-- A side of the polygon of the last letter commutes with collapsing the lines before the pair. -/
theorem segment_collapse_mul_segment (b : Bool) :
    segment (collapse m 0 (lineFeet (m + 2))) (lineFeet (m + 2)) *
        halfTurn (m + 2) (lastLetter m b) =
      segment (collapse m 0 (lineFeet (m + 2))) (collapse m 0 (turnFeet (m + 2) (lastLetter m b))) *
        segment (collapse m 0 (turnFeet (m + 2) (lastLetter m b)))
          (collapse m 0 (lineFeet (m + 2) ∘ adjSwap (m + 2) (lastLetter m b).1)) *
        segment (collapse m 0 (lineFeet (m + 2) ∘ adjSwap (m + 2) (lastLetter m b).1))
          (lineFeet (m + 2) ∘ adjSwap (m + 2) (lastLetter m b).1) := by
  set a := lastLetter m b with ha
  set l := lineFeet (m + 2) with hl
  set T := turnFeet (m + 2) a with hTf
  set l' := lineFeet (m + 2) ∘ adjSwap (m + 2) a.1 with hl'
  have hlow : ∀ x : Fin (m + 2), x.val < m → T x = l x ∧ l' x = l x := fun x hx =>
    ⟨((polygon_lastLetter b x).1 hx).1, ((polygon_lastLetter b x).1 hx).2⟩
  have hge : ∀ (α β γ : ℝ), 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      ∀ x : Fin (m + 2), ¬ x.val < m → (m : ℝ) ≤ (α • l + β • T + γ • l') x 0 := by
    intro α β γ hα hβ hγ hsum x hx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases (show x.val = m ∨ x.val = m + 1 by have := x.isLt; omega) with h | h
    · rw [hTf, hl', ha, ((polygon_lastLetter b x).2.1 h).1, ((polygon_lastLetter b x).2.1 h).2]
      simp [hl, lineFeet, h]
      nlinarith
    · rw [hTf, hl', ha, ((polygon_lastLetter b x).2.2 h).1, ((polygon_lastLetter b x).2.2 h).2]
      simp [hl, lineFeet, h]
      nlinarith
  have hlow' : ∀ (α β γ : ℝ), α + β + γ = 1 → ∀ x : Fin (m + 2), x.val < m →
      (α • l + β • T + γ • l') x = l x := fun α β γ hsum x hx => by
    simp [(hlow x hx).1, (hlow x hx).2, ← add_smul, hsum]
  have key : ∀ (α β γ : ℝ), 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 → (α = 0 ∨ γ = 0) →
      ∀ d, 0 ≤ d → d ≤ 1 → ∀ x y, collapse m d (α • l + β • T + γ • l') x =
        collapse m d (α • l + β • T + γ • l') y →
        x = y ∨ (x.val < m ∧ y.val < m ∧ d = 0) := by
    intro α β γ hα hβ hγ hsum h0 d hd hd' x y hxy
    have hi := injective_combination_turn a hα hβ hγ (by linarith) h0
    have small : ∀ z : Fin (m + 2), z.val < m →
        collapse m d (α • l + β • T + γ • l') z 0 < m := fun z hz => by
      have h1 : (z.val : ℝ) + 1 ≤ m := by exact_mod_cast hz
      rw [collapse, if_pos hz, hlow' α β γ hsum z hz]
      simp [hl, lineFeet]
      nlinarith [(Nat.cast_nonneg z.val : (0 : ℝ) ≤ z.val)]
    by_cases hx : x.val < m <;> by_cases hy : y.val < m
    · rcases hd.eq_or_lt with rfl | hd0
      · exact Or.inr ⟨hx, hy, rfl⟩
      · simp only [collapse, if_pos hx, if_pos hy] at hxy
        exact Or.inl (hi (smul_right_injective _ hd0.ne' hxy))
    · have := small x hx
      rw [hxy, collapse, if_neg hy] at this
      exact absurd (hge α β γ hα hβ hγ hsum y hy) (not_le.2 this)
    · have := small y hy
      rw [← hxy, collapse, if_neg hx] at this
      exact absurd (hge α β γ hα hβ hγ hsum x hx) (not_le.2 this)
    · simp only [collapse, if_neg hx, if_neg hy] at hxy
      exact Or.inl (hi hxy)
  have e1 : segment (collapse m 0 l) l * segment l T =
      segment (collapse m 0 l) (collapse m 0 T) * segment (collapse m 0 T) T := by
    refine segment_mul_segment_collapse (fun x hx => (hlow x hx).1.symm) ?_ ?_
    · intro d s hd hd' hs hs' x y h
      have h' := key (1 - s) s 0 (by linarith) hs le_rfl (by ring) (Or.inr rfl) d hd.le hd' x y
      simp only [zero_smul, add_zero] at h'
      exact (h' h).resolve_right fun h'' => hd.ne' h''.2.2
    · intro s hs hs' x y h
      have h' := key (1 - s) s 0 (by linarith) hs le_rfl (by ring) (Or.inr rfl) 0 le_rfl
        zero_le_one x y
      simp only [zero_smul, add_zero] at h'
      exact (h' h).imp id fun h'' => ⟨h''.1, h''.2.1⟩
  have e2 : segment (collapse m 0 T) T * segment T l' =
      segment (collapse m 0 T) (collapse m 0 l') * segment (collapse m 0 l') l' := by
    refine segment_mul_segment_collapse
      (fun x hx => (hlow x hx).1.trans (hlow x hx).2.symm) ?_ ?_
    · intro d s hd hd' hs hs' x y h
      have h' := key 0 (1 - s) s le_rfl (by linarith) hs (by ring) (Or.inl rfl) d hd.le hd' x y
      simp only [zero_smul, zero_add] at h'
      exact (h' h).resolve_right fun h'' => hd.ne' h''.2.2
    · intro s hs hs' x y h
      have h' := key 0 (1 - s) s le_rfl (by linarith) hs (by ring) (Or.inl rfl) 0 le_rfl
        zero_le_one x y
      simp only [zero_smul, zero_add] at h'
      exact (h' h).imp id fun h'' => ⟨h''.1, h''.2.1⟩
  rw [halfTurn, ← hl, ← hTf, ← hl', ← mul_assoc, e1, mul_assoc, e2, ← mul_assoc]

/-- **The half turn of the last pair.** -/
theorem segment_gathered_mul_halfTurn_last (m : ℕ) (b : Bool) :
    cable (addLast (m + 1)) (segment (gatheredFeet (m + 1)) (lineFeet (m + 1))) *
          segment (gatheredFeet (m + 2)) (lineFeet (m + 2)) * halfTurn (m + 2) (lastLetter m b) =
      cable (cab (m + 2) m) (segment (axisFeet ![0, 0, 1]) (axisFeet ![0, 1, 1])) *
          cable (pair (m + 2) m) (halfTurn 2 (0, b)) *
        cable (fun x => some (adjSwap (m + 2) (lastLetter m b).1 x))
          (cable (cab (m + 2) m) associatorSeries *
            (cable (addLast (m + 1)) (segment (gatheredFeet (m + 1)) (lineFeet (m + 1))) *
              segment (gatheredFeet (m + 2)) (lineFeet (m + 2)))) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h1 : segment (gatheredFeet 1) (lineFeet 1) = 1 :=
      segment_eq_one_of_radial (μ := 1) (w := 0) fun i j => by
        fin_cases i; fin_cases j <;> simp [gatheredFeet, lineFeet]
    have h2 : segment (gatheredFeet 2) (lineFeet 2) = 1 :=
      segment_eq_one_of_radial (μ := 1) (w := 0) fun i j => by
        fin_cases i <;> fin_cases j <;> simp [gatheredFeet, lineFeet]
    have h3 : cable (cab 2 0) (segment (axisFeet ![0, 0, 1]) (axisFeet ![0, 1, 1])) = 1 := by
      rw [cab_last, cable_segment]
      exact segment_eq_one_of_radial (μ := 0) (w := ![1, 0]) fun i j => by
        fin_cases i <;> fin_cases j <;> simp [axisFeet, clusterPair]
    have h4 : cable (cab 2 0) associatorSeries = 1 := by
      have e := congrArg (cable (cab (0 + 2) 0))
        (segment_mul_symm (axisFeet ![0, 0, 1]) (axisFeet ![0, 1, 1]))
      rwa [map_mul, map_one, h3, one_mul] at e
    have h5 : cable (pair 2 0) (halfTurn 2 (0, b)) = halfTurn 2 (lastLetter 0 b) := by
      rw [show pair 2 0 = fun x : Fin 2 => some (id x) from funext fun x => by
        fin_cases x <;> rfl, halfTurn, map_mul, cable_segment, cable_segment]
      rfl
    rw [h1, h2, map_one, h3, h4, h5]
    simp
  set a := lastLetter m b with ha
  set l := lineFeet (m + 2) with hl
  set l' := lineFeet (m + 2) ∘ adjSwap (m + 2) a.1 with hl'
  set X := cable (addLast (m + 1)) (segment (gatheredFeet (m + 1)) (lineFeet (m + 1))) *
    segment (gatheredFeet (m + 2)) l with hX
  set A : Feet 3 := axisFeet ![0, 0, (m : ℝ) + 1] with hA
  set T : Feet 3 := axisFeet ![0, (m : ℝ) + 1, (m : ℝ) + 1] with hTf
  set B : Feet 3 := axisFeet ![0, (m : ℝ), (m : ℝ) + 1] with hB
  set B' : Feet 3 := axisFeet ![0, (m : ℝ) + 1, (m : ℝ)] with hB'
  set σ := adjSwap (m + 2) a.1 with hσ
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hPhi : segment (axisFeet ![0, 0, 1]) (axisFeet ![0, 1, 1]) = segment A B * segment B T := by
    have e : B = A + ((m : ℝ) / (m + 1)) • (T - A) := by
      funext i j
      have : (m : ℝ) + 1 ≠ 0 := by positivity
      fin_cases i <;> fin_cases j <;> simp [hA, hB, hTf, axisFeet] <;> field_simp
    rw [e, segment_mul_segment A T (by positivity) (by rw [div_lt_one (by positivity)]; linarith)]
    refine (segment_congr_move (show (0 : ℝ) < (m : ℝ) + 1 by positivity) 0 0 ?_ ?_).symm <;>
      intro i j <;> fin_cases i <;> fin_cases j <;> simp [hA, hTf, axisFeet]
  have hPhi' : associatorSeries = segment T B * segment B A := by
    have e : (segment T B * segment B A) * (segment A B * segment B T) = 1 := by
      rw [mul_assoc (segment T B), ← mul_assoc (segment B A), segment_mul_symm, one_mul,
        segment_mul_symm]
    rw [← hPhi] at e
    calc associatorSeries = segment T B * segment B A *
          segment (axisFeet ![0, 0, 1]) (axisFeet ![0, 1, 1]) * associatorSeries := by
            rw [e, one_mul]
      _ = segment T B * segment B A := by
            rw [associatorSeries, mul_assoc, segment_mul_symm, mul_one]
  have hF : ∀ (d : Feet 3) (V : Feet (m + 2)), (∀ x : Fin (m + 2), x.val < m → d 0 = 0) →
      (∀ x, x.val = m → V x = d 1) → (∀ x, x.val = m + 1 → V x = d 2) →
      d ∘ clusterPair m = collapse m 0 V := fun d V h0 h1 h2 => by
    funext x
    have := x.isLt
    simp only [comp_apply, clusterPair, collapse]
    split_ifs with hx hx'
    · rw [h0 x hx, zero_smul]
    · exact (h1 x hx').symm
    · exact (h2 x (by omega)).symm
  have eB : B ∘ clusterPair m = collapse m 0 l := hF B l (fun _ _ => by ext j; fin_cases j <;>
    simp [hB, axisFeet]) (fun x hx => by simp [hB, axisFeet, hl, lineFeet, hx])
    fun x hx => by simp [hB, axisFeet, hl, lineFeet, hx]
  have eA : A ∘ clusterPair m = gatheredFeet (m + 2) := by
    funext x j
    have := x.isLt
    simp only [comp_apply, clusterPair, gatheredFeet]
    split_ifs with h1 h2 h3 h4 <;> first
      | omega
      | (fin_cases j <;> simp [hA, axisFeet] <;>
          first | done | exact_mod_cast (show m + 1 = x.val by omega))
  have eB' : B' ∘ clusterPair m = collapse m 0 l' := hF B' l' (fun _ _ => by ext j; fin_cases j <;>
    simp [hB', axisFeet]) (fun x hx => by
      rw [hl', ((polygon_lastLetter b x).2.1 hx).2]; simp [hB', axisFeet])
    fun x hx => by rw [hl', ((polygon_lastLetter b x).2.2 hx).2]; simp [hB', axisFeet]
  have eM : turnFeetThree m b ∘ clusterPair m = collapse m 0 (turnFeet (m + 2) a) :=
    hF (turnFeetThree m b) _ (fun _ _ => rfl)
      (fun x hx => by rw [ha, ((polygon_lastLetter b x).2.1 hx).1]; rfl)
      fun x hx => by rw [ha, ((polygon_lastLetter b x).2.2 hx).1]; rfl
  have hXsplit : X = cable (fun x => some (clusterPair m x)) (segment A B) *
      segment (collapse m 0 l) l := by
    rw [hX, cable_segment_gathered_mul_segment hm, cable_segment, eA, eB]
  have hσsplit : cable (fun x => some (σ x)) (cable (fun x => some (clusterPair m x))
      associatorSeries * X) =
      cable (fun x => some (clusterPair m x)) (segment T B') *
        segment (collapse m 0 l') l' := by
    have e : cable (fun x => some (clusterPair m x)) associatorSeries * X =
        cable (fun x => some (clusterPair m x)) (segment T B) * segment (collapse m 0 l) l := by
      rw [hXsplit, ← mul_assoc, ← map_mul, hPhi', mul_assoc, segment_mul_symm, mul_one]
    rw [e, map_mul, cable_segment, cable_segment, cable_segment, cable_segment]
    have hb : ∀ x : Fin (m + 2), σ x = σ.symm x := fun x => by
      rw [hσ, adjSwap, Equiv.symm_swap]
    have hval : ∀ x : Fin (m + 2), (σ x).val =
        if x.val = m then m + 1 else if x.val = m + 1 then m else x.val := fun x => by
      rw [hb, hσ, adjSwap_symm_apply]
      rfl
    have hc : ∀ x, clusterPair m (σ x) = Equiv.swap (1 : Fin 3) 2 (clusterPair m x) := fun x => by
      have := x.isLt
      simp only [clusterPair, hval]
      split_ifs <;> first | omega | rfl
    congr 1
    · congr 1 <;> funext x <;> simp only [comp_apply, hc] <;>
        generalize clusterPair m x = i <;> fin_cases i <;> rfl
    · congr 1
      · funext x
        simp only [comp_apply, collapse, hl']
        by_cases h : x.val < m
        · rw [if_pos h, if_pos (by
            rw [hb, hσ, adjSwap_symm_apply]; simp only [ha, lastLetter]
            split_ifs <;> omega)]
        · rw [if_neg h, if_neg (by
            rw [hb, hσ, adjSwap_symm_apply]; simp only [ha, lastLetter]
            have := x.isLt
            split_ifs <;> omega)]
  rw [cab_last, hσsplit, hXsplit, mul_assoc, segment_collapse_mul_segment b, ← eB, ← eM,
    ← eB', ← cable_segment, ← cable_segment, ← map_mul, ← mul_assoc, ← map_mul, hPhi]
  have h3 := segment_axis_mul_halfTurn hm' b
  rw [← hTf, ← hB, ← hB'] at h3
  have hpair : (fun x : Fin (m + 2) => (some (clusterPair m x)).bind ![none, some 0, some 1]) =
      pair (m + 2) m := by
    funext x
    have := x.isLt
    simp only [Option.bind_some, clusterPair, pair]
    split_ifs <;> first | omega | rfl
  have e : segment A B * (segment B (turnFeetThree m b) * segment (turnFeetThree m b) B') =
      segment A B * segment B T * (cable ![none, some 0, some 1] (halfTurn 2 (0, b)) *
        segment T B') := by
    rw [← h3, mul_assoc (segment A B), ← mul_assoc (segment B T), segment_mul_symm, one_mul]
  rw [e, map_mul, map_mul, map_mul, cable_cable, hpair]
  simp only [mul_assoc, hl', hσ, ha]

end Jacobi.Strands

end
