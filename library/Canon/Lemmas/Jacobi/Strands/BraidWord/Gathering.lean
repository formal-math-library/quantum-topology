/-
Gathering the lines in two steps.
-/
import Canon.Lemmas.Jacobi.Strands.BraidWord.Cable
import Canon.Lemmas.Jacobi.Strands.BraidWord.Collapse
import Canon.Lemmas.Jacobi.Strands.BraidWord.LastLine
import Canon.Lemmas.Jacobi.Strands.BraidWord.Short

/-!
# Gathering in two steps

Spreading all lines but the last from a point is the same as first moving the last but one away
and then spreading the lines before it.  The proof spreads these at a smaller scale than the last
but one and lets both scales tend to zero.

## Main results

* `Jacobi.Strands.cable_segment_gathered_mul_segment`

This file contains lemmas and auxiliary definitions only.
-/

open Filter Set Function StrandChord.BraidRep
open scoped Topology

noncomputable section

namespace Jacobi.Strands

variable {m : ℕ}

/-- Feet at two scales: the first `m` lines at `a`, the next one at `b`. -/
def scaleFeet (m k : ℕ) (a b : ℝ) : Feet k := fun x =>
  if x.val < m then ![a * x.val, 0] else if x.val = m then ![b * m, 0] else ![(x.val : ℝ), 0]

/-- The last line stands still. -/
theorem scaleFeet_of_lt {k : ℕ} (a b : ℝ) {x : Fin k} (h : m < x.val) :
    scaleFeet m k a b x = ![(x.val : ℝ), 0] := by
  rw [scaleFeet, if_neg (by omega), if_neg (by omega)]

/-- Feet at two scales are apart where the scales are positive and the first is not the larger. -/
theorem injective_scaleFeet {k : ℕ} (hk : k ≤ m + 2) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ 1) : Injective (scaleFeet m k a b) := by
  set f : ℕ → ℝ := fun i => if i < m then a * i else if i = m then b * m else i with hf
  have e : ∀ x : Fin k, scaleFeet m k a b x 0 = f x.val := fun x => by
    simp only [hf, scaleFeet]
    split_ifs <;> rfl
  have mono : ∀ x y : Fin k, x.val < y.val → f x.val < f y.val := fun x y hxy => by
    have hy := y.isLt
    have hxy' : (x.val : ℝ) + 1 ≤ y.val := by exact_mod_cast hxy
    simp only [hf]
    split_ifs with h1 h2 h3 h4 h5 h6 <;> (try omega)
    · nlinarith
    · have : (x.val : ℝ) + 1 ≤ m := by exact_mod_cast h1
      nlinarith
    · nlinarith
    · subst_vars
      nlinarith
  intro x y h
  have h0 := congrFun h 0
  rw [e, e] at h0
  by_contra hne
  rcases lt_or_gt_of_ne (fun he => hne (Fin.ext he)) with hlt | hlt
  · exact (mono x y hlt).ne h0
  · exact (mono y x hlt).ne' h0

/-- Combinations of feet at two scales. -/
theorem scaleFeet_combination (k : ℕ) (a b a' b' a'' b'' u v : ℝ) :
    scaleFeet m k a b + u • (scaleFeet m k a' b' - scaleFeet m k a b) +
        v • (scaleFeet m k a'' b'' - scaleFeet m k a b) =
      scaleFeet m k (a + u * (a' - a) + v * (a'' - a)) (b + u * (b' - b) + v * (b'' - b)) := by
  funext x j
  simp only [scaleFeet, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  split_ifs <;> first | omega | (fin_cases j <;> simp [*] <;> ring)

/-- The feet at rest are the feet at full scale. -/
theorem scaleFeet_one (k : ℕ) : scaleFeet m k 1 1 = lineFeet k := by
  funext x
  simp only [scaleFeet, lineFeet, one_mul]
  split_ifs with h1 h2 <;> first | rfl | rw [h2]

/-- The feet with the first lines gathered are those at scale zero. -/
theorem gatheredFeet_eq_scaleFeet : gatheredFeet (m + 2) = scaleFeet m (m + 2) 0 0 := by
  funext x j
  have := x.isLt
  simp only [gatheredFeet, scaleFeet]
  split_ifs <;> first | omega | (fin_cases j <;> simp)

/-- **Gathering in two steps.** -/
theorem cable_segment_gathered_mul_segment (hm : 1 ≤ m) :
    cable (addLast (m + 1)) (segment (gatheredFeet (m + 1)) (lineFeet (m + 1))) *
        segment (gatheredFeet (m + 2)) (lineFeet (m + 2)) =
      segment (gatheredFeet (m + 2)) (collapse m 0 (lineFeet (m + 2))) *
        segment (collapse m 0 (lineFeet (m + 2))) (lineFeet (m + 2)) := by
  set g := gatheredFeet (m + 2) with hg
  set l := lineFeet (m + 2) with hl
  set B := collapse m 0 l with hB
  set G : ℝ → Feet (m + 2) := fun s => scaleFeet m (m + 2) (s ^ 2) s with hG
  set g' := gatheredFeet (m + 1)
  set l' := lineFeet (m + 1)
  have hB' : B = scaleFeet m (m + 2) 0 1 := by
    funext x j
    have := x.isLt
    simp only [hB, hl, collapse, lineFeet, scaleFeet]
    split_ifs with h1 h2 <;> fin_cases j <;> simp [*]
  have hg' : g' = scaleFeet m (m + 1) 0 1 := by
    funext x j
    have := x.isLt
    simp only [g', gatheredFeet, scaleFeet]
    split_ifs <;> first | omega | (fin_cases j <;> simp [*])
  have key : ∀ s ∈ Ioo (0 : ℝ) 1,
      cable (addLast (m + 1)) (holonomy g' (l' - g') s 1) * segment g l =
        holonomy g (fun x => (B - g) x + s • (l - B) x) 0 s *
          (holonomy (g + (s ^ 2) • (l - B)) (B - g) s 1 * holonomy B (l - B) (s ^ 2) 1) := by
    intro s hs
    have hs2 : 0 < s ^ 2 := pow_pos hs.1 2
    have hs2' : s ^ 2 ≤ s := by nlinarith [hs.1, hs.2]
    have hcomb : ∀ a b : ℝ, (fun x => g x + a • (l - B) x + b • (B - g) x) =
        scaleFeet m (m + 2) a b := fun a b => by
      funext x j
      rw [hB', hl, ← scaleFeet_one, hg, gatheredFeet_eq_scaleFeet]
      simp only [scaleFeet, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      split_ifs <;> first | omega | (fin_cases j <;> simp [*] <;> ring_nf <;> simp)
    have e1 : segment g (G s) = holonomy g (fun x => (B - g) x + s • (l - B) x) 0 s := by
      have e := segment_part g (fun x => (B - g) x + s • (l - B) x) hs.1
      rw [zero_smul, add_zero] at e
      rw [← e]
      congr 1
      simp only [hG]
      rw [← hcomb]
      funext x j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have e2 : segment (G s) (scaleFeet m (m + 2) (s ^ 2) 1) =
        holonomy (g + (s ^ 2) • (l - B)) (B - g) s 1 := by
      rw [← segment_part (g + (s ^ 2) • (l - B)) (B - g) hs.2]
      simp only [hG, ← hcomb]
      rfl
    have e3 : segment (scaleFeet m (m + 2) (s ^ 2) 1) l = holonomy B (l - B) (s ^ 2) 1 := by
      rw [← segment_part B (l - B) (show s ^ 2 < 1 by nlinarith [hs.1, hs.2])]
      congr 1
      · rw [← hcomb]
        funext x j
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      · simp
    have t1 : segment (G s) l = segment (G s) (scaleFeet m (m + 2) (s ^ 2) 1) *
        segment (scaleFeet m (m + 2) (s ^ 2) 1) l := by
      refine (segment_mul_segment_of_triangle fun u v hu hv huv => ?_).symm
      rw [hl, ← scaleFeet_one (m := m), hG, scaleFeet_combination]
      rw [show s ^ 2 + u * (s ^ 2 - s ^ 2) + v * (1 - s ^ 2) = s ^ 2 * (1 - v) + v by ring,
        show s + u * (1 - s) + v * (1 - s) = s * (1 - u - v) + (u + v) by ring]
      have hsv : s * v ≤ v := mul_le_of_le_one_left hv hs.2.le
      have hsu : s * u ≤ u := mul_le_of_le_one_left hu hs.2.le
      have h2v : s ^ 2 * v ≤ v := mul_le_of_le_one_left hv (by linarith [hs.2])
      have h2 : s ^ 2 * (1 - v) ≤ s * (1 - v) :=
        mul_le_mul_of_nonneg_right hs2' (by linarith)
      have h3 : s * (1 - u - v) ≤ 1 - u - v := mul_le_of_le_one_left (by linarith) hs.2.le
      exact injective_scaleFeet le_rfl (by linarith) (by linarith) (by linarith)
    -- the cluster near the vertex
    set H : Feet (m + 1) := scaleFeet m (m + 1) (s ^ 2) s with hH
    have hlt : ∀ (x : Fin (m + 2)) (h : x.val < m + 1) (a b : ℝ),
        scaleFeet m (m + 2) a b x = scaleFeet m (m + 1) a b ⟨x.val, h⟩ :=
      fun x h a b => rfl
    have hv : segment g (G s) * segment (G s) l = cable (addLast (m + 1)) (segment H l') *
        segment g l := by
      refine segment_gathered_mul_segment (n := m + 1) (by omega) (fun x hx => hlt x hx _ _)
        (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun c => ?_) ?_
      · rfl
      · exact (scaleFeet_of_lt _ _ (by omega)).trans (by rw [hx])
      · rw [hl, lineFeet, hx]
      · have hc := c.isLt
        have hc' : (c.val : ℝ) ≤ m := by exact_mod_cast (show c.val ≤ m by omega)
        push_cast
        simp only [hH, l', lineFeet, scaleFeet, add_sub_cancel_right]
        refine ⟨?_, by simpa using hc'⟩
        split_ifs <;> simp <;> nlinarith [hs.1, hs.2]
      · intro u v hu hv hpos
        have e : u • H + v • l' = (u + v) • scaleFeet m (m + 1) ((u * s ^ 2 + v) / (u + v))
            ((u * s + v) / (u + v)) := by
          rw [hH, show l' = scaleFeet m (m + 1) 1 1 from (scaleFeet_one _).symm]
          funext x j
          simp only [scaleFeet, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          split_ifs <;> fin_cases j <;> simp <;> field_simp
        have hpos1 : 0 < u * s ^ 2 + v := by
          rcases hv.eq_or_lt with rfl | hv'
          · rw [add_zero] at hpos ⊢; exact mul_pos hpos hs2
          · positivity
        rw [e]
        exact (smul_right_injective (Fin 2 → ℝ) hpos.ne').comp
          (injective_scaleFeet (by omega) (div_pos hpos1 hpos)
            ((div_le_div_iff_of_pos_right hpos).2 (by nlinarith))
            ((div_le_one hpos).2 (by nlinarith)))
    have e4 : segment H l' = holonomy g' (l' - g') s 1 := by
      have hA : scaleFeet m (m + 1) s 1 = g' + s • (l' - g') := by
        rw [hg', show l' = scaleFeet m (m + 1) 1 1 from (scaleFeet_one _).symm]
        funext x j
        simp only [scaleFeet, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        split_ifs <;> first | omega | (fin_cases j <;> simp [*])
      have hrad : segment H (scaleFeet m (m + 1) s 1) = 1 := by
        refine segment_eq_one_of_radial (μ := s⁻¹) (w := 0) fun x j => ?_
        simp only [hH, scaleFeet, Pi.zero_apply, add_zero]
        have := hs.1.ne'
        have := x.isLt
        split_ifs <;> first | omega | (fin_cases j <;> simp <;> field_simp)
      have t : segment H (scaleFeet m (m + 1) s 1) * segment (scaleFeet m (m + 1) s 1) l' =
          segment H l' := by
        refine segment_mul_segment_of_triangle fun u v hu hv huv => ?_
        simp only [hH, l', ← scaleFeet_one (m := m) (m + 1), scaleFeet_combination]
        exact injective_scaleFeet (by omega) (by nlinarith [hs.1, hs.2]) (by nlinarith [hs.1, hs.2])
          (by nlinarith [hs.1, hs.2])
      rw [← t, hrad, one_mul, hA, ← segment_part g' (l' - g') hs.2]
      simp
    rw [← e4, ← hv, e1, t1, e2, e3]
  have hid : Tendsto (fun c : ℝ => c) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hsq : Tendsto (fun c : ℝ => c ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using hid.pow 2,
      eventually_nhdsWithin_of_forall fun c hc => pow_pos (show (0 : ℝ) < c from hc) 2⟩
  have hcomb0 : ∀ s : ℝ, ∀ x, g x + s • (B - g) x = scaleFeet m (m + 2) 0 s x := fun s x => by
    rw [hB', hg, gatheredFeet_eq_scaleFeet]
    funext j
    simp only [scaleFeet, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    split_ifs <;> first | omega | (fin_cases j <;> simp [*])
  have hsep : ∀ s : ℝ, 0 < s → s ≤ 1 → Separated g (B - g) s := fun s hs hs' x y h => by
    rw [hcomb0, hcomb0] at h
    have h0 := congrFun h 0
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hpos : 0 < s * (m : ℝ) := mul_pos hs (by linarith)
    have hle : s * (m : ℝ) ≤ m := by nlinarith
    have hval : ∀ z : Fin (m + 2), (B - g) z =
        if z.val = m then ![(m : ℝ), 0] else 0 := fun z => by
      rw [hB', hg, gatheredFeet_eq_scaleFeet]
      funext j
      simp only [scaleFeet, Pi.sub_apply]
      split_ifs <;> first | omega | (fin_cases j <;> simp)
    have big : ∀ z : Fin (m + 2), ¬ z.val < m → z.val ≠ m → (z.val : ℝ) = m + 1 := fun z h1 h2 => by
      have := z.isLt
      exact_mod_cast (show z.val = m + 1 by omega)
    rw [hval, hval]
    by_cases hx : x.val = m <;> by_cases hy : y.val = m
    · rw [if_pos hx, if_pos hy]
    · exfalso
      simp only [scaleFeet] at h0
      by_cases h1 : y.val < m <;> simp [hx, hy, h1] at h0
      · rcases h0 with h0 | h0 <;> linarith [show (1 : ℝ) ≤ m from hm', hs]
      · linarith [big y h1 hy]
    · exfalso
      simp only [scaleFeet] at h0
      by_cases h1 : x.val < m <;> simp [hx, hy, h1] at h0
      · rcases h0 with h0 | h0 <;> linarith [show (1 : ℝ) ≤ m from hm', hs]
      · linarith [big x h1 hx]
    · rw [if_neg hx, if_neg hy]
  have htight := (termTendsto_tight g (l - B) (B - g) (A := fun c => Real.sqrt c)
    (B := fun _ => (1 : ℝ)) zero_lt_one (fun s hs => hsep s hs.1 hs.2.le)
    ((Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).mono_left nhdsWithin_le_nhds)
    tendsto_const_nhds (Or.inr ?_) (Or.inl (hsep 1 zero_lt_one le_rfl))).comp hsq
  · have hlhs : TermTendsto (fun c =>
        cable (addLast (m + 1)) (holonomy g' (l' - g') c 1) * segment g l) (𝓝[>] 0)
        (cable (addLast (m + 1)) (segment g' l') * segment g l) :=
      ((termTendsto_holonomy_ends g' (l' - g') (B := fun _ => (1 : ℝ)) hid
        tendsto_const_nhds).cable (addLast (m + 1))).mul (termTendsto_const (segment g l))
    have hlim := (termTendsto_short g (B - g) (l - B)).mul (htight.mul
      (termTendsto_holonomy_ends B (l - B) (B := fun _ => (1 : ℝ))
        (hid.pow 2) tendsto_const_nhds))
    rw [one_mul, zero_pow two_ne_zero] at hlim
    refine hlhs.unique (hlim.congr' (eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun s hs => ?_))
    simp only [Function.comp_apply, Real.sqrt_sq hs.1.le]
    exact (key s hs).symm
  · refine (tendsto_inv_nhdsGT_zero.comp ?_).congr' ?_ (f₁ := fun c : ℝ => (Real.sqrt c)⁻¹)
    · exact tendsto_nhdsWithin_iff.2
        ⟨(Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun c hc => Real.sqrt_pos.2 hc⟩
    · filter_upwards [self_mem_nhdsWithin] with c hc
      have hc0 : 0 < c := hc
      rw [sub_zero]
      rw [eq_comm, div_eq_iff hc0.ne', inv_mul_eq_div, eq_div_iff (Real.sqrt_pos.2 hc0).ne',
        Real.mul_self_sqrt hc0.le]

end Jacobi.Strands

end
