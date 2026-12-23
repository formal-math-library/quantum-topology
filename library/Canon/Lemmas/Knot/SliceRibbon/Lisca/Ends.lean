/-
Vectors that meet few rows of a configuration.
-/
import Canon.Lemmas.Knot.SliceRibbon.Lisca.Config

/-!
# Vectors meeting few rows

The remark that `λ G - δ δᵀ` positive definite bounds the square of a vector by `λ`, applied to
the patterns of products that occur at columns with few entries: one row, two neighbours, the
ends of two paths, and a row with its two neighbours.

## Main results

* `Knot.SliceRibbon.Lisca.IsConfig.eq_zero_of_single`: one row.
* `Knot.SliceRibbon.Lisca.IsConfig.eq_zero_of_neighbours`: two neighbours with opposite signs.
* `Knot.SliceRibbon.Lisca.IsConfig.eq_zero_of_pair` and `sq_lt_two_of_pair`: two ends of two
  paths.
* `Knot.SliceRibbon.Lisca.IsConfig.eq_zero_of_triple`: a row and its two neighbours.
-/

open Finset

namespace Knot.SliceRibbon.Lisca

variable {v : ℕ → ℕ → ℤ} {R C : Finset ℕ}

/-- The product of a vector with a row. -/
def dot (v : ℕ → ℕ → ℤ) (C : Finset ℕ) (w : ℕ → ℤ) (r : ℕ) : ℤ :=
  ∑ k ∈ C, w k * v r k

/-- The bottom row of a nonempty set closed under neighbours is an end with none below. -/
theorem isEnd_min {T : Finset ℕ} (hT : T ⊆ R) (hne : T.Nonempty)
    (hcl : ∀ q, q + 1 ∈ T → Link v R C q → q ∈ T) :
    IsEnd v R C (T.min' hne) ∧ ∀ q, q + 1 = T.min' hne → ¬ Link v R C q := by
  have hm := T.min'_mem hne
  have key : ∀ q, q + 1 = T.min' hne → ¬ Link v R C q := fun q hq hl => by
    have := T.min'_le _ (hcl q (hq ▸ hm) hl)
    omega
  exact ⟨⟨hT hm, fun q hq hl => absurd hl (key q hq)⟩, key⟩

namespace IsConfig

variable (h : IsConfig v R C)
include h

/-- A row without neighbours is orthogonal to all others. -/
theorem sum_abs_ip_eq_zero {r : ℕ} (hr : r ∈ R) (hup : ¬ Link v R C r)
    (hdown : ∀ q, q + 1 = r → ¬ Link v R C q) :
    ∑ s ∈ R.erase r, |(ip v C r s : ℚ)| = 0 :=
  sum_eq_zero fun s hs => by
    rw [mem_erase] at hs
    rcases h.ip_cases hr hs.2 hs.1.symm with e | ⟨-, ⟨-, hl⟩ | ⟨e, hl⟩⟩
    · simp [e]
    · exact absurd hl hup
    · exact absurd hl (hdown s e.symm)

/-- The basic remark with the products of the vector given as integers. -/
theorem eq_zero_of_quad {w : ℕ → ℤ}
    (hsum : ∀ r ∈ R, ∑ s ∈ R.erase r, |((ip v C r s - dot v C w r * dot v C w s : ℤ) : ℚ)| ≤
      ((ip v C r r - dot v C w r * dot v C w r : ℤ) : ℚ))
    (hstrict : ∀ T ⊆ R, T.Nonempty →
      (∀ r ∈ T, ∀ s ∈ R, r ≠ s → ip v C r s - dot v C w r * dot v C w s ≠ 0 → s ∈ T) →
      ∃ r ∈ T, ∑ s ∈ R.erase r, |((ip v C r s - dot v C w r * dot v C w s : ℤ) : ℚ)| <
        ((ip v C r r - dot v C w r * dot v C w r : ℤ) : ℚ)) :
    ∀ k ∈ C, w k = 0 := by
  by_contra hcon
  push Not at hcon
  have hlt := h.sq_lt w 1 hcon fun x hx => by
    refine lt_of_lt_of_eq (quad_pos
      (M := fun r s => ((ip v C r s - dot v C w r * dot v C w s : ℤ) : ℚ))
      (fun r _ s _ => by rw [ip_comm, mul_comm (dot v C w r)]) hsum
      (fun T hT hne hcl => hstrict T hT hne fun r hr s hs hrs hne' =>
        hcl r hr s hs hrs (by exact_mod_cast hne')) hx)
      (sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_)
    simp only [dot]
    push_cast
    ring
  obtain ⟨k, hk, hne⟩ := hcon
  have h1 : w k ^ 2 ≤ ∑ k ∈ C, w k ^ 2 := single_le_sum (fun j _ => sq_nonneg (w j)) hk
  nlinarith [Int.one_le_abs hne, sq_abs (w k)]

/-- A vector that meets a single row `u`, with product `d`, is zero if `d² + 2 ≤ a` or if `u` is
an end and `d² + 1 ≤ a`, where `a` is the square of `u`. -/
theorem eq_zero_of_single {w : ℕ → ℤ} {u : ℕ} (hu : u ∈ R)
    (h0 : ∀ r ∈ R, r ≠ u → dot v C w r = 0)
    (hd : dot v C w u ^ 2 + 2 ≤ ip v C u u ∨
      IsEnd v R C u ∧ dot v C w u ^ 2 + 1 ≤ ip v C u u) :
    ∀ k ∈ C, w k = 0 := by
  set d := dot v C w u with hdu
  have hoff : ∀ r ∈ R, ∀ s ∈ R, r ≠ s →
      ip v C r s - dot v C w r * dot v C w s = ip v C r s := fun r hr s hs hrs => by
    by_cases e : r = u
    · rw [h0 s hs (e ▸ hrs.symm)]; ring
    · rw [h0 r hr e]; ring
  have hsumeq : ∀ r ∈ R,
      ∑ s ∈ R.erase r, |((ip v C r s - dot v C w r * dot v C w s : ℤ) : ℚ)| =
        ∑ s ∈ R.erase r, |(ip v C r s : ℚ)| := fun r hr => sum_congr rfl fun s hs => by
    rw [hoff r hr s (mem_of_mem_erase hs) (mem_erase.1 hs).1.symm]
  have hdiag : ∀ r ∈ R, r ≠ u →
      ((ip v C r r - dot v C w r * dot v C w r : ℤ) : ℚ) = ip v C r r := fun r hr hne => by
    rw [h0 r hr hne]; simp
  have htwo : ∀ r ∈ R, (2 : ℚ) ≤ ip v C r r := fun r hr => by exact_mod_cast h.two_le r hr
  refine h.eq_zero_of_quad (fun r hr => ?_) fun T hT hne hcl => ?_
  · rw [hsumeq r hr]
    by_cases e : r = u
    · subst e
      rcases hd with hd | ⟨he, hd⟩
      · have : (d : ℚ) ^ 2 + 2 ≤ ip v C r r := by exact_mod_cast hd
        push_cast; rw [← hdu]; linarith [h.sum_abs_ip_le hr, sq (d : ℚ)]
      · have : (d : ℚ) ^ 2 + 1 ≤ ip v C r r := by exact_mod_cast hd
        push_cast; rw [← hdu]; linarith [h.sum_abs_ip_le_one hr he, sq (d : ℚ)]
    · rw [hdiag r hr e]; linarith [h.sum_abs_ip_le hr, htwo r hr]
  · have hcl' : ∀ r ∈ T, ∀ s ∈ R, r ≠ s → ip v C r s ≠ 0 → s ∈ T := fun r hr s hs hrs hi =>
      hcl r hr s hs hrs (by rwa [hoff r (hT hr) s hs hrs])
    obtain ⟨hemax, hup⟩ := isEnd_max (v := v) (C := C) hT hne fun r hr hl =>
      hcl' r hr (r + 1) hl.2.1 (by omega) (by rw [hl.2.2]; norm_num)
    obtain ⟨hemin, hdown⟩ := isEnd_min (v := v) (C := C) hT hne fun q hq hl =>
      hcl' (q + 1) hq q hl.1 (by omega) (by rw [ip_comm, hl.2.2]; norm_num)
    by_cases hm : T.max' hne = u
    · by_cases hn : T.min' hne = u
      · refine ⟨u, hm ▸ T.max'_mem hne, ?_⟩
        rw [hsumeq u hu, h.sum_abs_ip_eq_zero hu (hm ▸ hup) (fun q hq => hdown q (hn ▸ hq))]
        have : (d : ℚ) ^ 2 + 1 ≤ ip v C u u := by
          rcases hd with hd | ⟨-, hd⟩ <;>
            [exact_mod_cast (show d ^ 2 + 1 ≤ _ by linarith); exact_mod_cast hd]
        push_cast; rw [← hdu]; linarith [sq (d : ℚ)]
      · refine ⟨_, T.min'_mem hne, ?_⟩
        rw [hsumeq _ hemin.1, hdiag _ hemin.1 hn]
        linarith [h.sum_abs_ip_le_one hemin.1 hemin, htwo _ hemin.1]
    · refine ⟨_, T.max'_mem hne, ?_⟩
      rw [hsumeq _ hemax.1, hdiag _ hemax.1 hm]
      linarith [h.sum_abs_ip_le_one hemax.1 hemax, htwo _ hemax.1]

/-- A vector that meets exactly two neighbours, with products of opposite unit size, is zero. -/
theorem eq_zero_of_neighbours {w : ℕ → ℤ} {u : ℕ} (hl : Link v R C u)
    (h0 : ∀ r ∈ R, r ≠ u → r ≠ u + 1 → dot v C w r = 0)
    (hd : dot v C w u * dot v C w (u + 1) = -1) :
    ∀ k ∈ C, w k = 0 := by
  obtain ⟨hu, hu1, hip⟩ := hl
  have hu2 : dot v C w u * dot v C w u = 1 ∧ dot v C w (u + 1) * dot v C w (u + 1) = 1 := by
    rcases Int.mul_eq_neg_one_iff_eq_one_or_neg_one.1 hd with ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp [e, e']
  have hone : ∀ r ∈ R, ∀ s ∈ R, r ≠ s →
      |((ip v C r s - dot v C w r * dot v C w s : ℤ) : ℚ)| ≤ |(ip v C r s : ℚ)| ∧
        ((r = u ∧ s = u + 1 ∨ r = u + 1 ∧ s = u) →
          ip v C r s - dot v C w r * dot v C w s = 0) := by
    intro r hr s hs hrs
    have key : (r = u ∧ s = u + 1 ∨ r = u + 1 ∧ s = u) →
        ip v C r s - dot v C w r * dot v C w s = 0 := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rw [hip, hd]; ring
      · rw [ip_comm, hip, mul_comm, hd]; ring
    refine ⟨?_, key⟩
    by_cases hp : r = u ∧ s = u + 1 ∨ r = u + 1 ∧ s = u
    · rw [key hp]; simp
    · have : dot v C w r * dot v C w s = 0 := by
        by_cases hra : r = u ∨ r = u + 1
        · rw [h0 s hs (by omega) (by omega)]; ring
        · rw [h0 r hr (by omega) (by omega)]; ring
      rw [this]; simp
  have hdiag : ∀ r ∈ R, ((ip v C r r : ℤ) : ℚ) - 1 ≤
      ((ip v C r r - dot v C w r * dot v C w r : ℤ) : ℚ) ∧ (r ≠ u → r ≠ u + 1 →
      ((ip v C r r - dot v C w r * dot v C w r : ℤ) : ℚ) = ip v C r r) := fun r hr => by
    refine ⟨?_, fun a b => by rw [h0 r hr a b]; simp⟩
    by_cases a : r = u
    · subst a; rw [hu2.1]; simp
    by_cases b : r = u + 1
    · subst b; rw [hu2.2]; simp
    rw [h0 r hr a b]; push_cast; linarith
  have htwo : ∀ r ∈ R, (2 : ℚ) ≤ ip v C r r := fun r hr => by exact_mod_cast h.two_le r hr
  have hspecial : ∀ r ∈ R, (r = u ∨ r = u + 1) →
      ∑ s ∈ R.erase r, |((ip v C r s - dot v C w r * dot v C w s : ℤ) : ℚ)| ≤
        (∑ s ∈ R.erase r, |(ip v C r s : ℚ)|) - 1 := by
    intro r hr hru
    have hother : ∃ o ∈ R.erase r, |(ip v C r o : ℚ)| = 1 ∧
        ip v C r o - dot v C w r * dot v C w o = 0 := by
      rcases hru with rfl | rfl
      · exact ⟨r + 1, mem_erase.2 ⟨by omega, hu1⟩, by rw [hip]; norm_num,
          (hone r hr _ hu1 (by omega)).2 (.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨u, mem_erase.2 ⟨by omega, hu⟩, by rw [ip_comm, hip]; norm_num,
          (hone (u + 1) hr _ hu (by omega)).2 (.inr ⟨rfl, rfl⟩)⟩
    obtain ⟨o, ho, ho1, ho0⟩ := hother
    rw [← add_sum_erase _ (fun s => |(ip v C r s : ℚ)|) ho, ho1,
      ← add_sum_erase _ (fun s =>
        |((ip v C r s - dot v C w r * dot v C w s : ℤ) : ℚ)|) ho, ho0, Int.cast_zero, abs_zero,
      zero_add, add_sub_cancel_left]
    refine sum_le_sum fun s hs => ?_
    simp only [mem_erase] at hs
    exact (hone r hr s hs.2.2 hs.2.1.symm).1
  refine h.eq_zero_of_quad (fun r hr => ?_) fun T hT hne hcl => ?_
  · by_cases hru : r = u ∨ r = u + 1
    · linarith [hspecial r hr hru, h.sum_abs_ip_le hr, (hdiag r hr).1, htwo r hr]
    · rw [(hdiag r hr).2 (by omega) (by omega)]
      refine le_trans (sum_le_sum fun s hs => (hone r hr s (mem_of_mem_erase hs)
        (mem_erase.1 hs).1.symm).1) ?_
      linarith [h.sum_abs_ip_le hr, htwo r hr]
  · have hout : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → ip v C r s ≠ 0 →
        ¬ (r = u ∧ s = u + 1 ∨ r = u + 1 ∧ s = u) →
        ip v C r s - dot v C w r * dot v C w s ≠ 0 := fun r hr s hs hrs hi hp => by
      have : dot v C w r * dot v C w s = 0 := by
        by_cases hra : r = u ∨ r = u + 1
        · rw [h0 s hs (by omega) (by omega)]; ring
        · rw [h0 r hr (by omega) (by omega)]; ring
      rw [this]; simpa using hi
    have hm := T.max'_mem hne
    have hn := T.min'_mem hne
    have hup : T.max' hne ≠ u → ¬ Link v R C (T.max' hne) := fun hmu hl => by
      have := T.le_max' _ (hcl _ hm _ hl.2.1 (by omega)
        (hout _ hl.1 _ hl.2.1 (by omega) (by rw [hl.2.2]; norm_num) (by omega)))
      omega
    have hdown : T.min' hne ≠ u + 1 → ∀ q, q + 1 = T.min' hne → ¬ Link v R C q :=
      fun hnu q hq hl => by
      have := T.min'_le _ (hcl _ hn q hl.1 (by omega) (hq ▸ hout _ hl.2.1 _ hl.1 (by omega)
        (by rw [ip_comm, hl.2.2]; norm_num) (by omega)))
      omega
    by_cases hmu : T.max' hne = u
    · have hnu : T.min' hne ≠ u + 1 := by
        have := T.min'_le_max' hne
        omega
      have he : IsEnd v R C (T.min' hne) := ⟨hT hn, fun q hq hl => absurd hl (hdown hnu q hq)⟩
      refine ⟨_, hn, ?_⟩
      by_cases e : T.min' hne = u
      · linarith [hspecial _ (hT hn) (.inl e), h.sum_abs_ip_le_one (hT hn) he, (hdiag _ (hT hn)).1,
          htwo _ (hT hn)]
      · rw [(hdiag _ (hT hn)).2 e hnu]
        refine lt_of_le_of_lt (sum_le_sum fun s hs => (hone _ (hT hn) s (mem_of_mem_erase hs)
          (mem_erase.1 hs).1.symm).1) ?_
        linarith [h.sum_abs_ip_le_one (hT hn) he, htwo _ (hT hn)]
    · have he : IsEnd v R C (T.max' hne) := ⟨hT hm, fun q hq _ => hup hmu⟩
      refine ⟨_, hm, ?_⟩
      by_cases e : T.max' hne = u + 1
      · linarith [hspecial _ (hT hm) (.inr e), h.sum_abs_ip_le_one (hT hm) he, (hdiag _ (hT hm)).1,
          htwo _ (hT hm)]
      · rw [(hdiag _ (hT hm)).2 hmu e]
        refine lt_of_le_of_lt (sum_le_sum fun s hs => (hone _ (hT hm) s (mem_of_mem_erase hs)
          (mem_erase.1 hs).1.symm).1) ?_
        linarith [h.sum_abs_ip_le_one (hT hm) he, htwo _ (hT hm)]

/-- The matrix behind a vector meeting two ends of different paths. -/
theorem pair_pos {w : ℕ → ℤ} {lam : ℤ} {u u' : ℕ} (hu : IsEnd v R C u) (hu' : IsEnd v R C u')
    (hlt : u < u') (hsep : ¬ SamePath v R C u u')
    (h0 : ∀ r ∈ R, r ≠ u → r ≠ u' → dot v C w r = 0)
    (hd : dot v C w u ^ 2 = 1) (hd' : dot v C w u' ^ 2 = 1) (hlam : 0 < lam)
    (hb : lam + 2 ≤ lam * ip v C u u) (hb' : lam + 2 ≤ lam * ip v C u' u')
    {x : ℕ → ℚ} (hx : ∃ r ∈ R, x r ≠ 0) :
    0 < ∑ r ∈ R, ∑ s ∈ R, x r *
      ((lam * ip v C r s - dot v C w r * dot v C w s : ℤ) : ℚ) * x s := by
  obtain ⟨g, hg1, hg2, hgl⟩ : ∃ g, u ≤ g ∧ g < u' ∧ ¬ Link v R C g := by
    simp only [SamePath, min_eq_left hlt.le, max_eq_right hlt.le] at hsep
    push Not at hsep
    exact hsep
  have huu' : ip v C u u' = 0 := by
    rcases h.ip_cases hu.1 hu'.1 hlt.ne with e | ⟨-, ⟨e, hl⟩ | ⟨e, -⟩⟩
    · exact e
    · exact absurd (show Link v R C g by rwa [show g = u by omega]) hgl
    · omega
  have hl0 : (0 : ℚ) < lam := by exact_mod_cast hlam
  have hsq : ∀ r ∈ R, dot v C w r ^ 2 = if r = u ∨ r = u' then 1 else 0 := fun r hr => by
    by_cases a : r = u
    · subst a; simp [hd]
    by_cases b : r = u'
    · subst b; simp [hd']
    rw [h0 r hr a b]; simp [a, b]
  -- the row sums
  have hrow : ∀ r ∈ R, ∑ s ∈ R.erase r,
      |((lam * ip v C r s - dot v C w r * dot v C w s : ℤ) : ℚ)| ≤
      lam * ∑ s ∈ R.erase r, |(ip v C r s : ℚ)| + if r = u ∨ r = u' then 1 else 0 := by
    intro r hr
    calc _ ≤ ∑ s ∈ R.erase r, ((lam : ℚ) * |(ip v C r s : ℚ)| +
          |(dot v C w r : ℚ)| * |(dot v C w s : ℚ)|) := sum_le_sum fun s _ => by
            push_cast
            refine le_trans (abs_sub _ _) ?_
            rw [abs_mul, abs_mul, abs_of_pos hl0]
      _ = lam * ∑ s ∈ R.erase r, |(ip v C r s : ℚ)| +
          |(dot v C w r : ℚ)| * ∑ s ∈ R.erase r, |(dot v C w s : ℚ)| := by
            rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ _ := by
        refine add_le_add_right ?_ _
        by_cases hr' : r = u ∨ r = u'
        · rw [if_pos hr']
          have h1 : |(dot v C w r : ℚ)| = 1 := by
            have := hsq r hr
            rw [if_pos hr'] at this
            exact (sq_eq_one_iff.1 (by exact_mod_cast this : (dot v C w r : ℚ) ^ 2 = 1)).elim
              (fun e => by rw [e, abs_one]) fun e => by rw [e, abs_neg, abs_one]
          have hsub : ∑ s ∈ R.erase r, |(dot v C w s : ℚ)| ≤ 1 := by
            rcases hr' with rfl | rfl
            · rw [sum_eq_single_of_mem u' (mem_erase.2 ⟨hlt.ne', hu'.1⟩)]
              · exact le_of_eq ((sq_eq_one_iff.1
                  (by exact_mod_cast hd' : (dot v C w u' : ℚ) ^ 2 = 1)).elim
                  (fun e => by rw [e, abs_one]) fun e => by rw [e, abs_neg, abs_one])
              · intro s hs hne
                rw [mem_erase] at hs
                rw [h0 s hs.2 hs.1 hne]; simp
            · rw [sum_eq_single_of_mem u (mem_erase.2 ⟨hlt.ne, hu.1⟩)]
              · exact le_of_eq ((sq_eq_one_iff.1
                  (by exact_mod_cast hd : (dot v C w u : ℚ) ^ 2 = 1)).elim
                  (fun e => by rw [e, abs_one]) fun e => by rw [e, abs_neg, abs_one])
              · intro s hs hne
                rw [mem_erase] at hs
                rw [h0 s hs.2 hne hs.1]; simp
          rw [h1, one_mul]; exact hsub
        · rw [if_neg hr', h0 r hr (by tauto) (by tauto)]; simp
  have hdiag : ∀ r ∈ R, ((lam * ip v C r r - dot v C w r * dot v C w r : ℤ) : ℚ) =
      lam * ip v C r r - if r = u ∨ r = u' then 1 else 0 := fun r hr => by
    rw [← sq, hsq r hr]; split_ifs <;> push_cast <;> ring
  have hbq : ∀ r, r = u ∨ r = u' → (lam : ℚ) + 2 ≤ lam * ip v C r r := by
    rintro r (rfl | rfl) <;> exact_mod_cast ‹_›
  have hother : ∀ r ∈ R, (2 : ℚ) * lam ≤ lam * ip v C r r := fun r hr => by
    have : (2 : ℚ) ≤ ip v C r r := by exact_mod_cast h.two_le r hr
    nlinarith
  refine quad_pos
    (M := fun r s => ((lam * ip v C r s - dot v C w r * dot v C w s : ℤ) : ℚ))
    (fun r _ s _ => by rw [ip_comm, mul_comm (dot v C w r)]) (fun r hr => ?_)
    (fun T hT hne hcl => ?_) hx
  · rw [hdiag r hr]
    refine (hrow r hr).trans ?_
    by_cases hr' : r = u ∨ r = u'
    · rw [if_pos hr']
      have he : IsEnd v R C r := by rcases hr' with rfl | rfl <;> assumption
      nlinarith [h.sum_abs_ip_le_one hr he, hbq r hr']
    · rw [if_neg hr']
      nlinarith [h.sum_abs_ip_le hr, hother r hr]
  · have hclip : ∀ r ∈ T, ∀ s ∈ R, r ≠ s → ip v C r s ≠ 0 → s ∈ T := fun r hr s hs hrs hi => by
      refine hcl r hr s hs hrs ?_
      have hz : dot v C w r * dot v C w s = 0 := by
        by_cases a : r = u ∨ r = u'
        · by_cases b : s = u ∨ s = u'
          · refine absurd ?_ hi
            rcases a with rfl | rfl <;> rcases b with rfl | rfl
            · exact absurd rfl hrs
            · exact huu'
            · rw [ip_comm]; exact huu'
            · exact absurd rfl hrs
          · rw [h0 s hs (by tauto) (by tauto)]; ring
        · rw [h0 r (hT hr) (by tauto) (by tauto)]; ring
      simp only [hz, sub_zero, ne_eq, Int.cast_eq_zero, mul_eq_zero, not_or]
      exact ⟨hlam.ne', hi⟩
    have hglue : u ∈ T ↔ u' ∈ T := by
      have hz : lam * ip v C u u' - dot v C w u * dot v C w u' ≠ 0 := by
        intro h0
        rw [huu', mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at h0
        rcases h0 with e | e <;> simp [e] at hd hd'
      exact ⟨fun a => hcl u a u' hu'.1 hlt.ne (by exact_mod_cast hz),
        fun a => hcl u' a u hu.1 hlt.ne' (by
          rw [ip_comm, mul_comm (dot v C w u')]; exact_mod_cast hz)⟩
    have hclup : ∀ r ∈ T, Link v R C r → r + 1 ∈ T := fun r hr hl =>
      hclip r hr (r + 1) hl.2.1 (by omega) (by rw [hl.2.2]; norm_num)
    obtain ⟨hemax, hup⟩ := isEnd_max (v := v) (C := C) hT hne hclup
    obtain ⟨hemin, hdown⟩ := isEnd_min (v := v) (C := C) hT hne fun q hq hl =>
      hclip (q + 1) hq q hl.1 (by omega) (by rw [ip_comm, hl.2.2]; norm_num)
    have done : ∀ p ∈ T, IsEnd v R C p → ¬ (p = u ∨ p = u') → ∃ r ∈ T, ∑ s ∈ R.erase r,
        |((lam * ip v C r s - dot v C w r * dot v C w s : ℤ) : ℚ)| <
        ((lam * ip v C r r - dot v C w r * dot v C w r : ℤ) : ℚ) := fun p hp he hpu => by
      refine ⟨p, hp, ?_⟩
      rw [hdiag p (hT hp), if_neg hpu]
      refine lt_of_le_of_lt (hrow p (hT hp)) ?_
      rw [if_neg hpu]
      nlinarith [h.sum_abs_ip_le_one (hT hp) he, hother p (hT hp)]
    by_cases hm : T.max' hne = u ∨ T.max' hne = u'
    swap
    · exact done _ (T.max'_mem hne) hemax hm
    have huT : u ∈ T := by
      rcases hm with e | e
      · exact e ▸ T.max'_mem hne
      · exact hglue.2 (e ▸ T.max'_mem hne)
    have hS : (T.filter (· ≤ g)).Nonempty := ⟨u, mem_filter.2 ⟨huT, hg1⟩⟩
    set p := (T.filter (· ≤ g)).max' hS with hp
    obtain ⟨hpT, hpg⟩ := mem_filter.1 ((T.filter (· ≤ g)).max'_mem hS)
    have hpu : u ≤ p := le_max' _ _ (mem_filter.2 ⟨huT, hg1⟩)
    have hpl : ¬ Link v R C p := fun hl => by
      by_cases hpg' : p = g
      · exact hgl (hpg' ▸ hl)
      · have := le_max' (T.filter (· ≤ g)) (p + 1) (mem_filter.2 ⟨hclup p hpT hl, by omega⟩)
        omega
    by_cases hpe : p = u
    · by_cases hn : T.min' hne = u
      · refine ⟨u, huT, ?_⟩
        rw [hdiag u hu.1, if_pos (.inl rfl)]
        refine lt_of_le_of_lt (hrow u hu.1) ?_
        rw [if_pos (.inl rfl), h.sum_abs_ip_eq_zero hu.1 (hpe ▸ hpl) (hn ▸ hdown)]
        linarith [hbq u (.inl rfl)]
      · exact done _ (T.min'_mem hne) hemin (by
          have := T.min'_le u huT
          omega)
    · exact done p hpT ⟨hT hpT, fun _ _ _ => hpl⟩ (by omega)

/-- A vector meeting two ends of different paths with unit products is zero if both squares are
at least three. -/
theorem eq_zero_of_pair {w : ℕ → ℤ} {u u' : ℕ} (hu : IsEnd v R C u) (hu' : IsEnd v R C u')
    (hlt : u < u') (hsep : ¬ SamePath v R C u u')
    (h0 : ∀ r ∈ R, r ≠ u → r ≠ u' → dot v C w r = 0)
    (hd : dot v C w u ^ 2 = 1) (hd' : dot v C w u' ^ 2 = 1)
    (ha : 3 ≤ ip v C u u) (ha' : 3 ≤ ip v C u' u') :
    ∀ k ∈ C, w k = 0 := by
  by_contra hcon
  push Not at hcon
  have hlt' := h.sq_lt w 1 hcon fun x hx => by
    refine lt_of_lt_of_eq (h.pair_pos (lam := 1) hu hu' hlt hsep h0 hd hd' one_pos (by linarith)
      (by linarith) hx) (sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_)
    simp only [dot]
    push_cast
    ring
  obtain ⟨k, hk, hne⟩ := hcon
  have h1 : w k ^ 2 ≤ ∑ k ∈ C, w k ^ 2 := single_le_sum (fun j _ => sq_nonneg (w j)) hk
  nlinarith [Int.one_le_abs hne, sq_abs (w k)]

/-- A nonzero vector meeting two ends of different paths with unit products has square one. -/
theorem sq_lt_two_of_pair {w : ℕ → ℤ} {u u' : ℕ} (hu : IsEnd v R C u) (hu' : IsEnd v R C u')
    (hlt : u < u') (hsep : ¬ SamePath v R C u u')
    (h0 : ∀ r ∈ R, r ≠ u → r ≠ u' → dot v C w r = 0)
    (hd : dot v C w u ^ 2 = 1) (hd' : dot v C w u' ^ 2 = 1) (hw : ∃ k ∈ C, w k ≠ 0) :
    ∑ k ∈ C, w k ^ 2 < 2 :=
  h.sq_lt w 2 hw fun x hx => by
    refine lt_of_lt_of_eq (h.pair_pos (lam := 2) hu hu' hlt hsep h0 hd hd' two_pos
      (by linarith [h.two_le u hu.1]) (by linarith [h.two_le u' hu'.1]) hx)
      (sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_)
    simp only [dot]
    push_cast
    ring

/-- A vector meeting a row `p + 1` and both its neighbours, with products alternating in sign, is
zero if both neighbours have square at least three. -/
theorem eq_zero_of_triple {w : ℕ → ℤ} {p : ℕ} (hl : Link v R C p) (hl' : Link v R C (p + 1))
    (h0 : ∀ r ∈ R, r ≠ p → r ≠ p + 1 → r ≠ p + 2 → dot v C w r = 0)
    (hd : dot v C w p * dot v C w (p + 1) = -1)
    (hd' : dot v C w (p + 1) * dot v C w (p + 2) = -1)
    (ha : 3 ≤ ip v C p p) (ha' : 3 ≤ ip v C (p + 2) (p + 2)) :
    ∀ k ∈ C, w k = 0 := by
  obtain ⟨hp, hr, hpr⟩ := hl
  obtain ⟨-, hq, hrq⟩ := hl'
  change p + 2 ∈ R at hq
  change ip v C (p + 1) (p + 2) = -1 at hrq
  set M : ℕ → ℕ → ℤ := fun r s => ip v C r s - dot v C w r * dot v C w s with hM
  have hunit : dot v C w p * dot v C w p = 1 ∧ dot v C w (p + 1) * dot v C w (p + 1) = 1 ∧
      dot v C w (p + 2) * dot v C w (p + 2) = 1 ∧ dot v C w p * dot v C w (p + 2) = 1 := by
    rcases Int.mul_eq_neg_one_iff_eq_one_or_neg_one.1 hd with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
      rw [e'] at hd' <;> simp [e, e'] <;> constructor <;> nlinarith
  have hpq : ip v C p (p + 2) = 0 := h.ip_eq_zero p hp _ hq (by omega) (by omega) (by omega)
  have hoff : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → (M r s : ℚ) =
      if (r = p ∧ s = p + 2) ∨ (r = p + 2 ∧ s = p) then -1
      else if r = p + 1 ∨ s = p + 1 then 0 else (ip v C r s : ℚ) := by
    intro r hr' s hs hrs
    simp only [hM]
    split_ifs with c1 c2
    · rcases c1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hpq, hunit.2.2.2]; norm_num
      · rw [ip_comm, hpq, mul_comm, hunit.2.2.2]; norm_num
    · rcases c2 with rfl | rfl
      · by_cases a : s = p
        · subst a; rw [ip_comm, hpr, mul_comm, hd]; norm_num
        by_cases b : s = p + 2
        · subst b; rw [hrq, hd']; norm_num
        rw [h0 s hs a hrs.symm b, h.ip_eq_zero _ hr' s hs hrs (by omega) (by omega)]; simp
      · by_cases a : r = p
        · subst a; rw [hpr, hd]; norm_num
        by_cases b : r = p + 2
        · subst b; rw [ip_comm, hrq, mul_comm, hd']; norm_num
        rw [h0 r hr' a hrs b, h.ip_eq_zero _ hr' _ hs hrs (by omega) (by omega)]; simp
    · push Not at c1 c2
      have : dot v C w r * dot v C w s = 0 := by
        by_cases a : r = p ∨ r = p + 2
        · rw [h0 s hs (by omega) (by omega) (by omega)]; ring
        · rw [h0 r hr' (by omega) (by omega) (by omega)]; ring
      rw [this]; simp
  have hdiag : ∀ r ∈ R, (M r r : ℚ) = ip v C r r -
      if r = p ∨ r = p + 1 ∨ r = p + 2 then 1 else 0 := fun r hr' => by
    simp only [hM]
    split_ifs with c
    · rcases c with rfl | rfl | rfl <;> push_cast [hunit.1, hunit.2.1, hunit.2.2.1] <;> norm_cast
    · rw [h0 r hr' (by tauto) (by tauto) (by tauto)]; simp
  have hle : ∀ r ∈ R, r ≠ p + 1 → ∑ s ∈ R.erase r, |(M r s : ℚ)| ≤
      ∑ s ∈ R.erase r, |(ip v C r s : ℚ)| := by
    intro r hr' hne
    by_cases c : r = p ∨ r = p + 2
    · -- the lost neighbour pays for the new one
      obtain ⟨o, ho, he⟩ : ∃ o ∈ R.erase r, o ≠ p + 1 ∧
          ∀ s ∈ R.erase r, s ≠ p + 1 → s ≠ o →
            |(M r s : ℚ)| = |(ip v C r s : ℚ)| := by
        rcases c with rfl | rfl
        · refine ⟨r + 2, mem_erase.2 ⟨by omega, hq⟩, by omega, fun s hs a b => ?_⟩
          rw [mem_erase] at hs
          rw [hoff r hr' s hs.2 hs.1.symm, if_neg (by omega), if_neg (by omega)]
        · refine ⟨p, mem_erase.2 ⟨by omega, hp⟩, by omega, fun s hs a b => ?_⟩
          rw [mem_erase] at hs
          rw [hoff _ hr' s hs.2 hs.1.symm, if_neg (by omega), if_neg (by omega)]
      obtain ⟨ho', he⟩ := he
      have hmid : p + 1 ∈ (R.erase r).erase o := mem_erase.2 ⟨ho'.symm, mem_erase.2 ⟨hne.symm, hr⟩⟩
      rw [← add_sum_erase _ _ ho, ← add_sum_erase _ _ hmid,
        ← add_sum_erase _ (fun s => |(ip v C r s : ℚ)|) ho,
        ← add_sum_erase _ (fun s => |(ip v C r s : ℚ)|) hmid]
      have h2 : |(M r (p + 1) : ℚ)| = 0 := by
        rw [hoff r hr' _ hr hne, if_neg (by omega), if_pos (.inr rfl), abs_zero]
      have h3 : |(ip v C r (p + 1) : ℚ)| = 1 := by
        rcases c with rfl | rfl
        · rw [hpr]; norm_num
        · rw [ip_comm, hrq]; norm_num
      have h1 : |(M r o : ℚ)| ≤ 1 := by
        rw [hoff r hr' o (mem_of_mem_erase ho) (mem_erase.1 ho).1.symm]
        split_ifs with a b
        · norm_num
        · norm_num
        · rcases h.ip_cases hr' (mem_of_mem_erase ho) (mem_erase.1 ho).1.symm with e | ⟨e, -⟩ <;>
            rw [e] <;> norm_num
      have h4 := sum_congr rfl fun s (hs : s ∈ ((R.erase r).erase o).erase (p + 1)) => by
        simp only [mem_erase] at hs
        exact he s (mem_erase.2 hs.2.2) hs.1 hs.2.1
      linarith [abs_nonneg (ip v C r o : ℚ)]
    · refine sum_le_sum fun s hs => ?_
      rw [mem_erase] at hs
      rw [hoff r hr' s hs.2 hs.1.symm, if_neg (by omega)]
      split_ifs <;> simp
  have hmidsum : ∑ s ∈ R.erase (p + 1), |(M (p + 1) s : ℚ)| = 0 := sum_eq_zero fun s hs => by
    rw [mem_erase] at hs
    rw [hoff _ hr s hs.2 hs.1.symm, if_neg (by omega), if_pos (.inl rfl), abs_zero]
  have htwo : ∀ r ∈ R, (2 : ℚ) ≤ ip v C r r := fun r hr => by exact_mod_cast h.two_le r hr
  have haq : ∀ r, r = p ∨ r = p + 2 → (3 : ℚ) ≤ ip v C r r := by
    rintro r (rfl | rfl) <;> exact_mod_cast ‹_›
  refine h.eq_zero_of_quad (fun r hr' => ?_) fun T hT hne hcl => ?_
  · show ∑ s ∈ R.erase r, |(M r s : ℚ)| ≤ (M r r : ℚ)
    rw [hdiag r hr']
    by_cases c : r = p + 1
    · subst c; rw [hmidsum, if_pos (by omega)]; linarith [htwo _ hr']
    by_cases c' : r = p ∨ r = p + 2
    · rw [if_pos (by omega)]; linarith [hle r hr' c, h.sum_abs_ip_le hr', haq r c']
    · rw [if_neg (by omega)]; linarith [hle r hr' c, h.sum_abs_ip_le hr', htwo r hr']
  · show ∃ r ∈ T, ∑ s ∈ R.erase r, |(M r s : ℚ)| < (M r r : ℚ)
    by_cases hmid : p + 1 ∈ T
    · refine ⟨_, hmid, ?_⟩
      rw [hmidsum, hdiag _ hr, if_pos (by omega)]; linarith [htwo _ hr]
    have hm := T.max'_mem hne
    have hmne : T.max' hne ≠ p + 1 := fun e => hmid (e ▸ hm)
    have hne' : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → ((r = p ∧ s = p + 2) ∨
        ip v C r s ≠ 0 ∧ r ≠ p + 1 ∧ s ≠ p + 1) → M r s ≠ 0 := fun r hr' s hs hrs c e => by
      have := hoff r hr' s hs hrs
      rw [e, Int.cast_zero] at this
      rcases c with c | c
      · rw [if_pos (.inl c)] at this; norm_num at this
      · by_cases c1 : (r = p ∧ s = p + 2) ∨ (r = p + 2 ∧ s = p)
        · rw [if_pos c1] at this; norm_num at this
        · rw [if_neg c1, if_neg (by omega)] at this; exact c.1 (by exact_mod_cast this.symm)
    have hmp : T.max' hne ≠ p := fun e => by
      have := T.le_max' _ (hcl _ (e ▸ hm) _ hq (by omega)
        (hne' p hp _ hq (by omega) (.inl ⟨rfl, rfl⟩)))
      omega
    have hup : ¬ Link v R C (T.max' hne) := fun hl => by
      have := T.le_max' _ (hcl _ hm _ hl.2.1 (by omega) (hne' _ hl.1 _ hl.2.1 (by omega)
        (.inr ⟨by rw [hl.2.2]; norm_num, hmne, by omega⟩)))
      omega
    refine ⟨_, hm, ?_⟩
    have he : IsEnd v R C (T.max' hne) := ⟨hT hm, fun _ _ _ => hup⟩
    rw [hdiag _ (hT hm)]
    by_cases c : T.max' hne = p + 2
    · rw [if_pos (by omega)]
      linarith [hle _ (hT hm) hmne, h.sum_abs_ip_le_one (hT hm) he, haq _ (.inr c)]
    · rw [if_neg (by omega)]
      linarith [hle _ (hT hm) hmne, h.sum_abs_ip_le_one (hT hm) he, htwo _ (hT hm)]

end IsConfig

end Knot.SliceRibbon.Lisca
