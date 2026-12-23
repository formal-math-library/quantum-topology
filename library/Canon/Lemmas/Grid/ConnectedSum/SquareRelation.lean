/-
Weights of rectangles that satisfy the square relation.
-/
import Canon.Lemmas.Grid.Juxt
import Mathlib.Data.ZMod.Basic

/-!
# Weights of rectangles with the square relation

A juxtaposition of two empty rectangles that does not return to its start has exactly one other
decomposition.  A weight of the empty rectangles with values in the field with two elements whose
products agree on the two decompositions is one everywhere if it is one on the rectangles of
height one, and likewise with width one.

## Main results

* `Grid.EmptyRectB.ext_chain`: a rectangle is determined by its states and its two-chain.
* `Grid.eq_flipPair_of_juxt_eq`: two decompositions of one domain.
* `Grid.eq_one_of_rows`, `Grid.eq_one_of_cols`.
-/

open Finset

namespace Grid

variable {n : ℕ}

/-- A rectangle is determined by its two states and its two-chain. -/
theorem EmptyRectB.ext_chain {r r' : EmptyRectB n} (hs : r.src = r'.src) (ht : r.tgt = r'.tgt)
    (hc : r.rect.chain = r'.rect.chain) : r = r' := by
  have h := r.tgt_eq
  rw [ht, r'.tgt_eq, hs] at h
  have h' := mul_left_cancel h
  have h1 := congrArg (fun σ : Equiv.Perm (Fin n) => σ r.rect.left) h'
  have h2 := congrArg (fun σ : Equiv.Perm (Fin n) => σ r.rect.right) h'
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at h1 h2
  have hne := r.rect.left_ne_right
  have hsame : r.rect.left = r'.rect.left ∧ r.rect.right = r'.rect.right ∨
      r.rect.left = r'.rect.right ∧ r.rect.right = r'.rect.left := by
    simp only [Equiv.swap_apply_def] at h1 h2
    grind
  rcases hsame with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact EmptyRectB.ext_cols hs e1 e2
  · exfalso
    have h3 := congrFun hc (r.rect.left, r.rect.bottom)
    have hbt := r.rect.bottom_ne_top
    rw [RectB.chain, RectB.chain, if_pos ⟨inArc_left hne, inArc_left hbt⟩, if_neg] at h3
    · exact one_ne_zero h3
    · rintro ⟨h4, -⟩
      have hne' := r'.rect.left_ne_right
      rw [e1] at h4
      simp only [InArc] at h4
      omega

/-- **A domain has no third decomposition.** -/
theorem eq_flipPair_of_juxt_eq {q q' : EmptyRectB n × EmptyRectB n}
    (hq : q.1.tgt = q.2.src ∧ q.2.tgt ≠ q.1.src) (hq' : q'.1.tgt = q'.2.src)
    (hs : q'.1.src = q.1.src) (ht : q'.2.tgt = q.2.tgt) (hj : juxt q'.1 q'.2 = juxt q.1 q.2) :
    q' = q ∨ q' = flipPair q := by
  have hchain : ∀ {p p' : EmptyRectB n × EmptyRectB n}, p.1.tgt = p.2.src → p'.1.tgt = p'.2.src →
      p.1 = p'.1 → p.2.tgt = p'.2.tgt → juxt p.1 p.2 = juxt p'.1 p'.2 → p = p' := by
    intro p p' hp hp' h1 h2 h3
    refine Prod.ext h1 (EmptyRectB.ext_chain (by rw [← hp, ← hp', h1]) h2 ?_)
    rw [juxt, juxt, h1] at h3
    exact add_left_cancel h3
  by_cases h1 : q'.1 = q.1
  · exact Or.inl (hchain hq' hq.1 h1 ht hj)
  right
  have hf := flipPair_fst_tgt hq
  have hfs := flipPair_fst_src hq
  have hft := flipPair_snd_tgt hq
  have hfj := juxt_flipPair hq
  by_cases h2 : q'.1 = (flipPair q).1
  · exact hchain hq' hf h2 (ht.trans hft.symm) (hj.trans hfj.symm)
  exfalso
  have hqf : q.1 ≠ (flipPair q).1 := fun e => flipPair_snd_src_ne hq (by rw [← hf, ← e, hq.1])
  have c1 := juxt_eq_juxt_cases hq.1 hq' hs.symm ht.symm hj.symm (Ne.symm h1)
  have c2 := juxt_eq_juxt_cases hq.1 hf hfs.symm hft.symm hfj.symm hqf
  have c3 := juxt_eq_juxt_cases hq' hf (hs.trans hfs.symm) (ht.trans hft.symm)
    (hj.trans hfj.symm) h2
  have n1 := q.1.rect.left_ne_right
  have n2 := q.2.rect.left_ne_right
  have n3 := q'.1.rect.left_ne_right
  have n4 := q'.2.rect.left_ne_right
  have n5 := (flipPair q).1.rect.left_ne_right
  have n6 := (flipPair q).2.rect.left_ne_right
  clear hchain hj hfj
  rcases c1 with ⟨d1, d2, d3, d4, e1, e2, -, -⟩ | c1 | c1
  · rcases c2 with ⟨-, -, -, -, e1', e2', -, -⟩ | c2 | c2
    · exact h2 (EmptyRectB.ext_cols (hs.trans hfs.symm) (e1.trans e1'.symm) (e2.trans e2'.symm))
    all_goals grind
  all_goals
    rcases c2 with ⟨d1, d2, d3, d4, -⟩ | c2 | c2 <;>
      rcases c3 with ⟨d5, d6, d7, d8, -⟩ | c3 | c3 <;> grind

/-- An inner point of an arc is nearer to its end than its start. -/
theorem sub_val_lt_of_inOpenArc {a b p : Fin n} (h : InOpenArc a b p) :
    ((b - p : Fin n) : ℕ) < (b - a : Fin n) := by
  have := NeZero.mk (show n ≠ 0 by have := a.isLt; omega)
  simp only [InOpenArc, Fin.lt_def] at h
  rcases Nat.lt_or_ge (b : ℕ) p with h1 | h1 <;> rcases Nat.lt_or_ge (b : ℕ) a with h2 | h2
  · rw [Fin.coe_sub_iff_lt.2 h1, Fin.coe_sub_iff_lt.2 h2]; omega
  · rw [Fin.coe_sub_iff_lt.2 h1, Fin.coe_sub_iff_le.2 h2]; omega
  · rw [Fin.coe_sub_iff_le.2 h1, Fin.coe_sub_iff_lt.2 h2]; omega
  · rw [Fin.coe_sub_iff_le.2 h1, Fin.coe_sub_iff_le.2 h2]; omega

variable {N : EmptyRectB n → ZMod 2}
  (hsq : ∀ q : EmptyRectB n × EmptyRectB n, q.1.tgt = q.2.src → q.2.tgt ≠ q.1.src →
    N q.1 * N q.2 + N (flipPair q).1 * N (flipPair q).2 = 0)
include hsq

/-- Two decompositions of a domain have the same weight. -/
theorem mul_eq_mul_of_juxt_eq {q q' : EmptyRectB n × EmptyRectB n}
    (hq : q.1.tgt = q.2.src ∧ q.2.tgt ≠ q.1.src) (hq' : q'.1.tgt = q'.2.src)
    (hne : q'.1 ≠ q.1) (hs : q'.1.src = q.1.src) (ht : q'.2.tgt = q.2.tgt)
    (hj : juxt q'.1 q'.2 = juxt q.1 q.2) : N q.1 * N q.2 = N q'.1 * N q'.2 := by
  rcases eq_flipPair_of_juxt_eq hq hq' hs ht hj with h | h
  · exact absurd (congrArg Prod.fst h) hne
  · have := hsq q hq.1 hq.2
    rw [← h] at this
    rw [eq_neg_of_add_eq_zero_left this, ZMod.neg_eq_self_mod_two]

/-- **Weights that are one in height one are one.** -/
theorem eq_one_of_rows (hn : 2 ≤ n)
    (hrow : ∀ x c, N (rowPair hn x c).1 = 1) (r : EmptyRectB n) : N r = 1 := by
  have : NeZero n := ⟨by omega⟩
  suffices key : ∀ (m : ℕ) (r : EmptyRectB n), ((r.rect.top - r.rect.bottom : Fin n) : ℕ) = m →
      N r = 1 from key _ r rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro r hm
    obtain ⟨x, hx⟩ : ∃ x, r.src = x := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a, r.rect.left = a := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, r.rect.right = b := ⟨_, rfl⟩
    have hxa : x a = r.rect.bottom := by rw [← hx, ← ha]; exact r.src_left
    have hxb : x b = r.rect.top := by rw [← hx, ← hb]; exact r.src_right
    have hempty : ∀ i, InOpenArc a b i → ¬ InOpenArc r.rect.bottom r.rect.top (x i) := by
      rw [← ha, ← hb, ← hx]
      exact r.empty
    by_cases hone : r.rect.top = finRotate n r.rect.bottom
    · rw [show r = (rowPair hn x r.rect.bottom).1 from EmptyRectB.ext_cols hx
        (ha.trans ((Equiv.eq_symm_apply _).2 hxa))
        (hb.trans ((Equiv.eq_symm_apply _).2 (hxb.trans hone)))]
      exact hrow x _
    set s := finRotate n r.rect.bottom with hs
    set j := x.symm s with hj
    have hxj : x j = s := Equiv.apply_symm_apply _ _
    have hsb : s ≠ r.rect.bottom := finRotate_ne_self hn
    have hja : j ≠ a := fun e => hsb (by rw [← hxj, e, hxa])
    have hjb : j ≠ b := fun e => hone (by rw [← hxb, ← e, hxj])
    have hab : a ≠ b := ha ▸ hb ▸ r.rect.left_ne_right
    have hv := coe_finRotate_eq r.rect.bottom
    rw [← hs] at hv
    have hbt := r.rect.bottom_ne_top
    have := r.rect.top.isLt
    have hin : InOpenArc r.rect.bottom r.rect.top s := by
      simp only [InOpenArc, Fin.lt_def, ne_eq, Fin.ext_iff] at hbt hone hsb ⊢
      split_ifs at hv <;> omega
    have hjout : ¬ InOpenArc a b j := fun h => hempty j h (by rw [hxj]; exact hin)
    let e1 : EmptyRectB n := (rowPair hn x r.rect.bottom).1
    have he1l : e1.rect.left = a := x.symm_apply_eq.2 hxa.symm
    have he1t : e1.tgt = x * Equiv.swap a j := by
      rw [e1.tgt_eq, he1l]
      rfl
    have hemp : EmptyAt (x * Equiv.swap a j) a b := by
      intro i hi
      have hia : i ≠ a := fun e => by subst e; simp only [InOpenArc] at hi; omega
      have hij : i ≠ j := fun e => hjout (e ▸ hi)
      rw [mul_swap_apply_left, mul_swap_apply_of_ne _ hia hij,
        mul_swap_apply_of_ne _ hab.symm (Ne.symm hjb), hxj, hxb]
      intro h
      refine hempty i hi ?_
      simp only [InOpenArc, Fin.lt_def, ne_eq, Fin.ext_iff] at h hbt hone hsb ⊢
      split_ifs at hv <;> omega
    let e2 : EmptyRectB n := EmptyRectB.ofCols (x * Equiv.swap a j) a b hab hemp
    let e3 : EmptyRectB n := (rowPair hn (x * Equiv.swap a b) r.rect.bottom).1
    have he3l : e3.rect.left = b := by
      change (x * Equiv.swap a b).symm r.rect.bottom = b
      rw [Equiv.symm_apply_eq, mul_swap_apply_right, hxa]
    have he3r : e3.rect.right = j := by
      change (x * Equiv.swap a b).symm s = j
      rw [Equiv.symm_apply_eq, mul_swap_apply_of_ne _ hja hjb, hxj]
    have hrt : r.tgt = x * Equiv.swap a b := by rw [← hx, ← ha, ← hb]; exact r.tgt_eq
    have hswap : x * Equiv.swap a b * Equiv.swap b j = x * Equiv.swap a j * Equiv.swap a b := by
      rw [mul_assoc, mul_assoc]
      congr 1
      ext i
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    have h3t : e3.tgt = e2.tgt := by
      rw [e3.tgt_eq, he3l, he3r]
      exact hswap
    have hj3 : juxt r e3 = juxt e1 e2 := by
      funext p
      have e1r : e1.rect.right = j := rfl
      have e1b : e1.rect.bottom = r.rect.bottom := Equiv.apply_symm_apply _ _
      have e1t : e1.rect.top = s := hxj
      have e3b : e3.rect.bottom = r.rect.bottom := Equiv.apply_symm_apply _ _
      have e3t : e3.rect.top = s := Equiv.apply_symm_apply _ _
      have e2l : e2.rect.left = a := rfl
      have e2r : e2.rect.right = b := rfl
      have e2b : e2.rect.bottom = s := by
        change (x * Equiv.swap a j) a = s
        rw [mul_swap_apply_left, hxj]
      have e2t : e2.rect.top = r.rect.top := by
        change (x * Equiv.swap a j) b = r.rect.top
        rw [mul_swap_apply_of_ne _ hab.symm (Ne.symm hjb), hxb]
      have hmid : InOpenArc a j b := by
        simp only [InOpenArc, Fin.lt_def, ne_eq, Fin.ext_iff] at hjout hab hja hjb ⊢
        omega
      simp only [juxt, Pi.add_apply, RectB.chain_apply, he1l, e1r, e1b, e1t, he3l, he3r, e3b, e3t,
        e2l, e2r, e2b, e2t, ha, hb, hin.arcInd_split p.2, hmid.arcInd_split p.1]
      ring
    have hne : r ≠ e1 := fun e => by
      have : r.rect.right = j := e ▸ rfl
      exact hjb (this.symm.trans hb)
    have key := mul_eq_mul_of_juxt_eq hsq (q := (e1, e2)) (q' := (r, e3)) ⟨he1t, fun e => ?_⟩
      (show r.tgt = e3.src from hrt) hne hx h3t hj3
    · have h2 : N e2 = 1 := by
        refine ih _ ?_ e2 rfl
        change (((x * Equiv.swap a j) b - (x * Equiv.swap a j) a : Fin n) : ℕ) < m
        rw [mul_swap_apply_left, mul_swap_apply_of_ne _ hab.symm (Ne.symm hjb), hxj, hxb, ← hm]
        exact sub_val_lt_of_inOpenArc hin
      simpa [hrow, h2, e1, e3] using key.symm
    · have := congrArg (fun σ : Equiv.Perm (Fin n) => σ a) e
      change (x * Equiv.swap a j * Equiv.swap a b) a = x a at this
      rw [mul_swap_apply_left, mul_swap_apply_of_ne _ hab.symm (Ne.symm hjb)] at this
      exact hab (x.injective this).symm

/-- **Weights that are one in width one are one.** -/
theorem eq_one_of_cols (hn : 2 ≤ n)
    (hcol : ∀ x c, N (colPair hn x c).1 = 1) (r : EmptyRectB n) : N r = 1 := by
  have : NeZero n := ⟨by omega⟩
  suffices key : ∀ (m : ℕ) (r : EmptyRectB n), ((r.rect.right - r.rect.left : Fin n) : ℕ) = m →
      N r = 1 from key _ r rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro r hm
    obtain ⟨x, hx⟩ : ∃ x, r.src = x := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a, r.rect.left = a := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, r.rect.right = b := ⟨_, rfl⟩
    have hxa : x a = r.rect.bottom := by rw [← hx, ← ha]; exact r.src_left
    have hxb : x b = r.rect.top := by rw [← hx, ← hb]; exact r.src_right
    have hempty : ∀ i, InOpenArc a b i → ¬ InOpenArc r.rect.bottom r.rect.top (x i) := by
      rw [← ha, ← hb, ← hx]
      exact r.empty
    by_cases hone : b = finRotate n a
    · rw [show r = (colPair hn x a).1 from EmptyRectB.ext_cols hx ha
        (hb.trans hone)]
      exact hcol x _
    set c := finRotate n a with hc
    have hca : c ≠ a := finRotate_ne_self hn
    have hcb : c ≠ b := Ne.symm hone
    have hab : a ≠ b := ha ▸ hb ▸ r.rect.left_ne_right
    have hv := coe_finRotate_eq a
    rw [← hc] at hv
    have := b.isLt
    have hin : InOpenArc a b c := by
      simp only [InOpenArc, Fin.lt_def, ne_eq, Fin.ext_iff] at hab hcb hca ⊢
      split_ifs at hv <;> omega
    have hout := hempty c hin
    have hxca : x c ≠ x a := fun e => hca (x.injective e)
    have hxcb : x c ≠ x b := fun e => hcb (x.injective e)
    let e1 : EmptyRectB n := (colPair hn x a).1
    have hemp : EmptyAt (x * Equiv.swap a c) c b := by
      intro i hi
      have hic : i ≠ c := fun e => by subst e; simp only [InOpenArc] at hi; omega
      have hia : i ≠ a ∧ InOpenArc a b i := by
        simp only [InOpenArc, Fin.lt_def, ne_eq, Fin.ext_iff] at hab hcb hca hi ⊢
        split_ifs at hv <;> omega
      rw [mul_swap_apply_right, mul_swap_apply_of_ne _ hia.1 hic,
        mul_swap_apply_of_ne _ hab.symm hcb.symm, hxa, hxb]
      exact hempty i hia.2
    let e2 : EmptyRectB n := EmptyRectB.ofCols (x * Equiv.swap a c) c b hcb hemp
    let e3 : EmptyRectB n := (colPair hn (x * Equiv.swap a b) a).1
    have hrt : r.tgt = x * Equiv.swap a b := by rw [← hx, ← ha, ← hb]; exact r.tgt_eq
    have hswap : x * Equiv.swap a b * Equiv.swap a c = x * Equiv.swap a c * Equiv.swap c b := by
      rw [mul_assoc, mul_assoc]
      congr 1
      ext i
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    have h3t : e3.tgt = e2.tgt := hswap
    have hj3 : juxt r e3 = juxt e1 e2 := by
      funext p
      have e1l : e1.rect.left = a := rfl
      have e1r : e1.rect.right = c := rfl
      have e1b : e1.rect.bottom = r.rect.bottom := hxa
      have e1t : e1.rect.top = x c := rfl
      have e3l : e3.rect.left = a := rfl
      have e3r : e3.rect.right = c := rfl
      have e3b : e3.rect.bottom = r.rect.top := by
        change (x * Equiv.swap a b) a = r.rect.top
        rw [mul_swap_apply_left, hxb]
      have e3t : e3.rect.top = x c := by
        change (x * Equiv.swap a b) c = x c
        rw [mul_swap_apply_of_ne _ hca hcb]
      have e2l : e2.rect.left = c := rfl
      have e2r : e2.rect.right = b := rfl
      have e2b : e2.rect.bottom = r.rect.bottom := by
        change (x * Equiv.swap a c) c = r.rect.bottom
        rw [mul_swap_apply_right, hxa]
      have e2t : e2.rect.top = r.rect.top := by
        change (x * Equiv.swap a c) b = r.rect.top
        rw [mul_swap_apply_of_ne _ hab.symm hcb.symm, hxb]
      have hbt := r.rect.bottom_ne_top
      rw [hxa] at hxca
      rw [hxb] at hxcb
      have hmid : InOpenArc r.rect.bottom (x c) r.rect.top := by
        simp only [InOpenArc, Fin.lt_def, ne_eq, Fin.ext_iff] at hout hxca hxcb hbt ⊢
        omega
      simp only [juxt, Pi.add_apply, RectB.chain_apply, e1l, e1r, e1b, e1t, e3l, e3r, e3b, e3t,
        e2l, e2r, e2b, e2t, ha, hb, hin.arcInd_split p.1, hmid.arcInd_split p.2]
      ring
    have hne : r ≠ e1 := fun e => by
      have : r.rect.right = c := e ▸ rfl
      exact hcb (this.symm.trans hb)
    have key := mul_eq_mul_of_juxt_eq hsq (q := (e1, e2)) (q' := (r, e3)) ⟨rfl, fun e => ?_⟩
      (show r.tgt = e3.src from hrt) hne hx h3t hj3
    · have h2 : N e2 = 1 := by
        refine ih _ ?_ e2 rfl
        change ((b - c : Fin n) : ℕ) < m
        rw [← hm, ha, hb]
        exact sub_val_lt_of_inOpenArc hin
      simpa [hcol, h2, e1, e3] using key.symm
    · have := congrArg (fun σ : Equiv.Perm (Fin n) => σ a) e
      change (x * Equiv.swap a c * Equiv.swap c b) a = x a at this
      rw [mul_swap_apply_of_ne _ hca.symm hab, mul_swap_apply_left] at this
      exact hca (x.injective this)

end Grid
