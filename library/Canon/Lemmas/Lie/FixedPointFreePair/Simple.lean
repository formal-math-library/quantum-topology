/-
Simple weights of a pair of automorphisms without common fixed vectors.
-/
import Canon.Lemmas.Lie.FixedPointFreePair.Weights

/-!
# Simple weights

A weight of positive degree is simple when it is nonzero and is no sum of two weights of positive
degree.  Subtracting a multiple of a simple weight lowers the degree of any other nonzero positive
weight, so the simple weight spaces generate the whole algebra and are lines.

## Main definitions

* `LieAlgebra.FixedPointFreePair.IsPositive`: a weight of positive degree.
* `LieAlgebra.FixedPointFreePair.IsSimpleWeight`: an indecomposable nonzero one.

## Main results

* `LieAlgebra.FixedPointFreePair.induction_positive`: descent to the simple weights.
* `LieAlgebra.FixedPointFreePair.eq_top_of_simple_le`: simple weight spaces generate.
* `LieAlgebra.FixedPointFreePair.mem_of_orthogonal`: the simple weights are connected.
-/

noncomputable section

open Module Module.End

namespace LieAlgebra.FixedPointFreePair

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] (P : FixedPointFreePair g)

/-- A weight of positive degree. -/
def IsPositive (a : g × ℤ) : Prop := P.IsWeight a.1 a.2 ∧ 0 < a.2

/-- A nonzero positive weight that is not a sum of two positive weights. -/
def IsSimpleWeight (a : g × ℤ) : Prop :=
  a.1 ≠ 0 ∧ P.IsPositive a ∧ ∀ b c, P.IsPositive b → P.IsPositive c → b + c ≠ a

/-- The same pair with the second automorphism inverted. -/
def symm : FixedPointFreePair g :=
  { P with
    B := P.B.symm
    commute := fun x => P.B.injective (show P.B (P.A (P.B.symm x)) = P.B (P.B.symm (P.A x)) by
      rw [← P.commute, P.B.apply_symm_apply, P.B.apply_symm_apply])
    eq_zero := fun x h1 h2 => P.eq_zero x h1 (by
      nth_rw 1 [← h2]
      exact P.B.apply_symm_apply x) }

theorem IsPositive.map {P : FixedPointFreePair g} {a : g × ℤ} (h : P.IsPositive a) :
    P.IsPositive (P.B a.1, a.2) := by
  obtain ⟨v, hv, h0⟩ := h.1.exists_mem
  exact ⟨P.isWeight_of_mem (P.B_mem_fixed h.1.1) (P.B_mem_space hv)
    fun e => h0 (P.B.injective (show P.B v = P.B 0 by rw [e, map_zero])), h.2⟩

/-- The second automorphism permutes the simple weights. -/
theorem IsSimpleWeight.map {P : FixedPointFreePair g} {a : g × ℤ} (h : P.IsSimpleWeight a) :
    P.IsSimpleWeight (P.B a.1, a.2) := by
  refine ⟨fun e => h.1 (P.B.injective (show P.B a.1 = P.B 0 by rw [map_zero]; exact e)), h.2.1.map,
    fun b c hb hc e => h.2.2 _ _ (hb.map (P := P.symm)) (hc.map (P := P.symm)) ?_⟩
  refine Prod.ext ?_ (show b.2 + c.2 = a.2 from congrArg Prod.snd e)
  change P.B.symm b.1 + P.B.symm c.1 = a.1
  rw [← map_add, show b.1 + c.1 = P.B a.1 from congrArg Prod.fst e, P.B.symm_apply_apply]

variable [FiniteDimensional ℂ g] [IsSimple ℂ g]

/-- The first automorphism has a nonzero fixed vector. -/
theorem isWeight_zero : P.IsWeight 0 P.order := by
  have : Nontrivial g := IsSimple.nontrivial ℂ g
  have hperf : ⁅(⊤ : LieIdeal ℂ g), (⊤ : LieIdeal ℂ g)⁆ = ⊤ :=
    (IsSimple.eq_bot_or_eq_top _).resolve_left fun h => IsSimple.non_abelian (R := ℂ) (L := g)
      ⟨fun x y => by
        have : ⁅x, y⁆ ∈ ⁅(⊤ : LieIdeal ℂ g), (⊤ : LieIdeal ℂ g)⁆ :=
          LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
        simpa [h] using this⟩
  obtain ⟨x, hx0, hx⟩ := P.A.toLieHom.exists_apply_eq_self P.A.injective hperf
  exact P.isWeight_of_mem (zero_mem _)
    ((P.mem_space_zero dvd_rfl).2 (P.mem_fixed.2 hx)) hx0

omit [FiniteDimensional ℂ g] [IsSimple ℂ g] in
/-- A weight has a representative of positive degree. -/
theorem exists_isPositive {t : g} {j : ℤ} (h : P.IsWeight t j) :
    ∃ i, (P.order : ℤ) ∣ i - j ∧ P.IsPositive (t, i) := by
  refine ⟨j + (|j| + 1) * P.order, ⟨|j| + 1, by ring⟩, ?_, ?_⟩
  · exact (P.isWeight_iff_of_dvd (j := j) ⟨|j| + 1, by ring⟩).2 h
  · have h1 : (1 : ℤ) ≤ P.order := by exact_mod_cast P.order_pos
    nlinarith [neg_abs_le j, abs_nonneg j]

/-- The degree of a simple weight is at most the order. -/
theorem IsSimpleWeight.degree_le {P : FixedPointFreePair g} {a : g × ℤ}
    (h : P.IsSimpleWeight a) : a.2 ≤ P.order := by
  by_contra hlt
  refine h.2.2 (a.1, a.2 - P.order) (0, (P.order : ℤ)) ⟨?_, by simpa using not_le.1 hlt⟩
    ⟨P.isWeight_zero, by simpa using P.order_pos⟩ (Prod.ext (by simp) (by simp))
  exact (P.isWeight_iff_of_dvd ⟨-1, by ring⟩).2 h.2.1.1

/-- The difference of two simple weights is not a weight. -/
theorem IsSimpleWeight.not_isWeight_sub {P : FixedPointFreePair g} {a b : g × ℤ}
    (ha : P.IsSimpleWeight a) (hb : P.IsSimpleWeight b) (hne : a ≠ b) :
    ¬P.IsWeight (b.1 - a.1) (b.2 - a.2) := fun h => by
  rcases lt_trichotomy (b.2 - a.2) 0 with hd | hd | hd
  · have h' := h.neg
    rw [neg_sub, neg_sub] at h'
    exact ha.2.2 b (a.1 - b.1, a.2 - b.2) hb.2.1 ⟨h', by simpa using hd⟩ (by ext <;> simp)
  · rw [hd] at h
    exact hne (Prod.ext
      (sub_eq_zero.1 (by_contra fun e => P.not_isWeight_zero e h)).symm (sub_eq_zero.1 hd).symm)
  · exact hb.2.2 a (b.1 - a.1, b.2 - a.2) ha.2.1 ⟨h, hd⟩ (by ext <;> simp)

/-- Distinct simple weights have nonpositive pairing. -/
theorem IsSimpleWeight.exists_int_nonpos {P : FixedPointFreePair g} {a b : g × ℤ}
    (ha : P.IsSimpleWeight a) (hb : P.IsSimpleWeight b) (hne : a ≠ b) :
    ∃ c : ℤ, c ≤ 0 ∧ 2 * killingForm ℂ g b.1 a.1 = c * killingForm ℂ g a.1 a.1 := by
  obtain ⟨c, hc⟩ := P.exists_int_killingForm ha.2.1.1 ha.1 hb.2.1.1
  refine ⟨c, ?_, hc⟩
  by_contra hpos
  have hnat : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg (by omega)
  have h := P.isWeight_sub (k := 1) ha.2.1.1 ha.1 hb.2.1.1 (c := c.toNat)
    (by rw [hc, ← Int.cast_natCast, hnat]) (by omega)
  simp only [Nat.cast_one, one_smul, one_mul] at h
  exact ha.not_isWeight_sub hb hne h

omit [FiniteDimensional ℂ g] [IsSimple ℂ g] in
/-- A functional that is nonpositive on the simple weights is so on the positive ones. -/
theorem re_killingForm_nonpos {x : g} (hx : ∀ q, P.IsSimpleWeight q → (killingForm ℂ g q.1 x).re ≤
    0)
    {a : g × ℤ} (ha : P.IsPositive a) : (killingForm ℂ g a.1 x).re ≤ 0 := by
  induction hn : a.2.toNat using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    by_cases h0 : a.1 = 0
    · simp [h0]
    by_cases hs : P.IsSimpleWeight a
    · exact hx a hs
    obtain ⟨b, c, hb, hc, rfl⟩ : ∃ b c, P.IsPositive b ∧ P.IsPositive c ∧ b + c = a := by
      simp only [IsSimpleWeight, not_and, not_forall, not_not] at hs
      obtain ⟨b, c, hb, hc, e⟩ := hs h0 ha
      exact ⟨b, c, hb, hc, e⟩
    have hbp := hb.2
    have hcp := hc.2
    simp only [Prod.snd_add] at hn
    rw [Prod.fst_add, map_add, LinearMap.add_apply, Complex.add_re]
    exact add_nonpos (ih _ (by omega) hb rfl) (ih _ (by omega) hc rfl)

/-- A multiple of a simple weight, at least twice it, is no weight of the multiple degree. -/
theorem space_smul_eq_bot {q : g × ℤ} (hq : P.IsSimpleWeight q) {i : ℕ} (hi : 2 ≤ i) :
    P.space ((i : ℤ) • q.1) (i * q.2) = ⊥ := by
  obtain ⟨e, he, he0⟩ := hq.2.1.1.exists_mem
  obtain ⟨f, hf, hsl⟩ := P.exists_isSl2Triple hq.2.1.1 hq.1 he he0
  rw [eq_bot_iff]
  intro v hv
  obtain ⟨w, hw, rfl⟩ := P.space_le_map hq.2.1.1 hq.1 hsl he hf (c := 2 * i)
    (by rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]; push_cast; ring) hv
  have hu : (ad ℂ g e ^ i) w ∈ P.fixed := by
    refine (P.mem_space_zero (dvd_zero _)).1 ?_
    convert P.pow_ad_mem_space he hw i using 2
    · push_cast; rw [mul_smul]; module
    · push_cast; ring
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  have hu2 : ad ℂ g e (ad ℂ g e ((ad ℂ g e ^ (k + 2)) w)) = 0 := by
    rw [ad_apply, ad_apply, ← lie_skew e ((ad ℂ g e ^ (k + 2)) w), (P.mem_space.1 he).2 _ hu,
      lie_neg, lie_smul, lie_self, smul_zero, neg_zero]
  rw [Submodule.mem_bot, two_mul, pow_add, Module.End.mul_apply]
  nth_rw 1 [pow_add]
  rw [Module.End.mul_apply, sq, Module.End.mul_apply, hu2, map_zero]

/-- Descent: a nonzero positive weight is simple or lowers by a multiple of a simple one. -/
theorem exists_descent {a : g × ℤ} (ha : P.IsPositive a) (h0 : a.1 ≠ 0)
    (hs : ¬P.IsSimpleWeight a) :
    ∃ q, P.IsSimpleWeight q ∧ ∃ n : ℕ, 2 * killingForm ℂ g a.1 q.1 = n * killingForm ℂ g q.1 q.1 ∧
      P.IsPositive (a.1 - (n : ℤ) • q.1, a.2 - n * q.2) ∧ a.1 - (n : ℤ) • q.1 ≠ 0 ∧
      killingForm ℂ g (a.1 - (n : ℤ) • q.1) (a.1 - (n : ℤ) • q.1) = killingForm ℂ g a.1 a.1 ∧ a.2 -
          n * q.2 < a.2 := by
  obtain ⟨r, hr, hra⟩ := P.exists_killingForm_self ha.1 h0
  obtain ⟨q, hq, hqa⟩ : ∃ q, P.IsSimpleWeight q ∧ 0 < (killingForm ℂ g q.1 a.1).re := by
    by_contra hcon
    push Not at hcon
    have := P.re_killingForm_nonpos hcon ha
    rw [hra, Complex.ofReal_re] at this
    linarith
  obtain ⟨rq, hrq, hq2⟩ := P.exists_killingForm_self hq.2.1.1 hq.1
  obtain ⟨c, hc⟩ := P.exists_int_killingForm hq.2.1.1 hq.1 ha.1
  have hcpos : 0 < c := by
    have h1 : 2 * (killingForm ℂ g a.1 q.1).re = (c : ℝ) * rq := by
      have := congrArg Complex.re hc
      simpa [hq2] using this
    rw [LieModule.traceForm_comm] at hqa
    have : (0 : ℝ) < c := by nlinarith
    exact_mod_cast this
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, c = n := ⟨c.toNat, (Int.toNat_of_nonneg hcpos.le).symm⟩
  rw [Int.cast_natCast] at hc
  have hn : 0 < n := by exact_mod_cast hcpos
  have hnorm : killingForm ℂ g (a.1 - (n : ℤ) • q.1) (a.1 - (n : ℤ) • q.1) = killingForm ℂ g a.1
      a.1 := by
    simp only [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, zsmul_eq_mul,
      Int.cast_natCast, LieModule.traceForm_comm ℂ g g q.1 a.1]
    linear_combination -(n : ℂ) * hc
  have hne : a.1 - (n : ℤ) • q.1 ≠ 0 := fun e => by
    rw [e, map_zero, hra, eq_comm, Complex.ofReal_eq_zero] at hnorm
    exact hr.ne' hnorm
  have hql := hq.2.1.2
  by_cases hdeg : 0 < a.2 - n * q.2
  · exact ⟨q, hq, n, hc, ⟨P.isWeight_sub hq.2.1.1 hq.1 ha.1 hc le_rfl, hdeg⟩, hne, hnorm,
      by nlinarith⟩
  exfalso
  classical
  have hex : ∃ i : ℕ, a.2 - i * q.2 ≤ 0 := ⟨n, not_lt.1 hdeg⟩
  set i := Nat.find hex with hi
  have hin : i ≤ n := Nat.find_min' hex (not_lt.1 hdeg)
  have hi0 : i ≠ 0 := fun e => by
    have := Nat.find_spec hex
    rw [← hi, e] at this
    simp only [Nat.cast_zero, zero_mul, sub_zero] at this
    exact absurd ha.2 (not_lt.2 this)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi0
  have hb : P.IsPositive (a.1 - (k : ℤ) • q.1, a.2 - k * q.2) :=
    ⟨P.isWeight_sub hq.2.1.1 hq.1 ha.1 hc (by omega),
      not_le.1 (Nat.find_min hex (show k < i by omega))⟩
  have hx : P.IsWeight (a.1 - (i : ℤ) • q.1) (a.2 - i * q.2) :=
    P.isWeight_sub hq.2.1.1 hq.1 ha.1 hc hin
  rcases (Nat.find_spec hex).lt_or_eq with hlt | heq
  · refine hq.2.2 _ (-(a.1 - (i : ℤ) • q.1), -(a.2 - i * q.2)) hb
      ⟨hx.neg, neg_pos.2 hlt⟩ (Prod.ext ?_ ?_)
    · simp only [Prod.fst_add, hk, Nat.cast_succ]; module
    · simp only [Prod.snd_add, hk, Nat.cast_succ]; ring
  · rw [← hi] at heq
    rw [heq] at hx
    have ht : a.1 = (i : ℤ) • q.1 := sub_eq_zero.1 (by_contra fun e => P.not_isWeight_zero e hx)
    rcases Nat.lt_or_ge i 2 with h2 | h2
    · have h1 : i = 1 := by omega
      rw [h1] at ht heq
      refine hs (?_ : P.IsSimpleWeight a)
      have : a = q := Prod.ext (by simpa using ht) (by simpa [sub_eq_zero] using heq)
      exact this ▸ hq
    · exact ha.1.2 (by rw [ht, sub_eq_zero.1 heq]; exact P.space_smul_eq_bot hq h2)

/-- To prove a statement for the nonzero positive weights it suffices to prove it for the simple
ones and along descents. -/
theorem induction_positive {p : g × ℤ → Prop} (h : ∀ q, P.IsSimpleWeight q → p q)
    (hstep : ∀ a q, ∀ n : ℕ, P.IsPositive a → P.IsSimpleWeight q →
      2 * killingForm ℂ g a.1 q.1 = n * killingForm ℂ g q.1 q.1 →
      killingForm ℂ g (a.1 - (n : ℤ) • q.1) (a.1 - (n : ℤ) • q.1) = killingForm ℂ g a.1 a.1 →
      p (a.1 - (n : ℤ) • q.1, a.2 - n * q.2) → p a)
    {a : g × ℤ} (ha : P.IsPositive a) (h0 : a.1 ≠ 0) : p a := by
  induction hn : a.2.toNat using Nat.strong_induction_on generalizing a with
  | _ N ih =>
    by_cases hs : P.IsSimpleWeight a
    · exact h a hs
    obtain ⟨q, hq, n, hc, hpos, hne, hnorm, hlt⟩ := P.exists_descent ha h0 hs
    have hap := ha.2
    exact hstep a q n ha hq hc hnorm (ih _ (by simp only; omega) hpos hne rfl)

/-- Some weight is nonzero. -/
theorem exists_isWeight_ne_zero : ∃ t j, P.IsWeight t j ∧ t ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx, hx0⟩ := P.isWeight_zero.exists_mem
  refine hx0 (eq_of_forall_lie_eq fun v => ?_)
  rw [zero_lie]
  induction v using P.induction_space with
  | h0 => simp
  | hadd u w h1 h2 => simp [lie_add, h1, h2]
  | h t ht j v hv =>
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    rw [(P.mem_space.1 hv).2 x ((P.mem_space_zero dvd_rfl).1 hx),
      hcon t j (P.isWeight_of_mem ht hv hv0)]
    simp

/-- There is a simple weight. -/
theorem exists_isSimpleWeight : ∃ q, P.IsSimpleWeight q := by
  obtain ⟨t, j, h, h0⟩ := P.exists_isWeight_ne_zero
  obtain ⟨i, -, hi⟩ := P.exists_isPositive h
  exact P.induction_positive (p := fun _ => ∃ q, P.IsSimpleWeight q) (fun q hq => ⟨q, hq⟩)
    (fun _ q _ _ hq _ _ _ => ⟨q, hq⟩) hi h0

/-- A subalgebra containing the simple weight spaces is everything. -/
theorem eq_top_of_simple_le {K : LieSubalgebra ℂ g}
    (hK : ∀ q, P.IsSimpleWeight q → P.space q.1 q.2 ≤ K.toSubmodule) : K = ⊤ := by
  have hreal : ∀ t j, P.IsWeight t j → t ≠ 0 → P.space t j ≤ K.toSubmodule := by
    intro t j h h0
    obtain ⟨i, hi, hpos⟩ := P.exists_isPositive h
    rw [← P.space_eq_of_dvd hi]
    refine P.induction_positive (a := (t, i))
      (p := fun a => P.space a.1 a.2 ≤ K.toSubmodule) hK ?_ hpos h0
    intro a q n _ hq hc _ ih
    obtain ⟨e, he, he0⟩ := hq.2.1.1.exists_mem
    obtain ⟨f, hf, hsl⟩ := P.exists_isSl2Triple hq.2.1.1 hq.1 he he0
    refine (P.space_le_map hq.2.1.1 hq.1 hsl he hf hc).trans ?_
    rintro _ ⟨w, hw, rfl⟩
    exact Module.End.pow_apply_mem_of_forall_mem n (fun u hu => K.lie_mem (hK q hq he) hu) w
      (ih hw)
  set G : Set g := {v | ∃ t j, P.IsWeight t j ∧ t ≠ 0 ∧ v ∈ P.space t j} with hG
  set R : LieSubalgebra ℂ g := LieSubalgebra.lieSpan ℂ g G with hR
  have hRK : R ≤ K := LieSubalgebra.lieSpan_le.2 fun v ⟨t, j, h, h0, hv⟩ => hreal t j h h0 hv
  have hideal : ∀ x y : g, y ∈ R → ⁅x, y⁆ ∈ R := by
    intro x
    induction x using P.induction_space with
    | h0 => simp
    | hadd u w h1 h2 => intro y hy; rw [add_lie]; exact add_mem (h1 y hy) (h2 y hy)
    | h s hs i u hu =>
      intro y hy
      induction hy using LieSubalgebra.lieSpan_induction with
      | mem v hv =>
        obtain ⟨t, j, h, h0, hv'⟩ := hv
        by_cases hs0 : s = 0
        · subst hs0
          rcases eq_or_ne ⁅u, v⁆ 0 with e | e
          · rw [e]; exact zero_mem _
          · have hm := P.lie_mem_space hu hv'
            rw [zero_add] at hm
            exact LieSubalgebra.subset_lieSpan ⟨t, i + j, P.isWeight_of_mem h.1 hm e, h0, hm⟩
        · rcases eq_or_ne u 0 with rfl | hu0
          · simp
          · exact R.lie_mem (LieSubalgebra.subset_lieSpan
              ⟨s, i, P.isWeight_of_mem hs hu hu0, hs0, hu⟩) (LieSubalgebra.subset_lieSpan
                ⟨t, j, h, h0, hv'⟩)
      | zero => simp
      | add v w _ _ h1 h2 => rw [lie_add]; exact add_mem h1 h2
      | smul c v _ h1 => rw [lie_smul]; exact R.smul_mem c h1
      | lie v w hv hw h1 h2 =>
        rw [leibniz_lie]
        exact add_mem (R.lie_mem h1 hw) (R.lie_mem hv h2)
  let I : LieIdeal ℂ g := { R.toSubmodule with lie_mem := fun {x y} hy => hideal x y hy }
  have hI : I = ⊤ := (IsSimple.eq_bot_or_eq_top I).resolve_left fun e => by
    obtain ⟨t, j, h, h0⟩ := P.exists_isWeight_ne_zero
    obtain ⟨v, hv, hv0⟩ := h.exists_mem
    have : v ∈ I := LieSubalgebra.subset_lieSpan ⟨t, j, h, h0, hv⟩
    exact hv0 (by simpa [e] using this)
  exact eq_top_iff.2 fun x _ => hRK (show x ∈ I from hI ▸ LieSubmodule.mem_top x)

/-- A simple weight space is a line. -/
theorem exists_eq_smul_of_simple {q : g × ℤ} (hq : P.IsSimpleWeight q) {v w : g}
    (hv : v ∈ P.space q.1 q.2) (hv0 : v ≠ 0) (hw : w ∈ P.space q.1 q.2) :
    ∃ c : ℂ, w = c • v := by
  obtain ⟨f, hf, hsl⟩ := P.exists_isSl2Triple hq.2.1.1 hq.1 hv hv0
  have hvf : killingForm ℂ g v f ≠ 0 := fun e => hsl.h_ne_zero (by
    rw [← hsl.lie_e_f, P.lie_eq_smul hq.2.1.1.1 hv hf, e, zero_smul])
  refine ⟨killingForm ℂ g w f / killingForm ℂ g v f, ?_⟩
  have hw' := sub_mem hw ((P.space q.1 q.2).smul_mem (killingForm ℂ g w f / killingForm ℂ g v f) hv)
  by_contra hne
  refine P.pow_ad_ne_zero hq.2.1.1 hq.1 hsl hw' (sub_ne_zero.2 hne) (c := 2) (k := 1)
    (by norm_num) one_le_two ?_
  rw [pow_one, ad_apply, ← lie_skew, P.lie_eq_smul hq.2.1.1.1 hw' hf, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hvf, sub_self,
    zero_smul, neg_zero]

/-- There are finitely many simple weights. -/
theorem finite_setOf_isSimpleWeight : {q | P.IsSimpleWeight q}.Finite := by
  have hT : {t : g | ∃ j, P.IsWeight t j}.Finite := by
    set b := Module.finBasis ℂ P.fixed.toSubmodule
    refine Set.Finite.of_finite_image (f := fun t k => killingForm ℂ g t (b k : g))
        ((Set.Finite.pi fun k =>
      Module.End.finite_hasEigenvalue (ad ℂ g (b k : g))).subset ?_) ?_
    · rintro _ ⟨t, ⟨j, h⟩, rfl⟩ k -
      obtain ⟨v, hv, hv0⟩ := h.exists_mem
      exact hasEigenvalue_of_hasEigenvector
        ⟨mem_eigenspace_iff.2 ((P.mem_space.1 hv).2 _ (b k).2), hv0⟩
    · rintro s ⟨i, hs⟩ t ⟨j, ht⟩ e
      refine sub_eq_zero.1 (P.eq_zero_of_forall_killingForm (sub_mem hs.1 ht.1) fun y hy => ?_)
      have h := b.ext (f₁ := (killingForm ℂ g (s - t)).comp P.fixed.toSubmodule.subtype) (f₂ := 0)
          fun k => by
        simpa [sub_eq_zero] using congrFun e k
      exact LinearMap.congr_fun h ⟨y, hy⟩
  exact (hT.prod (Set.finite_Icc (1 : ℤ) P.order)).subset fun q hq =>
    ⟨⟨q.2, hq.2.1.1⟩, hq.2.1.2, hq.degree_le⟩

/-- The simple weights do not split into orthogonal parts. -/
theorem mem_of_orthogonal {C : Set (g × ℤ)} (hne : C.Nonempty)
    (hC : ∀ a ∈ C, P.IsSimpleWeight a)
    (horth : ∀ a ∈ C, ∀ b, P.IsSimpleWeight b → b ∉ C → killingForm ℂ g b.1 a.1 = 0) {b : g × ℤ}
    (hb : P.IsSimpleWeight b) : b ∈ C := by
  by_contra hbC
  set G : Set g := {v | ∃ a ∈ C, v ∈ P.space a.1 a.2} with hG
  set K := LieSubalgebra.lieSpan ℂ g G with hKdef
  have hzero : ∀ q, P.IsSimpleWeight q → q ∉ C → ∀ w ∈ P.space q.1 q.2, ∀ y ∈ K, ⁅w, y⁆ = 0 := by
    intro q hq hqC w hw y hy
    induction hy using LieSubalgebra.lieSpan_induction with
    | mem u hu =>
      obtain ⟨a, haC, hu'⟩ := hu
      rcases eq_or_ne u 0 with rfl | hu0
      · simp
      have ha := hC a haC
      obtain ⟨f, hf, hsl⟩ := P.exists_isSl2Triple ha.2.1.1 ha.1 hu' hu0
      rw [← lie_skew, P.lie_eq_zero_of_lie_eq_zero ha.2.1.1 hsl hw (horth a haC q hq hqC),
        neg_zero]
      by_contra h0
      have hm := P.lie_mem_space hf hw
      rw [neg_add_eq_sub, neg_add_eq_sub] at hm
      exact ha.not_isWeight_sub hq (fun e => hqC (e ▸ haC))
        (P.isWeight_of_mem (sub_mem hq.2.1.1.1 ha.2.1.1.1) hm h0)
    | zero => simp
    | add u v _ _ h1 h2 => simp [lie_add, h1, h2]
    | smul c u _ h1 => simp [lie_smul, h1]
    | lie u v _ _ h1 h2 => simp [leibniz_lie w u v, h1, h2]
  let N : LieSubalgebra ℂ g :=
    { carrier := {x | ∀ y ∈ K, ⁅x, y⁆ ∈ K}
      add_mem' := fun hx hx' y hy => by rw [add_lie]; exact add_mem (hx y hy) (hx' y hy)
      zero_mem' := fun y _ => by simp
      smul_mem' := fun c x hx y hy => by rw [smul_lie]; exact K.smul_mem c (hx y hy)
      lie_mem' := fun {x x'} hx hx' y hy => by
        rw [lie_lie]; exact sub_mem (hx _ (hx' y hy)) (hx' _ (hx y hy)) }
  have hN : N = ⊤ := P.eq_top_of_simple_le fun q hq w hw y hy => by
    by_cases hqC : q ∈ C
    · exact K.lie_mem (LieSubalgebra.subset_lieSpan ⟨q, hqC, hw⟩) hy
    · rw [hzero q hq hqC w hw y hy]; exact zero_mem _
  let I : LieIdeal ℂ g :=
    { K.toSubmodule with lie_mem := fun {x y} hy => (hN ▸ LieSubalgebra.mem_top x : x ∈ N) y hy }
  have hI : I = ⊤ := (IsSimple.eq_bot_or_eq_top I).resolve_left fun e => by
    obtain ⟨a, ha⟩ := hne
    obtain ⟨v, hv, hv0⟩ := (hC a ha).2.1.1.exists_mem
    have : v ∈ I := LieSubalgebra.subset_lieSpan ⟨a, ha, hv⟩
    exact hv0 (by simpa [e] using this)
  obtain ⟨w, hw, hw0⟩ := hb.2.1.1.exists_mem
  refine hw0 (eq_of_forall_lie_eq fun y => ?_)
  rw [zero_lie]
  exact hzero b hb hbC w hw y (show y ∈ I from hI ▸ LieSubmodule.mem_top y)

end LieAlgebra.FixedPointFreePair
