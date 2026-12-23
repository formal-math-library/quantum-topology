/-
The blocks of Webster's tensor product algebras are finite-dimensional.
-/
import Canon.Lemmas.KLR.Positivity.RedStrandQuotient
import Canon.Lemmas.KLR.Spanning
import Canon.KLR.ParameterPolynomials
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.Ring.GeomSum

/-!
# Finiteness of the blocks of `T^λ`

In `T^λ` every dot is nilpotent: the leftmost black strand by the cyclotomic relation, a strand
to the right of a red strand through that strand, and a strand to the right of a black strand by
the relations of the double crossing. With the spanning set of the quiver Hecke algebra on all
strands this makes every block finitely generated over the ground ring.

* `KLR.TensorProductAlgebra.isNilpotent_mk_dot`: the dots are nilpotent.
* `KLR.TensorProductAlgebra.finite_of_parameters`: the blocks are finitely generated modules.
-/

universe u v

open Finset

namespace KLR

namespace TensorProductAlgebra

open KLRAlgebra (Seq lo hi evalTwo)
open StendhalTriple (allLabels)

section Slide

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {e x x' y ψ ψ' : A}

/-- Sliding a power of the left dot through a crossing of equal labels. -/
theorem slide_pow_of_eq (hex : Commute e x) (h : ψ * x = y * ψ + e) (n : ℕ) :
    ψ * x ^ n = y ^ n * ψ + ∑ j ∈ range n, y ^ j * x ^ (n - 1 - j) * e := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : ∀ j ∈ range n, y ^ j * x ^ (n - 1 - j) * e * x = y ^ j * x ^ (n - j) * e := by
      intro j hj
      rw [mul_assoc _ e x, hex.eq, ← mul_assoc, mul_assoc (y ^ j), ← pow_succ]
      congr 3
      have := mem_range.1 hj
      omega
    rw [pow_succ, ← mul_assoc, ih, add_mul, sum_mul, sum_congr rfl hs, mul_assoc, h, mul_add,
      ← mul_assoc, ← pow_succ, sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    abel

/-- Next to a nilpotent dot, the dot of a strand with the same label is nilpotent. -/
theorem isNilpotent_of_slide_eq (hxe : x * e = x) (hex : e * x = x)
    (hye : y * e = y) (hey : e * y = y) (hxy : Commute x y) (h1 : ψ * x = y * ψ + e)
    (h2 : ψ * y + e = x * ψ) (hψ : ψ * ψ = 0) (hx : IsNilpotent x) : IsNilpotent y := by
  have cx : Commute e x := hex.trans hxe.symm
  have cy : Commute e y := hey.trans hye.symm
  obtain ⟨N, hN⟩ := hx
  have hN' : x ^ (N + 1) = 0 := by rw [pow_succ, hN, zero_mul]
  set h : A := ∑ j ∈ range (N + 1), y ^ j * x ^ (N + 1 - 1 - j) * e with hh
  have e1 : y ^ (N + 1) * ψ = -h := by
    have := slide_pow_of_eq cx h1 (N + 1)
    rw [hN', mul_zero] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  have h2' : -ψ * y = x * -ψ + e := by rw [neg_mul, mul_neg, ← h2]; abel
  have e2 : ψ * y ^ (N + 1) = -h := by
    have := slide_pow_of_eq cy h2' (N + 1)
    rw [hN', zero_mul, zero_add, ← sum_mul, hxy.geom_sum₂_comm, sum_mul, neg_mul] at this
    exact neg_eq_iff_eq_neg.1 this
  have hsq : IsNilpotent h := ⟨2, by
    have h3 : -h * -h = 0 := by
      conv_lhs =>
        congr
        · rw [← e1]
        · rw [← e2]
      rw [mul_assoc, ← mul_assoc ψ ψ, hψ, zero_mul, mul_zero]
    rwa [neg_mul_neg, ← pow_two] at h3⟩
  have comm : ∀ p q p' q' : ℕ, Commute (y ^ p * x ^ q * e) (y ^ p' * x ^ q' * e) := by
    intro p q p' q'
    have a1 : Commute (y ^ p') (y ^ p * x ^ q * e) :=
      (((Commute.refl y).pow_pow p' p).mul_right (hxy.symm.pow_pow p' q)).mul_right
        (cy.symm.pow_left p')
    have a2 : Commute (x ^ q') (y ^ p * x ^ q * e) :=
      ((hxy.pow_pow q' p).mul_right ((Commute.refl x).pow_pow q' q)).mul_right
        (cx.symm.pow_left q')
    have a3 : Commute e (y ^ p * x ^ q * e) :=
      ((cy.pow_right p).mul_right (cx.pow_right q)).mul_right (Commute.refl e)
    exact ((a1.mul_left a2).mul_left a3).symm
  have hrest : IsNilpotent (∑ j ∈ range N, y ^ j * x ^ (N - j) * e) := by
    refine Commute.isNilpotent_sum (fun j hj => ?_) fun i j _ _ => comm _ _ _ _
    have hxj : IsNilpotent (x ^ (N - j)) :=
      IsNilpotent.pow_of_pos ⟨N, hN⟩ (by have := mem_range.1 hj; omega)
    have hc : Commute (x ^ (N - j)) e := cx.symm.pow_left _
    rw [mul_assoc]
    exact ((hxy.symm.pow_pow j (N - j)).mul_right (cy.symm.pow_left j)).isNilpotent_mul_left
      (hc.isNilpotent_mul_right hxj)
  have hsplit : h = ∑ j ∈ range N, y ^ j * x ^ (N - j) * e + y ^ N * x ^ 0 * e := by
    rw [hh, sum_range_succ, Nat.add_sub_cancel, Nat.sub_self]
  have hy : IsNilpotent (y ^ N * x ^ 0 * e) := by
    have hc : Commute h (∑ j ∈ range N, y ^ j * x ^ (N - j) * e) := by
      rw [hh]
      exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => comm _ _ _ _
    have := hc.isNilpotent_sub hsq hrest
    rwa [hsplit, add_sub_cancel_left] at this
  obtain ⟨R, hR⟩ := hy
  have he : e ^ R * y = y := by
    clear hR
    induction R with
    | zero => rw [pow_zero, one_mul]
    | succ R ih => rw [pow_succ, mul_assoc, hey, ih]
  refine ⟨N * R + 1, ?_⟩
  rw [pow_zero, mul_one, (cy.symm.pow_left N).mul_pow, ← pow_mul] at hR
  calc y ^ (N * R + 1) = y ^ (N * R) * (e ^ R * y) := by rw [he, pow_succ]
    _ = 0 := by rw [← mul_assoc, hR, zero_mul]

/-- Next to a nilpotent dot, the dot of a strand with a different label is nilpotent, when the
polynomial of the double crossing is a unit times a power of the second variable modulo the
first. -/
theorem isNilpotent_of_slide_ne (hex : e * x = x) (hxe : x * e = x) (hey : e * y = y)
    (hye : y * e = y) (hxy : Commute x y) {p : MvPolynomial (Fin 2) k} {c : kˣ}
    {r : ℕ} (hp : ∀ n, p.coeff (Finsupp.single 1 n) = if n = r then (c : k) else 0)
    (hsq : ψ' * ψ = evalTwo p e x y) (hsl : ψ * y = x' * ψ) (hx : IsNilpotent x)
    (hx' : IsNilpotent x') : IsNilpotent y := by
  classical
  obtain ⟨M, hM⟩ := hx'
  have cx : Commute e x := hex.trans hxe.symm
  have cy : Commute e y := hey.trans hye.symm
  have hpow : ∀ n, ψ * y ^ n = x' ^ n * ψ := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, mul_one, one_mul]
    | succ n ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hsl, ← mul_assoc, ← pow_succ]
  have h0 : evalTwo p e x y * y ^ M = 0 := by
    rw [← hsq, mul_assoc, hpow, hM, zero_mul, mul_zero]
  have comm : ∀ m m' : Fin 2 →₀ ℕ,
      Commute (e * x ^ m 0 * y ^ m 1) (e * x ^ m' 0 * y ^ m' 1) := by
    intro m m'
    have a1 : Commute e (e * x ^ m' 0 * y ^ m' 1) :=
      ((Commute.refl e).mul_right (cx.pow_right _)).mul_right (cy.pow_right _)
    have a2 : Commute (x ^ m 0) (e * x ^ m' 0 * y ^ m' 1) :=
      ((cx.symm.pow_left _).mul_right ((Commute.refl x).pow_pow _ _)).mul_right (hxy.pow_pow _ _)
    have a3 : Commute (y ^ m 1) (e * x ^ m' 0 * y ^ m' 1) :=
      ((cy.symm.pow_left _).mul_right (hxy.symm.pow_pow _ _)).mul_right
        ((Commute.refl y).pow_pow _ _)
    exact (a1.mul_left a2).mul_left a3
  have cey : ∀ m : Fin 2 →₀ ℕ, Commute (e * x ^ m 0 * y ^ m 1) (y ^ M) := fun m =>
    ((cy.pow_right M).mul_left (hxy.pow_pow _ _)).mul_left ((Commute.refl y).pow_pow _ _)
  set m₀ : Fin 2 →₀ ℕ := Finsupp.single 1 r with hm₀
  set T : (Fin 2 →₀ ℕ) → A := fun m => p.coeff m • (e * x ^ m 0 * y ^ m 1) * y ^ M with hT
  have hrest : IsNilpotent (∑ m ∈ p.support.erase m₀, T m) := by
    refine Commute.isNilpotent_sum (fun m hm => ?_) fun i j _ _ => ?_
    · rw [hT]
      rcases Nat.eq_zero_or_pos (m 0) with h | h
      · have := Finset.mem_erase.1 hm
        have hm' : m = Finsupp.single 1 (m 1) := StendhalAlgebra.eq_single_one h
        have hne : m 1 ≠ r := fun e' => this.1 (by rw [hm', e'])
        have hc : p.coeff m = 0 := by rw [hm', hp, if_neg hne]
        simp only [hc, zero_smul, zero_mul]
        exact IsNilpotent.zero
      · refine ((cey m).smul_left _).isNilpotent_mul_right ?_
        refine IsNilpotent.smul ?_ _
        refine Commute.isNilpotent_mul_right
          ((cy.pow_right _).mul_left (hxy.pow_pow _ _)) ?_
        exact Commute.isNilpotent_mul_left (cx.pow_right _) (IsNilpotent.pow_of_pos hx h.ne')
    · exact (((comm i j).smul_left _).smul_right _ |>.mul_right ((cey i).smul_left _)).mul_left
        (((cey j).smul_left _).symm.mul_right (Commute.refl _))
  have hsum : ∑ m ∈ p.support, T m = 0 := by
    rw [hT, ← Finset.sum_mul]
    exact h0
  have hlead : (c : k) • (e * y ^ (r + M)) = T m₀ := by
    simp only [hT, hm₀, Finsupp.single_eq_same]
    rw [hp, if_pos rfl, Finsupp.single_eq_of_ne (by decide), pow_zero, mul_one,
      smul_mul_assoc, mul_assoc,
      ← pow_add]
  have hnil : IsNilpotent (T m₀) := by
    by_cases hm : m₀ ∈ p.support
    · rw [← Finset.add_sum_erase _ _ hm, add_eq_zero_iff_eq_neg] at hsum
      rw [hsum]
      exact hrest.neg
    · simp only [hT, MvPolynomial.notMem_support_iff.1 hm, zero_smul, zero_mul]
      exact IsNilpotent.zero
  rw [← hlead] at hnil
  have h' := hnil.smul (↑c⁻¹ : k)
  rw [smul_smul, Units.inv_mul, one_smul] at h'
  obtain ⟨R, hR⟩ := h'
  have he : e ^ R * y = y := by
    clear hR
    induction R with
    | zero => rw [pow_zero, one_mul]
    | succ R ih => rw [pow_succ, mul_assoc, hey, ih]
  refine ⟨(r + M) * R + 1, ?_⟩
  rw [(cy.pow_right _).mul_pow, ← pow_mul] at hR
  calc y ^ ((r + M) * R + 1) = y ^ ((r + M) * R) * (e ^ R * y) := by rw [he, pow_succ]
    _ = 0 := by rw [← mul_assoc, ← ((cy.pow_left R).pow_right _).eq, hR, zero_mul]

end Slide

section Dots

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) {ν : Multiset I}

/-- In each `Q i j` with `i ≠ j` the part free of the first variable is a unit times a power of
the second one. -/
def HasUnitEdge : Prop :=
  ∀ i j, i ≠ j → ∃ (c : kˣ) (r : ℕ), ∀ n,
    (Q i j).coeff (Finsupp.single 1 n) = if n = r then (c : k) else 0

variable {Q}

/-- The dot on the black strand `a` of every triple is nilpotent in `T^λ`. -/
theorem isNilpotent_mk_dot (hQ : HasUnitEdge Q) : ∀ (a : Fin (Multiset.card ν))
    (s : StendhalTriple lam ν), IsNilpotent (mk Q lam (StendhalAlgebra.dot Q lam a s)) := by
  classical
  suffices h : ∀ (n b : ℕ) (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν), (a : ℕ) = n →
      (univ.filter fun m => (s.kappa m : ℕ) ≤ n).card = b →
        IsNilpotent (mk Q lam (StendhalAlgebra.dot Q lam a s)) from
    fun a s => h a _ a s rfl rfl
  intro n
  induction n using Nat.strong_induction_on with | _ n ihn => ?_
  intro b
  induction b using Nat.strong_induction_on with | _ b ihb => ?_
  intro a s ha hb
  by_cases hred : ∃ m, (s.kappa m : ℕ) = n
  · set S := univ.filter fun m => (s.kappa m : ℕ) = n with hS
    have hne : S.Nonempty := by
      obtain ⟨m, hm⟩ := hred
      exact ⟨m, mem_filter.2 ⟨mem_univ _, hm⟩⟩
    have hm : (s.kappa (S.max' hne) : ℕ) = n := (mem_filter.1 (S.max'_mem hne)).2
    obtain ⟨t, ht⟩ := s.exists_step (S.max' hne) (by have := a.isLt; omega) fun m' hm' => by
      refine lt_of_le_of_ne (s.kappa.monotone hm'.le) fun e => ?_
      exact absurd (S.le_max' m' (mem_filter.2 ⟨mem_univ _, by rw [← e, hm]⟩)) (not_le.2 hm')
    have hstr : ht.strand = a := Fin.ext (by rw [StendhalTriple.Step.strand_val, hm, ha])
    have hlt : (univ.filter fun m => (t.kappa m : ℕ) ≤ n).card < b := by
      rw [← hb]
      refine card_lt_card ((ssubset_iff_of_subset ?_).2 ⟨S.max' hne,
        mem_filter.2 ⟨mem_univ _, hm.le⟩, fun h => ?_⟩)
      · intro m' h'
        rw [mem_filter] at h' ⊢
        by_cases e : m' = S.max' hne
        · exact ⟨mem_univ _, by rw [e, hm]⟩
        · exact ⟨mem_univ _, by rw [← ht.2.2 m' e]; exact h'.2⟩
      · have := ht.2.1
        have := (mem_filter.1 h).2
        omega
    obtain ⟨N, hN⟩ := ihb _ hlt a t ha rfl
    set y := mk Q lam (StendhalAlgebra.dot Q lam a s) with hy
    have hup : ∀ j, mk Q lam (StendhalAlgebra.up Q lam ht) * y ^ j =
        mk Q lam (StendhalAlgebra.dot Q lam a t) ^ j * mk Q lam (StendhalAlgebra.up Q lam ht) := by
      intro j
      induction j with
      | zero => rw [pow_zero, pow_zero, mul_one, one_mul]
      | succ j ih =>
        rw [pow_succ, ← mul_assoc, ih, mul_assoc, hy, ← map_mul, StendhalAlgebra.up_mul_dot,
          map_mul, ← mul_assoc, ← pow_succ]
    have hsq : mk Q lam (StendhalAlgebra.down Q lam ht) * mk Q lam (StendhalAlgebra.up Q lam ht) =
        y ^ lam (S.max' hne) (s.seq ht.strand) * idem Q lam s := by
      rw [← map_mul, StendhalAlgebra.down_mul_up, map_mul, map_pow, mk_idem, hstr]
    have hzero : y ^ lam (S.max' hne) (s.seq ht.strand) * idem Q lam s * y ^ N = 0 := by
      rw [← hsq, mul_assoc, hup, hN, zero_mul, mul_zero]
    have hye : idem Q lam s * y = y := by
      rw [hy, ← mk_idem, ← map_mul, StendhalAlgebra.idem_mul_dot]
    refine ⟨lam (S.max' hne) (s.seq ht.strand) + (N + 1), ?_⟩
    calc y ^ (lam (S.max' hne) (s.seq ht.strand) + (N + 1))
        = y ^ lam (S.max' hne) (s.seq ht.strand) * (idem Q lam s * y ^ (N + 1)) := by
          rw [pow_add, pow_succ' y N, ← mul_assoc (idem Q lam s), hye]
      _ = 0 := by rw [pow_succ, ← mul_assoc, ← mul_assoc, hzero, zero_mul]
  · push Not at hred
    rcases Nat.eq_zero_or_pos n with hn | hn
    · have hv : s.IsViolated := ⟨a, fun m => by have := hred m; omega⟩
      refine ⟨1, ?_⟩
      rw [pow_one, ← StendhalAlgebra.idem_mul_dot, map_mul, mk_idem,
        idem_eq_zero_of_isViolated Q lam hv, zero_mul]
    · have hc : n - 1 < Multiset.card ν - 1 := by have := a.isLt; omega
      set c : Fin (Multiset.card ν - 1) := ⟨n - 1, hc⟩ with hcdef
      have hhi : hi c = a := Fin.ext (by simp [hcdef]; omega)
      have hadj : s.Adjacent c := fun m => by
        rw [hhi, ha]
        exact hred m
      have hIH : ∀ t : StendhalTriple lam ν,
          IsNilpotent (mk Q lam (StendhalAlgebra.dot Q lam (lo c) t)) :=
        fun t => ihn (n - 1) (by omega) _ (lo c) t (by simp [hcdef]) rfl
      have idl : ∀ b, idem Q lam s * mk Q lam (StendhalAlgebra.dot Q lam b s) =
          mk Q lam (StendhalAlgebra.dot Q lam b s) := fun b => by
        rw [← mk_idem, ← map_mul, StendhalAlgebra.idem_mul_dot]
      have idr : ∀ b, mk Q lam (StendhalAlgebra.dot Q lam b s) * idem Q lam s =
          mk Q lam (StendhalAlgebra.dot Q lam b s) := fun b => by
        rw [← mk_idem, ← map_mul, StendhalAlgebra.dot_mul_idem]
      have hxy : Commute (mk Q lam (StendhalAlgebra.dot Q lam (lo c) s))
          (mk Q lam (StendhalAlgebra.dot Q lam (hi c) s)) := by
        rw [Commute, SemiconjBy, ← map_mul, ← map_mul, StendhalAlgebra.dot_mul_dot_comm]
      rw [← hhi]
      by_cases heq : s.seq (lo c) = s.seq (hi c)
      · have h1 := congrArg (mk Q lam) (StendhalAlgebra.cross_mul_dot_lo_of_eq Q lam hadj heq)
        have h2 := congrArg (mk Q lam) (StendhalAlgebra.cross_mul_dot_hi_of_eq Q lam hadj heq)
        simp only [map_add, map_mul, mk_idem] at h1 h2
        have key : ∀ (s' : StendhalTriple lam ν) (h' : s'.Adjacent c), s' = s →
            StendhalAlgebra.cross Q lam c s' h' * StendhalAlgebra.cross Q lam c s hadj = 0 →
            StendhalAlgebra.cross Q lam c s hadj * StendhalAlgebra.cross Q lam c s hadj = 0 := by
          rintro s' h' rfl h
          exact h
        have h3 := congrArg (mk Q lam) (key _ _ (StendhalTriple.swap_eq_self heq)
          (StendhalAlgebra.cross_mul_cross_of_eq Q lam hadj heq))
        rw [map_mul, map_zero] at h3
        exact isNilpotent_of_slide_eq (idr _) (idl _) (idr _) (idl _) hxy h1 h2 h3 (hIH s)
      · have h1 := congrArg (mk Q lam) (StendhalAlgebra.cross_mul_cross_of_ne Q lam hadj heq)
        have h2 := congrArg (mk Q lam) (StendhalAlgebra.cross_mul_dot_hi_of_ne Q lam hadj heq)
        simp only [map_mul, KLRAlgebra.map_evalTwo, mk_idem] at h1 h2
        obtain ⟨u, r, hp⟩ := hQ _ _ heq
        exact isNilpotent_of_slide_ne (idl _) (idr _) (idl _) (idr _) hxy hp h1 h2 (hIH s)
          (hIH (s.swap c))

end Dots

section Finite

variable {I : Type u} {k : Type v} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k} {l : ℕ}

/-- A product of pairwise commuting elements, all killed by their `N`-th power, vanishes when one
of them occurs `N` times. -/
theorem prod_map_eq_zero {A ι : Type*} [MonoidWithZero A] [DecidableEq ι] (D : ι → A)
    (hcomm : ∀ p q, Commute (D p) (D q)) {N : ℕ} (hN : ∀ p, D p ^ N = 0) (w : List ι) {p : ι}
    (hp : N ≤ w.count p) : (w.map D).prod = 0 := by
  obtain ⟨rest, hrest⟩ := ((List.replicate_sublist_iff).2 hp).exists_perm_append
  rw [(hrest.map D).prod_eq' (List.pairwise_map.2
      (List.pairwise_of_forall (fun x y => hcomm x y)))]
  rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, hN, zero_mul]

/-- The parameters of the quiver Hecke algebra on all strands. -/
noncomputable def redDatum (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin l → I → ℕ) :
    I ⊕ Fin l → I ⊕ Fin l → MvPolynomial (Fin 2) k
  | Sum.inl i, Sum.inl j => Q i j
  | Sum.inl i, Sum.inr m => MvPolynomial.X 0 ^ lam m i
  | Sum.inr m, Sum.inl i => MvPolynomial.X 1 ^ lam m i
  | Sum.inr _, Sum.inr _ => 0

/-- The parameters on all strands restrict to the relations of Stendhal diagrams. -/
theorem isRedStrandDatum_redDatum (lam : Fin l → I → ℕ) :
    StendhalAlgebra.IsRedStrandDatum Q lam (redDatum Q lam) where
  black _ _ _ := rfl
  blackRed i m r := by
    classical
    rw [redDatum, MvPolynomial.coeff_X_pow]
    refine if_congr ?_ rfl rfl
    rw [(Finsupp.single_injective _).eq_iff, eq_comm]
  redBlack i m r := by
    classical
    rw [redDatum, MvPolynomial.coeff_X_pow]
    refine if_congr ?_ rfl rfl
    rw [(Finsupp.single_injective _).eq_iff, eq_comm]
  red _ _ _ := MvPolynomial.coeff_zero _

variable (lam : Fin l → I → ℕ) (ν : Multiset I)

/-- The blocks of `T^λ` are finitely generated modules over the ground ring when the parameters
have unit edges. -/
theorem finite_of_hasUnitEdge (hQ : HasUnitEdge Q) :
    Module.Finite k (TensorProductAlgebra Q lam ν) := by
  classical
  let f : KLRAlgebra (redDatum Q lam) (allLabels l ν) →ₐ[k] TensorProductAlgebra Q lam ν :=
    ofRedStrands (isRedStrandDatum_redDatum lam)
  have hsurj : Function.Surjective f.toLinearMap := by
    rw [← LinearMap.range_eq_top, eq_top_iff,
      ← iSup_grading Q lam (fun _ _ => (2 : ℤ)) 1]
    refine iSup_le fun n => ?_
    rw [← map_grading_ofRedStrands (isRedStrandDatum_redDatum lam) (c := fun _ _ => (2 : ℤ))
      (fun _ => rfl) n]
    exact LinearMap.map_le_range
  have hdot : ∀ p i, IsNilpotent (f (KLRAlgebra.dot (redDatum Q lam) p i)) := by
    intro p i
    have hf : f (KLRAlgebra.dot (redDatum Q lam) p i) =
        mk Q lam (StendhalAlgebra.imageDot Q lam p i) :=
      congrArg (mk Q lam) (StendhalAlgebra.ofRedStrands_mk_ι (isRedStrandDatum_redDatum lam)
        (Sum.inr (Sum.inl (p, i))))
    rw [hf]
    by_cases hi' : ∃ s : StendhalTriple lam ν, s.withRedStrands = i
    · obtain ⟨s, rfl⟩ := hi'
      obtain ⟨x | m, rfl⟩ := s.strandPos.surjective p
      · rw [StendhalAlgebra.imageDot_black]
        exact isNilpotent_mk_dot lam hQ x s
      · rw [StendhalAlgebra.imageDot_red Q lam (s.withRedStrands_strandPos (Sum.inr m)), map_zero]
        exact IsNilpotent.zero
    · rw [StendhalAlgebra.imageDot_eq_zero Q lam p hi', map_zero]
      exact IsNilpotent.zero
  have hD : ∀ p, IsNilpotent (f (KLRAlgebra.dotSum (redDatum Q lam) p)) := by
    intro p
    rw [KLRAlgebra.dotSum, map_sum]
    refine Commute.isNilpotent_sum (fun i _ => hdot p i) fun i j _ _ => ?_
    by_cases hij : i = j
    · rw [hij]
    · have hz : ∀ a b : Seq (allLabels l ν), a ≠ b →
          KLRAlgebra.dot (redDatum Q lam) p a * KLRAlgebra.dot (redDatum Q lam) p b = 0 :=
        fun a b hab => by
          rw [← KLRAlgebra.idem_mul_dot _ p b, ← mul_assoc,
            KLRAlgebra.dot_mul_idem_of_ne _ p hab, zero_mul]
      rw [Commute, SemiconjBy, ← map_mul, ← map_mul, hz i j hij, hz j i (Ne.symm hij)]
  choose Nf hNf using hD
  set N := (univ.sup Nf) + 1 with hNdef
  set card' := Multiset.card (allLabels l ν) with hcard
  set G : Set (KLRAlgebra (redDatum Q lam) (allLabels l ν)) :=
    {x | ∃ w ∈ KLRAlgebra.crossWords (redDatum Q lam) (allLabels l ν) card',
      ∃ (t : List (Fin card')) (i : Seq (allLabels l ν)), t.length ≤ card' * N ∧
        x = w * ((t.map (KLRAlgebra.dotSum (redDatum Q lam))).prod *
          KLRAlgebra.idem (redDatum Q lam) i)} with hG
  have hGfin : G.Finite := by
    refine Set.Finite.subset (((KLRAlgebra.finite_crossWords (redDatum Q lam) card').prod
      ((List.finite_length_le (Fin card') (card' * N)).prod
        (Set.finite_univ (α := Seq (allLabels l ν))))).image fun x =>
      x.1 * ((x.2.1.map (KLRAlgebra.dotSum (redDatum Q lam))).prod *
        KLRAlgebra.idem (redDatum Q lam) x.2.2)) ?_
    rintro x ⟨w, hw, t, i, ht, rfl⟩
    exact ⟨(w, t, i), ⟨hw, ht, Set.mem_univ _⟩, rfl⟩
  refine ⟨⟨(hGfin.image f).toFinset, ?_⟩⟩
  rw [Set.Finite.coe_toFinset, eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := hsurj y
  have hx : x ∈ Submodule.span k _ :=
    (KLRAlgebra.span_crossWords_mul_dotWord (redDatum Q lam)).symm ▸ Submodule.mem_top
  refine (Submodule.map_span_le f.toLinearMap _ _).2 ?_ ⟨x, hx, rfl⟩
  rintro _ ⟨w, hw, t, i, rfl⟩
  by_cases ht : t.length ≤ card' * N
  · exact Submodule.subset_span ⟨_, ⟨w, hw, t, i, ht, rfl⟩, rfl⟩
  · obtain ⟨p, hp⟩ : ∃ p, N ≤ t.count p := by
      by_contra hcon
      push Not at hcon
      refine ht ?_
      rw [← List.sum_toFinset_count_eq_length t]
      exact (Finset.sum_le_card_nsmul _ _ N fun p _ => (hcon p).le).trans (by
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_right N ((Finset.card_le_univ _).trans (Fintype.card_fin _).le))
    have hpow : ∀ q, f (KLRAlgebra.dotSum (redDatum Q lam) q) ^ N = 0 := fun q =>
      pow_eq_zero_of_le (le_trans (Finset.le_sup (mem_univ q)) (Nat.le_succ _)) (hNf q)
    have h0 : f ((t.map (KLRAlgebra.dotSum (redDatum Q lam))).prod) = 0 := by
      rw [map_list_prod, List.map_map]
      exact prod_map_eq_zero _ (fun a b => by
        rw [Commute, SemiconjBy, ← map_mul, ← map_mul,
          KLRAlgebra.dotSum_comm]) hpow t hp
    rw [AlgHom.toLinearMap_apply, map_mul, map_mul, h0, zero_mul, mul_zero]
    exact Submodule.zero_mem _

end Finite

section Parameters

variable {I : Type u} {k : Type v} [CommRing k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k}

/-- Parameter polynomials of a Cartan datum have unit edges. -/
theorem hasUnitEdge_of_isParameterPolynomials (hQ : IsParameterPolynomials C Q) :
    HasUnitEdge Q := by
  intro i j hij
  refine ⟨(hQ.isUnit_coeff j i (Ne.symm hij)).unit, (-C.cartan j i).toNat, fun n => ?_⟩
  have h1 : (Q i j).coeff (Finsupp.single 1 n) = (Q j i).coeff (Finsupp.single 0 n) := by
    rw [hQ.symm j i, ← MvPolynomial.coeff_rename_mapDomain (Equiv.swap (0 : Fin 2) 1)
      (Equiv.injective _) (Q j i) (Finsupp.single 0 n), Finsupp.mapDomain_single,
      Equiv.swap_apply_left]
  rw [h1]
  split_ifs with h
  · rw [h, IsUnit.unit_spec]
  · by_contra hne
    have := hQ.isWeightedHomogeneous j i (Ne.symm hij) hne
    simp [Finsupp.weight_apply, Finsupp.sum_single_index] at this
    have hd : (0 : ℤ) < C.d j := by exact_mod_cast C.d_pos j
    have h2 : (n : ℤ) = -C.cartan j i :=
      mul_left_cancel₀ (mul_ne_zero two_ne_zero hd.ne') (by
        linarith [this, mul_comm (n : ℤ) (2 * (C.d j : ℤ))])
    exact h (by rw [← h2, Int.toNat_natCast])

/-- For parameter polynomials every block of `T^λ` is a finitely generated module. -/
theorem finite_of_parameters (hQ : IsParameterPolynomials C Q) {l : ℕ} (lam : Fin l → I → ℕ)
    (ν : Multiset I) : Module.Finite k (TensorProductAlgebra Q lam ν) :=
  finite_of_hasUnitEdge lam ν (hasUnitEdge_of_isParameterPolynomials hQ)

end Parameters

end TensorProductAlgebra

end KLR
