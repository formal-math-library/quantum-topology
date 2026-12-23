import Canon.Lemmas.KLR.TensorProductAlgebra
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.RingTheory.TwoSidedIdeal.Basic

/-!
# One black strand and any number of red strands

For red strands with weights `λ_1, …, λ_ℓ` and one black strand with label `i`, a Stendhal
triple is given by the number `p` of red strands on the left of the black strand, and the
triple is violated exactly for `p = 0`. Write `Λ_p = λ_1^i + ⋯ + λ_p^i`. The part
`e(q) T^λ e(p)` of Webster's tensor product algebra is free with basis `y^a π_{qp}`,
`a < min(Λ_p, Λ_q)`, where `π_{qp}` is the diagram in which the black strand moves from the
`p`-th to the `q`-th position and `y` is the dot; the element `y^a π_{qp}` is homogeneous of
degree `2 d_i a + d_i |Λ_q - Λ_p|`.

* `KLR.StendhalTriple.onePos lam i p`: the triple with `p` red strands on the left of the black
  strand; `KLR.StendhalTriple.eq_onePos`: every triple is one of these.
* `KLR.TensorProductAlgebra.lamSum lam i p`: the number `Λ_p`.
* `KLR.TensorProductAlgebra.oneBasis Q lam i p q`: the family `a ↦ y^a π_{qp}` in `T^λ`.
* `KLR.TensorProductAlgebra.linearIndependent_oneBasis`,
  `KLR.TensorProductAlgebra.idem_mul_mul_idem_eq_iff`,
  `KLR.TensorProductAlgebra.oneBasis_mem_grading`: it is a basis of `e(q) T^λ e(p)` of
  homogeneous elements.
* `KLR.TensorProductAlgebra.free_and_finrank_oneBlack`: so `T^λ` is free of rank
  `∑_{p, q ≤ ℓ} min(Λ_p, Λ_q)`.
-/

universe u v

open Polynomial

namespace KLR

open KLRAlgebra (Seq)

variable {I : Type u}

namespace StendhalTriple

section OneBlack

variable {l : ℕ} (lam : Fin l → I → ℕ) (i : I)

/-- The triple with one black strand with label `i` that has the first `p` red strands on its
left and the others on its right (all of them for `p ≥ l`). -/
def onePos (p : ℕ) : StendhalTriple lam ({i} : Multiset I) :=
  ⟨⟨fun _ => i, rfl⟩, ⟨fun m => if (m : ℕ) < p then 0 else 1, fun m m' h => by
    beta_reduce
    by_cases h' : (m' : ℕ) < p
    · rw [if_pos h', if_pos (lt_of_le_of_lt (Fin.le_def.1 h) h')]
    · rw [if_neg h']
      exact Fin.le_def.2 (Nat.le_of_lt_succ (Fin.isLt _))⟩⟩

variable {lam i}

/-- The red strand `m` of `onePos lam i p` has no black strand on its left exactly when `m < p`. -/
theorem onePos_kappa (p : ℕ) (m : Fin l) :
    ((onePos lam i p).kappa m : ℕ) = if (m : ℕ) < p then 0 else 1 := by
  show ((if (m : ℕ) < p then 0 else 1 : Fin (Multiset.card ({i} : Multiset I) + 1)) : ℕ) = _
  split_ifs <;> rfl

/-- With one black strand, a red strand has at most one black strand on its left. -/
theorem kappa_le_one (s : StendhalTriple lam ({i} : Multiset I)) (m : Fin l) :
    (s.kappa m : ℕ) ≤ 1 :=
  Nat.le_of_lt_succ (s.kappa m).isLt

/-- The number of red strands on the left of the black strand. -/
def pos (s : StendhalTriple lam ({i} : Multiset I)) : ℕ :=
  (Finset.univ.filter fun m : Fin l => (s.kappa m : ℕ) = 0).card

/-- The red strands on the left of the black strand are the first `s.pos` ones. -/
theorem kappa_eq_zero_iff (s : StendhalTriple lam ({i} : Multiset I)) (m : Fin l) :
    (s.kappa m : ℕ) = 0 ↔ (m : ℕ) < s.pos := by
  constructor
  · intro h
    have h1 : Finset.Iic m ⊆ Finset.univ.filter fun m : Fin l => (s.kappa m : ℕ) = 0 := by
      intro m' hm'
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h2 := Fin.le_def.1 (s.kappa.monotone (Finset.mem_Iic.1 hm'))
      omega
    have h3 := Finset.card_le_card h1
    rw [Fin.card_Iic] at h3
    exact h3
  · intro h
    by_contra h0
    have h1 : (Finset.univ.filter fun m : Fin l => (s.kappa m : ℕ) = 0) ⊆ Finset.Iio m := by
      intro m' hm'
      rw [Finset.mem_filter] at hm'
      rw [Finset.mem_Iio]
      by_contra h2
      have h3 := Fin.le_def.1 (s.kappa.monotone (not_lt.1 h2))
      omega
    have h3 := Finset.card_le_card h1
    rw [Fin.card_Iio] at h3
    exact absurd h (not_lt.2 h3)

/-- The number of red strands on the left of the black strand is at most `l`. -/
theorem pos_le (s : StendhalTriple lam ({i} : Multiset I)) : s.pos ≤ l := by
  have h := Finset.card_le_univ (Finset.univ.filter fun m : Fin l => (s.kappa m : ℕ) = 0)
  rwa [Fintype.card_fin] at h

/-- Every triple with one black strand is determined by the number of red strands on the left
of the black strand. -/
theorem eq_onePos (s : StendhalTriple lam ({i} : Multiset I)) : s = onePos lam i s.pos := by
  have := Seq.subsingleton_of_forall_eq (KLRAlgebra.forall_eq_singleton i)
  refine ext (Subsingleton.elim _ _) (OrderHom.ext _ _ (funext fun m => Fin.ext ?_))
  rw [onePos_kappa]
  have h1 := s.kappa_eq_zero_iff m
  have h2 := s.kappa_le_one m
  split_ifs with h
  · exact h1.2 h
  · have h3 : (s.kappa m : ℕ) ≠ 0 := fun h0 => h (h1.1 h0)
    omega

/-- The triple `onePos lam i p` has `p` red strands on the left of its black strand, for
`p ≤ l`. -/
theorem pos_onePos {p : ℕ} (hp : p ≤ l) : (onePos lam i p).pos = p := by
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have h1 := ((onePos lam i p).kappa_eq_zero_iff ⟨(onePos lam i p).pos, by omega⟩).1 (by
      rw [onePos_kappa, if_pos h])
    exact lt_irrefl _ h1
  · have h1 := ((onePos lam i p).kappa_eq_zero_iff ⟨p, lt_of_lt_of_le h (pos_le _)⟩).2 h
    rw [onePos_kappa, if_neg (lt_irrefl _)] at h1
    exact one_ne_zero h1

/-- The triples `onePos lam i p` with `p ≤ l` are pairwise different. -/
theorem onePos_injective {p q : ℕ} (hp : p ≤ l) (hq : q ≤ l)
    (h : onePos lam i p = onePos lam i q) : p = q := by
  rw [← pos_onePos (lam := lam) (i := i) hp, h, pos_onePos hq]

/-- The triple is violated exactly when no red strand is on the left of the black strand. -/
theorem onePos_isViolated_iff {p : ℕ} (hp : p ≤ l) : (onePos lam i p).IsViolated ↔ p = 0 := by
  constructor
  · rintro ⟨a, ha⟩
    by_contra h0
    have h1 := ha ⟨0, by omega⟩
    rw [onePos_kappa, if_pos (Nat.pos_of_ne_zero h0)] at h1
    exact absurd h1 (Nat.not_lt_zero _)
  · rintro rfl
    refine ⟨⟨0, by simp⟩, fun m => ?_⟩
    rw [onePos_kappa, if_neg (Nat.not_lt_zero _)]
    exact Nat.zero_lt_one

/-- The black strand crosses the red strand on its left. -/
theorem onePos_step {p : ℕ} (hp : p < l) :
    (onePos lam i (p + 1)).Step ⟨p, hp⟩ (onePos lam i p) := by
  refine ⟨rfl, ?_, fun m' hm' => Fin.ext ?_⟩
  · rw [onePos_kappa, onePos_kappa, if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _)]
  · have h : (m' : ℕ) ≠ p := fun h => hm' (Fin.ext h)
    rw [onePos_kappa, onePos_kappa]
    by_cases h1 : (m' : ℕ) < p
    · rw [if_pos h1, if_pos (Nat.lt_succ_of_lt h1)]
    · rw [if_neg h1, if_neg (by omega)]

/-- In a step across the `m`-th red strand the black strand moves from position `m + 1` to
position `m`. -/
theorem Step.pos_eq {s t : StendhalTriple lam ({i} : Multiset I)} {m : Fin l}
    (h : s.Step m t) : s.pos = m + 1 ∧ t.pos = m := by
  have h1 := h.kappa_eq
  have h2 := t.kappa_le_one m
  have hs : (m : ℕ) < s.pos := (s.kappa_eq_zero_iff m).1 (by omega)
  have ht : ¬ (m : ℕ) < t.pos := fun h3 => by
    have := (t.kappa_eq_zero_iff m).2 h3
    omega
  constructor
  · by_contra h3
    have h4 : (m : ℕ) + 1 < s.pos := by omega
    have h5 : (m : ℕ) + 1 < l := lt_of_lt_of_le h4 s.pos_le
    have h6 := (s.kappa_eq_zero_iff ⟨m + 1, h5⟩).2 h4
    rw [← h.kappa_eq_of_ne (m' := ⟨m + 1, h5⟩) (fun h7 => by
      have := congrArg Fin.val h7
      simp at this)] at h6
    have h7 := (t.kappa_eq_zero_iff ⟨m + 1, h5⟩).1 h6
    exact ht (by simp only at h7; omega)
  · by_contra h3
    have h4 : t.pos < (m : ℕ) := by omega
    have h5 : t.pos < l := lt_trans h4 m.isLt
    have h6 := (s.kappa_eq_zero_iff ⟨t.pos, h5⟩).2 (by simp only; omega)
    rw [← h.kappa_eq_of_ne (m' := ⟨t.pos, h5⟩) (fun h7 => by
      have := congrArg Fin.val h7
      simp only at this
      omega)] at h6
    have h7 := (t.kappa_eq_zero_iff ⟨t.pos, h5⟩).1 h6
    exact lt_irrefl _ h7

/-- A triple with one black strand is violated exactly when no red strand is on the left of
the black strand. -/
theorem isViolated_iff_pos (s : StendhalTriple lam ({i} : Multiset I)) :
    s.IsViolated ↔ s.pos = 0 := by
  have h := onePos_isViolated_iff (lam := lam) (i := i) s.pos_le
  rwa [← s.eq_onePos] at h

end OneBlack

end StendhalTriple

namespace TensorProductAlgebra

section LamSum

variable {l : ℕ} (lam : Fin l → I → ℕ) (i : I)

/-- `Λ_p = λ_1^i + ⋯ + λ_p^i`: the sum of the values at `i` of the first `p` weights (of all of
them for `p ≥ l`). -/
def lamSum (p : ℕ) : ℕ :=
  ∑ m : Fin l, if (m : ℕ) < p then lam m i else 0

/-- The empty sum: `Λ_0 = 0`. -/
theorem lamSum_zero : lamSum lam i 0 = 0 :=
  Finset.sum_eq_zero fun _ _ => if_neg (Nat.not_lt_zero _)

/-- `Λ_{p + 1} = Λ_p + λ_{p + 1}^i`. -/
theorem lamSum_succ {p : ℕ} (hp : p < l) :
    lamSum lam i (p + 1) = lamSum lam i p + lam ⟨p, hp⟩ i := by
  have h : ∀ m : Fin l, (if (m : ℕ) < p + 1 then lam m i else 0) =
      (if (m : ℕ) < p then lam m i else 0) + if m = ⟨p, hp⟩ then lam m i else 0 := by
    intro m
    by_cases h1 : (m : ℕ) < p
    · rw [if_pos h1, if_pos (Nat.lt_succ_of_lt h1),
        if_neg (fun h2 => by rw [h2] at h1; exact lt_irrefl _ h1), add_zero]
    · by_cases h2 : m = ⟨p, hp⟩
      · rw [if_neg h1, if_pos h2, if_pos (by rw [h2]; exact Nat.lt_succ_self p), zero_add]
      · rw [if_neg h1, if_neg h2, if_neg (fun h3 => h2 (Fin.ext (by simp only; omega)))]
  unfold lamSum
  rw [Finset.sum_congr rfl fun m _ => h m, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _)]

/-- The numbers `Λ_p` increase with `p`. -/
theorem lamSum_mono {p q : ℕ} (h : p ≤ q) : lamSum lam i p ≤ lamSum lam i q :=
  Finset.sum_le_sum fun m _ => by
    by_cases h1 : (m : ℕ) < p
    · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 h)]
    · rw [if_neg h1]
      exact Nat.zero_le _

/-- `Λ_p`, for the position `p` of the black strand of a triple, is the sum of the `λ_m^i`
over the red strands `m` on the left of the black strand. -/
theorem lamSum_pos (s : StendhalTriple lam ({i} : Multiset I)) :
    lamSum lam i s.pos = ∑ m : Fin l, if (s.kappa m : ℕ) = 0 then lam m i else 0 :=
  Finset.sum_congr rfl fun m _ => if_congr (s.kappa_eq_zero_iff m).symm rfl rfl

end LamSum

end TensorProductAlgebra

/-! ### Two-sided ideals and quotients by relations -/

/-- The elements of a ring whose images under a ring homomorphism lie in an additive subgroup
that is stable under multiplication by the images on both sides: a two-sided ideal. -/
def comapIdeal {R B : Type*} [Ring R] [Ring B] (f : R →+* B) (N : AddSubgroup B)
    (hl : ∀ x, ∀ b ∈ N, f x * b ∈ N) (hr : ∀ x, ∀ b ∈ N, b * f x ∈ N) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {x | f x ∈ N}
    (by
      show f 0 ∈ N
      rw [map_zero]
      exact N.zero_mem)
    (fun {x y} hx hy => by
      show f (x + y) ∈ N
      rw [map_add]
      exact N.add_mem hx hy)
    (fun {x} hx => by
      show f (-x) ∈ N
      rw [map_neg]
      exact N.neg_mem hx)
    (fun {x y} hy => by
      show f (x * y) ∈ N
      rw [map_mul]
      exact hl x _ hy)
    (fun {x y} hx => by
      show f (x * y) ∈ N
      rw [map_mul]
      exact hr y _ hx)

/-- An element lies in `comapIdeal f N` exactly when its image under `f` lies in `N`. -/
theorem mem_comapIdeal {R B : Type*} [Ring R] [Ring B] (f : R →+* B) (N : AddSubgroup B)
    (hl : ∀ x, ∀ b ∈ N, f x * b ∈ N) (hr : ∀ x, ∀ b ∈ N, b * f x ∈ N) (x : R) :
    x ∈ comapIdeal f N hl hr ↔ f x ∈ N :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

/-- An element whose class in the quotient of a ring by relations vanishes lies in every
two-sided ideal that contains the differences of the related pairs. -/
theorem mem_of_mkRingHom_eq_zero {R : Type*} [Ring R] {r : R → R → Prop} (J : TwoSidedIdeal R)
    (hJ : ∀ ⦃a b⦄, r a b → a - b ∈ J) {x : R} (hx : RingQuot.mkRingHom r x = 0) : x ∈ J := by
  let f : RingQuot r →+* J.ringCon.Quotient :=
    RingQuot.lift ⟨J.ringCon.mk', fun a b h =>
      (RingCon.eq _).2 ((TwoSidedIdeal.rel_iff J a b).2 (hJ h))⟩
  have h1 : f (RingQuot.mkRingHom r x) = J.ringCon.mk' x := RingQuot.lift_mkRingHom_apply _ _ x
  rw [hx, map_zero] at h1
  have h2 : J.ringCon x 0 := (RingCon.eq _).1 (h1.symm.trans (map_zero (J.ringCon.mk')).symm)
  exact (TwoSidedIdeal.mem_iff J x).2 h2

section Corners

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {κ : ι → Type*} [∀ j, Fintype (κ j)]

/-- Families of linearly independent elements in different corners `e j * A * e' j` of an
algebra, each killed by the multiplications that cut out the other corners, are linearly
independent together. -/
theorem linearIndependent_sigma_of_corners (e e' : ι → A) (b : ∀ j, κ j → A)
    (h : ∀ j j' (a : κ j), e j' * b j a * e' j' = if j = j' then b j a else 0)
    (hli : ∀ j, LinearIndependent k (b j)) :
    LinearIndependent k fun x : Σ j, κ j => b x.1 x.2 := by
  refine Fintype.linearIndependent_iff.2 fun g hg x₀ => ?_
  obtain ⟨j₀, a₀⟩ := x₀
  have h1 : e j₀ * (∑ x : Σ j, κ j, g x • b x.1 x.2) * e' j₀ = 0 := by
    rw [hg, mul_zero, zero_mul]
  rw [Finset.mul_sum, Finset.sum_mul, Fintype.sum_sigma, Finset.sum_eq_single j₀] at h1
  · have h2 : ∑ a, g ⟨j₀, a⟩ • b j₀ a = 0 := by
      rw [← h1]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, h, if_pos rfl]
    exact Fintype.linearIndependent_iff.1 (hli j₀) (fun a => g ⟨j₀, a⟩) h2 a₀
  · intro j _ hj
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, h, if_neg hj, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [DecidableEq ι] in
/-- If two families of elements of an algebra add up to `1` each, and the families `b j` span
the corners that they cut out, then all the `b j` together span the algebra. -/
theorem span_range_sigma_eq_top_of_corners {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {κ : ι₁ × ι₂ → Type*} (f : ι₂ → A) (f' : ι₁ → A) (hf : ∑ j, f j = 1) (hf' : ∑ j, f' j = 1)
    (b : ∀ j, κ j → A)
    (hb : ∀ j x, f j.2 * x * f' j.1 ∈ Submodule.span k (Set.range (b j))) :
    Submodule.span k (Set.range fun x : Σ j, κ j => b x.1 x.2) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have h1 : x = ∑ q, ∑ p, f q * x * f' p := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hf, hf', one_mul, mul_one]
  rw [h1]
  refine Submodule.sum_mem _ fun q _ => Submodule.sum_mem _ fun p _ => ?_
  refine Submodule.span_mono ?_ (hb (p, q) x)
  rintro _ ⟨a, rfl⟩
  exact ⟨⟨(p, q), a⟩, rfl⟩

omit [DecidableEq ι] in
/-- An algebra with a family that is linearly independent and spans it is free, of rank the
number of members of the family. -/
theorem free_and_finrank_of_sigma [Nontrivial k] (b : ∀ j, κ j → A)
    (hli : LinearIndependent k fun x : Σ j, κ j => b x.1 x.2)
    (hsp : Submodule.span k (Set.range fun x : Σ j, κ j => b x.1 x.2) = ⊤) :
    Module.Free k A ∧ Module.finrank k A = ∑ j, Fintype.card (κ j) := by
  have B := Module.Basis.mk hli hsp.ge
  exact ⟨Module.Free.of_basis B, by rw [Module.finrank_eq_card_basis B, Fintype.card_sigma]⟩

end Corners

namespace TensorProductAlgebra

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) {ν : Multiset I}

/-- An element of `T̃^λ` whose class in `T^λ` vanishes lies in every two-sided ideal that
contains the idempotents of the violated triples. -/
theorem mem_of_mk_eq_zero (J : TwoSidedIdeal (StendhalAlgebra Q lam ν))
    (hJ : ∀ s : StendhalTriple lam ν, s.IsViolated → StendhalAlgebra.idem Q lam s ∈ J)
    {x : StendhalAlgebra Q lam ν} (hx : mk Q lam x = 0) : x ∈ J := by
  refine mem_of_mkRingHom_eq_zero (r := Rel Q lam ν) J ?_ ?_
  · rintro _ _ ⟨s, hs, rfl, rfl⟩
    rw [sub_zero]
    exact hJ s hs
  · have h := DFunLike.congr_fun (RingQuot.mkAlgHom_coe k (Rel Q lam ν)) x
    exact h.symm.trans hx

end TensorProductAlgebra

namespace StendhalAlgebra

section OneBlack

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) (i : I)

open StendhalTriple (onePos onePos_step)

/-- There is only one black strand. -/
theorem strand_eq (a b : Fin (Multiset.card ({i} : Multiset I))) : a = b :=
  Fin.ext (by
    have h1 := a.2
    have h2 := b.2
    simp only [Multiset.card_singleton] at h1 h2
    omega)

/-- The idempotent of the triple with `p` red strands on the left of the black strand. -/
noncomputable def idemAt (p : ℕ) : StendhalAlgebra Q lam ({i} : Multiset I) :=
  idem Q lam (onePos lam i p)

/-- The dot on the black strand, with `p` red strands on its left. -/
noncomputable def dotAt (p : ℕ) : StendhalAlgebra Q lam ({i} : Multiset I) :=
  dot Q lam ⟨0, by simp⟩ (onePos lam i p)

/-- The black strand crosses the red strand on its left: from `p + 1` red strands on its left
to `p` of them. It is zero for `p ≥ l`. -/
noncomputable def upAt (p : ℕ) : StendhalAlgebra Q lam ({i} : Multiset I) :=
  if h : p < l then up Q lam (onePos_step (lam := lam) (i := i) h) else 0

/-- The black strand crosses the red strand on its right: from `p` red strands on its left to
`p + 1` of them. It is zero for `p ≥ l`. -/
noncomputable def downAt (p : ℕ) : StendhalAlgebra Q lam ({i} : Multiset I) :=
  if h : p < l then down Q lam (onePos_step (lam := lam) (i := i) h) else 0

/-- The element `idemAt Q lam i p` is an idempotent. -/
theorem idemAt_mul_idemAt (p : ℕ) : idemAt Q lam i p * idemAt Q lam i p = idemAt Q lam i p :=
  idem_mul_idem Q lam _

/-- The idempotents of different positions of the black strand are orthogonal. -/
theorem idemAt_mul_idemAt_of_ne {p q : ℕ} (hp : p ≤ l) (hq : q ≤ l) (h : p ≠ q) :
    idemAt Q lam i p * idemAt Q lam i q = 0 :=
  idem_mul_idem_of_ne Q lam fun h' => h (StendhalTriple.onePos_injective hp hq h')

/-- The dot at the position `p` starts at the position `p`. -/
theorem idemAt_mul_dotAt (p : ℕ) : idemAt Q lam i p * dotAt Q lam i p = dotAt Q lam i p :=
  idem_mul_dot Q lam _ _

/-- The dot at the position `p` ends at the position `p`. -/
theorem dotAt_mul_idemAt (p : ℕ) : dotAt Q lam i p * idemAt Q lam i p = dotAt Q lam i p :=
  dot_mul_idem Q lam _ _

/-- The idempotent of a position commutes with the powers of the dot at that position. -/
theorem idemAt_mul_dotAt_pow (p a : ℕ) :
    idemAt Q lam i p * dotAt Q lam i p ^ a = dotAt Q lam i p ^ a * idemAt Q lam i p :=
  Commute.pow_right (show Commute (idemAt Q lam i p) (dotAt Q lam i p) from
    (idemAt_mul_dotAt Q lam i p).trans (dotAt_mul_idemAt Q lam i p).symm) a

/-- The crossing `upAt Q lam i p` ends at the position `p`. -/
theorem idemAt_mul_upAt (p : ℕ) : idemAt Q lam i p * upAt Q lam i p = upAt Q lam i p := by
  unfold upAt
  split_ifs with h
  · exact idem_mul_up Q lam _
  · exact mul_zero _

/-- The crossing `upAt Q lam i p` starts at the position `p + 1`. -/
theorem upAt_mul_idemAt (p : ℕ) : upAt Q lam i p * idemAt Q lam i (p + 1) = upAt Q lam i p := by
  unfold upAt
  split_ifs with h
  · exact up_mul_idem Q lam _
  · exact zero_mul _

/-- The crossing `downAt Q lam i p` ends at the position `p + 1`. -/
theorem idemAt_mul_downAt (p : ℕ) :
    idemAt Q lam i (p + 1) * downAt Q lam i p = downAt Q lam i p := by
  unfold downAt
  split_ifs with h
  · exact idem_mul_down Q lam _
  · exact mul_zero _

/-- The crossing `downAt Q lam i p` starts at the position `p`. -/
theorem downAt_mul_idemAt (p : ℕ) : downAt Q lam i p * idemAt Q lam i p = downAt Q lam i p := by
  unfold downAt
  split_ifs with h
  · exact down_mul_idem Q lam _
  · exact zero_mul _

/-- A dot passes through the crossing of the black strand with a red strand, towards the
left. -/
theorem upAt_mul_dotAt (p : ℕ) :
    upAt Q lam i p * dotAt Q lam i (p + 1) = dotAt Q lam i p * upAt Q lam i p := by
  unfold upAt
  split_ifs with h
  · exact up_mul_dot Q lam _ _
  · rw [zero_mul, mul_zero]

/-- A dot passes through the crossing of the black strand with a red strand, towards the
right. -/
theorem downAt_mul_dotAt (p : ℕ) :
    downAt Q lam i p * dotAt Q lam i p = dotAt Q lam i (p + 1) * downAt Q lam i p := by
  unfold downAt
  split_ifs with h
  · exact down_mul_dot Q lam _ _
  · rw [zero_mul, mul_zero]

/-- The black strand that crosses the red strand `λ_{p + 1}` to the left and comes back is
the straight strand with `λ_{p + 1}^i` dots. -/
theorem downAt_mul_upAt {p : ℕ} (hp : p < l) :
    downAt Q lam i p * upAt Q lam i p =
      dotAt Q lam i (p + 1) ^ lam ⟨p, hp⟩ i * idemAt Q lam i (p + 1) := by
  rw [downAt, upAt, dif_pos hp, dif_pos hp]
  have h := down_mul_up Q lam (onePos_step (lam := lam) (i := i) hp)
  rw [strand_eq i (onePos_step (lam := lam) (i := i) hp).strand ⟨0, by simp⟩] at h
  exact h

/-- The black strand that crosses the red strand `λ_{p + 1}` to the right and comes back is
the straight strand with `λ_{p + 1}^i` dots. -/
theorem upAt_mul_downAt {p : ℕ} (hp : p < l) :
    upAt Q lam i p * downAt Q lam i p = dotAt Q lam i p ^ lam ⟨p, hp⟩ i * idemAt Q lam i p := by
  rw [downAt, upAt, dif_pos hp, dif_pos hp]
  have h := up_mul_down Q lam (onePos_step (lam := lam) (i := i) hp)
  rw [strand_eq i (onePos_step (lam := lam) (i := i) hp).strand ⟨0, by simp⟩] at h
  exact h

/-- Dots pass through the crossing `downAt Q lam i p`. -/
theorem dotAt_pow_mul_downAt (p a : ℕ) :
    dotAt Q lam i (p + 1) ^ a * downAt Q lam i p = downAt Q lam i p * dotAt Q lam i p ^ a := by
  induction a with
  | zero => rw [pow_zero, pow_zero, one_mul, mul_one]
  | succ a ih =>
    rw [pow_succ, mul_assoc, ← downAt_mul_dotAt, ← mul_assoc, ih, mul_assoc, ← pow_succ]

/-- Dots pass through the crossing `upAt Q lam i p`. -/
theorem dotAt_pow_mul_upAt (p a : ℕ) :
    dotAt Q lam i p ^ a * upAt Q lam i p = upAt Q lam i p * dotAt Q lam i (p + 1) ^ a := by
  induction a with
  | zero => rw [pow_zero, pow_zero, one_mul, mul_one]
  | succ a ih => rw [pow_succ, mul_assoc, ← upAt_mul_dotAt, ← mul_assoc, ih, mul_assoc, ← pow_succ]

/-- The black strand moves to the right across `j` red strands, starting with `p` red strands
on its left. -/
noncomputable def pathRight (p : ℕ) : ℕ → StendhalAlgebra Q lam ({i} : Multiset I)
  | 0 => idemAt Q lam i p
  | j + 1 => downAt Q lam i (p + j) * pathRight p j

/-- The black strand moves to the left across `j` red strands, ending with `q` red strands on
its left. -/
noncomputable def pathLeft : ℕ → ℕ → StendhalAlgebra Q lam ({i} : Multiset I)
  | q, 0 => idemAt Q lam i q
  | q, j + 1 => upAt Q lam i q * pathLeft (q + 1) j

/-- The diagram `π_{qp}` in which the black strand moves from the position with `p` red strands
on its left, at the bottom, to the position with `q` red strands on its left, at the top, and
crosses each red strand at most once. -/
noncomputable def path (p q : ℕ) : StendhalAlgebra Q lam ({i} : Multiset I) :=
  if p ≤ q then pathRight Q lam i p (q - p) else pathLeft Q lam i q (p - q)

/-- The diagram `pathRight Q lam i p j` ends at the position `p + j`. -/
theorem idemAt_mul_pathRight (p j : ℕ) :
    idemAt Q lam i (p + j) * pathRight Q lam i p j = pathRight Q lam i p j := by
  cases j with
  | zero => exact idemAt_mul_idemAt Q lam i p
  | succ j =>
    show idemAt Q lam i (p + j + 1) * (downAt Q lam i (p + j) * pathRight Q lam i p j) = _
    rw [← mul_assoc, idemAt_mul_downAt]
    rfl

/-- The diagram `pathRight Q lam i p j` starts at the position `p`. -/
theorem pathRight_mul_idemAt (p j : ℕ) :
    pathRight Q lam i p j * idemAt Q lam i p = pathRight Q lam i p j := by
  induction j with
  | zero => exact idemAt_mul_idemAt Q lam i p
  | succ j ih =>
    show downAt Q lam i (p + j) * pathRight Q lam i p j * idemAt Q lam i p = _
    rw [mul_assoc, ih]
    rfl

/-- The diagram `pathLeft Q lam i q j` ends at the position `q`. -/
theorem idemAt_mul_pathLeft (q j : ℕ) :
    idemAt Q lam i q * pathLeft Q lam i q j = pathLeft Q lam i q j := by
  cases j with
  | zero => exact idemAt_mul_idemAt Q lam i q
  | succ j =>
    show idemAt Q lam i q * (upAt Q lam i q * pathLeft Q lam i (q + 1) j) = _
    rw [← mul_assoc, idemAt_mul_upAt]
    rfl

/-- The diagram `pathLeft Q lam i q j` starts at the position `q + j`. -/
theorem pathLeft_mul_idemAt (q j : ℕ) :
    pathLeft Q lam i q j * idemAt Q lam i (q + j) = pathLeft Q lam i q j := by
  induction j generalizing q with
  | zero => exact idemAt_mul_idemAt Q lam i q
  | succ j ih =>
    show upAt Q lam i q * pathLeft Q lam i (q + 1) j * idemAt Q lam i (q + (j + 1)) = _
    rw [mul_assoc, show q + (j + 1) = q + 1 + j by omega, ih]
    rfl

/-- For `p ≤ q` the diagram `π_{qp}` moves the black strand to the right. -/
theorem path_eq_pathRight {p q : ℕ} (h : p ≤ q) :
    path Q lam i p q = pathRight Q lam i p (q - p) :=
  if_pos h

/-- For `q ≤ p` the diagram `π_{qp}` moves the black strand to the left. -/
theorem path_eq_pathLeft {p q : ℕ} (h : q ≤ p) :
    path Q lam i p q = pathLeft Q lam i q (p - q) := by
  rcases h.eq_or_lt with rfl | h'
  · rw [path, if_pos le_rfl, Nat.sub_self]
    rfl
  · exact if_neg (not_le.2 h')

/-- The diagram `π_{pp}` is the idempotent of the position `p`. -/
theorem path_self (p : ℕ) : path Q lam i p p = idemAt Q lam i p := by
  rw [path_eq_pathRight Q lam i le_rfl, Nat.sub_self]
  rfl

/-- The diagram `π_{qp}` ends at the position `q`. -/
theorem idemAt_mul_path (p q : ℕ) :
    idemAt Q lam i q * path Q lam i p q = path Q lam i p q := by
  by_cases h : p ≤ q
  · rw [path_eq_pathRight Q lam i h]
    have h1 := idemAt_mul_pathRight Q lam i p (q - p)
    rwa [Nat.add_sub_cancel' h] at h1
  · rw [path_eq_pathLeft Q lam i (le_of_not_ge h)]
    exact idemAt_mul_pathLeft Q lam i q _

/-- The diagram `π_{qp}` starts at the position `p`. -/
theorem path_mul_idemAt (p q : ℕ) :
    path Q lam i p q * idemAt Q lam i p = path Q lam i p q := by
  by_cases h : p ≤ q
  · rw [path_eq_pathRight Q lam i h]
    exact pathRight_mul_idemAt Q lam i p _
  · rw [path_eq_pathLeft Q lam i (le_of_not_ge h)]
    have h1 := pathLeft_mul_idemAt Q lam i q (p - q)
    rwa [Nat.add_sub_cancel' (le_of_not_ge h)] at h1

/-- Dots pass through the diagram `pathRight Q lam i p j`. -/
theorem dotAt_pow_mul_pathRight (p j a : ℕ) :
    dotAt Q lam i (p + j) ^ a * pathRight Q lam i p j =
      pathRight Q lam i p j * dotAt Q lam i p ^ a := by
  induction j with
  | zero => exact (idemAt_mul_dotAt_pow Q lam i p a).symm
  | succ j ih =>
    show dotAt Q lam i (p + j + 1) ^ a * (downAt Q lam i (p + j) * pathRight Q lam i p j) =
      downAt Q lam i (p + j) * pathRight Q lam i p j * dotAt Q lam i p ^ a
    rw [← mul_assoc, dotAt_pow_mul_downAt, mul_assoc, ih, mul_assoc]

/-- Dots pass through the diagram `pathLeft Q lam i q j`. -/
theorem dotAt_pow_mul_pathLeft (q j a : ℕ) :
    dotAt Q lam i q ^ a * pathLeft Q lam i q j =
      pathLeft Q lam i q j * dotAt Q lam i (q + j) ^ a := by
  induction j generalizing q with
  | zero => exact (idemAt_mul_dotAt_pow Q lam i q a).symm
  | succ j ih =>
    show dotAt Q lam i q ^ a * (upAt Q lam i q * pathLeft Q lam i (q + 1) j) =
      upAt Q lam i q * pathLeft Q lam i (q + 1) j * dotAt Q lam i (q + (j + 1)) ^ a
    rw [← mul_assoc, dotAt_pow_mul_upAt, mul_assoc, ih, mul_assoc,
      show q + 1 + j = q + (j + 1) by omega]

/-- Dots slide along the black strand. -/
theorem dotAt_pow_mul_path (p q a : ℕ) :
    dotAt Q lam i q ^ a * path Q lam i p q = path Q lam i p q * dotAt Q lam i p ^ a := by
  by_cases h : p ≤ q
  · rw [path_eq_pathRight Q lam i h]
    have h1 := dotAt_pow_mul_pathRight Q lam i p (q - p) a
    rwa [Nat.add_sub_cancel' h] at h1
  · rw [path_eq_pathLeft Q lam i (le_of_not_ge h)]
    have h1 := dotAt_pow_mul_pathLeft Q lam i q (p - q) a
    rwa [Nat.add_sub_cancel' (le_of_not_ge h)] at h1

/-- For `r < p`, one more crossing to the left prolongs the diagram `π_{r+1,p}` to `π_{rp}`. -/
theorem upAt_mul_path_of_lt {p r : ℕ} (h : r < p) :
    upAt Q lam i r * path Q lam i p (r + 1) = path Q lam i p r := by
  rw [path_eq_pathLeft Q lam i (Nat.succ_le_of_lt h), path_eq_pathLeft Q lam i (le_of_lt h),
    show p - r = (p - (r + 1)) + 1 by omega]
  rfl

/-- For `p ≤ r`, the diagram `π_{r+1,p}` followed by the crossing back to the left is
`π_{rp}` with `λ_{r + 1}^i` dots. -/
theorem upAt_mul_path_of_le {p r : ℕ} (hr : r < l) (h : p ≤ r) :
    upAt Q lam i r * path Q lam i p (r + 1) =
      dotAt Q lam i r ^ lam ⟨r, hr⟩ i * path Q lam i p r := by
  rw [path_eq_pathRight Q lam i (Nat.le_succ_of_le h), path_eq_pathRight Q lam i h,
    show r + 1 - p = (r - p) + 1 by omega]
  show upAt Q lam i r * (downAt Q lam i (p + (r - p)) * pathRight Q lam i p (r - p)) = _
  have h1 := idemAt_mul_pathRight Q lam i p (r - p)
  rw [Nat.add_sub_cancel' h] at h1 ⊢
  rw [← mul_assoc, upAt_mul_downAt Q lam i hr, mul_assoc, h1]

/-- For `p ≤ r`, one more crossing to the right prolongs the diagram `π_{rp}` to `π_{r+1,p}`. -/
theorem downAt_mul_path_of_le {p r : ℕ} (h : p ≤ r) :
    downAt Q lam i r * path Q lam i p r = path Q lam i p (r + 1) := by
  rw [path_eq_pathRight Q lam i h, path_eq_pathRight Q lam i (Nat.le_succ_of_le h),
    show r + 1 - p = (r - p) + 1 by omega]
  show _ = downAt Q lam i (p + (r - p)) * pathRight Q lam i p (r - p)
  rw [Nat.add_sub_cancel' h]

/-- For `r < p`, the diagram `π_{rp}` followed by the crossing back to the right is
`π_{r+1,p}` with `λ_{r + 1}^i` dots. -/
theorem downAt_mul_path_of_lt {p r : ℕ} (hr : r < l) (h : r < p) :
    downAt Q lam i r * path Q lam i p r =
      dotAt Q lam i (r + 1) ^ lam ⟨r, hr⟩ i * path Q lam i p (r + 1) := by
  rw [path_eq_pathLeft Q lam i (le_of_lt h), path_eq_pathLeft Q lam i (Nat.succ_le_of_lt h),
    show p - r = (p - (r + 1)) + 1 by omega]
  show downAt Q lam i r * (upAt Q lam i r * pathLeft Q lam i (r + 1) (p - (r + 1))) = _
  rw [← mul_assoc, downAt_mul_upAt Q lam i hr, mul_assoc, idemAt_mul_pathLeft]

/-- The diagram `y^a π_{qp}`: the black strand moves from the position with `p` red strands on
its left to the position with `q` red strands on its left, and carries `a` dots. -/
noncomputable def word (a p q : ℕ) : StendhalAlgebra Q lam ({i} : Multiset I) :=
  dotAt Q lam i q ^ a * path Q lam i p q

/-- The diagram `y^a π_{qp}` ends at the position `q`. -/
theorem idemAt_mul_word (a p q : ℕ) :
    idemAt Q lam i q * word Q lam i a p q = word Q lam i a p q := by
  rw [word, ← mul_assoc, idemAt_mul_dotAt_pow, mul_assoc, idemAt_mul_path]

/-- The diagram `y^a π_{qp}` starts at the position `p`. -/
theorem word_mul_idemAt (a p q : ℕ) :
    word Q lam i a p q * idemAt Q lam i p = word Q lam i a p q := by
  rw [word, mul_assoc, path_mul_idemAt]

/-- The diagram `y^0 π_{pp}` is the idempotent of the position `p`. -/
theorem word_zero_self (p : ℕ) : word Q lam i 0 p p = idemAt Q lam i p := by
  rw [word, pow_zero, one_mul, path_self]

/-- The dots of `y^a π_{qp}` may be drawn at the bottom. -/
theorem word_eq_path_mul (a p q : ℕ) :
    word Q lam i a p q = path Q lam i p q * dotAt Q lam i p ^ a :=
  dotAt_pow_mul_path Q lam i p q a

/-- The idempotent of a position `r ≠ q` kills `y^a π_{qp}` from the left. -/
theorem idemAt_mul_word_of_ne {r q : ℕ} (hr : r ≤ l) (hq : q ≤ l) (h : r ≠ q) (a p : ℕ) :
    idemAt Q lam i r * word Q lam i a p q = 0 := by
  rw [← idemAt_mul_word, ← mul_assoc, idemAt_mul_idemAt_of_ne Q lam i hr hq h, zero_mul]

/-- The idempotent of a position `r ≠ p` kills `y^a π_{qp}` from the right. -/
theorem word_mul_idemAt_of_ne {r p : ℕ} (hr : r ≤ l) (hp : p ≤ l) (h : p ≠ r) (a q : ℕ) :
    word Q lam i a p q * idemAt Q lam i r = 0 := by
  rw [← word_mul_idemAt, mul_assoc, idemAt_mul_idemAt_of_ne Q lam i hp hr h, mul_zero]

/-- A dot on top of `y^a π_{qp}` gives `y^(a+1) π_{qp}`. -/
theorem dotAt_mul_word (a p q : ℕ) :
    dotAt Q lam i q * word Q lam i a p q = word Q lam i (a + 1) p q := by
  rw [word, word, ← mul_assoc, ← pow_succ']

/-- The dot at a position `r ≠ q` kills `y^a π_{qp}` from the left. -/
theorem dotAt_mul_word_of_ne {r q : ℕ} (hr : r ≤ l) (hq : q ≤ l) (h : r ≠ q) (a p : ℕ) :
    dotAt Q lam i r * word Q lam i a p q = 0 := by
  rw [← dotAt_mul_idemAt, mul_assoc, idemAt_mul_word_of_ne Q lam i hr hq h, mul_zero]

/-- The crossing to the left on top of `y^a π_{r+1,p}` is `y^a π_{rp}`, with `λ_{r + 1}^i`
more dots when `p ≤ r`. -/
theorem upAt_mul_word (a p : ℕ) {r : ℕ} (hr : r < l) :
    upAt Q lam i r * word Q lam i a p (r + 1) =
      if p ≤ r then word Q lam i (a + lam ⟨r, hr⟩ i) p r else word Q lam i a p r := by
  rw [word, ← mul_assoc, ← dotAt_pow_mul_upAt, mul_assoc]
  split_ifs with h
  · rw [upAt_mul_path_of_le Q lam i hr h, ← mul_assoc, ← pow_add]
    rfl
  · rw [upAt_mul_path_of_lt Q lam i (not_le.1 h)]
    rfl

/-- The crossing to the left from the position `r + 1` kills `y^a π_{qp}` for `q ≠ r + 1`. -/
theorem upAt_mul_word_of_ne {r q : ℕ} (hr : r < l) (hq : q ≤ l) (h : q ≠ r + 1) (a p : ℕ) :
    upAt Q lam i r * word Q lam i a p q = 0 := by
  rw [← upAt_mul_idemAt, mul_assoc,
    idemAt_mul_word_of_ne Q lam i (Nat.succ_le_of_lt hr) hq (Ne.symm h), mul_zero]

/-- The crossing to the right on top of `y^a π_{rp}` is `y^a π_{r+1,p}`, with `λ_{r + 1}^i`
more dots when `r < p`. -/
theorem downAt_mul_word (a p : ℕ) {r : ℕ} (hr : r < l) :
    downAt Q lam i r * word Q lam i a p r =
      if p ≤ r then word Q lam i a p (r + 1)
      else word Q lam i (a + lam ⟨r, hr⟩ i) p (r + 1) := by
  rw [word, ← mul_assoc, ← dotAt_pow_mul_downAt, mul_assoc]
  split_ifs with h
  · rw [downAt_mul_path_of_le Q lam i h]
    rfl
  · rw [downAt_mul_path_of_lt Q lam i hr (not_le.1 h), ← mul_assoc, ← pow_add]
    rfl

/-- The crossing to the right from the position `r` kills `y^a π_{qp}` for `q ≠ r`. -/
theorem downAt_mul_word_of_ne {r q : ℕ} (hr : r < l) (hq : q ≤ l) (h : q ≠ r) (a p : ℕ) :
    downAt Q lam i r * word Q lam i a p q = 0 := by
  rw [← downAt_mul_idemAt, mul_assoc,
    idemAt_mul_word_of_ne Q lam i (le_of_lt hr) hq (Ne.symm h), mul_zero]

variable {lam} in
/-- The idempotent of a triple is the idempotent of the position of its black strand. -/
theorem idem_eq_idemAt (s : StendhalTriple lam ({i} : Multiset I)) :
    idem Q lam s = idemAt Q lam i s.pos := by
  rw [idemAt, ← s.eq_onePos]

variable {lam} in
/-- The dot of a triple is the dot at the position of its black strand. -/
theorem dot_eq_dotAt (b : Fin (Multiset.card ({i} : Multiset I)))
    (s : StendhalTriple lam ({i} : Multiset I)) : dot Q lam b s = dotAt Q lam i s.pos := by
  rw [dotAt, ← s.eq_onePos, strand_eq i b]

variable {lam} in
/-- The crossing of the black strand with the red strand `m`, towards the left, is
`upAt Q lam i m`. -/
theorem up_eq_upAt {m : Fin l} {s t : StendhalTriple lam ({i} : Multiset I)} (h : s.Step m t) :
    up Q lam h = upAt Q lam i m := by
  obtain ⟨hs, ht⟩ := h.pos_eq
  have hs' : s = onePos lam i (m + 1) := by rw [← hs]; exact s.eq_onePos
  have ht' : t = onePos lam i m := by rw [← ht]; exact t.eq_onePos
  subst hs' ht'
  rw [upAt, dif_pos m.isLt]

variable {lam} in
/-- The crossing of the black strand with the red strand `m`, towards the right, is
`downAt Q lam i m`. -/
theorem down_eq_downAt {m : Fin l} {s t : StendhalTriple lam ({i} : Multiset I)}
    (h : s.Step m t) : down Q lam h = downAt Q lam i m := by
  obtain ⟨hs, ht⟩ := h.pos_eq
  have hs' : s = onePos lam i (m + 1) := by rw [← hs]; exact s.eq_onePos
  have ht' : t = onePos lam i m := by rw [← ht]; exact t.eq_onePos
  subst hs' ht'
  rw [downAt, dif_pos m.isLt]

/-- The span of the diagrams `y^a π_{qp}`. -/
def wordSpan : Submodule k (StendhalAlgebra Q lam ({i} : Multiset I)) :=
  Submodule.span k {x | ∃ a p q, p ≤ l ∧ q ≤ l ∧ x = word Q lam i a p q}

/-- The diagrams `y^a π_{qp}` with `p, q ≤ l` lie in their span. -/
theorem word_mem_wordSpan (a : ℕ) {p q : ℕ} (hp : p ≤ l) (hq : q ≤ l) :
    word Q lam i a p q ∈ wordSpan Q lam i :=
  Submodule.subset_span ⟨a, p, q, hp, hq, rfl⟩

/-- The elements of an algebra whose left multiplication maps a submodule into itself. -/
def leftStabilizer {A : Type*} [Semiring A] [Algebra k A] (S : Submodule k A) :
    Subalgebra k A where
  carrier := {x | ∀ w ∈ S, x * w ∈ S}
  mul_mem' := fun hx hy w hw => by rw [mul_assoc]; exact hx _ (hy _ hw)
  add_mem' := fun hx hy w hw => by rw [add_mul]; exact S.add_mem (hx _ hw) (hy _ hw)
  algebraMap_mem' := fun r w hw => by rw [← Algebra.smul_def]; exact S.smul_mem r hw

/-- An element that multiplies the diagrams `y^a π_{qp}` into their span multiplies the
span into itself. -/
theorem mem_leftStabilizer_wordSpan {g : StendhalAlgebra Q lam ({i} : Multiset I)}
    (hg : ∀ a p q, p ≤ l → q ≤ l → g * word Q lam i a p q ∈ wordSpan Q lam i) :
    g ∈ leftStabilizer (wordSpan Q lam i) := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, p, q, hp, hq, rfl⟩ := hw
    exact hg a p q hp hq
  | zero =>
    rw [mul_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [Algebra.mul_smul_comm]
    exact Submodule.smul_mem _ c hx

/-- The diagrams `y^a π_{qp}` span `T̃^λ`, for one black strand. -/
theorem mem_wordSpan (x : StendhalAlgebra Q lam ({i} : Multiset I)) : x ∈ wordSpan Q lam i := by
  have h1 : (1 : StendhalAlgebra Q lam ({i} : Multiset I)) ∈ wordSpan Q lam i := by
    rw [← sum_idem Q lam]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [idem_eq_idemAt Q i s, ← word_zero_self]
    exact word_mem_wordSpan Q lam i 0 s.pos_le s.pos_le
  have h2 : x ∈ leftStabilizer (wordSpan Q lam i) := by
    refine mem_of_generators Q lam _ (fun s => ?_) (fun b s => ?_)
      (fun a _ _ => (KLRAlgebra.not_fin_singleton i a).elim) (fun m s t h => ?_)
      (fun m s t h => ?_) x
    · refine mem_leftStabilizer_wordSpan Q lam i fun a p q hp hq => ?_
      rw [idem_eq_idemAt Q i s]
      by_cases h : s.pos = q
      · rw [h, idemAt_mul_word]
        exact word_mem_wordSpan Q lam i a hp hq
      · rw [idemAt_mul_word_of_ne Q lam i s.pos_le hq h]
        exact Submodule.zero_mem _
    · refine mem_leftStabilizer_wordSpan Q lam i fun a p q hp hq => ?_
      rw [dot_eq_dotAt Q i b s]
      by_cases h : s.pos = q
      · rw [h, dotAt_mul_word]
        exact word_mem_wordSpan Q lam i (a + 1) hp hq
      · rw [dotAt_mul_word_of_ne Q lam i s.pos_le hq h]
        exact Submodule.zero_mem _
    · refine mem_leftStabilizer_wordSpan Q lam i fun a p q hp hq => ?_
      rw [up_eq_upAt Q i h]
      by_cases h' : q = m + 1
      · rw [h', upAt_mul_word Q lam i a p m.isLt]
        split_ifs
        · exact word_mem_wordSpan Q lam i _ hp (le_of_lt m.isLt)
        · exact word_mem_wordSpan Q lam i _ hp (le_of_lt m.isLt)
      · rw [upAt_mul_word_of_ne Q lam i m.isLt hq h']
        exact Submodule.zero_mem _
    · refine mem_leftStabilizer_wordSpan Q lam i fun a p q hp hq => ?_
      rw [down_eq_downAt Q i h]
      by_cases h' : q = m
      · rw [h', downAt_mul_word Q lam i a p m.isLt]
        split_ifs
        · exact word_mem_wordSpan Q lam i _ hp (Nat.succ_le_of_lt m.isLt)
        · exact word_mem_wordSpan Q lam i _ hp (Nat.succ_le_of_lt m.isLt)
      · rw [downAt_mul_word_of_ne Q lam i m.isLt hq h']
        exact Submodule.zero_mem _
  have h3 := h2 1 h1
  rwa [mul_one] at h3

/-- The diagrams `y^a π_{qp}`, for all `a`, span `e(q) T̃^λ e(p)`. -/
theorem mem_span_word {p q : ℕ} (hp : p ≤ l) (hq : q ≤ l)
    {x : StendhalAlgebra Q lam ({i} : Multiset I)}
    (hx : idemAt Q lam i q * x * idemAt Q lam i p = x) :
    x ∈ Submodule.span k (Set.range fun a => word Q lam i a p q) := by
  have h : ∀ w ∈ wordSpan Q lam i, idemAt Q lam i q * w * idemAt Q lam i p ∈
      Submodule.span k (Set.range fun a => word Q lam i a p q) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a, p', q', hp', hq', rfl⟩ := hw
      by_cases h1 : p' = p
      · by_cases h2 : q = q'
        · rw [h1, h2, idemAt_mul_word, word_mul_idemAt]
          exact Submodule.subset_span ⟨a, rfl⟩
        · rw [idemAt_mul_word_of_ne Q lam i hq hq' h2, zero_mul]
          exact Submodule.zero_mem _
      · rw [mul_assoc, word_mul_idemAt_of_ne Q lam i hp hp' h1, mul_zero]
        exact Submodule.zero_mem _
    | zero =>
      rw [mul_zero, zero_mul]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [mul_add, add_mul]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      exact Submodule.smul_mem _ c hx
  rw [← hx]
  exact h x (mem_wordSpan Q lam i x)

section Grading

variable (c : I → I → ℤ) (d : I → ℤ)

open TensorProductAlgebra (lamSum lamSum_succ lamSum_mono)

/-- The idempotent of a position has degree `0`. -/
theorem idemAt_mem_grading (p : ℕ) :
    idemAt Q lam i p ∈ grading c d Q lam ({i} : Multiset I) 0 :=
  idem_mem_grading Q lam c d (onePos lam i p)

/-- The dot on the black strand has degree `2 d_i`. -/
theorem dotAt_mem_grading (p : ℕ) :
    dotAt Q lam i p ∈ grading c d Q lam ({i} : Multiset I) (2 * d i) :=
  dot_mem_grading Q lam c d ⟨0, by simp⟩ (onePos lam i p)

/-- The crossing of the black strand with the red strand `λ_{p + 1}`, towards the left, has
degree `d_i λ_{p + 1}^i`. -/
theorem upAt_mem_grading {p : ℕ} (hp : p < l) :
    upAt Q lam i p ∈ grading c d Q lam ({i} : Multiset I) (d i * lam ⟨p, hp⟩ i) := by
  rw [upAt, dif_pos hp]
  exact up_mem_grading Q lam c d (onePos_step (lam := lam) (i := i) hp)

/-- The crossing of the black strand with the red strand `λ_{p + 1}`, towards the right, has
degree `d_i λ_{p + 1}^i`. -/
theorem downAt_mem_grading {p : ℕ} (hp : p < l) :
    downAt Q lam i p ∈ grading c d Q lam ({i} : Multiset I) (d i * lam ⟨p, hp⟩ i) := by
  rw [downAt, dif_pos hp]
  exact down_mem_grading Q lam c d (onePos_step (lam := lam) (i := i) hp)

/-- The strand with `a` dots has degree `2 d_i a`. -/
theorem dotAt_pow_mem_grading (p a : ℕ) :
    dotAt Q lam i p ^ a ∈ grading c d Q lam ({i} : Multiset I) (2 * d i * a) := by
  induction a with
  | zero =>
    rw [pow_zero, Nat.cast_zero, mul_zero]
    exact one_mem_grading Q lam c d
  | succ a ih =>
    rw [pow_succ, Nat.cast_succ, mul_add, mul_one]
    exact mul_mem_grading Q lam c d ih (dotAt_mem_grading Q lam i c d p)

/-- The diagram `pathRight Q lam i p j` has degree `d_i (Λ_{p + j} - Λ_p)`. -/
theorem pathRight_mem_grading {p j : ℕ} (h : p + j ≤ l) :
    pathRight Q lam i p j ∈ grading c d Q lam ({i} : Multiset I)
      (d i * ((lamSum lam i (p + j) : ℤ) - lamSum lam i p)) := by
  induction j with
  | zero =>
    rw [Nat.add_zero, sub_self, mul_zero]
    exact idemAt_mem_grading Q lam i c d p
  | succ j ih =>
    have hj : p + j < l := h
    have h1 := mul_mem_grading Q lam c d (downAt_mem_grading Q lam i c d hj) (ih (le_of_lt hj))
    have h2 : d i * (lam ⟨p + j, hj⟩ i : ℤ) +
        d i * ((lamSum lam i (p + j) : ℤ) - lamSum lam i p) =
        d i * ((lamSum lam i (p + (j + 1)) : ℤ) - lamSum lam i p) := by
      rw [← Nat.add_assoc, lamSum_succ lam i hj]
      push_cast
      ring
    rw [h2] at h1
    exact h1

/-- The diagram `pathLeft Q lam i q j` has degree `d_i (Λ_{q + j} - Λ_q)`. -/
theorem pathLeft_mem_grading {q j : ℕ} (h : q + j ≤ l) :
    pathLeft Q lam i q j ∈ grading c d Q lam ({i} : Multiset I)
      (d i * ((lamSum lam i (q + j) : ℤ) - lamSum lam i q)) := by
  induction j generalizing q with
  | zero =>
    rw [Nat.add_zero, sub_self, mul_zero]
    exact idemAt_mem_grading Q lam i c d q
  | succ j ih =>
    have hq : q < l := by omega
    have h1 := mul_mem_grading Q lam c d (upAt_mem_grading Q lam i c d hq)
      (ih (q := q + 1) (by omega))
    have h2 : d i * (lam ⟨q, hq⟩ i : ℤ) +
        d i * ((lamSum lam i (q + 1 + j) : ℤ) - lamSum lam i (q + 1)) =
        d i * ((lamSum lam i (q + (j + 1)) : ℤ) - lamSum lam i q) := by
      rw [show q + (j + 1) = q + 1 + j by omega, lamSum_succ lam i hq]
      push_cast
      ring
    rw [h2] at h1
    exact h1

/-- The diagram `π_{qp}` is homogeneous of degree `d_i |Λ_q - Λ_p|`. -/
theorem path_mem_grading {p q : ℕ} (hp : p ≤ l) (hq : q ≤ l) :
    path Q lam i p q ∈ grading c d Q lam ({i} : Multiset I)
      (d i * |(lamSum lam i q : ℤ) - lamSum lam i p|) := by
  by_cases h : p ≤ q
  · rw [path_eq_pathRight Q lam i h,
      abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 (lamSum_mono lam i h)))]
    have h1 := pathRight_mem_grading Q lam i c d (p := p) (j := q - p) (by omega)
    rwa [Nat.add_sub_cancel' h] at h1
  · have h' : q ≤ p := le_of_not_ge h
    rw [path_eq_pathLeft Q lam i h',
      abs_of_nonpos (sub_nonpos.2 (Nat.cast_le.2 (lamSum_mono lam i h'))), neg_sub]
    have h1 := pathLeft_mem_grading Q lam i c d (q := q) (j := p - q) (by omega)
    rwa [Nat.add_sub_cancel' h'] at h1

/-- The diagram `y^a π_{qp}` is homogeneous of degree `2 d_i a + d_i |Λ_q - Λ_p|`. -/
theorem word_mem_grading (a : ℕ) {p q : ℕ} (hp : p ≤ l) (hq : q ≤ l) :
    word Q lam i a p q ∈ grading c d Q lam ({i} : Multiset I)
      (2 * d i * a + d i * |(lamSum lam i q : ℤ) - lamSum lam i p|) :=
  mul_mem_grading Q lam c d (dotAt_pow_mem_grading Q lam i c d q a)
    (path_mem_grading Q lam i c d hp hq)

end Grading

/-! ### The polynomial representation -/

section Rep

open TensorProductAlgebra (lamSum lamSum_succ lamSum_mono lamSum_pos)

variable (l) in
/-- The positions of `l` red strands relative to one black strand with label `i`. -/
abbrev RedPos : Type :=
  Fin l →o Fin (Multiset.card ({i} : Multiset I) + 1)

/-- There are finitely many positions. The instance is local to this section. -/
noncomputable local instance redPosFintype : Fintype (RedPos l i) :=
  Fintype.ofInjective (fun κ : RedPos l i => (κ : Fin l → _)) DFunLike.coe_injective

/-- The sum of the values at `i` of the weights of the red strands on the left of the black
strand. -/
def redWeight (κ : RedPos l i) : ℕ :=
  ∑ m : Fin l, if (κ m : ℕ) = 0 then lam m i else 0

variable {lam i} in
/-- The weight of the position of the black strand of a triple is `Λ_p` for its number `p`
of red strands on the left. -/
theorem redWeight_kappa (s : StendhalTriple lam ({i} : Multiset I)) :
    redWeight lam i s.kappa = lamSum lam i s.pos :=
  (lamSum_pos lam i s).symm

/-- The weight of the position with `p` red strands on the left of the black strand is
`Λ_p`. -/
theorem redWeight_onePos {p : ℕ} (hp : p ≤ l) :
    redWeight lam i (onePos lam i p).kappa = lamSum lam i p := by
  rw [redWeight_kappa, StendhalTriple.pos_onePos hp]

variable {lam i} in
/-- When the black strand crosses the red strand `λ_m` to the left, the weight of its
position drops by `λ_m^i`. -/
theorem redWeight_step {m : Fin l} {s t : StendhalTriple lam ({i} : Multiset I)}
    (h : s.Step m t) : redWeight lam i s.kappa = redWeight lam i t.kappa + lam m i := by
  rw [redWeight_kappa, redWeight_kappa, h.pos_eq.1, h.pos_eq.2, lamSum_succ lam i m.isLt]

variable (l) in
/-- The algebra `R(i) = k[x]` acts on polynomial vectors by scalar matrices. -/
noncomputable def scalarKLR :
    KLRAlgebra Q ({i} : Multiset I) →ₐ[k] Matrix (RedPos l i) (RedPos l i) k[X] :=
  (Matrix.scalarAlgHom (RedPos l i) k).comp (KLRAlgebra.toPolynomial Q i)

/-- The idempotent of `R(i)` acts as the identity matrix. -/
theorem scalarKLR_idem (s : Seq ({i} : Multiset I)) :
    scalarKLR Q l i (KLRAlgebra.idem Q s) = 1 := by
  simp [scalarKLR, KLRAlgebra.toPolynomial]

/-- The dot of `R(i)` acts as the scalar matrix `X`. -/
theorem scalarKLR_dot (a : Fin (Multiset.card ({i} : Multiset I))) (s : Seq ({i} : Multiset I)) :
    scalarKLR Q l i (KLRAlgebra.dot Q a s) = Matrix.scalar (RedPos l i) (X : k[X]) := by
  simp [scalarKLR, KLRAlgebra.toPolynomial]

/-- A matrix unit times a scalar matrix is the matrix unit with that scalar as its entry. -/
theorem single_one_mul_scalar_redPos (a b : RedPos l i) (y : k[X]) :
    Matrix.single a b (1 : k[X]) * Matrix.scalar (RedPos l i) y = Matrix.single a b y := by
  ext x z
  rw [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.single_apply, Matrix.single_apply]
  split_ifs <;> simp

/-- The representation of `T̃^λ`, for one black strand, on the polynomial vectors indexed by the
positions of the black strand: a dot is the multiplication by `X`, the black strand crossing a
red strand to the left is a matrix unit, and crossing the red strand `λ_m` to the right is
`X^(λ_m^i)` times a matrix unit. -/
noncomputable def polyRep : StendhalAlgebra Q lam ({i} : Multiset I) →ₐ[k]
    Matrix (RedPos l i) (RedPos l i) k[X] :=
  liftKLR Q lam (scalarKLR Q l i) (fun κ κ' => Matrix.single κ κ' 1)
    (fun a b c => by rw [Matrix.single_mul_single_same, one_mul])
    (fun a b b' c h => Matrix.single_mul_single_of_ne _ _ _ _ h _)
    (by
      rw [finsum_eq_sum_of_fintype]
      exact Matrix.sum_single_one)
    (fun a b x => by
      rw [scalarKLR, AlgHom.comp_apply, Matrix.scalarAlgHom_apply]
      exact ((Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).eq).symm)

/-- An idempotent acts as the diagonal matrix unit of its position. -/
theorem polyRep_idem (s : StendhalTriple lam ({i} : Multiset I)) :
    polyRep Q lam i (idem Q lam s) = Matrix.single s.kappa s.kappa 1 := by
  rw [polyRep, liftKLR_idem, scalarKLR_idem, mul_one]

/-- A dot acts as `X` times the diagonal matrix unit of its position. -/
theorem polyRep_dot (a : Fin (Multiset.card ({i} : Multiset I)))
    (s : StendhalTriple lam ({i} : Multiset I)) :
    polyRep Q lam i (dot Q lam a s) = Matrix.single s.kappa s.kappa X := by
  rw [polyRep, liftKLR_dot, scalarKLR_dot, single_one_mul_scalar_redPos]

/-- The black strand crossing a red strand to the left acts as a matrix unit. -/
theorem polyRep_up {m : Fin l} {s t : StendhalTriple lam ({i} : Multiset I)} (h : s.Step m t) :
    polyRep Q lam i (up Q lam h) = Matrix.single t.kappa s.kappa 1 := by
  rw [polyRep, liftKLR_up, scalarKLR_idem, mul_one]

/-- The black strand crossing the red strand `λ_m` to the right acts as `X^(λ_m^i)` times a
matrix unit. -/
theorem polyRep_down {m : Fin l} {s t : StendhalTriple lam ({i} : Multiset I)}
    (h : s.Step m t) :
    polyRep Q lam i (down Q lam h) = Matrix.single s.kappa t.kappa (X ^ lam m i) := by
  rw [polyRep, liftKLR_down, map_mul, map_pow, scalarKLR_idem, scalarKLR_dot, mul_one,
    ← map_pow, single_one_mul_scalar_redPos, TensorProductAlgebra.seq_singleton_apply]

/-- The idempotent of the position `p` acts as the diagonal matrix unit of that position. -/
theorem polyRep_idemAt (p : ℕ) :
    polyRep Q lam i (idemAt Q lam i p) =
      Matrix.single (onePos lam i p).kappa (onePos lam i p).kappa 1 :=
  polyRep_idem Q lam i _

/-- The dot at the position `p` acts as `X` times the diagonal matrix unit of that position. -/
theorem polyRep_dotAt (p : ℕ) :
    polyRep Q lam i (dotAt Q lam i p) =
      Matrix.single (onePos lam i p).kappa (onePos lam i p).kappa X :=
  polyRep_dot Q lam i _ _

/-- The crossing `upAt Q lam i p` acts as the matrix unit from the position `p + 1` to `p`. -/
theorem polyRep_upAt {p : ℕ} (hp : p < l) :
    polyRep Q lam i (upAt Q lam i p) =
      Matrix.single (onePos lam i p).kappa (onePos lam i (p + 1)).kappa 1 := by
  rw [upAt, dif_pos hp, polyRep_up]

/-- The crossing `downAt Q lam i p` acts as `X^(λ_{p + 1}^i)` times the matrix unit from the
position `p` to `p + 1`. -/
theorem polyRep_downAt {p : ℕ} (hp : p < l) :
    polyRep Q lam i (downAt Q lam i p) =
      Matrix.single (onePos lam i (p + 1)).kappa (onePos lam i p).kappa (X ^ lam ⟨p, hp⟩ i) := by
  rw [downAt, dif_pos hp, polyRep_down]

/-- The diagram `pathRight Q lam i p j` acts as `X^(Λ_{p + j} - Λ_p)` times a matrix unit. -/
theorem polyRep_pathRight {p j : ℕ} (h : p + j ≤ l) :
    polyRep Q lam i (pathRight Q lam i p j) =
      Matrix.single (onePos lam i (p + j)).kappa (onePos lam i p).kappa
        (X ^ (lamSum lam i (p + j) - lamSum lam i p)) := by
  induction j with
  | zero =>
    show polyRep Q lam i (idemAt Q lam i p) = Matrix.single (onePos lam i p).kappa
      (onePos lam i p).kappa (X ^ (lamSum lam i p - lamSum lam i p))
    rw [Nat.sub_self, pow_zero]
    exact polyRep_idemAt Q lam i p
  | succ j ih =>
    have hj : p + j < l := h
    show polyRep Q lam i (downAt Q lam i (p + j) * pathRight Q lam i p j) = _
    rw [map_mul, polyRep_downAt Q lam i hj, ih (le_of_lt hj), Matrix.single_mul_single_same,
      ← pow_add]
    have h1 := lamSum_mono lam i (Nat.le_add_right p j)
    have h2 := lamSum_succ lam i hj
    rw [show lam ⟨p + j, hj⟩ i + (lamSum lam i (p + j) - lamSum lam i p) =
      lamSum lam i (p + (j + 1)) - lamSum lam i p by rw [← Nat.add_assoc]; omega]
    rfl

/-- The diagram `pathLeft Q lam i q j` acts as a matrix unit. -/
theorem polyRep_pathLeft {q j : ℕ} (h : q + j ≤ l) :
    polyRep Q lam i (pathLeft Q lam i q j) =
      Matrix.single (onePos lam i q).kappa (onePos lam i (q + j)).kappa 1 := by
  induction j generalizing q with
  | zero => exact polyRep_idemAt Q lam i q
  | succ j ih =>
    show polyRep Q lam i (upAt Q lam i q * pathLeft Q lam i (q + 1) j) = _
    rw [map_mul, polyRep_upAt Q lam i (by omega), ih (by omega), Matrix.single_mul_single_same,
      one_mul, show q + 1 + j = q + (j + 1) by omega]

/-- The diagram `π_{qp}` acts as `X^(Λ_q - Λ_p)` times the matrix unit from the position `p`
to `q`, where the exponent is `0` for `q ≤ p`. -/
theorem polyRep_path {p q : ℕ} (hp : p ≤ l) (hq : q ≤ l) :
    polyRep Q lam i (path Q lam i p q) =
      Matrix.single (onePos lam i q).kappa (onePos lam i p).kappa
        (X ^ (lamSum lam i q - lamSum lam i p)) := by
  by_cases h : p ≤ q
  · rw [path_eq_pathRight Q lam i h]
    have h1 := polyRep_pathRight Q lam i (p := p) (j := q - p) (by omega)
    rwa [Nat.add_sub_cancel' h] at h1
  · have h' : q ≤ p := le_of_not_ge h
    rw [path_eq_pathLeft Q lam i h', Nat.sub_eq_zero_of_le (lamSum_mono lam i h'), pow_zero]
    have h1 := polyRep_pathLeft Q lam i (q := q) (j := p - q) (by omega)
    rwa [Nat.add_sub_cancel' h'] at h1

/-- The diagram `y^a π_{qp}` acts as `X^(a + (Λ_q - Λ_p))` times the matrix unit from the
position `p` to `q`, where the difference is `0` for `q ≤ p`. -/
theorem polyRep_word (a : ℕ) {p q : ℕ} (hp : p ≤ l) (hq : q ≤ l) :
    polyRep Q lam i (word Q lam i a p q) =
      Matrix.single (onePos lam i q).kappa (onePos lam i p).kappa
        (X ^ (a + (lamSum lam i q - lamSum lam i p))) := by
  rw [word, map_mul, map_pow, polyRep_dotAt, polyRep_path Q lam i hp hq]
  induction a with
  | zero => rw [pow_zero, one_mul, Nat.zero_add]
  | succ a ih =>
    rw [pow_succ', mul_assoc, ih, Matrix.single_mul_single_same, ← pow_succ',
      show a + 1 + (lamSum lam i q - lamSum lam i p) =
        a + (lamSum lam i q - lamSum lam i p) + 1 by omega]

/-- The matrices that map the vectors whose entry at each position `κ` is divisible by
`X^(Λ_κ)` to such vectors. -/
def weightSubalgebra : Subalgebra k (Matrix (RedPos l i) (RedPos l i) k[X]) where
  carrier := {A | ∀ a b, X ^ redWeight lam i a ∣ A a b * X ^ redWeight lam i b}
  mul_mem' := by
    intro A B hA hB a b
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.dvd_sum fun c _ => ?_
    obtain ⟨β, hβ⟩ := hB c b
    obtain ⟨α, hα⟩ := hA a c
    exact ⟨α * β, by rw [mul_assoc, hβ, ← mul_assoc, hα, mul_assoc]⟩
  add_mem' := by
    intro A B hA hB a b
    rw [Matrix.add_apply, add_mul]
    exact dvd_add (hA a b) (hB a b)
  algebraMap_mem' := by
    intro r a b
    rw [Matrix.algebraMap_matrix_apply]
    split_ifs with h
    · rw [h]
      exact Dvd.intro_left _ rfl
    · rw [zero_mul]
      exact dvd_zero _

/-- A multiple `f` of a matrix unit lies in `weightSubalgebra lam i` when `X` to the weight
of its row divides `f` times `X` to the weight of its column. -/
theorem single_mem_weightSubalgebra {a b : RedPos l i} {f : k[X]}
    (h : X ^ redWeight lam i a ∣ f * X ^ redWeight lam i b) :
    Matrix.single a b f ∈ weightSubalgebra (k := k) lam i := by
  intro a' b'
  rw [Matrix.single_apply]
  split_ifs with h'
  · obtain ⟨rfl, rfl⟩ := h'
    exact h
  · rw [zero_mul]
    exact dvd_zero _

/-- The polynomial representation takes its values in `weightSubalgebra lam i`. -/
theorem polyRep_mem_weightSubalgebra (x : StendhalAlgebra Q lam ({i} : Multiset I)) :
    polyRep Q lam i x ∈ weightSubalgebra (k := k) lam i := by
  refine mem_of_generators Q lam ((weightSubalgebra (k := k) lam i).comap (polyRep Q lam i))
    (fun s => ?_) (fun b s => ?_) (fun a _ _ => (KLRAlgebra.not_fin_singleton i a).elim)
    (fun m s t h => ?_) (fun m s t h => ?_) x
  · rw [Subalgebra.mem_comap, polyRep_idem]
    exact single_mem_weightSubalgebra lam i (Dvd.intro_left _ rfl)
  · rw [Subalgebra.mem_comap, polyRep_dot]
    exact single_mem_weightSubalgebra lam i (Dvd.intro_left _ rfl)
  · rw [Subalgebra.mem_comap, polyRep_up]
    refine single_mem_weightSubalgebra lam i ?_
    rw [one_mul, redWeight_step h, pow_add]
    exact Dvd.intro _ rfl
  · rw [Subalgebra.mem_comap, polyRep_down]
    refine single_mem_weightSubalgebra lam i ?_
    rw [redWeight_step h, pow_add, mul_comm]

/-- The matrices whose entries in each row `κ` are divisible by `X^(Λ_κ)`. -/
def weightRows : AddSubgroup (Matrix (RedPos l i) (RedPos l i) k[X]) where
  carrier := {A | ∀ a b, X ^ redWeight lam i a ∣ A a b}
  add_mem' := fun hA hB a b => dvd_add (hA a b) (hB a b)
  zero_mem' := fun _ _ => dvd_zero _
  neg_mem' := fun hA a b => (dvd_neg.2 (hA a b))

/-- The elements of `T̃^λ` that the polynomial representation sends to matrices whose entries in
each row `κ` are divisible by `X^(Λ_κ)`: a two-sided ideal that contains the idempotents of the
violated triples. -/
noncomputable def weightIdeal : TwoSidedIdeal (StendhalAlgebra Q lam ({i} : Multiset I)) :=
  comapIdeal (polyRep Q lam i : StendhalAlgebra Q lam ({i} : Multiset I) →+* _)
    (weightRows (k := k) lam i)
    (fun x B hB a b => by
      rw [Matrix.mul_apply]
      refine Finset.dvd_sum fun c _ => ?_
      obtain ⟨β, hβ⟩ := hB c b
      obtain ⟨α, hα⟩ := polyRep_mem_weightSubalgebra Q lam i x a c
      exact ⟨α * β, by rw [hβ, ← mul_assoc]; erw [hα]; rw [mul_assoc]⟩)
    (fun x B hB a b => by
      rw [Matrix.mul_apply]
      exact Finset.dvd_sum fun c _ => Dvd.dvd.mul_right (hB a c) _)

/-- An element lies in `weightIdeal Q lam i` exactly when `X` to the weight of a row
divides all entries of that row of its matrix. -/
theorem mem_weightIdeal (x : StendhalAlgebra Q lam ({i} : Multiset I)) :
    x ∈ weightIdeal Q lam i ↔ ∀ a b, X ^ redWeight lam i a ∣ polyRep Q lam i x a b :=
  mem_comapIdeal _ _ _ _ x

/-- The idempotent of a violated triple lies in `weightIdeal Q lam i`. -/
theorem idem_mem_weightIdeal {s : StendhalTriple lam ({i} : Multiset I)} (hs : s.IsViolated) :
    idem Q lam s ∈ weightIdeal Q lam i := by
  rw [mem_weightIdeal, polyRep_idem]
  intro a b
  rw [Matrix.single_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [redWeight_kappa, (s.isViolated_iff_pos).1 hs, TensorProductAlgebra.lamSum_zero, pow_zero]
  · exact dvd_zero _

/-- If a linear combination of the diagrams `y^a π_{qp}` lies in `weightIdeal Q lam i`, then
`X^(Λ_q)` divides the same combination of the monomials `X^(a + (Λ_q - Λ_p))`, where the
difference is `0` for `q ≤ p`. -/
theorem X_pow_dvd_of_sum_smul_word_mem {n : ℕ} (g : Fin n → k) {p q : ℕ} (hp : p ≤ l)
    (hq : q ≤ l) (h : ∑ a, g a • word Q lam i (a : ℕ) p q ∈ weightIdeal Q lam i) :
    X ^ lamSum lam i q ∣ ∑ a, g a • (X : k[X]) ^ ((a : ℕ) + (lamSum lam i q - lamSum lam i p)) := by
  rw [mem_weightIdeal] at h
  have h3 := h (onePos lam i q).kappa (onePos lam i p).kappa
  have h4 : polyRep Q lam i (∑ a, g a • word Q lam i (a : ℕ) p q)
      (onePos lam i q).kappa (onePos lam i p).kappa =
      ∑ a, g a • (X : k[X]) ^ ((a : ℕ) + (lamSum lam i q - lamSum lam i p)) := by
    rw [map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, Matrix.smul_apply, polyRep_word Q lam i a hp hq, Matrix.single_apply_same]
  rwa [h4, redWeight_onePos lam i hq] at h3

end Rep

end OneBlack

end StendhalAlgebra

namespace TensorProductAlgebra

section OneBlack

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) (i : I)

open StendhalTriple (onePos)

open StendhalAlgebra (idemAt dotAt upAt downAt path word)

/-- With `p` red strands on the left of the black strand, `Λ_p` dots on the black strand give
zero in `T^λ`. -/
theorem mk_dotAt_pow_mul_idemAt {p : ℕ} (hp : p ≤ l) :
    mk Q lam (dotAt Q lam i p ^ lamSum lam i p * idemAt Q lam i p) = 0 := by
  induction p with
  | zero =>
    rw [lamSum_zero, pow_zero, one_mul]
    exact idem_eq_zero_of_isViolated Q lam ((StendhalTriple.onePos_isViolated_iff hp).2 rfl)
  | succ p ih =>
    have hp' : p < l := hp
    rw [lamSum_succ lam i hp', pow_add, mul_assoc, ← StendhalAlgebra.downAt_mul_upAt Q lam i hp',
      ← mul_assoc, StendhalAlgebra.dotAt_pow_mul_downAt, ← StendhalAlgebra.idemAt_mul_upAt,
      ← mul_assoc, mul_assoc (downAt Q lam i p), map_mul, map_mul, ih (le_of_lt hp'), mul_zero,
      zero_mul]

/-- The diagram `y^a π_{qp}` is zero in `T^λ` when it has at least `Λ_q` dots. -/
theorem mk_word_eq_zero_of_le_top {a p q : ℕ} (hq : q ≤ l) (h : lamSum lam i q ≤ a) :
    mk Q lam (word Q lam i a p q) = 0 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [word, pow_add, ← StendhalAlgebra.idemAt_mul_path, ← mul_assoc,
    mul_assoc (dotAt Q lam i q ^ c), map_mul, map_mul, mk_dotAt_pow_mul_idemAt Q lam i hq,
    mul_zero, zero_mul]

/-- The diagram `y^a π_{qp}` is zero in `T^λ` when it has at least `Λ_p` dots. -/
theorem mk_word_eq_zero_of_le_bot {a p q : ℕ} (hp : p ≤ l) (h : lamSum lam i p ≤ a) :
    mk Q lam (word Q lam i a p q) = 0 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [StendhalAlgebra.word_eq_path_mul, ← StendhalAlgebra.path_mul_idemAt, mul_assoc,
    StendhalAlgebra.idemAt_mul_dotAt_pow, pow_add, mul_assoc (dotAt Q lam i p ^ c), map_mul,
    map_mul, mk_dotAt_pow_mul_idemAt Q lam i hp, mul_zero, mul_zero]

/-- The family `a ↦ y^a π_{qp}`, `a < min(Λ_p, Λ_q)`, of `T^λ`: the black strand moves from the
position with `p` red strands on its left, at the bottom, to the position with `q` red strands
on its left, at the top, and carries `a` dots. -/
noncomputable def oneBasis (p q : ℕ) (a : Fin (min (lamSum lam i p) (lamSum lam i q))) :
    TensorProductAlgebra Q lam ({i} : Multiset I) :=
  mk Q lam (word Q lam i a p q)

/-- The class of every diagram `y^a π_{qp}` in `T^λ` lies in the span of the family
`oneBasis Q lam i p q`. -/
theorem mk_word_mem_span (a : ℕ) {p q : ℕ} (hp : p ≤ l) (hq : q ≤ l) :
    mk Q lam (word Q lam i a p q) ∈ Submodule.span k (Set.range (oneBasis Q lam i p q)) := by
  by_cases h : a < min (lamSum lam i p) (lamSum lam i q)
  · exact Submodule.subset_span ⟨⟨a, h⟩, rfl⟩
  · rcases Nat.lt_or_ge a (lamSum lam i p) with h1 | h1
    · rw [mk_word_eq_zero_of_le_top Q lam i hq (by
        rcases Nat.lt_or_ge a (lamSum lam i q) with h2 | h2
        · exact absurd (lt_min h1 h2) h
        · exact h2)]
      exact Submodule.zero_mem _
    · rw [mk_word_eq_zero_of_le_bot Q lam i hp h1]
      exact Submodule.zero_mem _

/-- The elements `y^a π_{qp}`, `a < min(Λ_p, Λ_q)`, span `e(q) T^λ e(p)`. -/
theorem idem_mul_mul_idem_eq_iff {p q : ℕ} (hp : p ≤ l) (hq : q ≤ l)
    (x : TensorProductAlgebra Q lam ({i} : Multiset I)) :
    idem Q lam (onePos lam i q) * x * idem Q lam (onePos lam i p) = x ↔
      x ∈ Submodule.span k (Set.range (oneBasis Q lam i p q)) := by
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := mk_surjective Q lam x
    have h1 : idemAt Q lam i q * (idemAt Q lam i q * y * idemAt Q lam i p) * idemAt Q lam i p =
        idemAt Q lam i q * y * idemAt Q lam i p := by
      rw [← mul_assoc, ← mul_assoc, StendhalAlgebra.idemAt_mul_idemAt,
        mul_assoc _ _ (idemAt Q lam i p), StendhalAlgebra.idemAt_mul_idemAt]
    have h2 := StendhalAlgebra.mem_span_word Q lam i hp hq h1
    have h3 : ∀ z ∈ Submodule.span k (Set.range fun a => word Q lam i a p q),
        mk Q lam z ∈ Submodule.span k (Set.range (oneBasis Q lam i p q)) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨a, rfl⟩ := hz
        exact mk_word_mem_span Q lam i a hp hq
      | zero =>
        rw [map_zero]
        exact Submodule.zero_mem _
      | add x y _ _ hx hy =>
        rw [map_add]
        exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        rw [map_smul]
        exact Submodule.smul_mem _ c hx
    have h4 := h3 _ h2
    rw [map_mul, map_mul] at h4
    rw [← hx]
    exact h4
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      show mk Q lam (idemAt Q lam i q) * mk Q lam (word Q lam i a p q) *
        mk Q lam (idemAt Q lam i p) = mk Q lam (word Q lam i a p q)
      rw [← map_mul, ← map_mul, StendhalAlgebra.idemAt_mul_word, StendhalAlgebra.word_mul_idemAt]
    | zero => rw [mul_zero, zero_mul]
    | add x y _ _ hx hy => rw [mul_add, add_mul, hx, hy]
    | smul c x _ hx => rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hx]

/-- The element `y^a π_{qp}` of `T^λ` is homogeneous of degree `2 d_i a + d_i |Λ_q - Λ_p|`. -/
theorem oneBasis_mem_grading (c : I → I → ℤ) (d : I → ℤ) {p q : ℕ} (hp : p ≤ l) (hq : q ≤ l)
    (a : Fin (min (lamSum lam i p) (lamSum lam i q))) :
    oneBasis Q lam i p q a ∈ grading c d Q lam ({i} : Multiset I)
      (2 * d i * (a : ℕ) + d i * |(lamSum lam i q : ℤ) - lamSum lam i p|) :=
  mk_mem_grading Q lam c d (StendhalAlgebra.word_mem_grading Q lam i c d a hp hq)

/-- The elements `y^a π_{qp}`, `a < min(Λ_p, Λ_q)`, of `T^λ` are linearly independent. -/
theorem linearIndependent_oneBasis {p q : ℕ} (hp : p ≤ l) (hq : q ≤ l) :
    LinearIndependent k (oneBasis Q lam i p q) := by
  refine (@Fintype.linearIndependent_iff _ k (TensorProductAlgebra Q lam ({i} : Multiset I)) _ _
    Algebra.toModule _ _).2 fun g hg a₀ => ?_
  have h1 : mk Q lam (∑ a, g a • word Q lam i (a : ℕ) p q) = 0 := by
    rw [map_sum, ← hg]
    exact Finset.sum_congr rfl fun a _ => map_smul (mk Q lam) _ _
  have h2 := mem_of_mk_eq_zero Q lam (StendhalAlgebra.weightIdeal Q lam i)
    (fun s hs => StendhalAlgebra.idem_mem_weightIdeal Q lam i hs) h1
  have h3 := StendhalAlgebra.X_pow_dvd_of_sum_smul_word_mem Q lam i g hp hq h2
  rw [Polynomial.X_pow_dvd_iff] at h3
  have h5 := h3 ((a₀ : ℕ) + (lamSum lam i q - lamSum lam i p)) (by
    have h6 := a₀.2
    rw [lt_min_iff] at h6
    omega)
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single a₀] at h5
  · rwa [Polynomial.coeff_smul, Polynomial.coeff_X_pow, if_pos rfl, smul_eq_mul, mul_one] at h5
  · intro b _ hb
    rw [Polynomial.coeff_smul, Polynomial.coeff_X_pow, if_neg, smul_zero]
    intro h
    exact hb (Fin.ext (by omega))
  · intro h
    exact absurd (Finset.mem_univ _) h

end OneBlack

section OneBlackBasis

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) (i : I)

open StendhalTriple (onePos)

/-- Every triple with one black strand is `onePos lam i p` for exactly one `p ≤ l`. -/
theorem onePos_bijective :
    Function.Bijective fun p : Fin (l + 1) => onePos lam i (p : ℕ) :=
  ⟨fun p q h => Fin.ext (StendhalTriple.onePos_injective (Nat.le_of_lt_succ p.isLt)
      (Nat.le_of_lt_succ q.isLt) h),
    fun s => ⟨⟨s.pos, Nat.lt_succ_of_le s.pos_le⟩, s.eq_onePos.symm⟩⟩

/-- The idempotents of the positions of the black strand add up to `1`. -/
theorem sum_idem_onePos : ∑ p : Fin (l + 1), idem Q lam (onePos lam i (p : ℕ)) = 1 := by
  rw [← sum_idem Q lam]
  exact (onePos_bijective lam i).sum_comp fun s => idem Q lam s

/-- Multiplication with the idempotents of the positions `q₀` and `p₀` keeps `y^a π_{qp}` when
`q₀ = q` and `p₀ = p`, and kills it otherwise. -/
theorem idem_mul_oneBasis_mul_idem {p q p₀ q₀ : ℕ} (hp : p ≤ l) (hq : q ≤ l) (hp₀ : p₀ ≤ l)
    (hq₀ : q₀ ≤ l) (a : Fin (min (lamSum lam i p) (lamSum lam i q))) :
    idem Q lam (onePos lam i q₀) * oneBasis Q lam i p q a * idem Q lam (onePos lam i p₀) =
      if p = p₀ ∧ q = q₀ then oneBasis Q lam i p q a else 0 := by
  have h1 := (idem_mul_mul_idem_eq_iff Q lam i hp hq (oneBasis Q lam i p q a)).2
    (Submodule.subset_span ⟨a, rfl⟩)
  by_cases hq' : q = q₀
  · by_cases hp' : p = p₀
    · subst hq' hp'
      rw [if_pos ⟨rfl, rfl⟩, ← h1, ← mul_assoc, ← mul_assoc, idem_mul_idem,
        mul_assoc _ _ (idem Q lam _), mul_assoc _ _ (idem Q lam _), idem_mul_idem, ← mul_assoc]
    · rw [if_neg fun h => hp' h.1, ← h1, mul_assoc, mul_assoc, mul_assoc,
        idem_mul_idem_of_ne Q lam (fun h => hp' (StendhalTriple.onePos_injective hp hp₀ h)),
        mul_zero, mul_zero, mul_zero]
  · rw [if_neg fun h => hq' h.2, ← h1, ← mul_assoc, ← mul_assoc,
      idem_mul_idem_of_ne Q lam (fun h => hq' (StendhalTriple.onePos_injective hq₀ hq h).symm),
      zero_mul, zero_mul, zero_mul]

/-- The family of all elements `y^a π_{qp}` of `T^λ`, for the positions `p`, `q ≤ l` of the black
strand and `a < min(Λ_p, Λ_q)`. -/
noncomputable def oneFamily
    (x : Σ pq : Fin (l + 1) × Fin (l + 1), Fin (min (lamSum lam i pq.1) (lamSum lam i pq.2))) :
    TensorProductAlgebra Q lam ({i} : Multiset I) :=
  oneBasis Q lam i x.1.1 x.1.2 x.2

/-- The elements `y^a π_{qp}` of `T^λ`, for all positions `p`, `q`, are linearly independent. -/
theorem linearIndependent_oneFamily : LinearIndependent k (oneFamily Q lam i) :=
  linearIndependent_sigma_of_corners
    (fun pq : Fin (l + 1) × Fin (l + 1) => idem Q lam (onePos lam i (pq.2 : ℕ)))
    (fun pq => idem Q lam (onePos lam i (pq.1 : ℕ)))
    (fun pq a => oneBasis Q lam i pq.1 pq.2 a)
    (fun pq pq' a => by
      rw [idem_mul_oneBasis_mul_idem Q lam i (Nat.le_of_lt_succ pq.1.isLt)
        (Nat.le_of_lt_succ pq.2.isLt) (Nat.le_of_lt_succ pq'.1.isLt)
        (Nat.le_of_lt_succ pq'.2.isLt)]
      by_cases h : pq = pq'
      · rw [if_pos h, if_pos ⟨by rw [h], by rw [h]⟩]
      · rw [if_neg h, if_neg fun h' => h (Prod.ext (Fin.ext h'.1) (Fin.ext h'.2))])
    (fun pq => linearIndependent_oneBasis Q lam i (Nat.le_of_lt_succ pq.1.isLt)
      (Nat.le_of_lt_succ pq.2.isLt))

/-- The elements `y^a π_{qp}` span `T^λ`. -/
theorem span_range_oneFamily :
    Submodule.span k (Set.range (oneFamily Q lam i)) = ⊤ :=
  span_range_sigma_eq_top_of_corners
    (fun q : Fin (l + 1) => idem Q lam (onePos lam i (q : ℕ)))
    (fun p : Fin (l + 1) => idem Q lam (onePos lam i (p : ℕ)))
    (sum_idem_onePos Q lam i) (sum_idem_onePos Q lam i)
    (fun pq a => oneBasis Q lam i pq.1 pq.2 a)
    (fun pq x => (idem_mul_mul_idem_eq_iff Q lam i (Nat.le_of_lt_succ pq.1.isLt)
      (Nat.le_of_lt_succ pq.2.isLt) _).1 (by
        rw [← mul_assoc, ← mul_assoc, idem_mul_idem, mul_assoc _ _ (idem Q lam _),
          idem_mul_idem]))

/-- For one black strand with label `i` and red strands `λ_1, …, λ_ℓ`, the algebra `T^λ` is free
of rank `∑_{p, q ≤ ℓ} min(Λ_p, Λ_q)`, where `Λ_p = λ_1^i + ⋯ + λ_p^i`. -/
theorem free_and_finrank_oneBlack [Nontrivial k] :
    Module.Free k (TensorProductAlgebra Q lam ({i} : Multiset I)) ∧
      Module.finrank k (TensorProductAlgebra Q lam ({i} : Multiset I)) =
        ∑ p : Fin (l + 1), ∑ q : Fin (l + 1), min (lamSum lam i p) (lamSum lam i q) := by
  have h := free_and_finrank_of_sigma (k := k)
    (fun (pq : Fin (l + 1) × Fin (l + 1)) a => oneBasis Q lam i pq.1 pq.2 a)
    (linearIndependent_oneFamily Q lam i) (span_range_oneFamily Q lam i)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Fintype.card_fin _

end OneBlackBasis

end TensorProductAlgebra

end KLR
