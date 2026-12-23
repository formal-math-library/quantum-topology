import Canon.KLR.Flip
import Canon.Lemmas.KLR.Flip
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The flip of diagrams about a vertical axis

For a matrix `Q` with `Q j i (u, v) = Q i j (v, u)`, flipping a diagram about a vertical axis
and multiplying it by `-1` for each crossing of two strands of the same colour is an involution
`σ` of the Khovanov–Lauda–Rouquier algebra `R(ν)` (`KLRAlgebra.mirror`). It commutes with the
flip `ψ` about a horizontal axis (`KLRAlgebra.psi_mirror`). The matrix of a graph has this
symmetry.
-/

universe u v

open Finset

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k]

section Eval

variable {A : Type*} [Semiring A] [Algebra k A]

/-- Exchanging the two variables of a polynomial exchanges the two arguments of its value. -/
theorem evalTwo_rename_swap (p : MvPolynomial (Fin 2) k) (e : A) {x y : A} (h : Commute x y) :
    evalTwo (MvPolynomial.rename (Equiv.swap 0 1) p) e x y = evalTwo p e y x := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    have h0 : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m 0 = m 1 := by
      have := Finsupp.mapDomain_apply (Equiv.injective (Equiv.swap (0 : Fin 2) 1)) m 1
      rwa [Equiv.swap_apply_right] at this
    have h1 : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m 1 = m 0 := by
      have := Finsupp.mapDomain_apply (Equiv.injective (Equiv.swap (0 : Fin 2) 1)) m 0
      rwa [Equiv.swap_apply_left] at this
    rw [MvPolynomial.rename_monomial, evalTwo_monomial, evalTwo_monomial, h0, h1, mul_assoc,
      (h.pow_pow _ _).eq, ← mul_assoc]
  | add p q hp hq => rw [map_add, evalTwo_add, evalTwo_add, hp, hq]

/-- The divided difference is symmetric in its two outer arguments. -/
theorem divDiff_comm (p : MvPolynomial (Fin 2) k) (e : A) {x z : A} (y : A) (h : Commute x z) :
    divDiff p e x y z = divDiff p e z y x := by
  unfold divDiff
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [show m 0 - 1 - (m 0 - 1 - j) = j by omega, mul_assoc e, (h.pow_pow _ _).eq, ← mul_assoc]

end Eval

section Rev

variable {ν : Multiset I}

/-- The sequence `i` read from right to left. -/
def Seq.rev (i : Seq ν) : Seq ν :=
  ⟨i.1 ∘ (Fin.revPerm : Equiv.Perm (Fin (Multiset.card ν))), by
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
    exact i.2⟩

@[simp]
theorem Seq.rev_apply (i : Seq ν) (b : Fin (Multiset.card ν)) : i.rev b = i b.rev := rfl

@[simp]
theorem Seq.rev_rev (i : Seq ν) : i.rev.rev = i := by
  ext b
  simp

theorem Seq.rev_injective : Function.Injective (Seq.rev : Seq ν → Seq ν) := fun i j h => by
  rw [← Seq.rev_rev i, h, Seq.rev_rev]

/-- The pair of neighbouring strands that a flip about a vertical axis exchanges with the
`a`-th pair. -/
def revPair {n : ℕ} (a : Fin (n - 1)) : Fin (n - 1) := ⟨n - 2 - a.1, by have := a.2; omega⟩

theorem lo_revPair {n : ℕ} (a : Fin (n - 1)) : lo (revPair a) = (hi a).rev := by
  have := a.2
  ext
  simp only [lo_val, revPair, Fin.val_rev, hi_val]
  omega

theorem hi_revPair {n : ℕ} (a : Fin (n - 1)) : hi (revPair a) = (lo a).rev := by
  have := a.2
  ext
  simp only [hi_val, revPair, Fin.val_rev, lo_val]
  omega

@[simp]
theorem revPair_revPair {n : ℕ} (a : Fin (n - 1)) : revPair (revPair a) = a := by
  have := a.2
  ext
  simp only [revPair]
  omega

theorem Seq.swap_rev (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    (i.swap a).rev = i.rev.swap (revPair a) := by
  ext b
  simp only [Seq.rev_apply, Seq.swap_apply]
  rw [lo_revPair, hi_revPair, Equiv.swap_comm, ← Fin.rev_injective.swap_apply, Fin.rev_rev,
    Fin.rev_rev]

theorem Seq.rev_lo_revPair (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    i.rev (lo (revPair a)) = i (hi a) := by
  rw [Seq.rev_apply, lo_revPair, Fin.rev_rev]

theorem Seq.rev_hi_revPair (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    i.rev (hi (revPair a)) = i (lo a) := by
  rw [Seq.rev_apply, hi_revPair, Fin.rev_rev]

end Rev

section Sign

variable {ν : Multiset I}

open Classical in
/-- The sign `-1` for two equal colours and `1` for two different colours. -/
noncomputable def eqSign (k : Type v) [CommRing k] (x y : I) : k := if x = y then -1 else 1

theorem eqSign_of_eq {x y : I} (h : x = y) : eqSign k x y = -1 := if_pos h

theorem eqSign_of_ne {x y : I} (h : x ≠ y) : eqSign k x y = 1 := if_neg h

theorem eqSign_comm (x y : I) : eqSign k x y = eqSign k y x := by
  by_cases h : x = y
  · rw [eqSign_of_eq h, eqSign_of_eq h.symm]
  · rw [eqSign_of_ne h, eqSign_of_ne (Ne.symm h)]

theorem eqSign_mul_self (x y : I) : eqSign k x y * eqSign k x y = 1 := by
  by_cases h : x = y
  · rw [eqSign_of_eq h, neg_mul_neg, one_mul]
  · rw [eqSign_of_ne h, one_mul]

end Sign

section Mirror

variable (Q : I → I → MvPolynomial (Fin 2) k) (ν : Multiset I)

/-- The mirror image of a generator of `R(ν)` in a vertical axis: the strands are counted from
the right, and a crossing of two strands of the same colour changes its sign. -/
noncomputable def mirrorGen : Gen ν → KLRAlgebra Q ν
  | Sum3.in₀ i => idem Q i.rev
  | Sum3.in₁ (b, i) => dot Q b.rev i.rev
  | Sum3.in₂ (a, i) => eqSign k (i (lo a)) (i (hi a)) • cross Q (revPair a) i.rev

variable {ν}

theorem mirrorGen_rel (hQ : ∀ i j, Q j i = MvPolynomial.rename (Equiv.swap 0 1) (Q i j))
    ⦃p q : FreeAlgebra k (Gen ν)⦄ (h : Rel Q ν p q) :
    FreeAlgebra.lift k (mirrorGen Q ν) p = FreeAlgebra.lift k (mirrorGen Q ν) q := by
  have Fi : ∀ i, FreeAlgebra.lift k (mirrorGen Q ν) (idemF i) = idem Q i.rev :=
    fun i => by simp [idemF, mirrorGen]
  have Fd : ∀ b i, FreeAlgebra.lift k (mirrorGen Q ν) (dotF b i) = dot Q b.rev i.rev :=
    fun b i => by simp [dotF, mirrorGen]
  have Fc : ∀ a i, FreeAlgebra.lift k (mirrorGen Q ν) (crossF a i) =
      eqSign k (i (lo a)) (i (hi a)) • cross Q (revPair a) i.rev :=
    fun a i => by simp [crossF, mirrorGen]
  have rl : ∀ (a : Fin (Multiset.card ν - 1)) (i : Seq ν), i.rev (lo (revPair a)) = i (hi a) :=
    fun a i => Seq.rev_lo_revPair a i
  have rh : ∀ (a : Fin (Multiset.card ν - 1)) (i : Seq ν), i.rev (hi (revPair a)) = i (lo a) :=
    fun a i => Seq.rev_hi_revPair a i
  rcases h with ⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, i, rfl, rfl⟩ |
    ⟨a, i, rfl, rfl⟩ | ⟨a, b, i, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ |
    ⟨a, b, i, h, rfl, rfl⟩ | ⟨a, b, i, h1, h2, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ |
    ⟨a, i, h, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ |
    ⟨a, b, i, hab, h, rfl, rfl⟩ | ⟨a, b, i, hab, h1, h2, rfl, rfl⟩
  · simp only [map_mul, Fi]
    rw [idem_mul_idem]
  · simp only [map_mul, map_zero, Fi]
    exact idem_mul_idem_of_ne Q fun e => hij (Seq.rev_injective e)
  · rw [finsum_eq_sum_of_fintype, map_sum, map_one]
    simp only [Fi]
    rw [← sum_idem Q]
    exact Fintype.sum_equiv ⟨Seq.rev, Seq.rev, Seq.rev_rev, Seq.rev_rev⟩ _ _ fun i => rfl
  · simp only [map_mul, Fi, Fd]
    rw [idem_mul_dot_mul_idem]
  · simp only [map_mul, Fi, Fc]
    rw [Seq.swap_rev, mul_smul_comm, smul_mul_assoc, idem_mul_cross_mul_idem]
  · simp only [map_mul, Fd]
    rw [dot_mul_dot_comm]
  · simp only [map_mul, map_zero, Fc]
    rw [Seq.swap_rev, smul_mul_smul_comm,
      cross_mul_cross_of_eq Q (by rw [rl, rh]; exact h.symm), smul_zero]
  · simp only [map_mul, map_evalTwo, Fc, Fd, Fi]
    rw [Seq.swap_apply_lo, Seq.swap_apply_hi, eqSign_of_ne h, eqSign_of_ne (Ne.symm h), one_smul,
      one_smul, Seq.swap_rev, cross_mul_cross_of_ne Q (by rw [rl, rh]; exact Ne.symm h), rl, rh,
      lo_revPair, hi_revPair, hQ (i (lo a)) (i (hi a)),
      evalTwo_rename_swap _ _ (dot_mul_dot_comm Q _ _ _)]
  · -- distant crossings
    have hn := b.2
    have n1 : lo a ≠ lo b := fun e => by have := congrArg Fin.val e; simp at this; omega
    have n2 : lo a ≠ hi b := fun e => by have := congrArg Fin.val e; simp at this; omega
    have n3 : hi a ≠ lo b := fun e => by have := congrArg Fin.val e; simp at this; omega
    have n4 : hi a ≠ hi b := fun e => by have := congrArg Fin.val e; simp at this; omega
    simp only [map_mul, Fc]
    rw [Seq.swap_apply_of_ne i n1 n2, Seq.swap_apply_of_ne i n3 n4,
      Seq.swap_apply_of_ne i n1.symm n3.symm, Seq.swap_apply_of_ne i n2.symm n4.symm,
      Seq.swap_rev, Seq.swap_rev, smul_mul_smul_comm, smul_mul_smul_comm,
      mul_comm (eqSign k (i (lo b)) (i (hi b))),
      cross_mul_cross_far Q i.rev (a := revPair b) (b := revPair a) (by simp only [revPair]; omega)]
  · -- a dot away from the crossing
    simp only [map_mul, Fc, Fd]
    rw [Seq.swap_rev, smul_mul_assoc, mul_smul_comm,
      cross_mul_dot_far Q i.rev
        (fun e => h2 (Fin.rev_injective (e.trans (lo_revPair a))))
        (fun e => h1 (Fin.rev_injective (e.trans (hi_revPair a))))]
  · -- different colours, dot on the left strand
    simp only [map_mul, Fc, Fd]
    rw [← hi_revPair, ← lo_revPair, Seq.swap_rev, eqSign_of_ne h, one_smul,
      cross_mul_dot_hi_of_ne Q (by rw [rl, rh]; exact Ne.symm h)]
  · -- different colours, dot on the right strand
    simp only [map_mul, Fc, Fd]
    rw [← hi_revPair, ← lo_revPair, Seq.swap_rev, eqSign_of_ne h, one_smul,
      cross_mul_dot_lo_of_ne Q (by rw [rl, rh]; exact Ne.symm h)]
  · -- the same colour, dot on the left strand
    have hj : i.rev (lo (revPair a)) = i.rev (hi (revPair a)) := by rw [rl, rh]; exact h.symm
    simp only [map_mul, map_add, Fc, Fd, Fi]
    rw [← hi_revPair, ← lo_revPair, eqSign_of_eq h, neg_smul, one_smul, neg_mul, mul_neg,
      ← cross_mul_dot_hi_of_eq Q hj, neg_add, add_assoc, neg_add_cancel, add_zero]
  · -- the same colour, dot on the right strand
    have hj : i.rev (lo (revPair a)) = i.rev (hi (revPair a)) := by rw [rl, rh]; exact h.symm
    simp only [map_mul, map_add, Fc, Fd, Fi]
    rw [← hi_revPair, ← lo_revPair, eqSign_of_eq h, neg_smul, one_smul, neg_mul, mul_neg,
      cross_mul_dot_lo_of_eq Q hj, neg_add, add_assoc, neg_add_cancel, add_zero]
  · -- the braid relation without correction
    have hn := b.2
    have hb : lo b = hi a := Fin.ext (by simp [hab])
    have n1 : lo a ≠ lo b := fun e => by have := congrArg Fin.val e; simp at this; omega
    have n2 : lo a ≠ hi b := fun e => by have := congrArg Fin.val e; simp at this; omega
    have n4 : hi a ≠ hi b := fun e => by have := congrArg Fin.val e; simp at this; omega
    have e1 : (i.swap a) (lo b) = i (lo a) := by rw [hb, Seq.swap_apply_hi]
    have e2 : (i.swap a) (hi b) = i (hi b) := Seq.swap_apply_of_ne i n2.symm n4.symm
    have e3 : ((i.swap a).swap b) (lo a) = i (hi a) := by
      rw [Seq.swap_apply_of_ne _ n1 n2, Seq.swap_apply_lo]
    have e4 : ((i.swap a).swap b) (hi a) = i (hi b) := by
      rw [← hb, Seq.swap_apply_lo, e2]
    have e5 : (i.swap b) (lo a) = i (lo a) := Seq.swap_apply_of_ne i n1 n2
    have e6 : (i.swap b) (hi a) = i (hi b) := by rw [← hb, Seq.swap_apply_lo]
    have e7 : ((i.swap b).swap a) (lo b) = i (lo a) := by rw [hb, Seq.swap_apply_hi, e5]
    have e8 : ((i.swap b).swap a) (hi b) = i (hi a) := by
      rw [Seq.swap_apply_of_ne _ n2.symm n4.symm, Seq.swap_apply_hi, hb]
    have hab' : (revPair a).1 = (revPair b).1 + 1 := by simp only [revPair]; omega
    have hc : ¬ (i.rev (lo (revPair b)) = i.rev (hi (revPair a)) ∧
        i.rev (lo (revPair b)) ≠ i.rev (hi (revPair b))) := by
      rw [rl, rh, rh, hb]
      exact fun ⟨c1, c2⟩ => h ⟨c1.symm, fun c3 => c2 (c1.trans c3)⟩
    simp only [map_mul, Fc]
    rw [e1, e2, e3, e4, e5, e6, e7, e8, hb, Seq.swap_rev, Seq.swap_rev, Seq.swap_rev,
      Seq.swap_rev, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, smul_mul_smul_comm, braid Q i.rev hab' hc]
    congr 1
    ring
  · -- the braid relation with its correction
    have hn := b.2
    have hb : lo b = hi a := Fin.ext (by simp [hab])
    have n1 : lo a ≠ lo b := fun e => by have := congrArg Fin.val e; simp at this; omega
    have n2 : lo a ≠ hi b := fun e => by have := congrArg Fin.val e; simp at this; omega
    have n4 : hi a ≠ hi b := fun e => by have := congrArg Fin.val e; simp at this; omega
    have e1 : (i.swap a) (lo b) = i (lo a) := by rw [hb, Seq.swap_apply_hi]
    have e2 : (i.swap a) (hi b) = i (hi b) := Seq.swap_apply_of_ne i n2.symm n4.symm
    have e3 : ((i.swap a).swap b) (lo a) = i (hi a) := by
      rw [Seq.swap_apply_of_ne _ n1 n2, Seq.swap_apply_lo]
    have e4 : ((i.swap a).swap b) (hi a) = i (hi b) := by
      rw [← hb, Seq.swap_apply_lo, e2]
    have e5 : (i.swap b) (lo a) = i (lo a) := Seq.swap_apply_of_ne i n1 n2
    have e6 : (i.swap b) (hi a) = i (hi b) := by rw [← hb, Seq.swap_apply_lo]
    have e7 : ((i.swap b).swap a) (lo b) = i (lo a) := by rw [hb, Seq.swap_apply_hi, e5]
    have e8 : ((i.swap b).swap a) (hi b) = i (hi a) := by
      rw [Seq.swap_apply_of_ne _ n2.symm n4.symm, Seq.swap_apply_hi, hb]
    have hab' : (revPair a).1 = (revPair b).1 + 1 := by simp only [revPair]; omega
    have c1 : i.rev (lo (revPair b)) = i.rev (hi (revPair a)) := by rw [rl, rh]; exact h1.symm
    have c2 : i.rev (lo (revPair b)) ≠ i.rev (hi (revPair b)) := by
      rw [rl, rh, hb, ← h1]; exact h2
    simp only [map_mul, map_add, map_divDiff, Fc, Fd, Fi]
    rw [e1, e2, e3, e4, e5, e6, e7, e8, hb, Seq.swap_rev, Seq.swap_rev, Seq.swap_rev,
      Seq.swap_rev, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, smul_mul_smul_comm, braid_of_eq Q hab' c1 c2, rl, rh, hb,
      lo_revPair, hi_revPair, hi_revPair, hb, ← h1,
      divDiff_comm _ _ _ (dot_mul_dot_comm Q _ _ _), eqSign_of_ne h2,
      eqSign_of_ne (Ne.symm h2), eqSign_of_eq rfl, one_mul, mul_one, neg_smul, one_smul,
      neg_smul, one_smul, neg_add, add_assoc, neg_add_cancel, add_zero]

/-- The flip `σ` of diagrams about a vertical axis, with the sign `-1` for each crossing of two
strands of the same colour, for a matrix with `Q j i (u, v) = Q i j (v, u)`. -/
noncomputable def mirror (hQ : ∀ i j, Q j i = MvPolynomial.rename (Equiv.swap 0 1) (Q i j)) :
    KLRAlgebra Q ν →ₐ[k] KLRAlgebra Q ν :=
  lift Q (mirrorGen Q ν) (mirrorGen_rel Q hQ)

variable (hQ : ∀ i j, Q j i = MvPolynomial.rename (Equiv.swap 0 1) (Q i j))

@[simp]
theorem mirror_idem (i : Seq ν) : mirror Q hQ (idem Q i) = idem Q i.rev :=
  lift_idem Q _ _ i

@[simp]
theorem mirror_dot (b : Fin (Multiset.card ν)) (i : Seq ν) :
    mirror Q hQ (dot Q b i) = dot Q b.rev i.rev :=
  lift_dot Q _ _ b i

theorem mirror_cross (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    mirror Q hQ (cross Q a i) = eqSign k (i (lo a)) (i (hi a)) • cross Q (revPair a) i.rev :=
  lift_cross Q _ _ a i

/-- `σ` is an involution. -/
theorem mirror_mirror (x : KLRAlgebra Q ν) : mirror Q hQ (mirror Q hQ x) = x := by
  have h : (mirror Q hQ).comp (mirror Q hQ) = AlgHom.id k (KLRAlgebra Q ν) := by
    refine hom_ext Q (fun i => ?_) (fun b i => ?_) (fun a i => ?_)
    · rw [AlgHom.comp_apply, mirror_idem, mirror_idem, Seq.rev_rev, AlgHom.id_apply]
    · rw [AlgHom.comp_apply, mirror_dot, mirror_dot, Seq.rev_rev, Fin.rev_rev, AlgHom.id_apply]
    · rw [AlgHom.comp_apply, mirror_cross, map_smul, mirror_cross, Seq.rev_lo_revPair,
        Seq.rev_hi_revPair, eqSign_comm (i (hi a)), smul_smul, eqSign_mul_self, one_smul,
        revPair_revPair, Seq.rev_rev, AlgHom.id_apply]
  exact DFunLike.congr_fun h x

/-- `σ` commutes with the flip `ψ` about a horizontal axis. -/
theorem psi_mirror (x : KLRAlgebra Q ν) :
    psi Q ν (mirror Q hQ x) = mirror Q hQ (psi Q ν x) := by
  obtain ⟨p, rfl⟩ := mk_surjective Q x
  induction p using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, AlgHom.commutes, psi_algebraMap, AlgHom.commutes]
  | grade1 g =>
    rcases g with i | ⟨b, i⟩ | ⟨a, i⟩
    · change psi Q ν (mirror Q hQ (idem Q i)) = mirror Q hQ (psi Q ν (idem Q i))
      rw [mirror_idem, psi_idem, psi_idem, mirror_idem]
    · change psi Q ν (mirror Q hQ (dot Q b i)) = mirror Q hQ (psi Q ν (dot Q b i))
      rw [mirror_dot, psi_dot, psi_dot, mirror_dot]
    · change psi Q ν (mirror Q hQ (cross Q a i)) = mirror Q hQ (psi Q ν (cross Q a i))
      rw [mirror_cross, map_smul, psi_cross, psi_cross, mirror_cross, Seq.swap_apply_lo,
        Seq.swap_apply_hi, eqSign_comm (i (hi a)), Seq.swap_rev]
  | mul p q hp hq => rw [map_mul, map_mul, psi_mul, psi_mul, hp, hq, map_mul]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq, map_add]

end Mirror

/-- The matrix of a graph satisfies `Q j i (u, v) = Q i j (v, u)`. -/
theorem graphDatum_rename_swap (G : SimpleGraph I) (i j : I) :
    graphDatum (k := k) G j i = MvPolynomial.rename (Equiv.swap 0 1) (graphDatum G i j) := by
  by_cases hij : i = j
  · subst hij
    simp [graphDatum]
  · by_cases h : G.Adj i j
    · simp [graphDatum, hij, Ne.symm hij, h, h.symm, add_comm]
    · have h' : ¬ G.Adj j i := fun c => h c.symm
      simp [graphDatum, hij, Ne.symm hij, h, h']

end KLRAlgebra
