import Canon.KLR.CupCap
import Canon.Lemmas.KLR.CupCapExamples
import Canon.Lemmas.KLR.NilHeckeTwoStrands
import Canon.Lemmas.KLR.StendhalDividedIdempotent
import Mathlib.Tactic.FinCases

/-!
# A representation on the middle arrangement of two red and two black strands

With one label, two black strands and two red strands of weight at least `2`, the diagrams act
on a plane: the arrangements other than that with the black strands between the red ones act as
zero, and on this one the nilHecke algebra of two strands acts on the polynomials in one
variable `x` with `x² = 0`. The box of `L_μ` for the weight `2` fixes the constant.

## Main definitions

* `FoamCat.Webster.MiddleRep.rep`: the representation.
-/

universe u v

namespace FoamCat.Webster.MiddleRep

open KLR KLR.CupCap QuantumGroup
open KLRAlgebra (lo hi)

variable {I : Type u} [Subsingleton I] {k : Type v} [CommRing k]
  (Q : I → I → MvPolynomial (Fin 2) k) {lam : Fin 2 → I → ℕ} {ν : Multiset I}
  (hν : Multiset.card ν = 2) (h0 : ∀ i, 2 ≤ lam 0 i) (h1 : ∀ i, 2 ≤ lam 1 i)

/-- The black strands are between the red ones. -/
def IsMiddle (s : StendhalTriple lam ν) : Prop :=
  (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card ν

/-- There is one arrangement with the black strands between the red ones. -/
theorem existsUnique_isMiddle : ∃! s : StendhalTriple lam ν, IsMiddle s := by
  obtain ⟨q⟩ := KLRAlgebra.Seq.nonempty ν
  refine ⟨⟨q, ⟨![0, Fin.last _], Fin.monotone_iff_le_succ.2 fun a => by
    obtain rfl := Subsingleton.elim a 0; exact Fin.zero_le _⟩⟩, ⟨rfl, rfl⟩, fun t ht => ?_⟩
  refine StendhalTriple.ext (Subtype.ext (funext fun a => Subsingleton.elim _ _))
    (OrderHom.ext _ _ (funext fun m => Fin.ext ?_))
  fin_cases m
  · exact ht.1
  · exact ht.2

variable (k) in
/-- Multiplication by the variable. -/
def X : Matrix (Fin 2) (Fin 2) k := Matrix.of ![![0, 0], ![1, 0]]

variable (k) in
/-- The divided difference. -/
def P : Matrix (Fin 2) (Fin 2) k := Matrix.of ![![0, 1], ![0, 0]]

open Classical in
/-- The values on the generating diagrams. -/
noncomputable def value : StendhalAlgebra.Gen lam ν → Matrix (Fin 2) (Fin 2) k :=
  Sum.elim (fun s => if IsMiddle s then 1 else 0)
    (Sum.elim (fun x => if IsMiddle x.2 then (if (x.1 : ℕ) = 0 then X k else -X k) else 0)
      (Sum.elim (fun x => if IsMiddle x.1.2 then P k else 0)
        (Sum.elim (fun _ => 0) fun _ => 0)))

/-- The square of the variable is zero. -/
theorem X_mul_X : X k * X k = 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two]

/-- The square of the divided difference is zero. -/
theorem P_mul_P : P k * P k = 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]

/-- The relation of the nilHecke algebra. -/
theorem P_mul_X : P k * X k = 1 - X k * P k := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [P, X, Matrix.mul_apply, Fin.sum_univ_two]

/-- A power at least two of the variable or of its negative is zero. -/
theorem pow_eq_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) : X k ^ n = 0 ∧ (-X k) ^ n = 0 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨?_, ?_⟩ <;> rw [pow_add, pow_two]
  · rw [X_mul_X, zero_mul]
  · rw [neg_mul_neg, X_mul_X, zero_mul]

include hν h0 h1 in
/-- The values satisfy the local relations. -/
theorem value_rel {p q : FreeAlgebra k (StendhalAlgebra.Gen lam ν)}
    (h : StendhalAlgebra.Rel Q lam ν p q) :
    FreeAlgebra.lift k (value (k := k) (lam := lam) (ν := ν)) p =
      FreeAlgebra.lift k (value (k := k) (lam := lam) (ν := ν)) q := by
  classical
  obtain ⟨s₀, hs₀, huniq⟩ := existsUnique_isMiddle (lam := lam) (ν := ν)
  have hswap : ∀ (s : StendhalTriple lam ν) a, s.swap a = s := fun s a =>
    StendhalTriple.swap_eq_self (Subsingleton.elim _ _)
  have hfin : ∀ a : Fin (Multiset.card ν), (a : ℕ) = 0 ∨ (a : ℕ) = 1 := fun a => by omega
  have hlo : ∀ a : Fin (Multiset.card ν - 1), (lo a : ℕ) = 0 ∧ (hi a : ℕ) = 1 := fun a => by
    refine ⟨?_, ?_⟩ <;> simp [lo, hi] <;> omega
  rcases h with h | h | h | h
  · rcases h with ⟨s, rfl, rfl⟩ | ⟨s, t, hst, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, s, rfl, rfl⟩ |
      ⟨a, s, ha, rfl, rfl⟩ | ⟨m, s, t, hm, rfl, rfl⟩ | ⟨m, s, t, hm, rfl, rfl⟩
    · by_cases hs : IsMiddle s <;> simp [StendhalAlgebra.idemF, value, hs, Sum3.in₀]
    · simp only [StendhalAlgebra.idemF, map_mul, map_zero, FreeAlgebra.lift_ι_apply, value,
        Sum.elim_inl, Sum3.in₀]
      split_ifs with a b <;> first
        | exact absurd ((huniq s a).trans (huniq t b).symm) hst
        | simp
    · have := Fintype.ofFinite (StendhalTriple lam ν)
      rw [finsum_eq_sum_of_fintype, map_sum, map_one,
        Finset.sum_eq_single_of_mem s₀ (Finset.mem_univ _)]
      · simp [StendhalAlgebra.idemF, value, hs₀, Sum3.in₀]
      · intro s _ hs
        have : ¬IsMiddle s := fun h => hs (huniq s h)
        simp [StendhalAlgebra.idemF, value, this, Sum3.in₀]
    all_goals simp [StendhalAlgebra.idemF, StendhalAlgebra.dotF, StendhalAlgebra.crossF,
      StendhalAlgebra.upF, StendhalAlgebra.downF, value, hswap, Sum3.in₀, Sum3.in₁, Sum3.in₂]
    all_goals (split_ifs <;> simp_all)
  · rcases h with ⟨a, b, s, rfl, rfl⟩ | ⟨a, b, s, ha, hb1, hb2, rfl, rfl⟩ |
      ⟨a, b, s, ha, hb, hab, -⟩ | ⟨b, m, s, t, hm, rfl, rfl⟩ | ⟨b, m, s, t, hm, rfl, rfl⟩ |
      ⟨a, m, s, t, hm, hm', hs, ht, rfl, rfl⟩ | ⟨a, m, s, t, hm, hm', hs, ht, rfl, rfl⟩ |
      ⟨m, m', s, t, t', u, e1, e2, e3, e4, hne, rfl, rfl⟩ |
      ⟨m, m', s, t, t', u, e1, e2, e3, e4, hne, rfl, rfl⟩ |
      ⟨m, m', s, t, t', u, e1, e2, e3, e4, hne, rfl, rfl⟩
    · simp only [StendhalAlgebra.dotF, map_mul, FreeAlgebra.lift_ι_apply, value, Sum3.in₁,
        Sum.elim_inr, Sum.elim_inl]
      split_ifs <;> simp
    · exfalso
      rcases hfin b with e | e
      · exact hb1 (Fin.ext (e.trans (hlo a).1.symm))
      · exact hb2 (Fin.ext (e.trans (hlo a).2.symm))
    · exact absurd (Fin.ext (by omega)) hab
    all_goals simp [StendhalAlgebra.dotF, StendhalAlgebra.crossF,
      StendhalAlgebra.upF, StendhalAlgebra.downF, value, Sum3.in₀, Sum3.in₁, Sum3.in₂]
  · rcases h with ⟨a, s, ha, hne, -⟩ | ⟨a, s, ha, hne, -⟩ | ⟨a, s, ha, -, rfl, rfl⟩ |
      ⟨a, s, ha, -, rfl, rfl⟩ | ⟨a, s, ha, -, rfl, rfl⟩ | ⟨a, s, ha, hne, -⟩ |
      ⟨a, b, s, ha, hb, hab, -⟩ | ⟨a, b, s, ha, hb, hab, -⟩
    · exact absurd (Subsingleton.elim _ _) hne
    · exact absurd (Subsingleton.elim _ _) hne
    · simp only [StendhalAlgebra.crossF, StendhalAlgebra.dotF, StendhalAlgebra.idemF, map_add,
        map_mul, FreeAlgebra.lift_ι_apply, value, Sum3.in₀, Sum3.in₁, Sum3.in₂, Sum.elim_inr,
        Sum.elim_inl, hlo]
      split_ifs <;> simp_all [P_mul_X]
      abel
    · simp only [StendhalAlgebra.crossF, StendhalAlgebra.dotF, StendhalAlgebra.idemF, map_add,
        map_mul, FreeAlgebra.lift_ι_apply, value, Sum3.in₀, Sum3.in₁, Sum3.in₂, Sum.elim_inr,
        Sum.elim_inl, hlo]
      split_ifs <;> simp_all [P_mul_X]
    · simp [StendhalAlgebra.crossF, value, hswap, Sum3.in₀, Sum3.in₂, P_mul_P]
    · exact absurd (Subsingleton.elim _ _) hne
    · have := congrArg Fin.val hab; simp [lo, hi] at this; omega
    · have := congrArg Fin.val hab; simp [lo, hi] at this; omega
  · rcases h with ⟨m, s, t, hm, rfl, rfl⟩ | ⟨m, s, t, hm, rfl, rfl⟩ |
      ⟨a, m, s, t, u, e1, e2, e3, e4, hs, hu, -, rfl, rfl⟩ |
      ⟨a, m, s, t, u, e1, e2, e3, e4, hs, hu, -, rfl, rfl⟩ |
      ⟨a, m, r, s, t, e1, e2, e3, e4, hr, ht, -, hne, -⟩ |
      ⟨a, m, r, s, t, e1, e2, e3, e4, hr, ht, -, -, rfl, rfl⟩
    · have key : IsMiddle s → (hm.strand : ℕ) = 0 ∧ m = 0 := fun hs => by
        have := hm.2.1
        have := (t.kappa m).isLt
        have h2 : m = 0 ∨ m = 1 := by omega
        rcases h2 with rfl | rfl
        · exact ⟨hs.1, rfl⟩
        · have := hs.2; omega
      simp only [StendhalAlgebra.downF, StendhalAlgebra.upF, StendhalAlgebra.dotF,
        StendhalAlgebra.idemF, map_mul, map_pow, FreeAlgebra.lift_ι_apply, value, Sum3.in₀,
        Sum3.in₁, Sum3.in₂, Sum.elim_inr, Sum.elim_inl, zero_mul]
      by_cases hs : IsMiddle s
      · obtain ⟨e, rfl⟩ := key hs
        rw [if_pos hs, if_pos hs, if_pos e, (pow_eq_zero_of_two_le (h0 _)).1, zero_mul]
      · rw [if_neg hs, if_neg hs, mul_zero]
    · have key : IsMiddle t → (hm.strand : ℕ) ≠ 0 ∧ m = 1 := fun ht => by
        have hms := hm.2.1
        have h2 : m = 0 ∨ m = 1 := by omega
        rcases h2 with rfl | rfl
        · have := ht.1; omega
        · have := ht.2
          exact ⟨by show (s.kappa 1 : ℕ) ≠ 0; omega, rfl⟩
      simp only [StendhalAlgebra.downF, StendhalAlgebra.upF, StendhalAlgebra.dotF,
        StendhalAlgebra.idemF, map_mul, map_pow, FreeAlgebra.lift_ι_apply, value, Sum3.in₀,
        Sum3.in₁, Sum3.in₂, Sum.elim_inr, Sum.elim_inl, zero_mul]
      by_cases ht : IsMiddle t
      · obtain ⟨e, rfl⟩ := key ht
        rw [if_pos ht, if_pos ht, if_neg e, (pow_eq_zero_of_two_le (h1 _)).2, zero_mul]
      · rw [if_neg ht, if_neg ht, mul_zero]
    · simp [StendhalAlgebra.upF, value, Sum3.in₁, Sum3.in₂]
    · simp [StendhalAlgebra.downF, value, Sum3.in₂]
    · exact absurd (Subsingleton.elim _ _) hne
    · have hs : ¬IsMiddle s := fun h => by
        have h1 := e1.2.1
        have h2 := e2.2.1
        have h3 := (t.kappa m).isLt
        have h4 : m = 0 ∨ m = 1 := by omega
        rcases h4 with rfl | rfl <;> [have := h.1; have := h.2] <;> omega
      simp [StendhalAlgebra.upF, StendhalAlgebra.downF, StendhalAlgebra.idemF, value, hs,
        Sum3.in₀, Sum3.in₁, Sum3.in₂]

/-- The representation of the algebra of local relations. -/
noncomputable def stendhalRep : StendhalAlgebra Q lam ν →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k value, fun _ _ h => value_rel Q hν h0 h1 h⟩

/-- The value on a generator. -/
theorem stendhalRep_gen (g : StendhalAlgebra.Gen lam ν) :
    stendhalRep Q hν h0 h1 (StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g)) = value g :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- The representation: a violated arrangement has a black strand left of the first red one. -/
noncomputable def rep : TensorProductAlgebra Q lam ν →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  RingQuot.liftAlgHom k ⟨stendhalRep Q hν h0 h1, fun p q h => by
    obtain ⟨s, ⟨a, ha⟩, rfl, rfl⟩ := h
    have hs : ¬IsMiddle s := fun h => by have := ha 0; have := h.1; omega
    rw [map_zero]
    exact (stendhalRep_gen Q hν h0 h1 _).trans (if_neg hs)⟩

/-- The value on a class. -/
theorem rep_mk (x : StendhalAlgebra Q lam ν) :
    rep Q hν h0 h1 (TensorProductAlgebra.mk Q lam x) = stendhalRep Q hν h0 h1 x :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

/-- The representation read through the reflection of diagrams. -/
noncomputable def flippedRep :
    TensorProductAlgebra Q lam ν →ₐ[k] (Matrix (Fin 2) (Fin 2) k)ᵐᵒᵖ :=
  (AlgHom.op (rep Q hν h0 h1)).comp (TensorProductAlgebra.flipHom Q lam)

/-- Reflected diagrams act as the diagrams do, in the opposite order. -/
theorem flippedRep_gen (g : StendhalAlgebra.Gen lam ν) :
    flippedRep Q hν h0 h1 (TensorProductAlgebra.mk Q lam
      (StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g))) = MulOpposite.op (value g) := by
  refine congrArg MulOpposite.op ((congrArg (rep Q hν h0 h1)
    (TensorProductAlgebra.flip_mk Q lam (StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g)))).trans
      ((rep_mk Q hν h0 h1 _).trans ?_))
  rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · exact (congrArg _ (StendhalAlgebra.flip_idem Q lam s)).trans (stendhalRep_gen Q hν h0 h1 _)
  · exact (congrArg _ (StendhalAlgebra.flip_dot Q lam a s)).trans (stendhalRep_gen Q hν h0 h1 _)
  · refine (congrArg _ (StendhalAlgebra.flip_cross Q lam a s h)).trans
      ((stendhalRep_gen Q hν h0 h1 _).trans ?_)
    exact congrArg (value (k := k)) (congrArg (fun x => Sum.inr (Sum.inr (Sum.inl x))) (Subtype.ext
      (Prod.ext rfl (StendhalTriple.swap_eq_self (Subsingleton.elim _ _)))))
  · exact (congrArg _ (StendhalAlgebra.flip_up Q lam h)).trans (stendhalRep_gen Q hν h0 h1 _)
  · exact (congrArg _ (StendhalAlgebra.flip_down Q lam h)).trans (stendhalRep_gen Q hν h0 h1 _)

section Degrees

variable (C : CartanDatum I) (D : ℕ) (i : I)

/-- The matrices of one degree: the variable has the degree of a dot. -/
def degreePart (n : ℤ) : Submodule k (Matrix (Fin 2) (Fin 2) k) where
  carrier := {x | ∀ a b : Fin 2, (2 * symmetrizer C D i) * ((a : ℤ) - b) ≠ n → x a b = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hx hy a b h := by rw [Matrix.add_apply, hx a b h, hy a b h, add_zero]
  smul_mem' r x hx a b h := by rw [Matrix.smul_apply, hx a b h, smul_zero]

/-- The representation keeps degrees. -/
theorem rep_mem_degreePart {n : ℤ} {x : TensorProductAlgebra Q lam ν}
    (hx : x ∈ TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q lam ν n) :
    rep Q hν h0 h1 x ∈ degreePart (k := k) C D i n := by
  classical
  have hc : ∀ a b : I, form C D a b = 2 * symmetrizer C D i := fun a b => by
    rw [Subsingleton.elim a i, Subsingleton.elim b i]
    exact (fact_form_self C D).out i
  refine TensorProductAlgebra.map_mem_of_mem_grading Q lam _ _ _ (degreePart (k := k) C D i)
    ?_ ?_ ?_ hx
  · intro a b h
    exact Matrix.one_apply_ne fun e => h (by rw [e, sub_self, mul_zero])
  · intro m n x y hx hy a b h
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hm : (2 * symmetrizer C D i) * ((a : ℤ) - c) = m
    · rw [hy c b fun hn => h (by rw [← hm, ← hn]; ring), mul_zero]
    · rw [hx a c hm, zero_mul]
  · intro g
    rw [rep_mk, stendhalRep_gen]
    rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
    · by_cases hs : IsMiddle s
      · intro a b h
        simp only [value, Sum.elim_inl, if_pos hs]
        exact Matrix.one_apply_ne fun e => h (by rw [e, sub_self, mul_zero]; rfl)
      · simp only [value, Sum.elim_inl, if_neg hs]
        exact Submodule.zero_mem _
    · have hX : X k ∈ degreePart (k := k) C D i
          (StendhalAlgebra.genDegree (form C D) (symmetrizer C D) lam (Sum.inr (Sum.inl (a, s)))) := by
        intro x y h
        fin_cases x <;> fin_cases y <;> simp [X] at h ⊢
        exact (h (by simp [StendhalAlgebra.genDegree, Subsingleton.elim (s.seq a) i])).elim
      simp only [value, Sum.elim_inr, Sum.elim_inl]
      split_ifs
      · exact hX
      · exact Submodule.neg_mem _ hX
      · exact Submodule.zero_mem _
    · simp only [value, Sum.elim_inr, Sum.elim_inl]
      split_ifs
      · intro x y h'
        fin_cases x <;> fin_cases y <;> simp [P] at h' ⊢
        exact (h' (by simp [StendhalAlgebra.genDegree, hc])).elim
      · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _

end Degrees

section Box

variable {k' : Type v} [Field k'] (C : CartanDatum I) (Q' : I → I → MvPolynomial (Fin 2) k')
  (i : I) (mu : I → ℕ)

/-- For the weight `2` the box is the reflection of a dot times a crossing, so it acts as the
divided difference times the variable. -/
theorem rep_boxIdem (hν' : Multiset.card (content C [i] fun _ => 2) = 2) (hmu : ∀ a, 2 ≤ mu a) :
    rep (lam := ![fun _ => 2, mu]) Q' hν' (fun _ => le_rfl) hmu
      (boxIdem C Q' [i] (fun _ => 2) mu) = P k' * X k' := by
  classical
  let lam : Fin 2 → I → ℕ := ![fun _ => 2, mu]
  let w : List (I × ℕ) := extremalSequence C [i] fun _ => ((2 : ℕ) : ℤ)
  let κ := redPlaces C [i] (fun _ => 2)
  let b := StendhalAlgebra.dividedIdem.block w κ
  let ν : Fin 3 → Multiset I := fun j => KLRAlgebra.divContent (b j)
  obtain ⟨q₀⟩ := KLRAlgebra.Seq.nonempty (ν 1)
  obtain ⟨s, hs, -⟩ := StendhalAlgebra.ofTensorKLR.exists_mem_splitTriples (lam := lam)
    (ν := ν) fun j => (KLRAlgebra.Seq.nonempty (ν j)).some
  have huniq : ∀ t ∈ StendhalAlgebra.ofTensorKLR.splitTriples lam ν, t = s := fun t ht =>
    StendhalAlgebra.ofTensorKLR.eq_of_mem_splitTriples hs ht fun j a => Subsingleton.elim _ _
  have hbl := StendhalAlgebra.ofTensorKLR.isBlock_splitTriples lam ν 1
  have hν2 : (2 : ℕ) • ({i} : Multiset I) = ν 1 := (add_zero (2 • ({i} : Multiset I))).symm
  let a' : Fin (Multiset.card (ν 1) - 1) := ⟨0, by rw [← hν2]; simp⟩
  have hD : ∃ (a : Fin (Multiset.card (∑ j, ν j) - 1)) (h : s.Adjacent a),
      StendhalAlgebra.dividedIdem Q' lam w κ = StendhalAlgebra.dot Q' lam (lo a) s *
        StendhalAlgebra.cross Q' lam a s h := by
    have hx : (fun j => KLRAlgebra.dividedSeqIdem Q' (b j)) =
        Pi.mulSingle (M := fun j => KLRAlgebra Q' (ν j)) (1 : Fin 3)
          (KLRAlgebra.dot Q' (lo a') q₀ * KLRAlgebra.cross Q' a' q₀) := by
      funext j
      fin_cases j
      · exact (Pi.mulSingle_eq_of_ne (M := fun j => KLRAlgebra Q' (ν j)) (i := (1 : Fin 3))
          (i' := (0 : Fin 3)) (by decide) _).symm
      · exact (KLRAlgebra.dividedSeqIdem_singleton Q' _).trans
          ((KLRAlgebra.dot_lo_mul_cross_eq_congr_nilIdem_two Q' i hν2 a' q₀).symm.trans
            (Pi.mulSingle_eq_same (M := fun j => KLRAlgebra Q' (ν j)) (1 : Fin 3) _).symm)
      · exact (Pi.mulSingle_eq_of_ne (M := fun j => KLRAlgebra Q' (ν j)) (i := (1 : Fin 3))
          (i' := (2 : Fin 3)) (by decide) _).symm
    refine ⟨StendhalAlgebra.blockPair _ hbl.le a', hbl.adjacent s hs a', ?_⟩
    change StendhalAlgebra.ofTensorKLR Q' lam ν
      (PiTensorProduct.tprod k' fun j => KLRAlgebra.dividedSeqIdem Q' (b j)) = _
    rw [hx, StendhalAlgebra.ofTensorKLR_mulSingle, map_mul]
    change StendhalAlgebra.blockHom Q' hbl _ * StendhalAlgebra.blockHom Q' hbl _ = _
    rw [StendhalAlgebra.blockHom_dot, StendhalAlgebra.blockHom_cross]
    have hs' := (StendhalAlgebra.mem_blockTriples
      (S := StendhalAlgebra.ofTensorKLR.splitTriples lam ν) (hp := hbl.le) (i := q₀) (s := s)).2
        ⟨hs, fun a => Subsingleton.elim _ _⟩
    rw [Finset.sum_eq_single_of_mem s hs' fun t ht hts =>
        absurd (huniq t (StendhalAlgebra.mem_blockTriples.1 ht).1) hts,
      Finset.sum_eq_single_of_mem ⟨s, hs'⟩ (Finset.mem_attach _ _) fun t _ hts =>
        absurd (Subtype.ext (huniq t (StendhalAlgebra.mem_blockTriples.1 t.2).1)) hts]
    rfl
  obtain ⟨a, h, hD⟩ := hD
  have hswap : s.swap a = s := StendhalTriple.swap_eq_self (Subsingleton.elim _ _)
  have hcard : Multiset.card (∑ j, ν j) = 2 := hν'
  have hmid : IsMiddle s := by
    have hk := (StendhalAlgebra.ofTensorKLR.mem_splitTriples.1 hs).1
    exact ⟨(congrArg Fin.val rfl).trans ((hk 0).trans rfl), (hk 1).trans (by rw [hcard]; rfl)⟩
  have ha : (lo a : ℕ) = 0 := by
    have := a.isLt
    simp [lo]
    omega
  refine (congrArg (rep (lam := lam) Q' hν' (fun _ => le_refl 2) hmu) (TensorProductAlgebra.flip_mk Q' lam
    (StendhalAlgebra.dividedIdem Q' lam w κ))).trans ((rep_mk Q' hν' _ _ _).trans ?_)
  rw [hD, StendhalAlgebra.flip_mul, StendhalAlgebra.flip_dot, StendhalAlgebra.flip_cross]
  refine (map_mul (stendhalRep (lam := lam) Q' hν' _ _) _ _).trans ?_
  refine congrArg₂ (· * ·) ((stendhalRep_gen Q' hν' _ _ _).trans ?_)
    ((stendhalRep_gen Q' hν' _ _ _).trans ?_)
  · exact if_pos ((hswap.symm ▸ hmid : IsMiddle (s.swap a)))
  · exact (if_pos hmid).trans (if_pos ha)

end Box

end FoamCat.Webster.MiddleRep
