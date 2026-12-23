/-
Diagrams with red strands as matrices of diagrams of the black strands.
-/
import Canon.Lemmas.FurtherTheory.Webster.PolynomialStrands
import Canon.Lemmas.KLR.RestrictionSequence
import Canon.Lemmas.FurtherNotions.WebsterBox.RowOps
import Canon.Lemmas.FurtherNotions.WebsterBox.Insert

/-!
# Diagrams with red strands as matrices

Red strands only cut the row of black strands, and a black strand that crosses one gets dots, either
on its way to the left or on its way to the right. So the diagrams of black and red strands are
matrices over the diagrams of the black ones, and each red strand may give its dots on either way.

## Main definitions

* `FurtherNotions.Webster.cutRep`: the matrix of a diagram.

## Main results

* `FurtherNotions.Webster.eq_zero_of_dotSum_mul`: dots cancel.
-/

namespace FurtherNotions.Webster

open KLR KLRAlgebra FloerLinks.Webster
open FurtherTheory.Webster (freeLift_eq_of_intertwines diagonal_mul_single single_mul_diagonal)

section Cancel

variable {I k : Type*} [Field k] (c : I → I → ℤ) {Q : I → I → MvPolynomial (Fin 2) k}
  [Fact (IsHomogeneous c Q)] (hpos : ∀ i, 0 < c i i)
  (hQ : ∀ a b, a ≠ b → Q a b ≠ 0 ∧ Q b a = MvPolynomial.rename (Equiv.swap 0 1) (Q a b))
  {ν : Multiset I}
include hpos hQ

/-- **Dots cancel.** -/
theorem eq_zero_of_dotSum_mul (a : Fin (Multiset.card ν)) {y : KLRAlgebra Q ν}
    (h : dotSum Q a * y = 0) : y = 0 := by
  have hli := linearIndependent_dotMonomial_mul_tauWord_mul_idem (k := k) Q hQ (ν := ν)
    (fun v => permWord v) (fun v => lt_of_mem_permWord v)
    (fun v => by rw [wordPerm_permWord, length_permWord])
    fun v w h => by simpa only [wordPerm_permWord] using h
  have hy : y ∈ (⊤ : Submodule k (KLRAlgebra Q ν)) := Submodule.mem_top
  rw [← span_dotMonomial_mul_tauWord_mul_idem c Q hpos hQ wordPerm_permWord length_permWord,
    Finsupp.mem_span_range_iff_exists_finsupp] at hy
  obtain ⟨l, rfl⟩ := hy
  have h1 := hli.comp (fun p : Equiv.Perm (Fin (Multiset.card ν)) ×
    (Fin (Multiset.card ν) →₀ ℕ) × Seq ν => (p.1, p.2.1 + Finsupp.single a 1, p.2.2))
    fun p q h => by
      simp only [Prod.mk.injEq, add_left_inj] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  rw [linearIndependent_iff.1 h1 l ?_, Finsupp.sum_zero_index]
  rw [Finsupp.linearCombination_apply, ← h, Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  dsimp only [Function.comp_apply]
  rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, dotSum_mul_dotMonomial]

/-- Monomials in the dots cancel. -/
theorem eq_zero_of_dots_mul {ι : Type*} (s : Finset ι) (b : ι → ℕ)
    (hb : ∀ x ∈ s, b x < Multiset.card ν) (n : ι → ℕ) {y : KLRAlgebra Q ν}
    (h : dots Q ν 0 (∏ x ∈ s, MvPolynomial.X (b x) ^ n x) * y = 0) : y = 0 := by
  classical
  have hpow : ∀ (b : Fin (Multiset.card ν)) (n : ℕ) {y : KLRAlgebra Q ν},
      dotSum Q b ^ n * y = 0 → y = 0 := fun b n => by
    induction n with
    | zero => exact fun h => by rwa [pow_zero, one_mul] at h
    | succ n ih =>
      intro y h
      rw [pow_succ', mul_assoc] at h
      exact ih (eq_zero_of_dotSum_mul c hpos hQ b h)
  induction s using Finset.induction_on generalizing y with
  | empty => rwa [Finset.prod_empty, map_one, one_mul] at h
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, map_mul, mul_assoc, map_pow, dots_X, zero_add,
      dotAt_of_lt Q (hb x (Finset.mem_insert_self x s))] at h
    exact ih (fun x hx => hb x (Finset.mem_insert_of_mem hx)) (hpow _ _ h)

end Cancel

section Twist

variable {I : Type*} {ν : Multiset I} {r : ℕ}

/-- The cuts of a row of black strands by the red strands. -/
abbrev Cuts (r : ℕ) (ν : Multiset I) : Type := Fin r →o Fin (Multiset.card ν + 1)

/-- There are finitely many cuts. -/
noncomputable abbrev cutsFintype : Fintype (Cuts r ν) :=
  Fintype.ofInjective (fun κ : Cuts r ν => (κ : Fin r → _)) DFunLike.coe_injective

attribute [local instance] cutsFintype

variable (k : Type*) [Field k] (lam : Fin r → I → ℕ) (m₀ : Fin r → Prop) [DecidablePred m₀]

/-- The dots on the strands on the right of the red strands in `m₀`, as many as the weight of the
red strand, for strands with the labels `i`. -/
noncomputable def cutDots (κ : Cuts r ν) (i : Seq ν) : MvPolynomial ℕ k :=
  ∏ m, ∏ a ∈ Finset.Ico (κ m : ℕ) (Multiset.card ν), MvPolynomial.X a ^
    if m₀ m then (label i a).elim 0 (lam m) else 0

variable {k lam m₀}

/-- They are exchanged with two neighbouring strands. -/
theorem rename_cutDots {s : StendhalTriple lam ν} {b : Fin (Multiset.card ν - 1)}
    (h : s.Adjacent b) (i : Seq ν) :
    MvPolynomial.rename (Equiv.swap (b : ℕ) (b + 1)) (cutDots k lam m₀ s.kappa (i.swap b)) =
      cutDots k lam m₀ s.kappa i := by
  have hb := b.isLt
  rw [cutDots, map_prod]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [map_prod]
  refine Finset.prod_equiv (Equiv.swap (b : ℕ) (b + 1)) (fun a => ?_) fun a _ => by
    rw [map_pow, MvPolynomial.rename_X, label_swap]
  have : (s.kappa m : ℕ) ≠ b + 1 := h m
  rw [Finset.mem_Ico, Finset.mem_Ico]
  rcases eq_or_ne a b with rfl | h1
  · rw [Equiv.swap_apply_left]
    omega
  rcases eq_or_ne a (b + 1) with rfl | h2
  · rw [Equiv.swap_apply_right]
    omega
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- They change in a step by the dots of the strand that crosses. -/
theorem cutDots_step {s t : StendhalTriple lam ν} {m : Fin r} (h : s.Step m t) :
    cutDots k lam m₀ s.kappa s.seq = MvPolynomial.X (s.kappa m : ℕ) ^
      (if m₀ m then lam m (s.seq h.strand) else 0) * cutDots k lam m₀ t.kappa s.seq := by
  have h1 := h.kappa_eq
  have h2 := (t.kappa m).isLt
  rw [cutDots, cutDots, ← Finset.mul_prod_erase _ _ (Finset.mem_univ m),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ m), ← mul_assoc]
  congr 1
  · rw [h1, Finset.prod_eq_prod_Ico_succ_bot (by omega), label_of_lt s.seq (by omega)]
    rfl
  · refine Finset.prod_congr rfl fun m' hm' => ?_
    rw [h.kappa_eq_of_ne (Finset.ne_of_mem_erase hm')]

variable (Q : I → I → MvPolynomial (Fin 2) k)

variable (lam m₀) in
/-- These dots, for all labels of the strands. -/
noncomputable def cutTwist (κ : Cuts r ν) : KLRAlgebra Q ν :=
  ∑ i : Seq ν, dots Q ν 0 (cutDots k lam m₀ κ i) * idem Q i

/-- With given labels at the bottom. -/
theorem cutTwist_mul_idem (κ : Cuts r ν) (i : Seq ν) :
    cutTwist lam m₀ Q κ * idem Q i = dots Q ν 0 (cutDots k lam m₀ κ i) * idem Q i := by
  classical
  rw [cutTwist, Finset.sum_mul, Finset.sum_eq_single i (fun j _ hj => by
    rw [mul_assoc, idem_mul_idem_of_ne Q hj, mul_zero]) fun h => absurd (Finset.mem_univ i) h,
    mul_assoc, idem_mul_idem]

/-- With given labels at the top. -/
theorem idem_mul_cutTwist (κ : Cuts r ν) (i : Seq ν) :
    idem Q i * cutTwist lam m₀ Q κ = idem Q i * dots Q ν 0 (cutDots k lam m₀ κ i) := by
  classical
  rw [cutTwist, Finset.mul_sum, Finset.sum_eq_single i (fun j _ hj => by
    rw [← (commute_idem_dots j _).eq, ← mul_assoc, idem_mul_idem_of_ne Q hj.symm, zero_mul])
    fun h => absurd (Finset.mem_univ i) h, ← (commute_idem_dots i _).eq, ← mul_assoc, idem_mul_idem]

/-- The product with polynomials in the dots. -/
theorem cutTwist_mul_dots (κ : Cuts r ν) (i : Seq ν) (f : MvPolynomial ℕ k) :
    cutTwist lam m₀ Q κ * (dots Q ν 0 f * idem Q i) =
      dots Q ν 0 (cutDots k lam m₀ κ i * f) * idem Q i := by
  rw [← (commute_idem_dots i f).eq, ← mul_assoc, cutTwist_mul_idem, mul_assoc,
    (commute_idem_dots i f).eq, ← mul_assoc, map_mul]

/-- Dots commute with these. -/
theorem cutTwist_mul_dot (κ : Cuts r ν) (a : Fin (Multiset.card ν)) (i : Seq ν) :
    cutTwist lam m₀ Q κ * dot Q a i = dot Q a i * cutTwist lam m₀ Q κ := by
  have h : dotSum Q a = dots Q ν 0 (MvPolynomial.X (a : ℕ)) := by
    rw [dots_X, zero_add, dotAt_of_lt Q a.isLt]
  rw [← idem_mul_dotSum, ← mul_assoc, cutTwist_mul_idem, mul_assoc, ← dotSum_mul_idem_comm,
    mul_assoc, idem_mul_cutTwist, (commute_idem_dots i _).eq, h, ← mul_assoc, ← mul_assoc,
    ← map_mul, ← map_mul, mul_comm]

/-- **Crossings of neighbours commute with these dots.** -/
theorem cutTwist_mul_cross {s : StendhalTriple lam ν} {b : Fin (Multiset.card ν - 1)}
    (h : s.Adjacent b) (i : Seq ν) :
    cutTwist lam m₀ Q s.kappa * cross Q b i = cross Q b i * cutTwist lam m₀ Q s.kappa := by
  have hb := b.isLt
  have hf := rename_cutDots (k := k) (m₀ := m₀) h i
  let L : ℕ → I := fun a => (label i a).getD (i ⟨0, by omega⟩)
  have hL : ∀ {a} (ha : a < Multiset.card ν), L a = i ⟨a, ha⟩ := fun {a} ha => by
    show Option.getD _ _ = _
    rw [label_of_lt i ha]
    rfl
  have hO := isKLR_rowOps (ρ := Algebra.lmul k (KLRAlgebra Q ν)) (q := 0)
    (n := Multiset.card ν - 1) (by omega)
  have hv : idem Q i ∈ (rowOps (Algebra.lmul k (KLRAlgebra Q ν)) 0).state L :=
    mem_state.2 fun j hj => idem_mul_idem_of_ne Q fun e => hj fun a ha => by
      subst e
      exact (congrArg j (Fin.ext (zero_add a))).trans (hL (by omega)).symm
  have hT : tau Q ν (0 + b) = crossSum Q b := by rw [zero_add, tau_of_lt Q hb]
  have key : dots Q ν 0 (cutDots k lam m₀ s.kappa (i.swap b)) * (tau Q ν (0 + b) * idem Q i) =
      tau Q ν (0 + b) * (dots Q ν 0 (cutDots k lam m₀ s.kappa i) * idem Q i) := by
    by_cases h1 : L b = L (b + 1)
    · have h2 : i.swap b = i := Seq.swap_eq_self
        ((hL (by omega)).symm.trans (h1.trans (hL (by omega))))
      have h3 := hO.ev_T_of_eq (Nat.zero_le _) hb h1 (cutDots k lam m₀ s.kappa (i.swap b)) hv
      rw [hf, Soergel.demazure_of_invariant (by omega) (by rw [hf, h2]), map_zero,
        LinearMap.zero_apply, add_zero] at h3
      exact h3
    · have h3 := hO.ev_T_of_ne (Nat.zero_le _) hb h1 (cutDots k lam m₀ s.kappa (i.swap b)) hv
      rw [hf] at h3
      exact h3
  rw [hT] at key
  have h1 : cross Q b i = idem Q (i.swap b) * (crossSum Q b * idem Q i) := by
    rw [← mul_assoc, ← crossSum_mul_idem_comm, mul_assoc, idem_mul_idem, crossSum_mul_idem]
  rw [h1, ← mul_assoc, cutTwist_mul_idem, mul_assoc, ← h1, ← crossSum_mul_idem, key, mul_assoc,
    idem_mul_cutTwist, (commute_idem_dots i _).eq]

variable (k lam m₀) in
/-- **The matrices of the generating diagrams.** A black strand that crosses a red strand to the
right gets dots, for the red strands in `m₀` one that crosses it to the left. -/
noncomputable def cutGen :
    StendhalAlgebra.Gen lam ν → Matrix (Cuts r ν) (Cuts r ν) (KLRAlgebra Q ν) :=
  StendhalAlgebra.genMap (fun s => Matrix.single s.kappa s.kappa (idem Q s.seq))
    (fun a s => Matrix.single s.kappa s.kappa (dot Q a s.seq))
    (fun a s _ => Matrix.single s.kappa s.kappa (cross Q a s.seq))
    (fun m s t h => Matrix.single t.kappa s.kappa (dotAt Q ν (s.kappa m) ^
      (if m₀ m then lam m (s.seq h.strand) else 0) * idem Q s.seq))
    (fun m s t h => Matrix.single s.kappa t.kappa (dotAt Q ν (s.kappa m) ^
      (if m₀ m then 0 else lam m (s.seq h.strand)) * idem Q s.seq))

variable (c : I → I → ℤ) [Fact (IsHomogeneous c Q)] (hpos : ∀ i, 0 < c i i)
  (hQ : ∀ a b, a ≠ b → Q a b ≠ 0 ∧ Q b a = MvPolynomial.rename (Equiv.swap 0 1) (Q a b))
include c hpos hQ

variable {Q}

/-- These dots cancel. -/
theorem eq_of_cutTwist_mul (κ : Cuts r ν) {x y : KLRAlgebra Q ν}
    (h : cutTwist lam m₀ Q κ * x = cutTwist lam m₀ Q κ * y) : x = y := by
  rw [← sub_eq_zero, ← mul_sub] at h
  rw [← sub_eq_zero, ← one_mul (x - y), ← sum_idem, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : dots Q ν 0 (cutDots k lam m₀ κ i) * (idem Q i * (x - y)) = 0 := by
    rw [← mul_assoc, ← (commute_idem_dots i _).eq, ← idem_mul_cutTwist, mul_assoc, h, mul_zero]
  let S : Finset (Σ _ : Fin r, ℕ) :=
    Finset.univ.sigma fun m => Finset.Ico (κ m : ℕ) (Multiset.card ν)
  let n : (Σ _ : Fin r, ℕ) → ℕ := fun x => if m₀ x.1 then (label i x.2).elim 0 (lam x.1) else 0
  have h2 : cutDots k lam m₀ κ i = ∏ x ∈ S, MvPolynomial.X x.2 ^ n x := Finset.prod_sigma' _ _ _
  rw [h2] at h1
  exact eq_zero_of_dots_mul c hpos hQ S Sigma.snd
    (fun x hx => (Finset.mem_Ico.1 (Finset.mem_sigma.1 hx).2).2) n h1

/-- **They satisfy the relations of the diagrams.** -/
theorem cutGen_rel ⦃p q : FreeAlgebra k (StendhalAlgebra.Gen lam ν)⦄
    (h : StendhalAlgebra.Rel Q lam ν p q) :
    FreeAlgebra.lift k (cutGen k lam m₀ Q) p = FreeAlgebra.lift k (cutGen k lam m₀ Q) q := by
  refine freeLift_eq_of_intertwines (P := Matrix.diagonal (cutTwist lam m₀ Q))
    (fun a b hab => ?_) (fun x => ?_) (StendhalAlgebra.klrGen_rel lam (Q := Q)
      (ρ := Matrix.scalarAlgHom (Cuts r ν) k) (u := fun κ κ' => Matrix.single κ κ' 1)
      (fun a b c => by rw [Matrix.single_mul_single_same, one_mul])
      (fun a b b' c h => Matrix.single_mul_single_of_ne _ _ _ _ h _)
      (by rw [finsum_eq_sum_of_fintype]; exact Matrix.sum_single_one)
      (fun a b x => by
        rw [Matrix.scalarAlgHom_apply, Matrix.scalar_apply, diagonal_mul_single,
          single_mul_diagonal, one_mul, mul_one]) h)
  · refine Matrix.ext fun i j => eq_of_cutTwist_mul (lam := lam) (m₀ := m₀) c hpos hQ i ?_
    have h1 := congrFun (congrFun hab i) j
    rwa [Matrix.diagonal_mul, Matrix.diagonal_mul] at h1
  · have hs : ∀ y : KLRAlgebra Q ν, Matrix.scalarAlgHom (Cuts r ν) k y =
        Matrix.diagonal fun _ => y := fun y => rfl
    have hX : ∀ a n : ℕ, dotAt Q ν a ^ n = dots Q ν 0 (MvPolynomial.X a ^ n) := fun a n => by
      rw [map_pow, dots_X, zero_add]
    rcases x with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
    · show _ * Matrix.single s.kappa s.kappa (idem Q s.seq) = Matrix.single s.kappa s.kappa 1 *
        Matrix.scalarAlgHom (Cuts r ν) k (idem Q s.seq) * _
      rw [hs, diagonal_mul_single, single_mul_diagonal, single_mul_diagonal, one_mul,
        cutTwist_mul_idem, idem_mul_cutTwist, (commute_idem_dots _ _).eq]
    · show _ * Matrix.single s.kappa s.kappa (dot Q a s.seq) = Matrix.single s.kappa s.kappa 1 *
        Matrix.scalarAlgHom (Cuts r ν) k (dot Q a s.seq) * _
      rw [hs, diagonal_mul_single, single_mul_diagonal, single_mul_diagonal, one_mul,
        cutTwist_mul_dot]
    · show _ * Matrix.single s.kappa s.kappa (cross Q a s.seq) = Matrix.single s.kappa s.kappa 1 *
        Matrix.scalarAlgHom (Cuts r ν) k (cross Q a s.seq) * _
      rw [hs, diagonal_mul_single, single_mul_diagonal, single_mul_diagonal, one_mul,
        cutTwist_mul_cross Q h]
    · show _ * Matrix.single t.kappa s.kappa _ = Matrix.single t.kappa s.kappa 1 *
        Matrix.scalarAlgHom (Cuts r ν) k (idem Q s.seq) * _
      have h1 : cutTwist lam m₀ Q t.kappa * (dotAt Q ν (s.kappa m) ^
          (if m₀ m then lam m (s.seq h.strand) else 0) * idem Q s.seq) =
            idem Q s.seq * cutTwist lam m₀ Q s.kappa := by
        rw [idem_mul_cutTwist, cutDots_step h, (commute_idem_dots _ _).eq, hX, cutTwist_mul_dots,
          mul_comm]
      rw [hs, diagonal_mul_single, single_mul_diagonal, single_mul_diagonal, one_mul, h1]
    · show _ * Matrix.single s.kappa t.kappa _ = Matrix.single s.kappa t.kappa 1 *
        Matrix.scalarAlgHom (Cuts r ν) k (dot Q h.strand s.seq ^
          lam m (s.seq h.strand) * idem Q s.seq) * _
      have h1 : cutTwist lam m₀ Q s.kappa * (dotAt Q ν (s.kappa m) ^
          (if m₀ m then 0 else lam m (s.seq h.strand)) * idem Q s.seq) =
            dot Q h.strand s.seq ^ lam m (s.seq h.strand) * idem Q s.seq *
              cutTwist lam m₀ Q t.kappa := by
        have h3 : dotAt Q ν (s.kappa m) = dotSum Q h.strand := dotAt_of_lt Q h.strand.isLt
        have h2 : ∀ n, dot Q h.strand s.seq ^ n * idem Q s.seq =
            dots Q ν 0 (MvPolynomial.X (s.kappa m : ℕ) ^ n) * idem Q s.seq := fun n => by
          induction n with
          | zero => rw [pow_zero, pow_zero, map_one]
          | succ n ih =>
            rw [pow_succ', mul_assoc, ih, ← dotSum_mul_idem, mul_assoc, ← mul_assoc (idem Q s.seq),
              (commute_idem_dots _ _).eq, mul_assoc, idem_mul_idem, ← mul_assoc, pow_succ', map_mul,
              dots_X, zero_add, h3]
        rw [hX, cutTwist_mul_dots, cutDots_step h, h2, mul_assoc _ (idem Q s.seq),
          idem_mul_cutTwist, (commute_idem_dots _ _).eq, ← mul_assoc, ← map_mul]
        refine congrArg (fun f => dots Q ν 0 f * idem Q s.seq) ?_
        split_ifs
        · ring
        · ring
      rw [hs, diagonal_mul_single, single_mul_diagonal, single_mul_diagonal, one_mul, h1]

end Twist

section Rep

variable {I k : Type*} [Field k] (C : QuantumGroup.CartanDatum I)
  (Q : I → I → MvPolynomial (Fin 2) k) [hQ : Fact (IsParameterPolynomials C Q)] {r : ℕ}
  (lam : Fin r → I → ℕ) (m₀ : Fin r → Prop) [DecidablePred m₀] {ν : Multiset I}

attribute [local instance] cutsFintype

/-- **The matrix of a diagram.** -/
noncomputable def cutRep :
    StendhalAlgebra Q lam ν →ₐ[k] Matrix (Cuts r ν) (Cuts r ν) (KLRAlgebra Q ν) :=
  StendhalAlgebra.lift Q lam (cutGen k lam m₀ Q) (cutGen_rel C.pairing
    (fun i => by
      have := C.d_pos i
      rw [CartanPairing.pairing_self C i]
      omega)
    fun a b hab => ⟨fun h => by
      have h1 := hQ.out.isUnit_coeff a b hab
      rw [h, MvPolynomial.coeff_zero] at h1
      exact not_isUnit_zero h1, hQ.out.symm a b⟩)

/-- The matrix of a straight diagram. -/
theorem cutRep_idem (s : StendhalTriple lam ν) : cutRep C Q lam m₀ (StendhalAlgebra.idem Q lam s) =
    Matrix.single s.kappa s.kappa (idem Q s.seq) :=
  StendhalAlgebra.lift_idem Q lam _ _ s

/-- The matrix of a dot on a black strand. -/
theorem cutRep_dot (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    cutRep C Q lam m₀ (StendhalAlgebra.dot Q lam a s) =
      Matrix.single s.kappa s.kappa (dot Q a s.seq) :=
  StendhalAlgebra.lift_dot Q lam _ _ a s

/-- The matrix of a crossing of black strands. -/
theorem cutRep_cross (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) : cutRep C Q lam m₀ (StendhalAlgebra.cross Q lam a s h) =
      Matrix.single s.kappa s.kappa (cross Q a s.seq) :=
  StendhalAlgebra.lift_cross Q lam _ _ a s h

/-- The matrix of a black strand that crosses a red one to the left. -/
theorem cutRep_up {m : Fin r} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    cutRep C Q lam m₀ (StendhalAlgebra.up Q lam h) = Matrix.single t.kappa s.kappa
      (dotAt Q ν (s.kappa m) ^ (if m₀ m then lam m (s.seq h.strand) else 0) * idem Q s.seq) :=
  StendhalAlgebra.lift_up Q lam _ _ h

/-- The matrix of a black strand that crosses a red one to the right. -/
theorem cutRep_down {m : Fin r} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    cutRep C Q lam m₀ (StendhalAlgebra.down Q lam h) = Matrix.single s.kappa t.kappa
      (dotAt Q ν (s.kappa m) ^ (if m₀ m then 0 else lam m (s.seq h.strand)) * idem Q s.seq) :=
  StendhalAlgebra.lift_down Q lam _ _ h

end Rep

end FurtherNotions.Webster
