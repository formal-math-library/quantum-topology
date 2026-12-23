import Canon.Lemmas.Jacobi.Wheeling.WheelingAugmentation
import Canon.Lemmas.Jacobi.Wheeling.WheelSites
import Canon.Lemmas.Jacobi.Cabling.Basic
import Canon.Lemmas.Jacobi.Wheeling.WheelingValues
import Canon.Lemmas.Jacobi.Wheeling.StrutWheeling
import Canon.Lemmas.Jacobi.Wheeling.StrutGlue
import Canon.Lemmas.Jacobi.Wheeling.ContractAdjunction
import Mathlib.Algebra.Polynomial.Module.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The coiling argument of the Wheels formula, on Jacobi diagrams

Bar-Natan, Le and Thurston identify the Kontsevich integral of the unknot from the behaviour of
the unknot under cabling: the connected cable of the unknot with `n` strands is an unknot with
another framing. For a series `ν` of closed Jacobi diagrams this reads
`Ψ_n (ν # exp (θ / 2n)) = ν # exp (n θ / 2)` for all `n ≥ 1`, where `θ` is the closed diagram
with one chord and `Ψ_n` is the cabling of the circle. This file proves that the identity
forces `ν = χ (Ω)`.

Under `Υ = χ ∘ ∂_Ω`, an isomorphism of algebras by the Wheeling theorem, the identity becomes an
identity in the algebra of open diagrams, where `Ψ_n` multiplies a diagram with `j` legs by
`n ^ j`. Both sides are then polynomials in `n`, because the wheeling map of a product of `s + 1`
factors with legs has at least `s + 1` legs, and the comparison of one coefficient gives
`∂_Ω (Υ⁻¹ ν_d) = Ω_d`.

## Main statements

* `PolynomialModule.eq_of_forall_eval_natCast_succ_eq`: a polynomial with coefficients in a
  vector space is determined by its values at the positive integers.
* `Jacobi.eq_symmetrizationAt_component_wheelsElement_of_cabling`: the terms of a series of
  closed diagrams that satisfies the cabling identity are the symmetrizations of the terms of
  the wheels element.
-/

noncomputable section

namespace PolynomialModule

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]

/-- A polynomial with coefficients in a vector space over a field of characteristic zero is
determined by its values at the positive integers. -/
theorem eq_of_forall_eval_natCast_succ_eq {P Q : PolynomialModule k V}
    (h : ∀ n : ℕ, eval ((n : k) + 1) P = eval ((n : k) + 1) Q) : P = Q := by
  refine coeff_injective (Finsupp.ext fun i => ?_)
  set N := (P.coeff.support ∪ Q.coeff.support ∪ {i}).sup id with hN
  have hle : ∀ j ∈ P.coeff.support ∪ Q.coeff.support ∪ {i}, j ∈ Finset.range (N + 1) :=
    fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  have hev : ∀ R : PolynomialModule k V, R.coeff.support ⊆ Finset.range (N + 1) →
      ∀ c : k, eval c R = ∑ j ∈ Finset.range (N + 1), c ^ j • R.coeff j := fun R hR c =>
    Finsupp.sum_of_support_subset _ hR _ fun j _ => smul_zero _
  have hP : P.coeff.support ⊆ Finset.range (N + 1) := fun j hj =>
    hle j (Finset.mem_union_left _ (Finset.mem_union_left _ hj))
  have hQ : Q.coeff.support ⊆ Finset.range (N + 1) := fun j hj =>
    hle j (Finset.mem_union_left _ (Finset.mem_union_right _ hj))
  refine Jacobi.eq_of_forall_sum_pow_smul_eq (k := k) N (fun j => P.coeff j) (fun j => Q.coeff j)
    (fun n hn => ?_)
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hle i (Finset.mem_union_right _
      (Finset.mem_singleton_self i)))))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [Nat.cast_succ, ← hev P hP, ← hev Q hQ]
  exact h n

/-- The comparison of coefficients behind the proof of the Wheels formula. Let `x p`, for
`p = (e, s)` with `e + s = d`, be vectors on which operators `m c` act polynomially in `c`:
`c ^ e • m c (x p)` is the value at `c` of a polynomial `P p`. If, for every integer `n ≥ 1`,
`∑ (1 / 2n) ^ s / s! • m n (x p) = ∑ (n / 2) ^ s / s! • x p`, then the coefficients of degree `d`
of the polynomials, weighted by `1 / (2 ^ s s!)`, add up to `x (d, 0)`. -/
theorem sum_coeff_eq_of_forall_sum_eq (d : ℕ) (m : k → V →ₗ[k] V) (x : ℕ × ℕ → V)
    (P : ℕ × ℕ → PolynomialModule k V)
    (hP : ∀ p ∈ Finset.antidiagonal d, ∀ c : k, c ^ p.1 • m c (x p) = eval c (P p))
    (h : ∀ n : ℕ,
      ∑ p ∈ Finset.antidiagonal d,
          ((2 * ((n : k) + 1))⁻¹ ^ p.2 * (p.2.factorial : k)⁻¹) • m ((n : k) + 1) (x p) =
        ∑ p ∈ Finset.antidiagonal d,
          ((((n : k) + 1) / 2) ^ p.2 * (p.2.factorial : k)⁻¹) • x p) :
    ∑ p ∈ Finset.antidiagonal d, ((2 : k) ^ p.2 * (p.2.factorial : k))⁻¹ • (P p).coeff d =
      x (d, 0) := by
  have key : ∑ p ∈ Finset.antidiagonal d, ((2 : k) ^ p.2 * (p.2.factorial : k))⁻¹ • P p =
      ∑ p ∈ Finset.antidiagonal d,
        single k (d + p.2) (((2 : k) ^ p.2 * (p.2.factorial : k))⁻¹ • x p) := by
    refine eq_of_forall_eval_natCast_succ_eq fun n => ?_
    have hn : ((n : k) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have h2 : (2 : k) ≠ 0 := two_ne_zero
    have hmul := congrArg (fun v => ((n : k) + 1) ^ d • v) (h n)
    simp only [Finset.smul_sum, smul_smul] at hmul
    rw [map_sum, map_sum]
    refine (Finset.sum_congr rfl fun p hp => ?_).trans
      (hmul.trans (Finset.sum_congr rfl fun p hp => ?_))
    · have hf : ((p.2.factorial : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr p.2.factorial_ne_zero
      rw [_root_.map_smul, ← hP p hp, smul_smul]
      congr 1
      rw [← Finset.mem_antidiagonal.mp hp]
      simp only [mul_inv, mul_pow, inv_pow, pow_add]
      field_simp
    · have hf : ((p.2.factorial : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr p.2.factorial_ne_zero
      rw [eval_single, smul_smul]
      congr 1
      simp only [div_pow, pow_add, mul_inv]
      field_simp
  have hc := congrArg (fun Q : PolynomialModule k V => Q.coeff d) key
  simp only [coeff_sum, Finsupp.finsetSum_apply, coeff_single] at hc
  have hR : ∑ p ∈ Finset.antidiagonal d,
      (Finsupp.single (d + p.2) (((2 : k) ^ p.2 * (p.2.factorial : k))⁻¹ • x p)) d = x (d, 0) := by
    rw [Finset.sum_eq_single (d, 0)]
    · simp
    · intro b hb hne
      rw [Finsupp.single_apply, if_neg]
      intro hd
      refine hne (Prod.ext ?_ ?_)
      · have := Finset.mem_antidiagonal.mp hb
        simp only
        omega
      · simp only
        omega
    · intro hd
      exact absurd (Finset.mem_antidiagonal.mpr (add_zero d)) hd
  rw [← hR, ← hc]
  exact Finset.sum_congr rfl fun p _ => rfl

end PolynomialModule

namespace Jacobi

open TangleSpace TangleDiagram GradedCompletion

variable {k : Type*} [Field k] [CharZero k]

/-- In the algebra of open diagrams, products add the numbers of legs. -/
theorem OpenSpace.mul_mem_legSpan_eq {a b : ℕ} {x y : OpenSpace k}
    (hx : x ∈ legSpan (k := k) (fun _ : Unit => SiteKind.asterisk) fun n => n () = a)
    (hy : y ∈ legSpan (k := k) (fun _ : Unit => SiteKind.asterisk) fun n => n () = b) :
    x * y ∈ legSpan (k := k) (fun _ : Unit => SiteKind.asterisk) fun n => n () = a + b := by
  refine map_mem_of_mem_legSpan
    ((union k (fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl)).flip y) _ (fun D hD => ?_) hx
  refine map_mem_of_mem_legSpan
    (union k (fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl) (of k _ D)) _ (fun E hE => ?_) hy
  rw [union_of_of]
  refine of_mem_legSpan _ ?_
  change (unionAt () D E).numLegs () = a + b
  rw [numLegs_unionAt_self, ← numLegs_unit, show D.numLegs () = a from hD,
    show E.numLegs () = b from hE]

/-- In the algebra of open diagrams, the `n`-th power of a combination of diagrams with `a` legs
is a combination of diagrams with `n * a` legs. -/
theorem OpenSpace.pow_mem_legSpan_eq {a : ℕ} {x : OpenSpace k}
    (hx : x ∈ legSpan (k := k) (fun _ : Unit => SiteKind.asterisk) fun n => n () = a) (n : ℕ) :
    x ^ n ∈ legSpan (k := k) (fun _ : Unit => SiteKind.asterisk) fun m => m () = n * a := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.zero_mul, OpenSpace.one_def]
    exact of_mem_legSpan _ rfl
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact OpenSpace.mul_mem_legSpan_eq ih hx

/-- The term of degree `d` of the wheels element is a combination of diagrams with `d` legs. -/
theorem component_wheelsElement_mem_legSpan (d : ℕ) :
    component (degreePart k fun _ : Unit => SiteKind.asterisk) d (wheelsElement k)
      ∈ legSpan (k := k) (fun _ : Unit => SiteKind.asterisk) fun n => n () = d := by
  have h : OpenSpace.balancedPart k d
      ≤ legSpan (k := k) (fun _ : Unit => SiteKind.asterisk) fun n => n () = d :=
    Submodule.span_le.mpr (by
      rintro _ ⟨C, -, hL, rfl⟩
      exact of_mem_legSpan C ((numLegs_unit C).trans hL))
  exact h (component_wheelsElement_mem_balancedPart k d)

omit [CharZero k] in
/-- The strut is an open diagram with two legs. -/
theorem of_strut_mem_legSpan :
    (of k _ SmallDiagram.strut : OpenSpace k)
      ∈ legSpan (k := k) (fun _ : Unit => SiteKind.asterisk) fun n => n () = 2 :=
  of_mem_legSpan SmallDiagram.strut rfl

/-- The operator `legScale c` multiplies a combination of open diagrams with `N` legs by
`c ^ N`. -/
theorem legScale_eq_pow_smul_of_mem_legSpan {N : ℕ} {x : OpenSpace k}
    (hx : x ∈ legSpan (k := k) (fun _ : Unit => SiteKind.asterisk) fun n => n () = N) (c : k) :
    legScale k (fun _ : Unit => SiteKind.asterisk) () rfl c x = c ^ N • x := by
  have h := map_mem_of_mem_legSpan
    (legScale k (fun _ : Unit => SiteKind.asterisk) () rfl c - c ^ N • LinearMap.id) ⊥
    (fun D hD => ?_) hx
  · rwa [Submodule.mem_bot, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at h
  · rw [Submodule.mem_bot, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      legScale_of, show D.numLegs () = N from hD, sub_self]

/-- The operator `legScale c` is polynomial in `c`: on a combination `x` of open diagrams with
more than `s` legs, `c ^ e • legScale c x` is the value at `c` of a polynomial without a term of
degree `e + s`. -/
theorem exists_polynomialModule_of_mem_legSpan (e s : ℕ) {x : OpenSpace k}
    (hx : x ∈ legSpan (k := k) (fun _ : Unit => SiteKind.asterisk) fun n => s + 1 ≤ n ()) :
    ∃ P : PolynomialModule k (OpenSpace k),
      (∀ c : k, c ^ e • legScale k (fun _ : Unit => SiteKind.asterisk) () rfl c x =
        PolynomialModule.eval c P) ∧ P.coeff (e + s) = 0 := by
  unfold legSpan at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    refine ⟨PolynomialModule.single k (e + D.numLegs ()) (of k _ D), fun c => ?_, ?_⟩
    · rw [PolynomialModule.eval_single, legScale_of, smul_smul, pow_add]
    · rw [PolynomialModule.coeff_single, Finsupp.single_apply, if_neg]
      have : s + 1 ≤ D.numLegs () := hD
      omega
  | zero => exact ⟨0, fun c => by rw [map_zero, smul_zero, map_zero], rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, hP0⟩ := hx
    obtain ⟨Q, hQ, hQ0⟩ := hy
    refine ⟨P + Q, fun c => ?_, ?_⟩
    · rw [map_add, smul_add, hP, hQ, map_add]
    · rw [PolynomialModule.coeff_add, Finsupp.add_apply, hP0, hQ0, add_zero]
  | smul r x _ hx =>
    obtain ⟨P, hP, hP0⟩ := hx
    refine ⟨r • P, fun c => ?_, ?_⟩
    · rw [map_smul, smul_comm, hP, map_smul]
    · change r • P.coeff (e + s) = 0
      rw [hP0, smul_zero]

/-- The wheeling map of a power of the strut:
`∂_Ω (⌢ ^ d) = ∑_{j ≤ d} C(d, j) 2 ^ j j! ⌢ ^ (d - j) Ω_j`, the sum of the operators of the terms
of the wheels element. -/
theorem wheelingMap_strut_pow (d : ℕ) :
    wheelingMap k () (Or.inl rfl) ((of k _ SmallDiagram.strut : OpenSpace k) ^ d)
      = ∑ j ∈ Finset.range (d + 1), ((d.choose j * 2 ^ j * j.factorial : ℕ) : k) •
          ((of k _ SmallDiagram.strut : OpenSpace k) ^ (d - j) *
            component (degreePart k fun _ : Unit => SiteKind.asterisk) j (wheelsElement k)) := by
  have hle : (of k _ SmallDiagram.strut : OpenSpace k) ^ d
      ∈ legsLE k (fun _ : Unit => SiteKind.asterisk) () (d * 2) :=
    map_mem_of_mem_legSpan LinearMap.id _
      (fun D hD => of_mem_legsLE k _ () D (le_of_eq hD))
      (OpenSpace.pow_mem_legSpan_eq of_strut_mem_legSpan d)
  rw [wheelingMap_eq_diffOpUpTo k () (Or.inl rfl) hle, diffOpUpTo_apply, LinearMap.sum_apply]
  simp only [diffOp_component_wheelsElement_strut_pow]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_).symm
  rw [Nat.choose_eq_zero_of_lt (by simpa using hj), Nat.zero_mul, Nat.zero_mul, Nat.cast_zero,
    zero_smul]

variable (k) in
/-- **The coiling argument of the Wheels formula**, on the side of Jacobi diagrams. Let `ν` be a
series of closed diagrams, with the term `ν d` of degree `d` and `ν 0 = 1`, that satisfies in
every degree the cabling identity `Ψ_n (ν # exp (θ / 2n)) = ν # exp (n θ / 2)` for all `n ≥ 1`,
where `θ = χ (⌢)` is the closed diagram with one chord. Then `ν d = χ (Ω_d)`: the series is
the symmetrization of the wheels element.

With `ν_e = Υ (u_e)` for `Υ = χ ∘ ∂_Ω`, which is an isomorphism of algebras by the Wheeling
theorem, and `θ = Υ (⌢)`, the identity reads
`∑ (2n) ^ (-s) / s! • m_n (∂_Ω (u_e ⊔ ⌢ ^ s)) = ∑ (n / 2) ^ s / s! • ∂_Ω (u_e ⊔ ⌢ ^ s)`, the sums
over `e + s = d`, where `m_n` multiplies a diagram with `j` legs by `n ^ j`. For `e ≥ 1` the
diagrams of `∂_Ω (u_e ⊔ ⌢ ^ s)` have more than `s` legs, and `∂_Ω (⌢ ^ d)` is known, so both
sides are polynomials in `n`; their terms without `n` are `Ω_d` and `∂_Ω (u_d)`. -/
theorem eq_symmetrizationAt_component_wheelsElement_of_cabling (ν : ℕ → ClosedSpace k)
    (hν : ∀ d, ν d ∈ degreePart k (fun _ : Unit => SiteKind.circle) d) (h0 : ν 0 = 1)
    (h : ∀ m d : ℕ,
      cabling k (m + 1) (∑ p ∈ Finset.antidiagonal d,
          ((2 * (m + 1 : k))⁻¹ ^ p.2 * (p.2.factorial : k)⁻¹) •
            (ν p.1 * symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
              (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
              (of k _ SmallDiagram.strut) ^ p.2)) =
        ∑ p ∈ Finset.antidiagonal d,
          (((m + 1 : k) / 2) ^ p.2 * (p.2.factorial : k)⁻¹) •
            (ν p.1 * symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
              (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
              (of k _ SmallDiagram.strut) ^ p.2))
    (d : ℕ) :
    ν d = symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
      (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
      (component (degreePart k (fun _ : Unit => SiteKind.asterisk)) d (wheelsElement k)) := by
  have : Fact (∀ s, wheelKinds s = SiteKind.interval ∨ wheelKinds s = SiteKind.asterisk) :=
    ⟨wheelKinds_eq_interval_or_asterisk⟩
  obtain ⟨hbij, hmul⟩ := wheeling_of_isWheelMap (k := k) wheelKinds_variable
    injective_wheelVariable wheelKinds_zero
    (TangleSpace.isWheelMap_whPoly_of_nodup (e := 3) (ρ := 4) (t := 5) wheelKinds_variable
      wheelKinds_three wheelKinds_four wheelKinds_five nodup_wheelColours)
  have hstr5 := wheelingMap_strut_pow (k := k) d
  have hχinj : Function.Injective
      (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)) :=
    symmetrizationAt_injective_of_circle ⟨Or.inl rfl, rfl⟩ _
      (fun t ht => absurd (Subsingleton.elim t ()) ht)
  have hχ1 := symmetrizationAt_one k
  have hW1 := wheelingMap_one k
  have hWs := wheelingMap_of_strut k
  have hΨ := cabling_symmetrizationAt k
  have hpos := fun (e : ℕ) (he : 1 ≤ e) (u : OpenSpace k) =>
    mem_legSpan_of_symmetrizationAt_wheelingMap_mem_degreePart k he (u := u)
  have hA4 := wheelingMap_prod_mem_legSpan k
  set χ := symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
    (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) with hχ
  set W := wheelingMap k (κ := fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl) with hW
  set str : OpenSpace k := of k _ SmallDiagram.strut with hstr
  set Ω := wheelsElement k with hΩ
  -- `Υ = χ ∘ ∂_Ω` is multiplicative
  have hΥmul : ∀ x y : OpenSpace k, χ (W (x * y)) = χ (W x) * χ (W y) := hmul
  have hΥpow : ∀ (x : OpenSpace k) (s : ℕ), χ (W (x * str ^ s)) = χ (W x) * χ str ^ s := by
    intro x s
    induction s with
    | zero => rw [pow_zero, pow_zero, mul_one, mul_one]
    | succ s ih => rw [pow_succ, ← mul_assoc, hΥmul, ih, hWs, pow_succ, mul_assoc]
  -- preimages of the terms of `ν`
  choose u hΥu using fun e => hbij.2 (ν e)
  replace hΥu : ∀ e, χ (W (u e)) = ν e := hΥu
  have hu0 : u 0 = 1 := hbij.1 (by
    change χ (W (u 0)) = χ (W 1)
    rw [hΥu, h0, hW1, hχ1])
  -- the polynomials
  have hpoly : ∀ p ∈ Finset.antidiagonal d, ∃ P : PolynomialModule k (OpenSpace k),
      (∀ c : k, c ^ p.1 • legScale k (fun _ : Unit => SiteKind.asterisk) () rfl c
        (W (u p.1 * str ^ p.2)) = PolynomialModule.eval c P) ∧
      P.coeff d = if p.1 = 0 then ((2 : k) ^ d * (d.factorial : k)) •
        component (degreePart k fun _ : Unit => SiteKind.asterisk) d Ω else 0 := by
    rintro ⟨e, s⟩ hp
    have hes : e + s = d := Finset.mem_antidiagonal.mp hp
    rcases Nat.eq_zero_or_pos e with rfl | he
    · obtain rfl : s = d := by omega
      refine ⟨∑ j ∈ Finset.range (s + 1), PolynomialModule.single k ((s - j) * 2 + j)
        (((s.choose j * 2 ^ j * j.factorial : ℕ) : k) •
          (str ^ (s - j) * component (degreePart k fun _ : Unit => SiteKind.asterisk) j Ω)),
        fun c => ?_, ?_⟩
      · simp only [hu0, one_mul, pow_zero, one_smul, hstr5, map_sum, map_smul,
          PolynomialModule.eval_single]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [legScale_eq_pow_smul_of_mem_legSpan (OpenSpace.mul_mem_legSpan_eq
          (OpenSpace.pow_mem_legSpan_eq of_strut_mem_legSpan (s - j))
          (component_wheelsElement_mem_legSpan j)) c, smul_comm]
      · simp only [PolynomialModule.coeff_sum, Finsupp.finsetSum_apply,
          PolynomialModule.coeff_single]
        rw [Finset.sum_eq_single s]
        · rw [Nat.sub_self, Nat.zero_mul, Nat.zero_add, Finsupp.single_eq_same, if_pos trivial,
            pow_zero, one_mul, Nat.choose_self, Nat.one_mul, Nat.cast_mul, Nat.cast_pow,
            Nat.cast_ofNat]
        · intro j hj hne
          rw [Finsupp.single_apply, if_neg]
          have := Finset.mem_range.mp hj
          omega
        · intro h
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self s)) h
    · have hmem : W (u e * str ^ s)
          ∈ legSpan (k := k) (fun _ : Unit => SiteKind.asterisk) fun n => s + 1 ≤ n () := by
        have hl := hA4 (u e :: List.replicate s str) (by
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hpos e he _ (by rw [hΥu]; exact hν e)
          · rw [List.eq_of_mem_replicate hb]
            exact of_mem_legSpan SmallDiagram.strut (by decide))
        rw [List.prod_cons, List.prod_replicate, List.length_cons, List.length_replicate] at hl
        exact hl
      obtain ⟨P, hP, hP0⟩ := exists_polynomialModule_of_mem_legSpan e s hmem
      exact ⟨P, hP, by rw [if_neg he.ne', ← hes]; exact hP0⟩
  choose! P hP hPd using hpoly
  have hsum := PolynomialModule.sum_coeff_eq_of_forall_sum_eq d
    (legScale k (fun _ : Unit => SiteKind.asterisk) () rfl)
    (fun p => W (u p.1 * str ^ p.2)) P hP (fun n => ?_)
  · rw [Finset.sum_eq_single (0, d)] at hsum
    · have h2 : (2 : k) ^ d * (d.factorial : k) ≠ 0 :=
        mul_ne_zero (pow_ne_zero d two_ne_zero) (Nat.cast_ne_zero.mpr d.factorial_ne_zero)
      rw [hPd (0, d) (Finset.mem_antidiagonal.mpr (zero_add d)), if_pos rfl, smul_smul,
        inv_mul_cancel₀ h2, one_smul, pow_zero, mul_one] at hsum
      rw [hsum, hΥu]
    · intro p hp hne
      have hp' := Finset.mem_antidiagonal.mp hp
      rw [hPd p hp, if_neg (fun h0 => hne (Prod.ext h0 (by simp only; omega))), smul_zero]
    · intro h
      exact absurd (Finset.mem_antidiagonal.mpr (zero_add d)) h
  · apply hχinj
    have hn := h n d
    rw [map_sum] at hn
    rw [map_sum, map_sum]
    refine (Finset.sum_congr rfl fun p _ => ?_).trans
      (hn.trans (Finset.sum_congr rfl fun p _ => ?_))
    · have hcast : (n : k) + 1 = ((n + 1 : ℕ) : k) := (Nat.cast_succ n).symm
      rw [map_smul, map_smul, hcast, ← hΨ, hΥpow, hΥu]
    · rw [map_smul, hΥpow, hΥu]

end Jacobi
