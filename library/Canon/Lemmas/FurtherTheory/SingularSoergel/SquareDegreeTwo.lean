import Canon.Lemmas.FurtherTheory.SingularSoergel.SquareRing

/-!
# The part of degree two of the bimodule of a crossing

For colours `a, b ≥ 1` the bimodule `M_0` of a crossing has in degree two the sums of the roots of
its four alphabets `A'`, `B`, `C'`, `D`, with the one relation that comes from `A' B = C' D`; so
this part has dimension three.

## Main results

* `FurtherTheory.SingularSoergel.rootSum_relation`: the relation.
* `FurtherTheory.SingularSoergel.finrank_squarePiece_two`: the dimension.
-/

open Polynomial

noncomputable section

namespace FurtherTheory.SingularSoergel

open Soergel Soergel.Singular

variable {K : Type} [Field K] {a b i : ℕ}

/-- The sum of the roots of an alphabet, up to sign. -/
def rootSum (K : Type) [Field K] {n : ℕ} (g : Fin n → SquareGen a b i) (hn : 0 < n) :
    SquareRing K a b i :=
  Ideal.Quotient.mk _ (MvPolynomial.X (g ⟨n - 1, by omega⟩))

/-- The polynomial `T ^ (n - 1) (T - s)` is monic of degree `n`. -/
theorem hasTop_X_pow_mul {n : ℕ} (hn : 0 < n) (s : K) : HasTop n (X ^ (n - 1) * (X - C s)) := by
  have h : HasTop (n - 1) (X ^ (n - 1) : K[X]) := ⟨by simp, by simp⟩
  have := h.mul (hasTop_X_sub_C s)
  rwa [Nat.sub_add_cancel hn] at this

/-- Its second coefficient. -/
theorem coeff_X_pow_mul {n : ℕ} (hn : 0 < n) (s : K) :
    (X ^ (n - 1) * (X - C s)).coeff (n - 1) = -s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [mul_sub, coeff_X_pow, ← pow_succ]

/-- The four sums of roots satisfy one relation. -/
theorem rootSum_relation (ha : 0 < a) (hb : 0 < b) :
    rootSum K (SquareGen.leftFirst : Fin (a - 0) → SquareGen a b 0) ha +
        rootSum K SquareGen.leftSecond hb =
      rootSum K (SquareGen.rightFirst : Fin (b - 0) → SquareGen a b 0) hb +
        rootSum K SquareGen.rightSecond ha := by
  have := Soergel.Singular.nontrivial_squareRing (k := K) (a := a) (b := b) (i := 0)
    (Nat.zero_le _) (Nat.zero_le _)
  have key : ∀ {n : ℕ} (g : Fin n → SquareGen a b 0) (hn : 0 < n),
      (squarePoly K a b 0 g).nextCoeff = rootSum K g hn := fun {n} g hn => by
    have h : HasTop n (squarePoly K a b 0 g) := hasTop_monicOf _
    rw [nextCoeff_of_natDegree_pos (h.natDegree_eq.symm ▸ hn), h.natDegree_eq]
    exact coeff_squarePoly K a b 0 (g := g) ⟨n - 1, by omega⟩
  have h := congrArg nextCoeff (squarePoly_relation K a b 0)
  have hm : ∀ {n : ℕ} (g : Fin n → SquareGen a b 0), (squarePoly K a b 0 g).Monic := fun g =>
    (hasTop_monicOf _).monic
  rw [(hm _).nextCoeff_mul (hm _), (hm _).nextCoeff_mul (hm _)] at h
  rw [← key, ← key, ← key, ← key]
  exact h

/-- A monomial of the least positive degree is a variable. -/
theorem eq_single_of_weight_eq {σ : Type*} {w : σ → ℤ} {d : ℤ} (hd : 0 < d) (hw : ∀ s, d ≤ w s)
    {m : σ →₀ ℕ} (hm : Finsupp.weight w m = d) : ∃ s, m = Finsupp.single s 1 ∧ w s = d := by
  have hle : d * (m.sum fun _ n => n : ℕ) ≤ Finsupp.weight w m := by
    rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hw s) (Int.natCast_nonneg _)
  rw [hm] at hle
  have hne : (m.sum fun _ n => n) ≠ 0 := fun h => by
    have : m = 0 := by
      ext s
      by_contra hs
      have := Finset.single_le_sum (f := fun s => m s) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.2 hs)
      rw [Finsupp.sum] at h
      simp only [Finsupp.coe_zero, Pi.zero_apply] at hs
      omega
    rw [this, map_zero] at hm
    omega
  have h1 : (m.sum fun _ n => n) = 1 := by
    have : ((m.sum fun _ n => n : ℕ) : ℤ) ≤ 1 := by
      by_contra h
      nlinarith
    omega
  obtain ⟨s, rfl⟩ := (Finsupp.sum_eq_one_iff _).1 h1
  exact ⟨s, rfl, by simpa [Finsupp.weight_apply] using hm⟩

/-- The variables of degree two span the part of degree two. -/
theorem squarePiece_two_le (ha : 0 < a) (hb : 0 < b) :
    squarePiece K a b 0 2 ≤ Submodule.span K (Set.range
      ![rootSum K SquareGen.leftSecond hb,
        rootSum K (SquareGen.rightFirst : Fin (b - 0) → SquareGen a b 0) hb,
        rootSum K SquareGen.rightSecond ha]) := by
  rintro _ ⟨f, hf, rfl⟩
  set S := Submodule.span K (Set.range ![rootSum K SquareGen.leftSecond hb,
    rootSum K (SquareGen.rightFirst : Fin (b - 0) → SquareGen a b 0) hb,
    rootSum K SquareGen.rightSecond ha])
  have h1 : rootSum K SquareGen.leftSecond hb ∈ S := Submodule.subset_span ⟨0, rfl⟩
  have h2 : rootSum K (SquareGen.rightFirst : Fin (b - 0) → SquareGen a b 0) hb ∈ S :=
    Submodule.subset_span ⟨1, rfl⟩
  have h3 : rootSum K SquareGen.rightSecond ha ∈ S := Submodule.subset_span ⟨2, rfl⟩
  have h0 : rootSum K (SquareGen.leftFirst : Fin (a - 0) → SquareGen a b 0) ha ∈ S := by
    rw [eq_sub_of_add_eq (rootSum_relation ha hb)]
    exact sub_mem (add_mem h2 h3) h1
  have key : ∀ {n : ℕ} {g : Fin n → SquareGen a b 0} {hn : 0 < n}, rootSum K g hn ∈ S →
      ∀ r : Fin n, 2 * ((n : ℤ) - r) = 2 → Ideal.Quotient.mk _ (MvPolynomial.X (g r)) ∈ S :=
    fun {n g hn} h r hr => by
      have hr' : (⟨n - 1, Nat.sub_lt hn one_pos⟩ : Fin n) = r := Fin.ext (by simp; omega)
      exact hr' ▸ h
  have hX : ∀ g : SquareGen a b 0, squareWeight a b 0 g = 2 →
      Ideal.Quotient.mk (squareIdeal K a b 0) (MvPolynomial.X g) ∈ S := fun g hg => by
    rcases g with r | r | r | r | r
    · exact r.elim0
    · exact key h0 r hg
    · exact key h1 r hg
    · exact key h2 r hg
    · exact key h3 r hg
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  obtain ⟨g, rfl, hg⟩ := eq_single_of_weight_eq (w := squareWeight a b 0) two_pos (fun g => by
    rcases g with r | r | r | r | r
    · exact r.elim0
    all_goals simp only [squareWeight]; omega) (hf (MvPolynomial.mem_support_iff.1 hm))
  have := Submodule.smul_mem _ (MvPolynomial.coeff (Finsupp.single g 1) f) (hX g hg)
  convert this using 1
  change Ideal.Quotient.mkₐ K _ _ = _ • Ideal.Quotient.mkₐ K _ _
  rw [← map_smul, MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul_X_eq_monomial]

/-- The three remaining sums of roots are independent. -/
theorem linearIndependent_rootSum (ha : 0 < a) (hb : 0 < b) :
    LinearIndependent K ![rootSum K SquareGen.leftSecond hb,
      rootSum K (SquareGen.rightFirst : Fin (b - 0) → SquareGen a b 0) hb,
      rootSum K SquareGen.rightSecond ha] := by
  have hval : ∀ {n : ℕ} {g : Fin n → SquareGen a b 0} (hn : 0 < n) (s : K)
      {φ : SquareRing K a b 0 →ₐ[K] K},
      (squarePoly K a b 0 g).map φ.toRingHom = X ^ (n - 1) * (X - C s) → φ (rootSum K g hn) = -s :=
    fun {n g} hn s φ h => by
      have := congrArg (fun F : K[X] => F.coeff (n - 1)) h
      rw [coeff_X_pow_mul hn, coeff_map] at this
      rw [← this]
      exact congrArg φ (coeff_squarePoly K a b 0 (g := g) ⟨n - 1, by omega⟩).symm
  have hY : HasTop 0 (1 : K[X]) := ⟨by simp, by simp⟩
  have point : ∀ s t : K, ∃ φ : SquareRing K a b 0 →ₐ[K] K,
      φ (rootSum K SquareGen.leftSecond hb) = -t ∧
      φ (rootSum K (SquareGen.rightFirst : Fin (b - 0) → SquareGen a b 0) hb) = -s ∧
      φ (rootSum K SquareGen.rightSecond ha) = -t := fun s t => by
    obtain ⟨φ, -, -, h2, h3, h4⟩ := exists_squareHom (k := K) (a := a) (b := b) (i := 0) hY
      (hasTop_X_pow_mul ha s) (hasTop_X_pow_mul hb t) (hasTop_X_pow_mul hb s)
      (hasTop_X_pow_mul ha t) (by ring)
    exact ⟨φ, hval hb t h2, hval hb s h3, hval ha t h4⟩
  have point' : ∀ s t : K, ∃ φ : SquareRing K a b 0 →ₐ[K] K,
      φ (rootSum K SquareGen.leftSecond hb) = -t ∧
      φ (rootSum K (SquareGen.rightFirst : Fin (b - 0) → SquareGen a b 0) hb) = -t ∧
      φ (rootSum K SquareGen.rightSecond ha) = -s := fun s t => by
    obtain ⟨φ, -, -, h2, h3, h4⟩ := exists_squareHom (k := K) (a := a) (b := b) (i := 0) hY
      (hasTop_X_pow_mul ha s) (hasTop_X_pow_mul hb t) (hasTop_X_pow_mul hb t)
      (hasTop_X_pow_mul ha s) (by ring)
    exact ⟨φ, hval hb t h2, hval hb t h3, hval ha s h4⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_three] at hc
  have hφ : ∀ φ : SquareRing K a b 0 →ₐ[K] K,
      c 0 * φ (rootSum K SquareGen.leftSecond hb) +
        c 1 * φ (rootSum K (SquareGen.rightFirst : Fin (b - 0) → SquareGen a b 0) hb) +
          c 2 * φ (rootSum K SquareGen.rightSecond ha) = 0 := fun φ => by
    simpa using congrArg φ hc
  obtain ⟨φ₁, p0, p1, p2⟩ := point 1 0
  obtain ⟨φ₂, q0, q1, q2⟩ := point' 1 0
  obtain ⟨φ₃, r0, r1, r2⟩ := point 0 1
  have e1 := hφ φ₁
  have e2 := hφ φ₂
  have e3 := hφ φ₃
  rw [p0, p1, p2] at e1
  rw [q0, q1, q2] at e2
  rw [r0, r1, r2] at e3
  have c1 : c 1 = 0 := by linear_combination -e1
  have c2 : c 2 = 0 := by linear_combination -e2
  have c0 : c 0 = 0 := by linear_combination -e3 - c2
  intro j
  fin_cases j <;> assumption

/-- **The part of degree two of the bimodule `M_0` of a crossing has dimension three**: the sums of
the roots of the four alphabets, with one relation. -/
theorem finrank_squarePiece_two (ha : 0 < a) (hb : 0 < b) :
    Module.finrank K (squarePiece K a b 0 2) = 3 := by
  have hle : Submodule.span K (Set.range ![rootSum K SquareGen.leftSecond hb,
      rootSum K (SquareGen.rightFirst : Fin (b - 0) → SquareGen a b 0) hb,
      rootSum K SquareGen.rightSecond ha]) ≤ squarePiece K a b 0 2 := by
    have key : ∀ {n : ℕ} {g : Fin n → SquareGen a b 0} (hn : 0 < n),
        (∀ r : Fin n, squareWeight a b 0 (g r) = 2 * ((n : ℤ) - r)) →
          rootSum K g hn ∈ squarePiece K a b 0 2 := fun {n g} hn h =>
      mem_of_eq (gen_mem_squarePiece K a b 0 _) ((h _).trans (by simp; omega))
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    fin_cases j
    exacts [key hb fun _ => rfl, key hb fun _ => rfl, key ha fun _ => rfl]
  rw [le_antisymm (squarePiece_two_le ha hb) hle,
    finrank_span_eq_card (linearIndependent_rootSum ha hb), Fintype.card_fin]

end FurtherTheory.SingularSoergel
