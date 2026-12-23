/-
The exponentials of commuting nilpotent matrices of an affine algebraic group, as a subscheme.
-/
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Canon.Lemmas.Hopf.ReductivePoints.Matrices
import Canon.Lemmas.LinearAlgebraicGroup.GroupClosure

/-!
# The subgroup of exponentials of commuting nilpotent matrices

Let `c` be a point matrix of an affine complex algebraic group and `a` a space of commuting
nilpotent matrices in the Lie algebra of its group of matrices.  In coordinates of `a` the
functions of the group restrict to polynomials, and to all of them: as `exp (k X) = exp X ^ k`,
interpolation at natural numbers writes `X` as a combination of powers of `exp X`.

## Main results

* `HopfPoint.IsPointMatrix.exists_expParametrisation`: the restriction, a surjection to a
  polynomial ring.
-/

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

open WithConv

attribute [local instance] LieRing.ofAssociativeRing

namespace HopfPoint

/-- The exponential of a matrix with vanishing `N`th power is a finite sum. -/
theorem exp_eq_sum_of_pow_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ}
    {N : ℕ} (hX : X ^ N = 0) :
    NormedSpace.exp X = ∑ i ∈ Finset.range N, ((i.factorial : ℂ))⁻¹ • X ^ i := by
  rw [NormedSpace.exp_eq_tsum ℂ]
  refine tsum_eq_sum fun i hi => ?_
  rw [Finset.mem_range, not_lt] at hi
  rw [pow_eq_zero_of_le hi hX, smul_zero]

/-- Weights at `0, …, N - 1` that read off the linear coefficient of a polynomial. -/
theorem exists_sum_mul_pow_eq_ite (N : ℕ) :
    ∃ w : ℕ → ℂ, ∀ m < N,
      ∑ k ∈ Finset.range N, w k * (k : ℂ) ^ m = if m = 1 then 1 else 0 := by
  classical
  refine ⟨fun k => (Lagrange.basis (Finset.range N) (fun i : ℕ => (i : ℂ)) k).coeff 1,
    fun m hm => ?_⟩
  have h := Lagrange.eq_interpolate (s := Finset.range N) (v := fun i : ℕ => (i : ℂ))
    (f := (Polynomial.X : Polynomial ℂ) ^ m) Nat.cast_injective.injOn
    (by rw [Polynomial.degree_X_pow, Finset.card_range]; exact_mod_cast hm)
  have h' := congrArg (fun p => Polynomial.coeff p 1) h
  simp only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.eval_pow, Polynomial.eval_X] at h'
  rw [Finset.sum_congr rfl fun k _ => mul_comm _ _, ← h']
  exact if_congr eq_comm rfl rfl

variable {H : Type*} [CommRing H] [HopfAlgebra ℂ H] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {c : Matrix ι ι H}

/-- The functions of the group restrict onto the polynomials in linear coordinates of a space of
commuting nilpotent matrices of its Lie algebra, by the exponential. -/
theorem IsPointMatrix.exists_expParametrisation (hc : IsPointMatrix c)
    (a : Submodule ℂ (Matrix ι ι ℂ)) (ha : ∀ X ∈ a, ∀ Y ∈ a, Commute X Y)
    (hn : ∀ X ∈ a, IsNilpotent X)
    (hle : a ≤ (LinearAlgebraicGroup.lieAlgebra hc.pointGroup).toSubmodule) :
    ∃ (d : ℕ) (ψ : H →ₐ[ℂ] MvPolynomial (Fin d) ℂ), Function.Surjective ψ ∧
      ∀ g : WithConv (H →ₐ[ℂ] ℂ), (∀ x, ψ x = 0 → g.ofConv x = 0) ↔
        hc.pointHom g ∈ LinearAlgebraicGroup.expSubgroup a ha := by
  classical
  let e := Module.finBasis ℂ a
  let X : (Fin (Module.finrank ℂ a) → ℂ) → Matrix ι ι ℂ := fun v =>
    (∑ i, v i • e i : a)
  have hXsum : ∀ v, X v = ∑ i, v i • (e i : Matrix ι ι ℂ) := fun v => by simp [X]
  have hXmem : ∀ v, X v ∈ a := fun v => (∑ i, v i • e i : a).2
  obtain ⟨N, hN, hpow⟩ : ∃ N : ℕ, 1 < N ∧ ∀ v, X v ^ N = 0 := by
    refine ⟨Fintype.card ι + 2, by omega, fun v => ?_⟩
    have hc' : (X v).charpoly = Polynomial.X ^ Fintype.card ι :=
      sub_eq_zero.1 (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent (hn _ (hXmem v))).eq_zero
    have h0 := Matrix.aeval_self_charpoly (X v)
    rw [hc', map_pow, Polynomial.aeval_X] at h0
    rw [pow_add, h0, zero_mul]
  -- the points and the restriction to functions of the coordinates
  have hpt : ∀ v, ∃ g, hc.pointHom g = LinearAlgebraicGroup.expUnit (X v) := fun v =>
    LinearAlgebraicGroup.expUnit_mem_of_mem_lieAlgebra hc.isClosed_pointGroup (hle (hXmem v))
  choose pt hpt using hpt
  let Φ : H →ₐ[ℂ] ((Fin (Module.finrank ℂ a) → ℂ) → ℂ) :=
    AlgHom.pi fun v => (pt v).ofConv
  let E : MvPolynomial (Fin (Module.finrank ℂ a)) ℂ →ₐ[ℂ]
      ((Fin (Module.finrank ℂ a) → ℂ) → ℂ) :=
    AlgHom.pi fun v => MvPolynomial.aeval v
  have hE : Function.Injective E := fun p q h => MvPolynomial.funext fun v => congrFun h v
  have hΦc : ∀ i j v, Φ (c i j) v = NormedSpace.exp (X v) i j := fun i j v => by
    change (pt v).ofConv (c i j) = _
    rw [← hc.pointHom_apply, hpt, LinearAlgebraicGroup.val_expUnit]
  have hle₁ : Φ.range ≤ E.range := by
    rw [← Algebra.map_top, ← hc.adjoin_eq_top, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨⟨i, j⟩, rfl⟩, rfl⟩
    let M : Matrix ι ι (MvPolynomial (Fin (Module.finrank ℂ a)) ℂ) :=
      ∑ k : Fin (Module.finrank ℂ a),
        (MvPolynomial.X k : MvPolynomial (Fin (Module.finrank ℂ a)) ℂ) •
          (e k : Matrix ι ι ℂ).map fun r => MvPolynomial.C r
    refine ⟨∑ k ∈ Finset.range N, MvPolynomial.C ((k.factorial : ℂ))⁻¹ * (M ^ k) i j,
      funext fun v => ?_⟩
    have hM : (MvPolynomial.aeval v).mapMatrix M = X v := by
      ext p q
      simp [M, hXsum, Matrix.sum_apply, Matrix.map_apply]
    change MvPolynomial.aeval v (∑ k ∈ Finset.range N, _) = Φ (c i j) v
    rw [hΦc, exp_eq_sum_of_pow_eq_zero (hpow v), Matrix.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, MvPolynomial.aeval_C, Matrix.smul_apply, smul_eq_mul, ← hM, ← map_pow,
      AlgHom.mapMatrix_apply, Matrix.map_apply]
    rfl
  have hle₂ : E.range ≤ Φ.range := by
    rw [← Algebra.map_top, ← MvPolynomial.adjoin_range_X, AlgHom.map_adjoin,
      Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    obtain ⟨L, hL⟩ := (e.coord m).exists_extend
    have hLX : ∀ v, L (X v) = v m := fun v => by
      have h := LinearMap.congr_fun hL (∑ i, v i • e i)
      rw [LinearMap.comp_apply, Submodule.subtype_apply] at h
      change L (((∑ i, v i • e i : a) : Matrix ι ι ℂ)) = v m
      rw [h, Module.Basis.coord_apply, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single m]
      · simp
      · exact fun b _ hb => by simp [Finsupp.single_eq_of_ne hb.symm]
      · simp
    obtain ⟨w, hw⟩ := exists_sum_mul_pow_eq_ite N
    have hXexp : ∀ v, X v = ∑ k ∈ Finset.range N, w k • NormedSpace.exp (X v) ^ k := fun v => by
      have h1 : ∀ k : ℕ, w k • NormedSpace.exp (X v) ^ k = ∑ i ∈ Finset.range N,
          (w k * (k : ℂ) ^ i * ((i.factorial : ℂ))⁻¹) • X v ^ i := fun k => by
        have hk : ((k : ℂ) • X v) ^ N = 0 := by rw [smul_pow, hpow, smul_zero]
        rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, exp_eq_sum_of_pow_eq_zero hk,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_pow, smul_smul, smul_smul]
        ring_nf
      rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm,
        Finset.sum_congr rfl fun i hi => (Finset.sum_smul).symm, Finset.sum_eq_single 1]
      · rw [← Finset.sum_mul, hw 1 hN]
        simp
      · intro i hi h
        rw [← Finset.sum_mul, hw i (Finset.mem_range.1 hi), if_neg h, zero_mul, zero_smul]
      · exact fun h => absurd (Finset.mem_range.2 hN) h
    refine ⟨∑ k ∈ Finset.range N, ∑ p, ∑ q,
      (w k * L (Matrix.single p q 1)) • (c ^ k) p q, funext fun v => ?_⟩
    change Φ _ v = MvPolynomial.aeval v (MvPolynomial.X m)
    rw [MvPolynomial.aeval_X, ← hLX v, hXexp v]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (pt v).ofConv.mapMatrix (c ^ k) = NormedSpace.exp (X v) ^ k := by
      rw [map_pow]
      congr 1
      ext p q
      exact hΦc p q v
    conv_rhs => rw [Matrix.matrix_eq_sum_single (NormedSpace.exp (X v) ^ k)]
    simp only [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hs : ∀ r : ℂ, Matrix.single p q r = r • Matrix.single p q 1 := fun r => by simp
    rw [← hk, hs (((pt v).ofConv.mapMatrix (c ^ k)) p q), map_smul, smul_eq_mul]
    change _ * (pt v).ofConv ((c ^ k) p q) = _
    rw [AlgHom.mapMatrix_apply, Matrix.map_apply]
    ring
  let ψ : H →ₐ[ℂ] MvPolynomial (Fin (Module.finrank ℂ a)) ℂ :=
    (AlgEquiv.ofInjective E hE).symm.toAlgHom.comp
      (Φ.codRestrict E.range fun x => hle₁ ⟨x, rfl⟩)
  have hψ : ∀ x, E (ψ x) = Φ x := fun x =>
    congrArg Subtype.val
      ((AlgEquiv.ofInjective E hE).apply_symm_apply ⟨Φ x, hle₁ ⟨x, rfl⟩⟩)
  have hsurj : Function.Surjective ψ := fun p => by
    obtain ⟨x, hx⟩ := hle₂ (AlgHom.mem_range_self E p)
    exact ⟨x, hE ((hψ x).trans hx)⟩
  have hptψ : ∀ v x, (pt v).ofConv x = MvPolynomial.aeval v (ψ x) := fun v x =>
    (congrFun (hψ x) v).symm
  refine ⟨_, ψ, hsurj, fun g => ⟨fun h => ?_, ?_⟩⟩
  · let f := AlgHom.liftOfSurjective ψ hsurj g.ofConv fun x hx => h x hx
    refine ⟨X (fun i => f (MvPolynomial.X i)), hXmem _, ?_⟩
    rw [← hpt]
    refine congrArg hc.pointHom (WithConv.ofConv_injective (AlgHom.ext fun x => ?_))
    rw [hptψ, ← AlgHom.liftOfSurjective_apply ψ hsurj g.ofConv (fun x hx => h x hx) x]
    exact AlgHom.congr_fun (MvPolynomial.algHom_ext fun i => by simp [f]) (ψ x)
  · rintro ⟨Y, hY, hYg⟩ x hx
    have hv : X (fun i => e.repr ⟨Y, hY⟩ i) = Y := congrArg Subtype.val (e.sum_repr ⟨Y, hY⟩)
    have : g = pt fun i => e.repr ⟨Y, hY⟩ i := hc.pointHom_injective (by rw [hpt, hv, hYg])
    rw [this, hptψ, hx, map_zero]

end HopfPoint

end
