/-
Rationality and behaviour at infinity of an intertwiner with polynomial coefficients.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.LaurentSeries

/-!
# Intertwiners with polynomial coefficients

Let `A o`, `B o` be square matrices of polynomials in `z` and `v` a vector that generates under
the words in the `A o` at one value of `z`.  Then a matrix `X` over an algebra above `ℂ[z]` with
`X A o = B o X` and `X v = f v` is `f` times one rational matrix `N / D`.  If a series `Y` in
`1 / z` also solves the equations, then `N / D` is regular at infinity, with the value
`Y(0) / g(0)` there.

## Main statements

* `GarsideBaxter.Transfer.exists_rationalIntertwiner`: the matrix `N / D`.
* `GarsideBaxter.Transfer.natDegree_le_and_coeff_eq`: its behaviour at infinity.
-/

namespace GarsideBaxter.Transfer

open Matrix Polynomial

section Rational

variable {n ι : Type*} [Fintype n] [DecidableEq n]

/-- An intertwiner of the generators intertwines their words. -/
theorem mul_map_list_prod {S : Type*} [CommRing S] (φ : ℂ[X] →+* S)
    {A B : ι → Matrix n n ℂ[X]} {X : Matrix n n S}
    (hX : ∀ o, X * (A o).map φ = (B o).map φ * X) (l : List ι) :
    X * ((l.map A).prod).map φ = ((l.map B).prod).map φ * X := by
  induction l with
  | nil => simp
  | cons o l ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.map_mul]
    rw [← mul_assoc, hX, mul_assoc, ih, mul_assoc]

/-- Words whose values at a point span pick a square matrix of polynomial columns with nonzero
determinant. -/
theorem exists_words_det_ne_zero (A : ι → Matrix n n ℂ[X]) (v : n → ℂ) {z₀ : ℂ}
    (hspan : Submodule.span ℂ (Set.range fun l : List ι =>
      ((l.map A).prod).map (evalRingHom z₀) *ᵥ v) = ⊤) :
    ∃ w : n → List ι,
      (Matrix.of fun i c => ((((w c).map A).prod) *ᵥ fun a => C (v a)) i).det ≠ 0 := by
  classical
  set E : List ι → n → ℂ := fun l => ((l.map A).prod).map (evalRingHom z₀) *ᵥ v with hE
  obtain ⟨b, hbs, hbspan, hbli⟩ := exists_linearIndependent ℂ (Set.range E)
  rw [hspan] at hbspan
  set bas : Module.Basis b ℂ (n → ℂ) := Module.Basis.mk hbli (by simp [hbspan])
  set e := bas.indexEquiv (Pi.basisFun ℂ n)
  choose w hw using fun x : b => hbs x.2
  refine ⟨fun c => w (e.symm c), fun hdet => ?_⟩
  have hval : ∀ i c, (evalRingHom z₀)
      (((((w (e.symm c)).map A).prod) *ᵥ fun a => C (v a)) i) = (bas.reindex e c) i := fun i c => by
    rw [bas.reindex_apply, Module.Basis.mk_apply, ← hw (e.symm c), hE, RingHom.map_mulVec]
    simp [Function.comp_def]
  have hzero : ((Pi.basisFun ℂ n).toMatrix (bas.reindex e)).det = 0 := by
    have := congrArg (evalRingHom z₀) hdet
    rw [RingHom.map_det, map_zero] at this
    convert this using 2
    ext i c
    rw [RingHom.mapMatrix_apply, map_apply, of_apply, hval, Module.Basis.toMatrix_apply,
      Pi.basisFun_repr]
  have hmul := (Pi.basisFun ℂ n).toMatrix_mul_toMatrix_flip (bas.reindex e)
  have h1 := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hzero, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

/-- **A rational intertwiner.** A generating vector at one value of `z` gives one polynomial
matrix `N` and one nonzero polynomial `D` such that every solution of the intertwining equations
that multiplies `v` by `f` is `f N / D`. -/
theorem exists_rationalIntertwiner (A B : ι → Matrix n n ℂ[X]) (v : n → ℂ) {z₀ : ℂ}
    (hspan : Submodule.span ℂ (Set.range fun l : List ι =>
      ((l.map A).prod).map (evalRingHom z₀) *ᵥ v) = ⊤) :
    ∃ (D : ℂ[X]) (N : Matrix n n ℂ[X]), D ≠ 0 ∧
      ∀ {S : Type} [CommRing S] (φ : ℂ[X] →+* S) (X : Matrix n n S) (f : S),
        (∀ o, X * (A o).map φ = (B o).map φ * X) →
        (X *ᵥ fun a => φ (C (v a))) = f • (fun a => φ (C (v a))) →
        φ D • X = f • N.map φ := by
  obtain ⟨w, hdet⟩ := exists_words_det_ne_zero A v hspan
  set P : Matrix n n ℂ[X] :=
    of fun i c => ((((w c).map A).prod) *ᵥ fun a => C (v a)) i
  set P' : Matrix n n ℂ[X] :=
    of fun i c => ((((w c).map B).prod) *ᵥ fun a => C (v a)) i
  refine ⟨P.det, P' * P.adjugate, hdet, fun {S} _ φ X f hX hv => ?_⟩
  have hcol : X * P.map φ = f • P'.map φ := by
    refine ext_col fun c => ?_
    have hA : ∀ Q : ι → Matrix n n ℂ[X],
        (fun i => φ (((((w c).map Q).prod) *ᵥ fun a => C (v a)) i)) =
          ((((w c).map Q).prod).map φ *ᵥ fun a => φ (C (v a))) := fun Q =>
      funext fun i => RingHom.map_mulVec φ _ _ i
    change X *ᵥ (fun i => φ (((((w c).map A).prod) *ᵥ fun a => C (v a)) i)) =
      f • fun i => φ (((((w c).map B).prod) *ᵥ fun a => C (v a)) i)
    rw [hA, hA, mulVec_mulVec, mul_map_list_prod φ hX, ← mulVec_mulVec, hv, mulVec_smul]
  calc φ P.det • X = X * (P.map φ * P.adjugate.map φ) := by
        rw [← Matrix.map_mul, mul_adjugate,
          show (P.det • (1 : Matrix n n ℂ[X])).map φ = φ P.det • (1 : Matrix n n S) by
            ext i j; by_cases h : i = j <;> simp [h, one_apply],
          Matrix.mul_smul, mul_one]
    _ = f • (P' * P.adjugate).map φ := by rw [← mul_assoc, hcol, smul_mul, Matrix.map_mul]

end Rational

section Infinity

open LaurentSeries

/-- Evaluation of polynomials at `1 / z` in Laurent series. -/
noncomputable def atInfinity : ℂ[X] →+* LaurentSeries ℂ :=
  eval₂RingHom HahnSeries.C (HahnSeries.single (-1 : ℤ) 1)

/-- At infinity a polynomial of degree at most `d` is its reflection divided by the `d`-th power
of the variable. -/
theorem atInfinity_mul_single {p : ℂ[X]} {d : ℕ} (hp : p.natDegree ≤ d) :
    atInfinity p * HahnSeries.single (d : ℤ) 1 =
      HahnSeries.ofPowerSeries ℤ ℂ (p.reflect d : ℂ[X]) := by
  refine Polynomial.induction_with_natDegree_le
    (fun p : ℂ[X] => atInfinity p * HahnSeries.single (d : ℤ) 1 =
      HahnSeries.ofPowerSeries ℤ ℂ (p.reflect d : ℂ[X])) d ?_ ?_ ?_ p hp
  · simp
  · intro k r _ hk
    rw [atInfinity, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X_pow, reflect_C_mul,
      reflect_monomial, revAt_le hk, coe_mul, coe_C, coe_pow, coe_X, map_mul,
      HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X_pow, mul_assoc,
      HahnSeries.single_pow, one_pow, HahnSeries.single_mul_single, one_mul, Nat.cast_sub hk]
    congr 2
    simp
    ring_nf
  · intro p r _ _ hp hr
    simp only [map_add, reflect_add, coe_add, add_mul, hp, hr]

variable {n ι : Type*} [Fintype n]

/-- **Regularity at infinity.** A series `Y` in `1 / z` that solves the intertwining equations,
cleared of denominators, bounds the degree of the rational intertwiner and gives its value at
infinity. -/
theorem natDegree_le_and_coeff_eq {A B : ι → Matrix n n ℂ[X]} {v : n → ℂ} {D : ℂ[X]}
    {N : Matrix n n ℂ[X]}
    (huniv : ∀ (X : Matrix n n (LaurentSeries ℂ)) (f : LaurentSeries ℂ),
        (∀ o, X * (A o).map atInfinity = (B o).map atInfinity * X) →
        (X *ᵥ fun a => atInfinity (C (v a))) = f • (fun a => atInfinity (C (v a))) →
        atInfinity D • X = f • N.map atInfinity)
    (s : ι → ℕ) (hA : ∀ o i j, (A o i j).natDegree ≤ s o)
    (hB : ∀ o i j, (B o i j).natDegree ≤ s o)
    {Y : Matrix n n (PowerSeries ℂ)} {g : PowerSeries ℂ} (hg : PowerSeries.constantCoeff g ≠ 0)
    (hY : ∀ o, Y * (A o).map (fun p => ((p.reflect (s o) : ℂ[X]) : PowerSeries ℂ)) =
      (B o).map (fun p => ((p.reflect (s o) : ℂ[X]) : PowerSeries ℂ)) * Y)
    (hv : (Y *ᵥ fun a => PowerSeries.C (v a)) = g • fun a => PowerSeries.C (v a)) :
    ∀ i j, (N i j).natDegree ≤ D.natDegree ∧
      PowerSeries.constantCoeff g * (N i j).coeff D.natDegree =
        D.leadingCoeff * PowerSeries.constantCoeff (Y i j) := by
  set ofPS := HahnSeries.ofPowerSeries ℤ ℂ
  have key := huniv (Y.map ofPS) (ofPS g) (fun o => ?_) ?_
  · intro i j
    set e := D.natDegree
    set d := max e (N i j).natDegree
    have hij : (D.reflect d : PowerSeries ℂ) * Y i j = g * ((N i j).reflect d : ℂ[X]) := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      have := congrArg (fun M => M i j * HahnSeries.single (d : ℤ) (1 : ℂ)) key
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at this
      rw [mul_right_comm, atInfinity_mul_single (le_max_left _ _), mul_assoc,
        atInfinity_mul_single (le_max_right _ _)] at this
      simpa [map_mul] using this
    have hdeg : (N i j).natDegree ≤ e := by
      by_contra hlt
      rw [not_le] at hlt
      have h0 := congrArg PowerSeries.constantCoeff hij
      rw [map_mul, map_mul, constantCoeff_coe, constantCoeff_coe, coeff_reflect, coeff_reflect,
        revAt_le (Nat.zero_le d), Nat.sub_zero, show d = (N i j).natDegree from max_eq_right hlt.le,
        coeff_eq_zero_of_natDegree_lt hlt, zero_mul] at h0
      have hne : N i j ≠ 0 := fun h => by simp [h] at hlt
      exact mul_ne_zero hg (leadingCoeff_ne_zero.2 hne) h0.symm
    refine ⟨hdeg, ?_⟩
    have h0 := congrArg PowerSeries.constantCoeff hij
    rw [map_mul, map_mul, constantCoeff_coe, constantCoeff_coe, coeff_reflect, coeff_reflect,
      revAt_le (Nat.zero_le d), Nat.sub_zero, show d = e from max_eq_left hdeg] at h0
    exact h0.symm
  · have h := congrArg (fun M => M.map ofPS) (hY o)
    simp only [Matrix.map_mul, Matrix.map_map] at h
    have hr : ∀ M : Matrix n n ℂ[X], (∀ i j, (M i j).natDegree ≤ s o) →
        M.map (⇑ofPS ∘ fun p => ((p.reflect (s o) : ℂ[X]) : PowerSeries ℂ)) =
          HahnSeries.single (s o : ℤ) (1 : ℂ) • M.map atInfinity := fun M hM => by
      ext i j
      rw [Matrix.map_apply, Function.comp_apply, ← atInfinity_mul_single (hM i j),
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_comm]
    rw [hr _ (hA o), hr _ (hB o)] at h
    refine Matrix.ext fun i j => ?_
    have h' := congrFun (congrFun h i) j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, mul_left_comm (_ : LaurentSeries ℂ)
      (HahnSeries.single (s o : ℤ) (1 : ℂ)), mul_assoc, ← Finset.mul_sum] at h'
    simpa only [Matrix.mul_apply] using
      mul_left_cancel₀ (HahnSeries.single_ne_zero one_ne_zero) h'
  · have h := congrArg (fun u : n → PowerSeries ℂ => ⇑ofPS ∘ u) hv
    have hC : (fun a => atInfinity (C (v a))) = ⇑ofPS ∘ fun a => PowerSeries.C (v a) :=
      funext fun a => by simp [atInfinity, ofPS, HahnSeries.ofPowerSeries_C]
    rw [hC]
    refine funext fun a => ?_
    rw [← RingHom.map_mulVec]
    exact (congrFun h a).trans (map_mul ofPS _ _)

end Infinity

end GarsideBaxter.Transfer
