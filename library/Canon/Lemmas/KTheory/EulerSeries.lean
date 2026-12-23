import Canon.Lemmas.KTheory.EulerFormBasis
import Mathlib.RingTheory.LaurentSeries

/-!
# The Euler form with values in Laurent series

For a graded algebra `A` over a field `k`, the graded dimension `dim_q Hom(P, P')` of the
homomorphisms between two finitely generated graded projective modules is a series: the
coefficient of `q ^ n` is the dimension of the space of the homomorphisms that raise the degree
by `n`. It is a Laurent series when these spaces are finite-dimensional and vanish for `n` far
below `0`; it is a Laurent polynomial only when they vanish for almost all `n`, as over a
finite-dimensional algebra. This file treats biadditive maps on the Grothendieck group with
values in the Laurent series `ℤ((q))` that are the Euler form `⟨[P], [P']⟩ = dim_q Hom(P, P')`:
there is at most one, it is antilinear in the first variable and linear in the second for the
shift, it is the graded dimension of the corner `e A e'` on the classes of `A e` and `A e'`,
and the Euler form with values in the Laurent polynomials, when there is one, gives it.

## Main definitions

* `KTheory.toLaurentSeries`: a Laurent polynomial as a Laurent series.
* `KTheory.GradedK0.IsEulerSeries B`: the biadditive map `B` with values in the Laurent series
  is the Euler form.
-/

universe u v

open CategoryTheory GradedModuleCatB

namespace KTheory

open LaurentPolynomial

/-- A Laurent polynomial with integer coefficients as a Laurent series: the series with the
same coefficients. -/
noncomputable def toLaurentSeries : LaurentPolynomial ℤ →+ LaurentSeries ℤ where
  toFun p := HahnSeries.ofFinsupp p.coeff
  map_zero' := HahnSeries.ext rfl
  map_add' _ _ := HahnSeries.ext rfl

/-- The coefficients of the Laurent series of a Laurent polynomial. -/
theorem coeff_toLaurentSeries (p : LaurentPolynomial ℤ) (n : ℤ) :
    (toLaurentSeries p).coeff n = p.coeff n :=
  rfl

/-- The Laurent series of the monomial `T ^ a` is the monomial `q ^ a`. -/
theorem toLaurentSeries_T (a : ℤ) :
    toLaurentSeries (T a) = HahnSeries.single a (1 : ℤ) := by
  refine HahnSeries.ext (funext fun n => ?_)
  rw [coeff_toLaurentSeries, T_apply, HahnSeries.coeff_single]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

namespace GradedK0

open IdemModule

variable {k : Type v} {A : Type u} [Field k] [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ι ι' : Type} [Fintype ι] [Fintype ι']

/-- The biadditive map `B` on the Grothendieck group of a graded algebra over a field `k`,
with values in the Laurent series with integer coefficients, is the Euler form
`⟨[P], [P']⟩ = dim_q Hom(P, P')`: for finitely generated graded projective modules `P` and `P'`
and every integer `n`, the space `P⟦n⟧ ⟶ P'` of the homomorphisms `P → P'` that raise the
degree by `n` is finite-dimensional over `k`, and its dimension is the coefficient of `q ^ n`
in `B [P] [P']`. -/
def IsEulerSeries (B : GradedK0 𝒜 →+ GradedK0 𝒜 →+ LaurentSeries ℤ) : Prop :=
  ∀ (P P' : GradedModuleCatB 𝒜) (hP : isFGProjective 𝒜 P) (hP' : isFGProjective 𝒜 P') (n : ℤ),
    Module.Finite k (P⟦n⟧ ⟶ P') ∧
      (B (of P hP) (of P' hP')).coeff n = (Module.finrank k (P⟦n⟧ ⟶ P') : ℤ)

/-- The Euler form with values in the Laurent polynomials, read in the Laurent series, is the
Euler form with values in the Laurent series. -/
theorem IsEulerForm.isEulerSeries {B : GradedK0 𝒜 →+ GradedK0 𝒜 →+ LaurentPolynomial ℤ}
    (h : IsEulerForm B) : IsEulerSeries ((AddMonoidHom.compHom toLaurentSeries).comp B) :=
  fun P P' hP hP' n => h P P' hP hP' n

/-- A finite-dimensional graded algebra over a field has an Euler form with values in the
Laurent series. -/
theorem exists_isEulerSeries [Module.Finite k A] :
    ∃ B : GradedK0 𝒜 →+ GradedK0 𝒜 →+ LaurentSeries ℤ, IsEulerSeries B := by
  obtain ⟨B, hB⟩ := exists_isEulerForm (k := k) (𝒜 := 𝒜)
  exact ⟨_, hB.isEulerSeries⟩

/-- The Euler form on the classes of two homogeneous idempotent matrices: the space of the
matrices of the homomorphisms of degree `n` is finite-dimensional, and its dimension is the
coefficient of `q ^ n`. -/
theorem IsEulerSeries.coeff_ofIdem {B : GradedK0 𝒜 →+ GradedK0 𝒜 →+ LaurentSeries ℤ}
    (h : IsEulerSeries B) (P : Datum 𝒜 ι) (P' : Datum 𝒜 ι') (n : ℤ) :
    Module.Finite k (homSpace P P' n) ∧
      (B (ofIdem P) (ofIdem P')).coeff n = (Module.finrank k (homSpace P P' n) : ℤ) := by
  classical
  obtain ⟨h1, h2⟩ := h P.module P'.module P.isFGProjective_module P'.isFGProjective_module n
  refine ⟨Module.Finite.equiv (homEquiv P P' n), ?_⟩
  rw [← (homEquiv P P' n).finrank_eq]
  exact h2

/-- There is at most one Euler form with values in the Laurent series. -/
theorem IsEulerSeries.eq {B B' : GradedK0 𝒜 →+ GradedK0 𝒜 →+ LaurentSeries ℤ}
    (h : IsEulerSeries B) (h' : IsEulerSeries B') : B = B' := by
  refine hom_ext_ofIdem fun m P => hom_ext_ofIdem fun m' P' =>
    HahnSeries.ext (funext fun n => ?_)
  rw [(h.coeff_ofIdem P P' n).2, (h'.coeff_ofIdem P P' n).2]

/-- The Euler form is antilinear in the first variable: shifting the first module up by `a`
multiplies the form by `q ^ (-a)`. -/
theorem IsEulerSeries.T_smul_left {B : GradedK0 𝒜 →+ GradedK0 𝒜 →+ LaurentSeries ℤ}
    (h : IsEulerSeries B) (a : ℤ) (x y : GradedK0 𝒜) :
    B ((T a : LaurentPolynomial ℤ) • x) y = HahnSeries.single (-a) (1 : ℤ) * B x y := by
  have key : (B.comp (DistribSMul.toAddMonoidHom (GradedK0 𝒜) (T a : LaurentPolynomial ℤ))) =
      (AddMonoidHom.mulLeft (HahnSeries.single (-a) (1 : ℤ))).compHom.comp B := by
    refine hom_ext_ofIdem fun m P => hom_ext_ofIdem fun m' P' =>
      HahnSeries.ext (funext fun n => ?_)
    change (B ((T a : LaurentPolynomial ℤ) • ofIdem P) (ofIdem P')).coeff n =
      (HahnSeries.single (-a) (1 : ℤ) * B (ofIdem P) (ofIdem P')).coeff n
    rw [T_smul_ofIdem, (h.coeff_ofIdem (P.shiftBy a) P' n).2, homSpace_shiftBy_left,
      HahnSeries.coeff_single_mul, one_mul, (h.coeff_ofIdem P P' (n - -a)).2, sub_neg_eq_add]
  exact DFunLike.congr_fun (DFunLike.congr_fun key x) y

/-- The Euler form is linear in the second variable: shifting the second module up by `a`
multiplies the form by `q ^ a`. -/
theorem IsEulerSeries.T_smul_right {B : GradedK0 𝒜 →+ GradedK0 𝒜 →+ LaurentSeries ℤ}
    (h : IsEulerSeries B) (a : ℤ) (x y : GradedK0 𝒜) :
    B x ((T a : LaurentPolynomial ℤ) • y) = HahnSeries.single a (1 : ℤ) * B x y := by
  have key : (AddMonoidHom.compHom' (DistribSMul.toAddMonoidHom (GradedK0 𝒜)
      (T a : LaurentPolynomial ℤ))).comp B =
      (AddMonoidHom.mulLeft (HahnSeries.single a (1 : ℤ))).compHom.comp B := by
    refine hom_ext_ofIdem fun m P => hom_ext_ofIdem fun m' P' =>
      HahnSeries.ext (funext fun n => ?_)
    change (B (ofIdem P) ((T a : LaurentPolynomial ℤ) • ofIdem P')).coeff n =
      (HahnSeries.single a (1 : ℤ) * B (ofIdem P) (ofIdem P')).coeff n
    rw [T_smul_ofIdem, (h.coeff_ofIdem P (P'.shiftBy a) n).2, homSpace_shiftBy_right,
      HahnSeries.coeff_single_mul, one_mul, (h.coeff_ofIdem P P' (n - a)).2]
  exact DFunLike.congr_fun (DFunLike.congr_fun key x) y

/-- The Euler form on the classes of the modules `A e {a}` and `A e' {a'}` of two idempotents
of degree `0`: the component of degree `n + a - a'` of the corner `e A e'` is
finite-dimensional, and its dimension is the coefficient of `q ^ n`. -/
theorem IsEulerSeries.coeff_ofIdem_single {B : GradedK0 𝒜 →+ GradedK0 𝒜 →+ LaurentSeries ℤ}
    (h : IsEulerSeries B) (e : A) (he : e * e = e) (hdeg : e ∈ 𝒜 0) (a : ℤ) (e' : A)
    (he' : e' * e' = e') (hdeg' : e' ∈ 𝒜 0) (a' n : ℤ) :
    Module.Finite k (corner 𝒜 e e' (n + a - a')) ∧
      (B (ofIdem (Datum.single e he hdeg a)) (ofIdem (Datum.single e' he' hdeg' a'))).coeff n =
        (Module.finrank k (corner 𝒜 e e' (n + a - a')) : ℤ) := by
  obtain ⟨h1, h2⟩ := h.coeff_ofIdem (Datum.single e he hdeg a) (Datum.single e' he' hdeg' a') n
  refine ⟨Module.Finite.equiv (homSpaceSingle e he hdeg a e' he' hdeg' a' n), ?_⟩
  rw [h2, (homSpaceSingle e he hdeg a e' he' hdeg' a' n).finrank_eq]

/-- The coefficient of `q ^ (-n)` of the Euler form counts the homomorphisms that lower the
degree by `n`: the space `P ⟶ P'⟦n⟧` is finite-dimensional, and its dimension is the
coefficient of `q ^ (-n)` in `B [P] [P']`. -/
theorem IsEulerSeries.coeff_neg {B : GradedK0 𝒜 →+ GradedK0 𝒜 →+ LaurentSeries ℤ}
    (h : IsEulerSeries B) (P P' : GradedModuleCatB 𝒜) (hP : isFGProjective 𝒜 P)
    (hP' : isFGProjective 𝒜 P') (n : ℤ) :
    Module.Finite k (P ⟶ P'⟦n⟧) ∧
      (B (of P hP) (of P' hP')).coeff (-n) = (Module.finrank k (P ⟶ P'⟦n⟧) : ℤ) := by
  obtain ⟨h1, h2⟩ := h P P' hP hP' (-n)
  refine ⟨Module.Finite.equiv (homShiftEquiv P P' n), ?_⟩
  rw [h2, (homShiftEquiv P P' n).finrank_eq]

/-- The Euler form on the classes of the modules `A e` and `A e'` of two idempotents of
degree `0`, when the corner `e A e'` has a basis of homogeneous elements `b j` of degrees
`deg j`: it is the graded dimension `∑ j, q ^ deg j` of the corner. -/
theorem IsEulerSeries.ofIdem_single_of_basis {J : Type} [Fintype J]
    {B : GradedK0 𝒜 →+ GradedK0 𝒜 →+ LaurentSeries ℤ} (h : IsEulerSeries B) (e : A)
    (he : e * e = e) (hdeg : e ∈ 𝒜 0) (e' : A) (he' : e' * e' = e') (hdeg' : e' ∈ 𝒜 0)
    (b : J → A) (deg : J → ℤ) (hli : LinearIndependent k b)
    (hspan : ∀ x, e * x * e' = x ↔ x ∈ Submodule.span k (Set.range b))
    (hb : ∀ j, b j ∈ 𝒜 (deg j)) :
    B (ofIdem (Datum.single e he hdeg 0)) (ofIdem (Datum.single e' he' hdeg' 0)) =
      ∑ j, HahnSeries.single (deg j) (1 : ℤ) := by
  classical
  refine HahnSeries.ext (funext fun n => ?_)
  have key := (h.coeff_ofIdem_single e he hdeg 0 e' he' hdeg' 0 n).2
  rw [add_zero, sub_zero] at key
  rw [key, finrank_corner_of_basis e e' b deg hli hspan hb n, Finset.card_filter,
    HahnSeries.coeff_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [HahnSeries.coeff_single]
  split_ifs with h1 h2 h2
  · exact Nat.cast_one
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · exact Nat.cast_zero

end GradedK0

end KTheory
