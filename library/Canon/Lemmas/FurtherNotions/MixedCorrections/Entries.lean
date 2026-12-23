/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.MixedCorrections.Levels
import Canon.Lemmas.FurtherNotions.MixedCorrections.Numerators
import Canon.Lemmas.FurtherNotions.MixedCorrections.TwoRoots
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Entries of the corrections of the unit on three strands

The differential of the unit is a Koszul differential on a basis of eigenvectors of the tori.  On
this basis the corrections with one form have no diagonal entries and do not lower the exterior
degree, and the derivatives of the entries of the differential are their commutators.

## Main definitions

* `FurtherNotions.MixedCorrections.IsUnitBasis`: such a basis.
-/

noncomputable section

open MatrixFactorization FurtherTheory OblomkovRozansky MvPolynomial

namespace FurtherNotions.MixedCorrections

/-- The point `(E₁₁, u, Y)` of the reduced space. -/
def pt (v : GL (Fin 3) ℂ) (w : Fin 3 → ℂ) : (reducedSpace 3).Point :=
  point v w

/-- The equation of a generator: an entry of `u` below the diagonal. -/
def row (k : Root 3 1) (z : (reducedSpace 3).Point) : ℂ :=
  (ReducedPoint.g z).val k.col k.row

/-- The tori multiply the equations by characters. -/
theorem row_smul (k : Root 3 1) (s : StrongGroup Unit 3 2) (z : (reducedSpace 3).Point) :
    row k (strongIncl Unit 3 2 s • z) = s.2.1 0 k.col * (s.2.1 1 k.row : ℂ)⁻¹ * row k z := by
  rw [row, show ReducedPoint.g (strongIncl Unit 3 2 s • z) = _ from ReducedPoint.smul_g _ _]
  show (Matrix.diagonal (fun i => (s.2.1 0 i : ℂ)) * (ReducedPoint.g z).val *
    Matrix.diagonal fun i => (((s.2.1 1 i)⁻¹ : ℂˣ) : ℂ)) k.col k.row = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Units.val_inv_eq_inv_val, mul_right_comm]
  rfl

/-- The matrix at which only one equation does not vanish. -/
def lowerUnit (k : Root 3 1) : GL (Fin 3) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.transvection k.col k.row 1) (by
    rw [Matrix.det_transvection_of_ne _ _ k.row_lt_col.ne']
    exact one_ne_zero)

theorem row_lowerUnit (j k : Root 3 1) : row j (pt (lowerUnit k) 0) = if j = k then 1 else 0 := by
  show (Matrix.transvection k.col k.row 1 : Matrix (Fin 3) (Fin 3) ℂ) j.col j.row = _
  rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne j.row_lt_col.ne', zero_add,
    Matrix.single_apply]
  refine if_congr ⟨fun h => Root.ext' (Subsingleton.elim _ _) h.2.symm h.1.symm, ?_⟩ rfl rfl
  rintro rfl
  exact ⟨rfl, rfl⟩

/-- A basis on which the differential contracts the equations and multiplies with other functions,
and on which the group acts through the tori. -/
structure IsUnitBasis {F : (reducedSpace 3).Point → ℂ}
    (X : MixedFactorization (reducedSpace 3) F)
    (e : Module.Basis (Finset (Root 3 1)) ℂ X.carrier) (b : Root 3 1 → (reducedSpace 3).Point → ℂ)
    (χ₀ : StrongGroup Unit 3 2 → ℂˣ) (χ : Root 3 1 → StrongGroup Unit 3 2 → ℂˣ) (p₀ : ℕ) :
    Prop where
  rep : ∀ h A, X.rep h (e A) = ((χ₀ (strongProj Unit 3 2 h) *
    ∏ k ∈ A, χ k (strongProj Unit 3 2 h) : ℂˣ) : ℂ) • e A
  sign : ∀ A, X.sign (e A) = (-1 : ℂ) ^ (p₀ + A.card) • e A
  diff : ∀ z A A', e.repr (X.diff ∅ z (e A)) A' = koszulCoeff row z A A' + koszulCoeff b z A' A

namespace IsUnitBasis

variable {F : (reducedSpace 3).Point → ℂ} {X : MixedFactorization (reducedSpace 3) F}
  {e : Module.Basis (Finset (Root 3 1)) ℂ X.carrier} {b : Root 3 1 → (reducedSpace 3).Point → ℂ}
  {χ₀ : StrongGroup Unit 3 2 → ℂˣ} {χ : Root 3 1 → StrongGroup Unit 3 2 → ℂˣ} {p₀ : ℕ}

/-- The unipotent radicals fix the carrier. -/
theorem rep_rootSubgroup (h : IsUnitBasis X e b χ₀ χ p₀) (r : Root 3 2) (t : ℂ) (v : X.carrier) :
    X.rep (rootSubgroup r t) v = v := by
  have h1 : X.rep (rootSubgroup r t) = LinearMap.id := e.ext fun A => by
    have h2 := h.rep 1 A
    rw [map_one, map_one, Module.End.one_apply] at h2
    rw [h.rep, strongProj_rootSubgroup, LinearMap.id_apply]
    exact h2.symm
  rw [h1, LinearMap.id_apply]

/-- The coordinates of the image of a vector under the group. -/
theorem repr_rep (h : IsUnitBasis X e b χ₀ χ p₀) (s : StrongGroup Unit 3 2) (v : X.carrier)
    (A : Finset (Root 3 1)) : e.repr (X.rep (strongIncl Unit 3 2 s) v) A =
      ((χ₀ s * ∏ k ∈ A, χ k s : ℂˣ) : ℂ) * e.repr v A :=
  LinearMap.congr_fun (f := e.coord A ∘ₗ X.rep (strongIncl Unit 3 2 s))
    (g := ((χ₀ s * ∏ k ∈ A, χ k s : ℂˣ) : ℂ) • e.coord A) (e.ext fun B => by
      rcases eq_or_ne B A with rfl | hB
      · simp [h.rep, strongProj_strongIncl]
      · simp [h.rep, hB]) v

/-- The entries of the differential and of the corrections, translated by the group. -/
theorem entry_smul (h : IsUnitBasis X e b χ₀ χ p₀) (s : StrongGroup Unit 3 2)
    (T : Finset (Root 3 2)) (z : (reducedSpace 3).Point) (A A' : Finset (Root 3 1)) :
    (∏ k ∈ A, (χ k s : ℂ)) * e.repr (X.diff T (strongIncl Unit 3 2 s • z) (e A)) A' =
      monomialWeight Unit T s * s.2.2.2 * (∏ k ∈ A', (χ k s : ℂ)) *
        e.repr (X.diff T z (e A)) A' := by
  have h1 := congrArg (fun v => e.repr v A') (X.homogeneous.equivariant s T z (e A))
  simp only [h.rep, strongProj_strongIncl, map_smul, Finsupp.smul_apply, h.repr_rep, smul_eq_mul,
    Units.val_mul, Units.coe_prod, zpow_one] at h1
  refine mul_left_cancel₀ (χ₀ s).ne_zero ?_
  linear_combination h1

/-- The characters of the generators. -/
theorem char_mul (h : IsUnitBasis X e b χ₀ χ p₀) (k : Root 3 1) (s : StrongGroup Unit 3 2) :
    (χ k s : ℂ) * s.2.1 0 k.col = s.2.2.2 * s.2.1 1 k.row := by
  have hz : row k (pt (lowerUnit k) 0) = 1 := row_lowerUnit k k |>.trans (if_pos rfl)
  have h1 := h.entry_smul s ∅ (pt (lowerUnit k) 0) {k} ∅
  simp only [h.diff, koszulCoeff, Finset.sum_singleton, Finset.erase_singleton, if_true,
    Forms.shuffle_empty_right, one_mul, Finset.sum_empty, add_zero, Finset.prod_singleton,
    Finset.prod_empty, monomialWeight_empty, MonoidHom.one_apply, Units.val_one, hz, row_smul,
    mul_one] at h1
  have h2 : (s.2.1 1 k.row : ℂ) ≠ 0 := Units.ne_zero _
  field_simp at h1
  rw [h1, mul_comm]

/-- For some element of the group the eigenvalues are distinct. -/
theorem exists_injective (h : IsUnitBasis X e b χ₀ χ p₀) :
    ∃ s : StrongGroup Unit 3 2, Function.Injective fun A : Finset (Root 3 1) =>
      ((χ₀ s * ∏ k ∈ A, χ k s : ℂˣ) : ℂ) := by
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  have six : (6 : ℂ) ≠ 0 := by norm_num
  have hun : (100 : ℂ) ≠ 0 := by norm_num
  let s : StrongGroup Unit 3 2 :=
    (1, ![![1, Units.mk0 2 two, 1], ![Units.mk0 6 six, Units.mk0 100 hun, 1]], 1)
  have h1 : (χ ⟨0, 0, 1, by decide⟩ s : ℂ) = 3 := by
    have := h.char_mul ⟨0, 0, 1, by decide⟩ s
    simp [s] at this
    linear_combination this / 2
  have h2 : (χ ⟨0, 0, 2, by decide⟩ s : ℂ) = 6 := by
    simpa [s] using h.char_mul ⟨0, 0, 2, by decide⟩ s
  have h3 : (χ ⟨0, 1, 2, by decide⟩ s : ℂ) = 100 := by
    simpa [s] using h.char_mul ⟨0, 1, 2, by decide⟩ s
  refine ⟨s, fun A B hAB => ?_⟩
  have hc : (χ₀ s : ℂ) ≠ 0 := Units.ne_zero _
  simp only [Units.val_mul, Units.coe_prod, mul_eq_mul_left_iff, hc, or_false] at hAB
  have hA : ∀ A : Finset (Root 3 1), A = ∅ ∨ A = {⟨0, 0, 1, by decide⟩} ∨
      A = {⟨0, 0, 2, by decide⟩} ∨ A = {⟨0, 1, 2, by decide⟩} ∨
      A = {⟨0, 0, 1, by decide⟩, ⟨0, 0, 2, by decide⟩} ∨
      A = {⟨0, 0, 1, by decide⟩, ⟨0, 1, 2, by decide⟩} ∨
      A = {⟨0, 0, 2, by decide⟩, ⟨0, 1, 2, by decide⟩} ∨
      A = {⟨0, 0, 1, by decide⟩, ⟨0, 0, 2, by decide⟩, ⟨0, 1, 2, by decide⟩} := by decide
  rcases hA A with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hA B with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (simp +decide [h1, h2, h3] at hAB <;> norm_num at hAB)

/-- There is a level of the monomials that all corrections raise. -/
theorem exists_level (h : IsUnitBasis X e b χ₀ χ p₀) : ∃ level : Finset (Root 3 1) → ℕ,
    ∀ T ≠ ∅, ∀ z A A', e.repr (X.diff T z (e A)) A' ≠ 0 → level A < level A' :=
  have ⟨_, hs⟩ := h.exists_injective
  MixedCorrections.exists_level X e hs fun A => by rw [h.rep, strongProj_strongIncl]

/-- The corrections have no diagonal entries. -/
theorem entry_self (h : IsUnitBasis X e b χ₀ χ p₀) {T : Finset (Root 3 2)} (hT : T ≠ ∅)
    (z : (reducedSpace 3).Point) (A : Finset (Root 3 1)) : e.repr (X.diff T z (e A)) A = 0 := by
  obtain ⟨level, hl⟩ := h.exists_level
  by_contra hA
  exact lt_irrefl _ (hl T hT z A A hA)

/-- The corrections with one form keep the parity of the exterior degree. -/
theorem entry_of_odd (h : IsUnitBasis X e b χ₀ χ p₀) (r : Root 3 2) (z : (reducedSpace 3).Point)
    {A A' : Finset (Root 3 1)} (hA : Odd (A.card + A'.card)) :
    e.repr (X.diff {r} z (e A)) A' = 0 := by
  have hs : ∀ v, e.repr (X.sign v) A' = (-1 : ℂ) ^ (p₀ + A'.card) * e.repr v A' := fun v =>
    LinearMap.congr_fun (f := e.coord A' ∘ₗ X.sign) (g := (-1 : ℂ) ^ (p₀ + A'.card) • e.coord A')
      (e.ext fun B => by
        rcases eq_or_ne B A' with rfl | hB
        · simp [h.sign]
        · simp [h.sign, hB]) v
  have h1 := congrArg (fun v => e.repr v A') (X.homogeneous.parity {r} z (e A))
  simp only [hs, h.sign, map_smul, Finsupp.smul_apply, smul_eq_mul, Finset.card_singleton] at h1
  have h2 : (-1 : ℂ) ^ ((1 : ℤ) + (1 : ℕ)) = 1 := by norm_num
  have h3 : (-1 : ℂ) ^ A'.card = -(-1) ^ A.card := by
    have h4 := hA.neg_one_pow (α := ℂ)
    have h5 : ((-1 : ℂ) ^ A.card) * (-1) ^ A.card = 1 := by rw [← mul_pow]; simp
    rw [pow_add] at h4
    linear_combination (-1 : ℂ) ^ A.card * h4 - (-1 : ℂ) ^ A'.card * h5
  have hp : ((-1 : ℂ) ^ p₀) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hA' : ((-1 : ℂ) ^ A.card) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [h2, one_mul, pow_add, pow_add, h3] at h1
  have h4 : (2 * ((-1 : ℂ) ^ p₀ * (-1) ^ A.card)) * e.repr (X.diff {r} z (e A)) A' = 0 := by
    linear_combination -h1
  exact (mul_eq_zero.1 h4).resolve_left (mul_ne_zero two_ne_zero (mul_ne_zero hp hA'))

/-- The entries are regular. -/
theorem entry_mem (e : Module.Basis (Finset (Root 3 1)) ℂ X.carrier) (T : Finset (Root 3 2))
    (A A' : Finset (Root 3 1)) : (fun z => e.repr (X.diff T z (e A)) A') ∈ reducedRing 3 :=
  regularMaps_complex.1 (linearMap_comp_mem_regularMaps (e.coord A')
    (X.homogeneous.regular T (e A)))

/-- The torus scales the strictly upper triangular matrix. -/
theorem scale_smul_point (μ : ℂˣ) (v : GL (Fin 3) ℂ) (w : Fin 3 → ℂ) :
    (strongIncl Unit 3 2 (1, 1, 1, μ) • point v w : ReducedPoint 3) =
      point v ((μ : ℂ) ^ 2 • w) := by
  have h1 : (strongIncl Unit 3 2 (1, 1, 1, μ)).2.1 = 1 := funext fun _ => map_one borelDiag
  refine ReducedPoint.ext ?_ ?_ ?_
  · rw [ReducedPoint.smul_X, h1]
    simp [strongIncl, point_X]
  · rw [ReducedPoint.smul_g, h1]
    simp [point_g]
  · rw [ReducedPoint.smul_Y, h1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [strongIncl, point_Y]

/-- The corrections with one form do not lower the exterior degree. -/
theorem entry_of_card_lt (h : IsUnitBasis X e b χ₀ χ p₀) (r : Root 3 2) {A A' : Finset (Root 3 1)}
    (hA : A'.card < A.card) (v : GL (Fin 3) ℂ) (w : Fin 3 → ℂ) :
    e.repr (X.diff {r} (pt v w) (e A)) A' = 0 := by
  obtain ⟨N, P, hP'⟩ := exists_isNumerator (entry_mem e {r} A A')
  have hP : ∀ v w, e.repr (X.diff {r} (pt v w) (e A)) A' * v.val.det ^ N =
    eval (coords v.val w) P := hP'
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hA
  have hμ : ∀ μ : ℂ, μ ≠ 0 →
      μ ^ (k + 1) * eval (coords v.val (μ ^ 2 • w)) P = eval (coords v.val w) P := fun μ hμ => by
    have hz : strongIncl Unit 3 2 (1, 1, 1, Units.mk0 μ hμ) • pt v w = pt v (μ ^ 2 • w) :=
      scale_smul_point _ v w
    have h1 := h.entry_smul (1, 1, 1, Units.mk0 μ hμ) {r} (pt v w) A A'
    have hχ : ∀ k, (χ k (1, 1, 1, Units.mk0 μ hμ) : ℂ) = μ := fun k => by
      simpa using h.char_mul k (1, 1, 1, Units.mk0 μ hμ)
    have hm : (monomialWeight Unit {r} (1, 1, 1, Units.mk0 μ hμ) : ℂ) = μ⁻¹ := by
      simp [monomialWeight, rootWeight]
    rw [hz, hm] at h1
    simp only [hχ, Finset.prod_const, Units.val_mk0, inv_mul_cancel₀ hμ, one_mul] at h1
    rw [← hP v w, ← hP v (μ ^ 2 • w)]
    refine mul_left_cancel₀ (pow_ne_zero A'.card hμ) ?_
    rw [hk] at h1
    linear_combination v.val.det ^ N * h1
  have hc : Continuous fun μ : ℂ => μ ^ (k + 1) * eval (coords v.val (μ ^ 2 • w)) P := by
    refine (continuous_pow _).mul
      ((MvPolynomial.continuous_eval P).comp (continuous_pi fun i => ?_))
    rcases i with i | i
    · exact continuous_const
    · exact (continuous_pow 2).mul continuous_const
  have h0 := congrFun (hc.ext_on (dense_compl_singleton (0 : ℂ)) continuous_const
    fun μ h => hμ μ h) 0
  simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
    zero_mul] at h0
  have h1 := hP v w
  rw [← h0] at h1
  exact (mul_eq_zero.1 h1).resolve_right (pow_ne_zero _ v.det.ne_zero)

/-- The coordinates of an image. -/
theorem repr_apply (e : Module.Basis (Finset (Root 3 1)) ℂ X.carrier)
    (L : X.carrier →ₗ[ℂ] X.carrier) (v : X.carrier) (A' : Finset (Root 3 1)) :
    e.repr (L v) A' = ∑ B, e.repr v B * e.repr (L (e B)) A' := by
  conv_lhs => rw [← e.sum_repr v]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]

/-- The derivative of an entry of a scalar function along a root. -/
abbrev lie (r : Root 3 2) (f : (reducedSpace 3).Point → ℂ) : (reducedSpace 3).Point → ℂ :=
  (reducedSpace 3).lie (1 : Representation ℂ (EquivGroup Unit 3 2) ℂ) r f

/-- The derivatives of the entries of the differential. -/
theorem lie_diff (h : IsUnitBasis X e b χ₀ χ p₀) (r : Root 3 2) (z : (reducedSpace 3).Point)
    (A A' : Finset (Root 3 1)) : lie r (fun y => e.repr (X.diff ∅ y (e A)) A') z =
      ∑ B, e.repr (X.diff {r} z (e A)) B * e.repr (X.diff ∅ z (e B)) A' -
        ∑ B, e.repr (X.diff ∅ z (e A)) B * e.repr (X.diff {r} z (e B)) A' := by
  have hfix : ∀ q t v, X.rep (rootSubgroup q t) v = v := h.rep_rootSubgroup
  have h1 := congrArg (fun v => e.coord A' v) (X.lie_diff_add hfix r z (e A))
  have h2 : X.sign (X.diff ∅ z (X.sign (X.diff {r} z (e A)))) =
      -X.diff ∅ z (X.diff {r} z (e A)) := by
    rw [X.homogeneous.parity, X.sign_sign]
    norm_num
  rw [h2] at h1
  simp only [map_add, map_neg, map_zero] at h1
  rw [X.map_lie hfix (e.coord A') (X.homogeneous.regular ∅ (e A))] at h1
  simp only [Module.Basis.coord_apply] at h1
  rw [repr_apply e (X.diff ∅ z) (X.diff {r} z (e A)),
    repr_apply e (X.diff {r} z) (X.diff ∅ z (e A))] at h1
  linear_combination h1

/-- Where no correction mixes two roots, the derivatives of the entries of the two corrections. -/
theorem lie_correction (h : IsUnitBasis X e b χ₀ χ p₀) {r s : Root 3 2} (hrs : r.copy < s.copy)
    (h0 : X.diff {r, s} = 0) (z : (reducedSpace 3).Point) (A A' : Finset (Root 3 1)) :
    lie r (fun y => e.repr (X.diff {s} y (e A)) A') z -
        lie s (fun y => e.repr (X.diff {r} y (e A)) A') z =
      ∑ B, e.repr (X.diff {r} z (e A)) B * e.repr (X.diff {s} z (e B)) A' -
        ∑ B, e.repr (X.diff {s} z (e A)) B * e.repr (X.diff {r} z (e B)) A' := by
  have hfix : ∀ q t v, X.rep (rootSubgroup q t) v = v := h.rep_rootSubgroup
  have h1 := congrArg (fun v => e.coord A' v) (X.lie_correction_sub hfix hrs h0 z (e A))
  simp only [map_add, map_sub, map_zero] at h1
  rw [X.map_lie hfix (e.coord A') (X.homogeneous.regular {s} (e A)),
    X.map_lie hfix (e.coord A') (X.homogeneous.regular {r} (e A))] at h1
  simp only [Module.Basis.coord_apply] at h1
  rw [repr_apply e (X.diff {r} z) (X.diff {s} z (e A)),
    repr_apply e (X.diff {s} z) (X.diff {r} z (e A))] at h1
  linear_combination h1

end IsUnitBasis

end FurtherNotions.MixedCorrections
