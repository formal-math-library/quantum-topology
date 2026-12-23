/-
Bounds for the volume of the orbit space of a congruence subgroup of the Picard group.
-/
import Canon.Lemmas.Hyperbolic.PicardCusps
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.LatticeArea
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Six cusps and sixty half Picard sets

The congruence subgroup of level `2 + i` of the Picard group acts on hyperbolic 3-space as the
group of isometries `Hyperbolic.Picard.isomGamma`. This file gives the two sets that bound the
volume of its orbit space, whose value is `20 G = 18.319…` for Catalan's constant `G`.

* `Hyperbolic.Picard.exists_measurableSet_volume_eq_fifteen`: six cusp regions, each the part
  above height one over a fundamental parallelogram of the lattice `(2 + i) ℤ[i]` in the
  coordinate of a cusp, of volume `5/2`, are disjoint from each other and from their translates
  by the nontrivial elements of the group. Their union has volume `15`.
* `Hyperbolic.Picard.halfCoverSet`: the union of the translates of the half Picard set
  `|Re z| ≤ 1/2`, `0 ≤ Im z ≤ 1/2`, `|z|² + t² ≥ 1` by `60` matrices of the Picard group, one for
  each pair of opposite matrices modulo `2 + i`. It meets every orbit of the group
  (`Hyperbolic.Picard.exists_mem_isomGamma_mem_halfCoverSet`), and its volume is at most `60`
  times that of the half Picard set (`Hyperbolic.Picard.volume_halfCoverSet_le`).
* `Hyperbolic.Picard.lintegral_halfSquare_le`: the integral of `1 / (2 (1 - |w|²))` over the half
  square `|Re w| ≤ 1/2`, `0 ≤ Im w ≤ 1/2`, which is the volume of the half Picard set, is at most
  `14/45`.
-/

open Matrix Complex MeasureTheory Set

noncomputable section

namespace Hyperbolic.Picard

open UpperHalfSpace

/-! ### Six cusps -/

/-- Precise invariance of the cusp regions: let `A` be a set of the plane that contains at most
one point of each class modulo the lattice `(2 + i) ℤ[i]`. If an element of the congruence
subgroup maps a point over `A` above height one in the coordinate of the `i`-th cusp to such a
point in the coordinate of the `j`-th cusp, then `i = j` and the element is the identity. -/
theorem eq_and_eq_one_of_smul_eq {A : Set ℂ}
    (hA : ∀ z ∈ A, ∀ m n : ℤ, z + (m * (2 + I) + n * (-1 + 2 * I)) ∈ A → m = 0 ∧ n = 0)
    {G : SpecialLinearGroup (Fin 2) GaussianInt} (hG : G ∈ Gamma) {i j : Fin 6}
    {p q : UpperHalfSpace} (hp : p.z ∈ A ∧ 1 < p.t) (hq : q.z ∈ A ∧ 1 < q.t)
    (h : toSL G • toSL (cuspRep i) • p = toSL (cuspRep j) • q) : i = j ∧ G = 1 := by
  obtain ⟨hij, -⟩ := eq_and_mem_closure_of_smul_eq hG hp.2 hq.2 h
  subst hij
  refine ⟨rfl, ?_⟩
  set s := (cuspRep i)⁻¹ * G * cuspRep i with hs
  have hsp : toSL s • p = q := by
    rw [hs, map_mul, map_mul, mul_smul, mul_smul, h, map_inv, inv_smul_smul]
  have hs10 : s 1 0 = 0 := by
    by_contra hne
    have h1 := toSL_smul_t_lt_one hne hp.2
    rw [hsp] at h1
    linarith [hq.2]
  have hsΓ : s ∈ Gamma := by
    have h1 := Gamma_normal.conj_mem G hG (cuspRep i)⁻¹
    rwa [inv_inv] at h1
  obtain ⟨hst, hb⟩ := eq_transl_of_mem_Gamma hsΓ hs10
  obtain ⟨w, hw⟩ := exists_eq_mul_of_red5_eq_zero hb
  have hz : q.z = p.z + ((w.re : ℤ) * (2 + I) + (w.im : ℤ) * (-1 + 2 * I)) := by
    rw [← hsp, hst, transl_smul_z, hw, map_mul, GaussianInt.toComplex_def,
      GaussianInt.toComplex_def]
    push_cast
    linear_combination (w.im : ℂ) * Complex.I_mul_I
  obtain ⟨h1, h2⟩ := hA p.z hp.1 w.re w.im (hz ▸ hq.1)
  have hw0 : w = 0 := Zsqrtd.ext h1 h2
  have hs1 : s = 1 := by
    rw [hst, hw, hw0, mul_zero]
    refine SpecialLinearGroup.ext _ _ fun a b => ?_
    fin_cases a <;> fin_cases b <;> simp [transl]
  have hG' : G = cuspRep i * s * (cuspRep i)⁻¹ := by
    rw [hs]
    group
  rw [hG', hs1, mul_one, mul_inv_cancel]

/-- Six disjoint cusps: there is a measurable subset of `H³` of hyperbolic volume `15` that is
disjoint from its translates by the nontrivial elements of the congruence group. -/
theorem exists_measurableSet_volume_eq_fifteen :
    ∃ B : Set UpperHalfSpace, MeasurableSet B ∧
      (∀ γ ∈ isomGamma, γ ≠ 1 → Disjoint (γ '' B) B) ∧ volume B = ENNReal.ofReal 15 := by
  obtain ⟨A, hAm, hAv, -, hA⟩ :=
    Complex.exists_measurableSet_volume_eq_of_linearIndependent linearIndependent_cusp
  set E : Set UpperHalfSpace := {p | p.z ∈ A ∧ 1 < p.t} with hE
  have hEm : MeasurableSet E := measurableSet_setOf_z_mem_and_lt_t hAm 1
  set f : Fin 6 → Set UpperHalfSpace := fun i => moebius (toSL (cuspRep i)) '' E with hf
  have hfm : ∀ i, MeasurableSet (f i) := fun i => measurableSet_image_isometryEquiv _ hEm
  refine ⟨⋃ i, f i, MeasurableSet.iUnion hfm, fun γ hγ hγ1 => ?_, ?_⟩
  · obtain ⟨G, hG, rfl⟩ := hγ
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hy
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j, q, hq, hqp⟩ := mem_iUnion.1 hy
    refine hγ1 ?_
    have h : toSL G • toSL (cuspRep i) • p = toSL (cuspRep j) • q := by
      rw [MonoidHom.comp_apply, moebius_apply, moebius_apply, moebius_apply] at hqp
      exact hqp.symm
    rw [(eq_and_eq_one_of_smul_eq hA hG hp hq h).2, map_one]
  · have hdisj : Pairwise (Function.onFun Disjoint f) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
      refine hij (eq_and_eq_one_of_smul_eq hA Gamma.one_mem hp hq ?_).1
      rw [map_one, one_smul]
      rw [moebius_apply, moebius_apply] at hqp
      exact hqp.symm
    have hvol : ∀ i, volume (f i) = ENNReal.ofReal (5 / 2) := by
      intro i
      rw [hf, volume_image_isometryEquiv, hE, volume_setOf_z_mem_and_lt_t hAm one_pos, hAv,
        ← ENNReal.ofReal_mul (abs_nonneg _)]
      congr 1
      have e : (starRingEnd ℂ (2 + I) * (-1 + 2 * I)).im = 5 := by
        simp
        norm_num
      rw [e]
      norm_num
    rw [measure_iUnion hdisj hfm, tsum_fintype]
    simp only [hvol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show ((6 : ℕ) : ENNReal) = ENNReal.ofReal 6 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    norm_num

/-! ### Sixty half Picard sets -/

/-- The half `|Re w| ≤ 1/2`, `0 ≤ Im w ≤ 1/2` of the unit square of the complex plane. -/
def halfSquare : Set ℂ := {w | |w.re| ≤ 1 / 2 ∧ 0 ≤ w.im ∧ w.im ≤ 1 / 2}

/-- The half Picard set: the points `(z, t)` of the upper half-space with `z` in the half square
`|Re z| ≤ 1/2`, `0 ≤ Im z ≤ 1/2` and `|z|² + t² ≥ 1`. -/
def halfSet : Set UpperHalfSpace := {p | p.z ∈ halfSquare ∧ 1 ≤ normSq p.z + p.t ^ 2}

/-- The rotation matrix `[[i, 0], [0, -i]]` of the Picard group. -/
def halfTurn : SpecialLinearGroup (Fin 2) GaussianInt :=
  ⟨!![⟨0, 1⟩, 0; 0, ⟨0, -1⟩], by rw [Matrix.det_fin_two_of]; decide⟩

/-- The rotation matrix acts as the half-turn `(z, t) ↦ (-z, t)` about the vertical axis. -/
theorem toSL_halfTurn_smul (p : UpperHalfSpace) :
    toSL halfTurn • p = UpperHalfSpace.mk (-p.z) p.t p.t_pos := by
  have h00 : toSL halfTurn 0 0 = I := by
    rw [toSL_apply]
    show GaussianInt.toComplex ⟨0, 1⟩ = I
    rw [GaussianInt.toComplex_def']
    simp
  have h01 : toSL halfTurn 0 1 = 0 := by
    rw [toSL_apply]
    exact map_zero _
  have h10 : toSL halfTurn 1 0 = 0 := by
    rw [toSL_apply]
    exact map_zero _
  have h11 : toSL halfTurn 1 1 = -I := by
    rw [toSL_apply]
    show GaussianInt.toComplex ⟨0, -1⟩ = -I
    rw [GaussianInt.toComplex_def']
    simp
  have hd : denom (toSL halfTurn) p = 1 := by
    simp [denom, h10, h11]
  refine UpperHalfSpace.ext ?_ ?_
  · rw [smul_z, hd, h00, h01, h10, h11, mk_z]
    simp only [zero_mul, zero_add, add_zero, map_zero, mul_zero, map_neg, conj_I, neg_neg,
      ofReal_one, div_one]
    linear_combination p.z * I_mul_I
  · rw [smul_t, hd, div_one, mk_t]

/-- Every point of the upper half-space is moved into the half Picard set by some element of the
Picard group. -/
theorem exists_smul_mem_halfSet (p : UpperHalfSpace) :
    ∃ g : SpecialLinearGroup (Fin 2) GaussianInt, toSL g • p ∈ halfSet := by
  obtain ⟨g, h1, h2, h3⟩ := exists_smul_mem_fundSet p
  rw [abs_le] at h2
  by_cases him : 0 ≤ (toSL g • p).z.im
  · exact ⟨g, ⟨h1, him, h2.2⟩, h3⟩
  · refine ⟨halfTurn * g, ?_⟩
    rw [map_mul, mul_smul, toSL_halfTurn_smul]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [mk_z, neg_re, abs_neg]
      exact h1
    · rw [mk_z, neg_im]
      linarith
    · rw [mk_z, neg_im]
      linarith
    · rw [mk_z, mk_t, normSq_neg]
      exact h3

/-- The entries of a matrix of the Picard group modulo `2 + i`. -/
def residues (g : SpecialLinearGroup (Fin 2) GaussianInt) : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 :=
  (red5 (g 0 0), red5 (g 0 1), red5 (g 1 0), red5 (g 1 1))

/-- The quadruples `(a, b, c, d)` of residues with `a d - b c = 1` in which the first nonzero
entry of `(a, c)` is `1` or `2`: one of each pair of opposite matrices of `SL(2, ℤ/5)`. -/
def halfResidues : Finset (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
  Finset.univ.filter fun k => k.1 * k.2.2.2 - k.2.1 * k.2.2.1 = 1 ∧
    (k.1 = 1 ∨ k.1 = 2 ∨ (k.1 = 0 ∧ (k.2.2.1 = 1 ∨ k.2.2.1 = 2)))

set_option maxRecDepth 100000 in
/-- There are `60` normalised quadruples, half the order of `SL(2, ℤ/5)`. -/
theorem card_halfResidues : halfResidues.card = 60 := by
  decide

/-- Each matrix of `SL(2, ℤ/5)` or its opposite is normalised. -/
theorem mem_halfResidues_or_neg {a b c d : ZMod 5} (h : a * d - b * c = 1) :
    (a, b, c, d) ∈ halfResidues ∨ (-a, -b, -c, -d) ∈ halfResidues := by
  have aux : ∀ a c : ZMod 5, (a = 1 ∨ a = 2 ∨ (a = 0 ∧ (c = 1 ∨ c = 2))) ∨
      (-a = 1 ∨ -a = 2 ∨ (-a = 0 ∧ (-c = 1 ∨ -c = 2))) ∨ (a = 0 ∧ c = 0) := by
    decide
  simp only [halfResidues, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases aux a c with h1 | h1 | ⟨rfl, rfl⟩
  · exact Or.inl ⟨h, h1⟩
  · exact Or.inr ⟨by rw [← h]; ring, h1⟩
  · rw [zero_mul, mul_zero, sub_zero] at h
    exact absurd h (by decide)

/-- The residues of the entries of a matrix of the Picard group have determinant one. -/
theorem residues_det (g : SpecialLinearGroup (Fin 2) GaussianInt) :
    (residues g).1 * (residues g).2.2.2 - (residues g).2.1 * (residues g).2.2.1 = 1 := by
  have h := congrArg red5 (entry_det g)
  rwa [map_sub, map_mul, map_mul, map_one] at h

/-- Two matrices of the Picard group with the same residues differ by an element of the
congruence subgroup. -/
theorem mul_inv_mem_Gamma_of_residues_eq {s g : SpecialLinearGroup (Fin 2) GaussianInt}
    (h : residues s = residues g) : s * g⁻¹ ∈ Gamma := by
  have h' : SpecialLinearGroup.map red5 s = SpecialLinearGroup.map red5 g := by
    simp only [residues, Prod.mk.injEq] at h
    obtain ⟨h00, h01, h10, h11⟩ := h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  unfold Gamma
  rw [MonoidHom.mem_ker, map_mul, map_inv, h', mul_inv_cancel]

/-- The opposite of a matrix of the Picard group acts on the upper half-space as the matrix. -/
theorem toSL_neg_smul (g : SpecialLinearGroup (Fin 2) GaussianInt) (p : UpperHalfSpace) :
    toSL (-g) • p = toSL g • p := by
  have h : toSL (-g) = -toSL g := by
    ext i j
    simp [toSL_apply]
  rw [h, sl_neg_smul]

/-- A matrix of the Picard group with given residues modulo `2 + i`, if there is one. -/
def ofResidues (k : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) : SpecialLinearGroup (Fin 2) GaussianInt :=
  Function.invFun residues k

/-- The chosen matrix with the residues of a matrix has these residues. -/
theorem residues_ofResidues (g : SpecialLinearGroup (Fin 2) GaussianInt) :
    residues (ofResidues (residues g)) = residues g :=
  Function.invFun_eq ⟨g, rfl⟩

/-- The union of the translates of the half Picard set by `60` matrices of the Picard group, one
for each pair of opposite matrices modulo `2 + i`: every orbit of the congruence subgroup meets
it. -/
def halfCoverSet : Set UpperHalfSpace :=
  ⋃ k ∈ halfResidues, moebius (toSL (ofResidues k)) '' halfSet

/-- Every point of the upper half-space is moved into `halfCoverSet` by an element of the
congruence subgroup. -/
theorem exists_mem_Gamma_smul_mem_halfCoverSet (p : UpperHalfSpace) :
    ∃ γ ∈ Gamma, toSL γ • p ∈ halfCoverSet := by
  obtain ⟨h, hh⟩ := exists_smul_mem_halfSet p
  obtain ⟨g, hg, hgp⟩ : ∃ g : SpecialLinearGroup (Fin 2) GaussianInt,
      residues g ∈ halfResidues ∧ toSL g⁻¹ • p = toSL h • p := by
    rcases mem_halfResidues_or_neg (residues_det h⁻¹) with h1 | h1
    · exact ⟨h⁻¹, h1, by rw [inv_inv]⟩
    · refine ⟨-h⁻¹, ?_, ?_⟩
      · have e : residues (-h⁻¹) = (-(residues h⁻¹).1, -(residues h⁻¹).2.1,
            -(residues h⁻¹).2.2.1, -(residues h⁻¹).2.2.2) := by
          simp [residues]
        rw [e]
        exact h1
      · rw [← neg_inv, inv_inv, toSL_neg_smul]
  refine ⟨ofResidues (residues g) * g⁻¹,
    mul_inv_mem_Gamma_of_residues_eq (residues_ofResidues g), ?_⟩
  rw [map_mul, mul_smul, hgp]
  exact mem_iUnion₂.2 ⟨residues g, hg, toSL h • p, hh, moebius_apply _ _⟩

/-- Every point of the upper half-space is moved into `halfCoverSet` by an isometry of the
congruence group. -/
theorem exists_mem_isomGamma_mem_halfCoverSet (p : UpperHalfSpace) :
    ∃ g ∈ isomGamma, g p ∈ halfCoverSet := by
  obtain ⟨γ, hγ, h⟩ := exists_mem_Gamma_smul_mem_halfCoverSet p
  exact ⟨(moebius.comp toSL) γ, ⟨γ, hγ, rfl⟩, by rw [MonoidHom.comp_apply, moebius_apply]; exact h⟩

/-- The half square is closed. -/
theorem isClosed_halfSquare : IsClosed halfSquare := by
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact isClosed_le (continuous_abs.comp continuous_re) continuous_const
  · exact isClosed_le continuous_const continuous_im
  · exact isClosed_le continuous_im continuous_const

/-- The half Picard set is closed in the upper half-space. -/
theorem isClosed_halfSet : IsClosed halfSet := by
  have h : halfSet = coords ⁻¹' {q : ℂ × ℝ | q.1 ∈ halfSquare ∧ 1 ≤ normSq q.1 + q.2 ^ 2} := rfl
  rw [h]
  refine IsClosed.preimage continuous_coords (IsClosed.inter ?_ ?_)
  · exact isClosed_halfSquare.preimage continuous_fst
  · exact isClosed_le continuous_const
      ((continuous_normSq.comp continuous_fst).add (continuous_snd.pow 2))

/-- The set `halfCoverSet` is measurable. -/
theorem measurableSet_halfCoverSet : MeasurableSet halfCoverSet :=
  Finset.measurableSet_biUnion _ fun _ _ =>
    measurableSet_image_isometryEquiv _ isClosed_halfSet.measurableSet

/-- The hyperbolic volume of `halfCoverSet` is at most `60` times that of the half Picard set. -/
theorem volume_halfCoverSet_le : volume halfCoverSet ≤ 60 * volume halfSet := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  simp only [volume_image_isometryEquiv, Finset.sum_const, card_halfResidues, nsmul_eq_mul]
  norm_num

/-! ### The integral over the half square -/

/-- The integral over `0 ≤ y ≤ 1/2` of the polynomial `1/2 + u/2 + u²` in `u = x² + y²`. -/
theorem integral_half_add_sq_add_sq (x : ℝ) :
    ∫ y in (0 : ℝ)..(1 / 2), (1 / 2 + (x ^ 2 + y ^ 2) / 2 + (x ^ 2 + y ^ 2) ^ 2) =
      (1 / 2 + x ^ 2 / 2 + x ^ 4) * (1 / 2) + (1 / 2 + 2 * x ^ 2) * (1 / 24) + 1 / 160 := by
  have e : ∀ y : ℝ, 1 / 2 + (x ^ 2 + y ^ 2) / 2 + (x ^ 2 + y ^ 2) ^ 2 =
      (1 / 2 + x ^ 2 / 2 + x ^ 4) + (1 / 2 + 2 * x ^ 2) * y ^ 2 + y ^ 4 := fun y => by ring
  simp only [e]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow,
    intervalIntegral.integral_const]
  norm_num
  ring

/-- The integral over `-1/2 ≤ x ≤ 1/2` of the polynomial of `integral_half_add_sq_add_sq`. -/
theorem integral_integral_half_add_sq_add_sq :
    ∫ x in (-1 / 2 : ℝ)..(1 / 2),
      ((1 / 2 + x ^ 2 / 2 + x ^ 4) * (1 / 2) + (1 / 2 + 2 * x ^ 2) * (1 / 24) + 1 / 160) =
      14 / 45 := by
  have e : ∀ x : ℝ,
      (1 / 2 + x ^ 2 / 2 + x ^ 4) * (1 / 2) + (1 / 2 + 2 * x ^ 2) * (1 / 24) + 1 / 160 =
        133 / 480 + (1 / 3) * x ^ 2 + (1 / 2) * x ^ 4 := fun x => by ring
  simp only [e]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_pow, intervalIntegral.integral_const]
  norm_num

/-- The integral of `1 / (2 (1 - |w|²))` over the half square is at most `14/45`: the integrand
is at most `1/2 + u/2 + u²` for `u = |w|² ≤ 1/2`, and the integral of this polynomial over the
half square is `14/45`. -/
theorem lintegral_halfSquare_le :
    ∫⁻ w in halfSquare, ENNReal.ofReal (1 / (2 * (1 - normSq w))) ≤ ENNReal.ofReal (14 / 45) := by
  set P : ℝ × ℝ → ℝ := fun q => 1 / 2 + (q.1 ^ 2 + q.2 ^ 2) / 2 + (q.1 ^ 2 + q.2 ^ 2) ^ 2 with hP
  set R : Set (ℝ × ℝ) := Icc (-1 / 2) (1 / 2) ×ˢ Icc 0 (1 / 2) with hR
  have hRm : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hpre : halfSquare = measurableEquivRealProd ⁻¹' R := by
    ext w
    simp only [halfSquare, hR, mem_ofPred_eq, mem_preimage, measurableEquivRealProd_apply, mem_prod,
      mem_Icc, abs_le]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by linarith, h2⟩, h3, h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by linarith, h2⟩, h3, h4⟩
  have hPc : Continuous P := by fun_prop
  have hPnn : ∀ q, 0 ≤ P q := fun q => by positivity
  have hint : IntegrableOn P R :=
    hPc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  calc ∫⁻ w in halfSquare, ENNReal.ofReal (1 / (2 * (1 - normSq w)))
      ≤ ∫⁻ w in halfSquare, ENNReal.ofReal (P (measurableEquivRealProd w)) := by
        refine setLIntegral_mono' isClosed_halfSquare.measurableSet fun w hw =>
          ENNReal.ofReal_le_ofReal ?_
        obtain ⟨h1, h2, h3⟩ := hw
        rw [abs_le] at h1
        have hu : normSq w = w.re ^ 2 + w.im ^ 2 := by
          rw [normSq_apply]
          ring
        have hu2 : w.re ^ 2 + w.im ^ 2 ≤ 1 / 2 := by nlinarith
        have hu0 : 0 ≤ w.re ^ 2 + w.im ^ 2 := by positivity
        rw [hu, hP, measurableEquivRealProd_apply, div_le_iff₀ (by linarith)]
        nlinarith [mul_nonneg (sq_nonneg (w.re ^ 2 + w.im ^ 2))
          (by linarith : 0 ≤ 1 - 2 * (w.re ^ 2 + w.im ^ 2))]
    _ = ∫⁻ q in R, ENNReal.ofReal (P q) := by
        rw [hpre]
        exact volume_preserving_equiv_real_prod.setLIntegral_comp_preimage hRm
          (ENNReal.measurable_ofReal.comp hPc.measurable)
    _ = ENNReal.ofReal (∫ q in R, P q) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hPnn)]
    _ = ENNReal.ofReal (14 / 45) := by
        congr 1
        rw [Measure.volume_eq_prod, setIntegral_prod _ hint]
        simp only [integral_Icc_eq_integral_Ioc]
        rw [← intervalIntegral.integral_of_le (by norm_num)]
        simp only [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 / 2 by norm_num), hP,
          integral_half_add_sq_add_sq]
        exact integral_integral_half_add_sq_add_sq

end Hyperbolic.Picard
