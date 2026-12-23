/-
The congruence subgroup of level `2 + i` of the Picard group and its action on hyperbolic 3-space.
-/
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic

/-!
# A congruence subgroup of the Picard group acting on hyperbolic 3-space

The Picard group is `SL(2, ℤ[i])`, the group of `2 × 2` matrices of determinant one with Gaussian
integer entries. Its principal congruence subgroup of level `2 + i`, `Hyperbolic.Picard.Gamma`, is
the kernel of the reduction to `SL(2, ℤ/5)`. It acts on the upper half-space by the Poincaré
extension, freely, properly discontinuously and with a finite union of translates of the Picard
set meeting every orbit.

## Algebra

* `Gamma` is normal of finite index;
* the trace of each of its elements is congruent to `2` modulo `(2 + i)² = 3 + 4 i`, so an
  element whose trace is a rational integer between `-2` and `2` has trace `2`;
* only finitely many matrices of the Picard group have all entries of norm at most a given bound.

## Action

* `eq_one_of_mem_isomGamma_of_fixed`: the action is free;
* `finite_closedBall_inter`: only finitely many elements move a closed ball to a set meeting it;
* `exists_smul_mem_fundSet`: every orbit of the full Picard group meets the Picard set
  `|Re z| ≤ 1/2`, `|Im z| ≤ 1/2`, `|z|² + t² ≥ 1`;
* `exists_mem_isomGamma_mem_coverSet`: every orbit of the congruence group meets a finite union
  of translates of the Picard set.
-/

open Matrix Complex

namespace Hyperbolic.Picard

/-- Reduction of Gaussian integers modulo the prime `2 + i`: the ring homomorphism
`ℤ[i] → ℤ/5` that sends `i` to `3`. -/
def red5 : GaussianInt →+* ZMod 5 := Zsqrtd.lift ⟨3, by decide⟩

/-- The value of the reduction on `a + b i` is the class of `a + 3 b`. -/
theorem red5_apply (x : GaussianInt) : red5 x = (x.re : ZMod 5) + x.im * 3 := by
  simp [red5, Zsqrtd.lift]

/-- A Gaussian integer in the kernel of `red5` is a multiple of `2 + i`. -/
theorem exists_eq_mul_of_red5_eq_zero {x : GaussianInt} (h : red5 x = 0) :
    ∃ w : GaussianInt, x = ⟨2, 1⟩ * w := by
  rw [red5_apply] at h
  have h5 : (5 : ℤ) ∣ x.re + x.im * 3 := by
    have : ((x.re + x.im * 3 : ℤ) : ZMod 5) = 0 := by push_cast; exact h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp this
  obtain ⟨k, hk⟩ := h5
  refine ⟨⟨2 * k - x.im, x.im - k⟩, ?_⟩
  ext
  · simp only [Zsqrtd.re_mul]; omega
  · simp only [Zsqrtd.im_mul]; omega

/-- The principal congruence subgroup of level `2 + i` of the Picard group `SL(2, ℤ[i])`: the
matrices that are congruent to the identity modulo `2 + i`. -/
def Gamma : Subgroup (SpecialLinearGroup (Fin 2) GaussianInt) :=
  (SpecialLinearGroup.map red5).ker

/-- The congruence subgroup has finite index in the Picard group. -/
theorem Gamma_finiteIndex : Gamma.FiniteIndex := by
  unfold Gamma
  infer_instance

/-- The congruence subgroup is normal in the Picard group. -/
theorem Gamma_normal : Gamma.Normal := by
  unfold Gamma
  infer_instance

/-- The congruence subgroup has finitely many cosets. -/
theorem Gamma_finite_quotient : Finite (SpecialLinearGroup (Fin 2) GaussianInt ⧸ Gamma) :=
  haveI := Gamma_finiteIndex
  Subgroup.finite_quotient_of_finiteIndex

/-- Membership in the congruence subgroup, entry by entry. -/
theorem mem_Gamma_iff (g : SpecialLinearGroup (Fin 2) GaussianInt) :
    g ∈ Gamma ↔ red5 (g 0 0) = 1 ∧ red5 (g 0 1) = 0 ∧ red5 (g 1 0) = 0 ∧ red5 (g 1 1) = 1 := by
  unfold Gamma
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    have h' := congrArg
      (fun m : SpecialLinearGroup (Fin 2) (ZMod 5) => (m : Matrix (Fin 2) (Fin 2) (ZMod 5))) h
    simp only [SpecialLinearGroup.coe_one] at h'
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using congrFun (congrFun h' 0) 0
    · simpa using congrFun (congrFun h' 0) 1
    · simpa using congrFun (congrFun h' 1) 0
    · simpa using congrFun (congrFun h' 1) 1
  · rintro ⟨h00, h01, h10, h11⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

/-- The trace of a matrix of `Gamma` is congruent to `2` modulo `(2 + i)² = 3 + 4 i`. -/
theorem exists_trace_eq_of_mem_Gamma {g : SpecialLinearGroup (Fin 2) GaussianInt}
    (hg : g ∈ Gamma) : ∃ w : GaussianInt, g 0 0 + g 1 1 = 2 + ⟨3, 4⟩ * w := by
  obtain ⟨h00, h01, h10, h11⟩ := (mem_Gamma_iff g).mp hg
  obtain ⟨α, hα⟩ := exists_eq_mul_of_red5_eq_zero (x := g 0 0 - 1) (by simp [h00])
  obtain ⟨β, hβ⟩ := exists_eq_mul_of_red5_eq_zero h01
  obtain ⟨γ, hγ⟩ := exists_eq_mul_of_red5_eq_zero h10
  obtain ⟨δ, hδ⟩ := exists_eq_mul_of_red5_eq_zero (x := g 1 1 - 1) (by simp [h11])
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  refine ⟨β * γ - α * δ, ?_⟩
  have e : (⟨3, 4⟩ : GaussianInt) = ⟨2, 1⟩ * ⟨2, 1⟩ := by
    ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
  have ha : g 0 0 = 1 + ⟨2, 1⟩ * α := by rw [← hα]; ring
  have hd : g 1 1 = 1 + ⟨2, 1⟩ * δ := by rw [← hδ]; ring
  rw [e]
  rw [ha, hd, hβ, hγ] at hdet
  rw [ha, hd]
  linear_combination hdet

/-- A matrix of `Gamma` whose trace is a rational integer of absolute value at most `2` has
trace `2`. -/
theorem trace_eq_two_of_mem_Gamma {g : SpecialLinearGroup (Fin 2) GaussianInt}
    (hg : g ∈ Gamma) (him : (g 0 0 + g 1 1).im = 0) (hre : |(g 0 0 + g 1 1).re| ≤ 2) :
    g 0 0 + g 1 1 = 2 := by
  obtain ⟨w, hw⟩ := exists_trace_eq_of_mem_Gamma hg
  have h1 := congrArg Zsqrtd.re hw
  have h2 := congrArg Zsqrtd.im hw
  rw [hw] at him hre
  simp only [Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul] at h1 h2 him hre
  have r2 : (2 : GaussianInt).re = 2 := rfl
  have i2 : (2 : GaussianInt).im = 0 := rfl
  rw [r2] at hre
  rw [i2] at him
  rw [abs_le] at hre
  have hw0 : w = 0 := by
    ext
    · simp only [Zsqrtd.re_zero]; omega
    · simp only [Zsqrtd.im_zero]; omega
  rw [hw, hw0]; simp

/-- Only finitely many Gaussian integers have norm at most `R`. -/
theorem finite_gaussianInt_norm_le (R : ℤ) : {x : GaussianInt | x.norm ≤ R}.Finite := by
  have : {x : GaussianInt | x.norm ≤ R} ⊆
      (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : GaussianInt)) '' (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Zsqrtd.norm_def] at hx
    refine ⟨(x.re, x.im), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩ <;> simp only <;>
      nlinarith [sq_nonneg x.re, sq_nonneg x.im, sq_nonneg (x.re + 1), sq_nonneg (x.re - 1),
        sq_nonneg (x.im + 1), sq_nonneg (x.im - 1)]
  exact Set.Finite.subset (((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).image _) this

/-- Only finitely many matrices of `SL(2, ℤ[i])` have all entries of norm at most `R`. -/
theorem finite_norm_le (R : ℤ) :
    {g : SpecialLinearGroup (Fin 2) GaussianInt | ∀ i j, (g i j).norm ≤ R}.Finite := by
  have hmat : {m : Matrix (Fin 2) (Fin 2) GaussianInt | ∀ i j, (m i j).norm ≤ R}.Finite :=
    Set.Finite.pi' (fun _ => Set.Finite.pi' (fun _ => finite_gaussianInt_norm_le R))
  exact Set.Finite.preimage (Subtype.val_injective.injOn) hmat

open UpperHalfSpace

/-- The inclusion of the Picard group `SL(2, ℤ[i])` into `SL(2, ℂ)`. -/
noncomputable def toSL : SpecialLinearGroup (Fin 2) GaussianInt →* SpecialLinearGroup (Fin 2) ℂ :=
  SpecialLinearGroup.map GaussianInt.toComplex

/-- The entries of the image of a Picard matrix in `SL(2, ℂ)`. -/
theorem toSL_apply (g : SpecialLinearGroup (Fin 2) GaussianInt) (i j : Fin 2) :
    toSL g i j = GaussianInt.toComplex (g i j) := rfl

/-- The inclusion of the Picard group into `SL(2, ℂ)` is injective. -/
theorem toSL_injective : Function.Injective toSL := by
  intro g h hgh
  apply Subtype.ext
  funext i j
  have := congrArg (fun m : SpecialLinearGroup (Fin 2) ℂ => m i j) hgh
  simp only [toSL_apply] at this
  exact GaussianInt.toComplex_injective this

/-- The congruence subgroup `Gamma` acts freely on the upper half-space: an element fixing a point
is the identity. -/
theorem eq_one_of_mem_Gamma_of_smul_eq_self {g : SpecialLinearGroup (Fin 2) GaussianInt}
    (hg : g ∈ Gamma) (p : UpperHalfSpace) (h : toSL g • p = p) : g = 1 := by
  obtain ⟨h1, h2, -, -⟩ := trace_of_smul_eq_self (toSL g) p h
  set u := toSL g 1 0 * p.z + toSL g 1 1 with hu
  have hure : |u.re| ≤ 1 := by
    rw [normSq_apply] at h2
    rw [abs_le]
    constructor <;>
      nlinarith [mul_self_nonneg u.im, mul_self_nonneg (u.re - 1), mul_self_nonneg (u.re + 1)]
  have htr : (GaussianInt.toComplex (g 0 0 + g 1 1) : ℂ) = ((2 * u.re : ℝ) : ℂ) := by
    rw [map_add]; exact h1
  have hre : (((g 0 0 + g 1 1).re : ℤ) : ℝ) = 2 * u.re := by
    have := congrArg Complex.re htr
    rw [ofReal_re] at this
    rw [← this]
    exact GaussianInt.intCast_re _
  have him : (((g 0 0 + g 1 1).im : ℤ) : ℝ) = 0 := by
    have := congrArg Complex.im htr
    rw [ofReal_im] at this
    rw [← this]
    exact GaussianInt.intCast_im _
  have him' : (g 0 0 + g 1 1).im = 0 := by exact_mod_cast him
  have hre' : |(g 0 0 + g 1 1).re| ≤ 2 := by
    have : |(((g 0 0 + g 1 1).re : ℤ) : ℝ)| ≤ 2 := by
      rw [hre, abs_mul]; simp only [abs_two]; linarith
    exact_mod_cast this
  have h2 := trace_eq_two_of_mem_Gamma hg him' hre'
  have h3 : toSL g = 1 := by
    apply eq_one_of_smul_eq_self_of_trace (toSL g) p h
    rw [toSL_apply, toSL_apply, ← map_add, h2]
    exact map_ofNat GaussianInt.toComplex 2
  exact toSL_injective (by rw [h3, map_one])

/-- The entries of a matrix of the Picard group are bounded by the distance by which it moves the
base point. -/
theorem norm_entry_le (g : SpecialLinearGroup (Fin 2) GaussianInt) (i k : Fin 2) :
    ((g i k).norm : ℝ) ≤ 2 * Real.cosh (dist basePoint (toSL g • basePoint)) := by
  rw [← normSq_entries_eq, GaussianInt.intCast_real_norm]
  have h00 := normSq_nonneg (toSL g 0 0)
  have h01 := normSq_nonneg (toSL g 0 1)
  have h10 := normSq_nonneg (toSL g 1 0)
  have h11 := normSq_nonneg (toSL g 1 1)
  fin_cases i <;> fin_cases k <;> simp only [toSL_apply] at * <;>
    simp only [Fin.zero_eta, Fin.mk_one] <;> linarith

/-- The congruence subgroup `Gamma` of the Picard group, as a group of isometries of the upper
half-space. -/
noncomputable def isomGamma : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  Gamma.map (moebius.comp toSL)

/-- The congruence subgroup acts properly discontinuously: only finitely many of its elements
move a closed ball to a set meeting that ball. -/
theorem finite_closedBall_inter (c : UpperHalfSpace) (r : ℝ) :
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace | g ∈ isomGamma ∧
      (g '' Metric.closedBall c r ∩ Metric.closedBall c r).Nonempty}.Finite := by
  set D : ℝ := 2 * dist basePoint c + 2 * r with hD
  have hfin := finite_norm_le ⌊2 * Real.cosh D⌋
  refine Set.Finite.subset (hfin.image (moebius.comp toSL)) ?_
  rintro g ⟨hg, y, ⟨x, hx, rfl⟩, hy⟩
  obtain ⟨γ, -, rfl⟩ := hg
  refine ⟨γ, ?_, rfl⟩
  intro i k
  rw [Metric.mem_closedBall] at hx hy
  have hgx : ∀ q : UpperHalfSpace, (moebius.comp toSL) γ q = toSL γ • q :=
    fun q => moebius_apply _ _
  have hiso : ∀ q q' : UpperHalfSpace, dist (toSL γ • q) (toSL γ • q') = dist q q' := by
    intro q q'
    rw [← hgx, ← hgx]
    exact ((moebius.comp toSL) γ).dist_eq q q'
  rw [hgx] at hy
  have h1 : dist basePoint (toSL γ • basePoint) ≤ D := by
    have t1 := dist_triangle basePoint c (toSL γ • basePoint)
    have t2 := dist_triangle c (toSL γ • x) (toSL γ • basePoint)
    have t3 := dist_triangle x c basePoint
    have e1 : dist (toSL γ • x) (toSL γ • basePoint) = dist x basePoint := hiso _ _
    have e2 : dist c (toSL γ • x) = dist (toSL γ • x) c := dist_comm _ _
    have e3 : dist c basePoint = dist basePoint c := dist_comm _ _
    rw [hD]
    linarith
  have h2 : Real.cosh (dist basePoint (toSL γ • basePoint)) ≤ Real.cosh D := by
    rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg]
    exact h1.trans (le_abs_self D)
  have h3 := norm_entry_le γ i k
  exact Int.le_floor.mpr (by linarith)

/-- The positive definite form `(c, d) ↦ |c z + d|² + |c|² t²` attached to a point `(z, t)` of
the upper half-space, on pairs of Gaussian integers. -/
noncomputable def rowForm (p : UpperHalfSpace) (cd : GaussianInt × GaussianInt) : ℝ :=
  normSq ((cd.1 : ℂ) * p.z + cd.2) + normSq (cd.1 : ℂ) * p.t ^ 2

/-- The denominator of a Picard matrix is the value of `rowForm` on its second row. -/
theorem denom_toSL (g : SpecialLinearGroup (Fin 2) GaussianInt) (p : UpperHalfSpace) :
    denom (toSL g) p = rowForm p (g 1 0, g 1 1) := rfl

/-- The form `rowForm p` is proper: it is bounded by `R` only on a finite set of pairs. -/
theorem finite_rowForm_le (p : UpperHalfSpace) (R : ℝ) :
    {cd : GaussianInt × GaussianInt | rowForm p cd ≤ R}.Finite := by
  have ht := p.t_pos
  set R1 : ℤ := ⌊R / p.t ^ 2⌋ with hR1
  set R2 : ℤ := ⌊2 * R + 2 * (R / p.t ^ 2) * normSq p.z⌋ with hR2
  refine Set.Finite.subset ((finite_gaussianInt_norm_le R1).prod (finite_gaussianInt_norm_le R2)) ?_
  rintro ⟨c, d⟩ h
  simp only [Set.mem_ofPred_eq, rowForm] at h
  have hc : normSq (c : ℂ) ≤ R / p.t ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [normSq_nonneg ((c : ℂ) * p.z + d)]
  have hu : normSq ((c : ℂ) * p.z + d) ≤ R := by
    nlinarith [mul_nonneg (normSq_nonneg (c : ℂ)) (sq_nonneg p.t)]
  have hd : normSq (d : ℂ) ≤ 2 * R + 2 * (R / p.t ^ 2) * normSq p.z := by
    have h1 : normSq (d : ℂ) ≤ 2 * normSq ((c : ℂ) * p.z + d) + 2 * normSq ((c : ℂ) * p.z) := by
      have e : (d : ℂ) = ((c : ℂ) * p.z + d) - (c : ℂ) * p.z := by ring
      have h2 := normSq_nonneg (((c : ℂ) * p.z + d) + (c : ℂ) * p.z)
      rw [normSq_add] at h2
      conv_lhs => rw [e]
      rw [normSq_sub]
      linarith
    rw [normSq_mul] at h1
    nlinarith [normSq_nonneg p.z, normSq_nonneg (c : ℂ)]
  refine ⟨?_, ?_⟩
  · show c.norm ≤ R1
    rw [hR1, Int.le_floor, GaussianInt.intCast_real_norm]
    exact hc
  · show d.norm ≤ R2
    rw [hR2, Int.le_floor, GaussianInt.intCast_real_norm]
    exact hd

/-- Among the translates of a point under the Picard group there is one of greatest height:
some `g₀` minimises the denominator. -/
theorem exists_denom_min (p : UpperHalfSpace) :
    ∃ g₀ : SpecialLinearGroup (Fin 2) GaussianInt,
      ∀ g : SpecialLinearGroup (Fin 2) GaussianInt, denom (toSL g₀) p ≤ denom (toSL g) p := by
  set row : SpecialLinearGroup (Fin 2) GaussianInt → GaussianInt × GaussianInt :=
    fun g => (g 1 0, g 1 1) with hrow
  set B : Set (GaussianInt × GaussianInt) :=
    {cd | rowForm p cd ≤ denom (toSL 1) p} ∩ Set.range row with hB
  have hBfin : B.Finite := (finite_rowForm_le p _).inter_of_left _
  have hBne : B.Nonempty := ⟨row 1, le_of_eq (denom_toSL 1 p).symm, ⟨1, rfl⟩⟩
  obtain ⟨cd₀, ⟨h₀, ⟨g₀, rfl⟩⟩, hmin⟩ := Set.exists_min_image B (rowForm p) hBfin hBne
  refine ⟨g₀, fun g => ?_⟩
  rw [denom_toSL, denom_toSL]
  by_cases hg : rowForm p (row g) ≤ denom (toSL 1) p
  · exact hmin (row g) ⟨hg, ⟨g, rfl⟩⟩
  · exact h₀.trans (le_of_lt (not_le.mp hg))

/-- The Picard set: points `(z, t)` of the upper half-space with `|Re z| ≤ 1/2`, `|Im z| ≤ 1/2`
and `|z|² + t² ≥ 1`.  Every orbit of the Picard group `SL(2, ℤ[i])` meets it. -/
def fundSet : Set UpperHalfSpace :=
  {p | |p.z.re| ≤ 1 / 2 ∧ |p.z.im| ≤ 1 / 2 ∧ 1 ≤ normSq p.z + p.t ^ 2}

/-- The translation matrix `[[1, m], [0, 1]]` of the Picard group. -/
def transl (m : GaussianInt) : SpecialLinearGroup (Fin 2) GaussianInt :=
  ⟨!![1, m; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The inversion matrix `[[0, -1], [1, 0]]` of the Picard group. -/
def invn : SpecialLinearGroup (Fin 2) GaussianInt :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

/-- The entries of a translation matrix, in `SL(2, ℂ)`. -/
theorem toSL_transl (m : GaussianInt) :
    toSL (transl m) 0 0 = 1 ∧ toSL (transl m) 0 1 = m ∧ toSL (transl m) 1 0 = 0 ∧
      toSL (transl m) 1 1 = 1 := by
  simp only [toSL_apply]
  exact ⟨map_one _, rfl, map_zero _, map_one _⟩

/-- The entries of the inversion matrix, in `SL(2, ℂ)`. -/
theorem toSL_invn :
    toSL invn 0 0 = 0 ∧ toSL invn 0 1 = -1 ∧ toSL invn 1 0 = 1 ∧ toSL invn 1 1 = 0 := by
  simp only [toSL_apply]
  refine ⟨map_zero _, ?_, map_one _, map_zero _⟩
  show GaussianInt.toComplex (-1) = -1
  rw [map_neg, map_one]

/-- The denominator of a translation is `1`. -/
theorem denom_transl (m : GaussianInt) (p : UpperHalfSpace) : denom (toSL (transl m)) p = 1 := by
  obtain ⟨h00, h01, h10, h11⟩ := toSL_transl m
  simp [denom, h10, h11]

/-- A translation preserves heights. -/
theorem transl_smul_t (m : GaussianInt) (p : UpperHalfSpace) :
    (toSL (transl m) • p).t = p.t := by
  rw [smul_t, denom_transl, div_one]

/-- A translation matrix adds its entry to the complex coordinate. -/
theorem transl_smul_z (m : GaussianInt) (p : UpperHalfSpace) :
    (toSL (transl m) • p).z = p.z + m := by
  obtain ⟨h00, h01, h10, h11⟩ := toSL_transl m
  rw [smul_z, denom_transl]
  simp [h00, h01, h10, h11]

/-- The denominator of the inversion at `(z, t)` is `|z|² + t²`. -/
theorem denom_invn (p : UpperHalfSpace) : denom (toSL invn) p = normSq p.z + p.t ^ 2 := by
  obtain ⟨h00, h01, h10, h11⟩ := toSL_invn
  simp [denom, h10, h11]

/-- Every point of the upper half-space is moved into the Picard set by some element of the
Picard group. -/
theorem exists_smul_mem_fundSet (p : UpperHalfSpace) :
    ∃ g : SpecialLinearGroup (Fin 2) GaussianInt, toSL g • p ∈ fundSet := by
  obtain ⟨g₀, hg₀⟩ := exists_denom_min p
  set p₁ := toSL g₀ • p with hp₁
  set m : GaussianInt := ⟨-round p₁.z.re, -round p₁.z.im⟩ with hm
  set p₂ := toSL (transl m) • p₁ with hp₂
  have hp₂' : p₂ = toSL (transl m * g₀) • p := by
    rw [hp₂, hp₁, map_mul, mul_smul]
  refine ⟨transl m * g₀, ?_⟩
  rw [← hp₂']
  have hz : p₂.z = p₁.z + m := transl_smul_z m p₁
  have ht : p₂.t = p₁.t := transl_smul_t m p₁
  have hmre : ((m : GaussianInt) : ℂ).re = -round p₁.z.re := by
    rw [hm, GaussianInt.toComplex_def']; simp
  have hmim : ((m : GaussianInt) : ℂ).im = -round p₁.z.im := by
    rw [hm, GaussianInt.toComplex_def']; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hz, add_re, hmre]
    have := abs_sub_round p₁.z.re
    simpa [sub_eq_add_neg] using this
  · rw [hz, add_im, hmim]
    have := abs_sub_round p₁.z.im
    simpa [sub_eq_add_neg] using this
  · -- the inversion does not increase the height
    have h1 : (toSL invn • p₂).t = p₂.t / (normSq p₂.z + p₂.t ^ 2) := by
      rw [smul_t, denom_invn]
    have h2 : toSL invn • p₂ = toSL (invn * (transl m * g₀)) • p := by
      rw [hp₂', ← mul_smul, ← map_mul]
    have h3 : (toSL invn • p₂).t ≤ p₂.t := by
      rw [h2, smul_t, ht, hp₁, smul_t]
      exact div_le_div_of_nonneg_left p.t_pos.le (denom_pos _ _) (hg₀ _)
    rw [h1] at h3
    have hpos : 0 < normSq p₂.z + p₂.t ^ 2 := by
      have := p₂.t_pos
      have := normSq_nonneg p₂.z
      positivity
    rw [div_le_iff₀ hpos] at h3
    have := p₂.t_pos
    nlinarith

/-- The union of the translates of the Picard set by one representative of each coset of the
congruence subgroup `Gamma`: every orbit of `Gamma` meets it. -/
noncomputable def coverSet : Set UpperHalfSpace :=
  ⋃ q : SpecialLinearGroup (Fin 2) GaussianInt ⧸ Gamma,
    (fun p : UpperHalfSpace => toSL (Quotient.out q) • p) '' fundSet

/-- Every point of the upper half-space is moved into `coverSet` by an element of the congruence
subgroup. -/
theorem exists_mem_Gamma_smul_mem_coverSet (p : UpperHalfSpace) :
    ∃ γ ∈ Gamma, toSL γ • p ∈ coverSet := by
  obtain ⟨h, hh⟩ := exists_smul_mem_fundSet p
  set q : SpecialLinearGroup (Fin 2) GaussianInt ⧸ Gamma := QuotientGroup.mk h⁻¹ with hq
  set s := Quotient.out q with hs
  have h1 : s⁻¹ * h⁻¹ ∈ Gamma := by
    rw [← QuotientGroup.eq]
    exact QuotientGroup.out_eq' q
  have h2 : s * h ∈ Gamma := by
    have h3 : (s⁻¹ * h⁻¹)⁻¹ ∈ Gamma := Gamma.inv_mem h1
    have h4 := Gamma_normal.conj_mem _ h3 s
    simpa [mul_assoc] using h4
  refine ⟨s * h, h2, ?_⟩
  rw [map_mul, mul_smul]
  exact Set.mem_iUnion.mpr ⟨q, ⟨_, hh, rfl⟩⟩

/-- Every point of the upper half-space is moved into `coverSet` by an isometry of the
congruence group. -/
theorem exists_mem_isomGamma_mem_coverSet (p : UpperHalfSpace) :
    ∃ g ∈ isomGamma, g p ∈ coverSet := by
  obtain ⟨γ, hγ, h⟩ := exists_mem_Gamma_smul_mem_coverSet p
  exact ⟨(moebius.comp toSL) γ, ⟨γ, hγ, rfl⟩, by rw [MonoidHom.comp_apply, moebius_apply]; exact h⟩

/-- The congruence group acts freely on the upper half-space. -/
theorem eq_one_of_mem_isomGamma_of_fixed (g : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (hg : g ∈ isomGamma) (p : UpperHalfSpace) (h : g p = p) : g = 1 := by
  obtain ⟨γ, hγ, rfl⟩ := hg
  rw [MonoidHom.comp_apply, moebius_apply] at h
  rw [eq_one_of_mem_Gamma_of_smul_eq_self hγ p h, map_one]

/-- A Gaussian integer reduces to zero modulo `2 + i` exactly when `2 + i` divides it. -/
theorem red5_eq_zero_iff (x : GaussianInt) : red5 x = 0 ↔ (⟨2, 1⟩ : GaussianInt) ∣ x := by
  constructor
  · intro h
    exact exists_eq_mul_of_red5_eq_zero h
  · rintro ⟨w, rfl⟩
    have h21 : red5 (⟨2, 1⟩ : GaussianInt) = 0 := by
      rw [red5_apply]
      decide
    rw [map_mul, h21, zero_mul]

/-- Membership in the congruence subgroup in terms of divisibility: the diagonal entries are
congruent to `1` and the other entries to `0` modulo `2 + i`. -/
theorem mem_Gamma_iff_dvd (g : SpecialLinearGroup (Fin 2) GaussianInt) :
    g ∈ Gamma ↔ (⟨2, 1⟩ : GaussianInt) ∣ g 0 0 - 1 ∧ (⟨2, 1⟩ : GaussianInt) ∣ g 0 1 ∧
      (⟨2, 1⟩ : GaussianInt) ∣ g 1 0 ∧ (⟨2, 1⟩ : GaussianInt) ∣ g 1 1 - 1 := by
  rw [mem_Gamma_iff, ← red5_eq_zero_iff, ← red5_eq_zero_iff, ← red5_eq_zero_iff,
    ← red5_eq_zero_iff, map_sub, map_sub, map_one, sub_eq_zero, sub_eq_zero]

/-- The isometries of the congruence subgroup, spelled out: the Möbius transformations of the
matrices of determinant one with Gaussian integer entries that are congruent to the identity
modulo `2 + i`. -/
theorem mem_isomGamma_iff (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    g ∈ isomGamma ↔ ∃ A : SpecialLinearGroup (Fin 2) GaussianInt,
      ((⟨2, 1⟩ : GaussianInt) ∣ A 0 0 - 1 ∧ (⟨2, 1⟩ : GaussianInt) ∣ A 0 1 ∧
        (⟨2, 1⟩ : GaussianInt) ∣ A 1 0 ∧ (⟨2, 1⟩ : GaussianInt) ∣ A 1 1 - 1) ∧
      g = moebius (SpecialLinearGroup.map GaussianInt.toComplex A) := by
  unfold isomGamma
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨A, (mem_Gamma_iff_dvd A).1 hA, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨A, (mem_Gamma_iff_dvd A).2 hA, rfl⟩

end Hyperbolic.Picard
