/-
Examples of groups of isometries with limit set a circle: the modular group and its relatives.
-/
import Canon.Hyperbolic.CuspCompactification
import Canon.Hyperbolic.LimitSet
import Canon.Lemmas.FareySet.Modular
import Canon.Lemmas.Hyperbolic.GlideReflection
import Canon.Lemmas.Hyperbolic.IdealMoebius
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Canon.Surface.Curve
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# Groups with limit set the extended real line

The modular group is discrete, its limit set is the extended real line and it leaves both sides
of that line invariant.  Three relatives show that these properties are independent: with the
half turn `z ↦ -z` the two sides are exchanged, with the reflection in the plane over the real
line the group reverses orientation, and the real affine group is not discrete.  The integer
translations have a single limit point.

This file contains examples and lemmas only.
-/

noncomputable section

open Filter Topology Matrix
open scoped MatrixGroups OnePoint ComplexConjugate

namespace Hyperbolic.QuasiFuchsianExamples

open UpperHalfSpace

/-- The real line with `∞`, as a subset of the Riemann sphere. -/
def realCircle : Set (OnePoint ℂ) := Set.range (OnePoint.map ((↑) : ℝ → ℂ))

/-- A finite point is on the extended real line when it is real. -/
theorem coe_mem_realCircle {b : ℂ} : (b : OnePoint ℂ) ∈ realCircle ↔ b.im = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    induction x using OnePoint.rec with
    | infty => exact absurd hx (OnePoint.infty_ne_coe b)
    | coe x =>
      rw [OnePoint.map_some, OnePoint.coe_eq_coe] at hx
      rw [← hx, Complex.ofReal_im]
  · intro h
    refine ⟨(b.re : OnePoint ℝ), ?_⟩
    rw [OnePoint.map_some, OnePoint.coe_eq_coe]
    exact Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, h])

/-- The complement of the extended real line is made of the two half-planes. -/
theorem compl_realCircle :
    realCircleᶜ = ((↑) : ℂ → OnePoint ℂ) '' {z | z.im ≠ 0} := by
  ext w
  induction w using OnePoint.rec with
  | infty =>
    refine iff_of_false (fun h => h ⟨∞, OnePoint.map_infty _⟩) ?_
    rintro ⟨z, _, hz⟩
    exact OnePoint.coe_ne_infty z hz
  | coe z => simp [coe_mem_realCircle]

/-- The extended real line is a Jordan curve. -/
theorem isSimpleClosedCurve_realCircle : Surface.IsSimpleClosedCurve realCircle := by
  have e₁ : OnePoint ℝ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    onePointEquivSphereOfFinrankEq (by simp)
  have e₂ : Circle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by
      simp [Submonoid.unitSphere]
  let e := e₂.trans e₁.symm
  have hc : Continuous (OnePoint.map ((↑) : ℝ → ℂ)) :=
    OnePoint.continuous_map Complex.continuous_ofReal
      (by
        simpa [coclosedCompact_eq_cocompact] using
          Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact)
  have hi : Function.Injective (OnePoint.map ((↑) : ℝ → ℂ)) :=
    Option.map_injective Complex.ofReal_injective
  refine ⟨OnePoint.map ((↑) : ℝ → ℂ) ∘ e, ?_, ?_⟩
  · exact ((hc.comp e.continuous).isClosedEmbedding (hi.comp e.injective)).isEmbedding
  · exact e.surjective.range_comp _

/-- The entries of the image of a matrix under a map of coefficients. -/
@[local simp]
theorem map_entry {R : Type*} [CommRing R] (f : R →+* ℂ) (A : SL(2, R)) (i j : Fin 2) :
    (Matrix.SpecialLinearGroup.map f A) i j = f (A i j) := rfl

/-- A matrix and its negative are the only ones with a given isometry. -/
theorem eq_or_eq_neg {g h : SL(2, ℂ)} (e : moebius g = moebius h) : g = h ∨ g = -h := by
  have h1 : moebius (g * h⁻¹) = 1 := by rw [map_mul, map_inv, e, mul_inv_cancel]
  rcases (moebius_eq_one_iff _).1 h1 with h2 | h2
  · exact Or.inl (mul_inv_eq_one.1 h2)
  · refine Or.inr ?_
    have h3 := mul_inv_eq_iff_eq_mul.1 h2
    rw [h3]
    ext i j
    simp

/-- The real and the imaginary matrices of `SL(2, ℂ)`: they preserve the plane over the real
line. -/
def planeGroup : Subgroup SL(2, ℂ) where
  carrier := {g | (∀ i j, (g i j).im = 0) ∨ ∀ i j, (g i j).re = 0}
  one_mem' := Or.inl fun i j => by fin_cases i <;> fin_cases j <;> simp
  mul_mem' {g h} hg hh := by
    rcases hg with hg | hg <;> rcases hh with hh | hh
    · exact Or.inl fun i j => by simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_im, hg, hh]
    · exact Or.inr fun i j => by simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, hg, hh]
    · exact Or.inr fun i j => by simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, hg, hh]
    · exact Or.inl fun i j => by simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_im, hg, hh]
  inv_mem' {g} hg := by
    rcases hg with hg | hg
    · exact Or.inl fun i j => by
        rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
        fin_cases i <;> fin_cases j <;> simp [hg]
    · exact Or.inr fun i j => by
        rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
        fin_cases i <;> fin_cases j <;> simp [hg]

/-- A matrix of `planeGroup` moves a point over the real line to such a point. -/
theorem smul_z_im {g : SL(2, ℂ)} (hg : g ∈ planeGroup) {p : UpperHalfSpace} (hp : p.z.im = 0) :
    (g • p).z.im = 0 := by
  rw [smul_z]
  rcases hg with hg | hg <;>
    simp [hg, hp, Complex.div_im, Complex.mul_im, Complex.mul_re, sq]

/-- A group whose orbit stays over the real line has its limit set on the extended real line. -/
theorem limitSet_subset {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (h : ∀ g ∈ Γ, (g basePoint).z.im = 0) : limitSet Γ ⊆ realCircle := by
  intro w hw
  induction w using OnePoint.rec with
  | infty => exact ⟨∞, OnePoint.map_infty _⟩
  | coe b =>
    rw [coe_mem_realCircle]
    by_contra hb
    have hF := tendsto_idealNhds_coe_iff.1
      (tendsto_id : Tendsto id (idealNhds (b : OnePoint ℂ)) _)
    have ho : IsOpen {q : ℂ × ℝ | q.1.im ≠ 0} :=
      isOpen_ne.preimage (Complex.continuous_im.comp continuous_fst)
    obtain ⟨p, hp, g, hg, rfl⟩ :=
      ((hF.eventually (ho.mem_nhds hb)).and_frequently hw).exists
    exact hp (h g hg)

/-- The modular group in `SL(2, ℂ)`. -/
def modularMatrices : Subgroup SL(2, ℂ) :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ)).range

/-- The modular group, as a group of isometries of hyperbolic 3-space. -/
def modularGroup : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) := modularMatrices.map moebius

/-- The Picard group in `SL(2, ℂ)`. -/
def picardMatrices : Subgroup SL(2, ℂ) :=
  (Matrix.SpecialLinearGroup.map GaussianInt.toComplex).range

/-- The modular group is part of the Picard group. -/
theorem modularMatrices_le_picard : modularMatrices ≤ picardMatrices := by
  rintro _ ⟨A, rfl⟩
  refine ⟨Matrix.SpecialLinearGroup.map (Int.castRingHom GaussianInt) A, ?_⟩
  ext i j
  exact map_intCast GaussianInt.toComplex _

/-- The modular matrices are real. -/
theorem im_eq_zero_of_mem {g : SL(2, ℂ)} (hg : g ∈ modularMatrices) (i j : Fin 2) :
    (g i j).im = 0 := by
  obtain ⟨A, rfl⟩ := hg
  exact Complex.intCast_im _

/-- The modular matrices preserve the plane over the real line. -/
theorem modularMatrices_le_planeGroup : modularMatrices ≤ planeGroup :=
  fun _ hg => Or.inl (im_eq_zero_of_mem hg)

/-- A group of isometries of matrices of the Picard group moves each closed ball off itself, but
for finitely many elements. -/
theorem finite_of_le_picard {G : Subgroup SL(2, ℂ)} (hG : G ≤ picardMatrices) (c : UpperHalfSpace)
    (r : ℝ) : {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ G.map moebius ∧ (g '' Metric.closedBall c r ∩ Metric.closedBall c r).Nonempty}.Finite := by
  have hd : DiscreteTopology picardMatrices := by
    refine discreteTopology_iff_isOpen_singleton_one.2 ?_
    have ho : IsOpen {g : picardMatrices | ∀ i j : Fin 2,
        dist ((g : SL(2, ℂ)) i j) ((1 : SL(2, ℂ)) i j) < 1} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_lt ((((continuous_id.matrix_elem i j).comp continuous_subtype_val).comp
          (continuous_subtype_val : Continuous ((↑) : picardMatrices → SL(2, ℂ)))).dist
          continuous_const) continuous_const
    convert ho using 1
    ext g
    refine ⟨fun hg i j => by rw [Set.mem_singleton_iff.1 hg]; simp, fun hg => ?_⟩
    obtain ⟨_, A, rfl⟩ := g
    refine Set.mem_singleton_iff.2 (Subtype.ext (Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_))
    have key : ∀ a b : GaussianInt,
        dist (GaussianInt.toComplex a) (GaussianInt.toComplex b) < 1 → a = b := by
      intro a b hab
      rw [dist_eq_norm, ← map_sub] at hab
      have h1 : Complex.normSq (GaussianInt.toComplex (a - b)) < 1 := by
        rw [Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg (GaussianInt.toComplex (a - b))]
      rw [← GaussianInt.intCast_real_norm] at h1
      have h2 : Zsqrtd.norm (a - b) < 1 := by exact_mod_cast h1
      exact sub_eq_zero.1 ((GaussianInt.norm_eq_zero).1
        (le_antisymm (by omega) (GaussianInt.norm_nonneg _)))
    have h := key (A i j) ((1 : SL(2, GaussianInt)) i j) (by
      have h1 := hg i j
      fin_cases i <;> fin_cases j <;> simpa [map_entry] using h1)
    show GaussianInt.toComplex (A i j) = _
    rw [h]
    fin_cases i <;> fin_cases j <;> simp
  exact ((discreteTopology_iff_finite_closedBall_inter _).1 hd c r).subset
    fun g hg => ⟨Subgroup.map_mono hG hg.1, hg.2⟩

/-- The modular matrices congruent to the identity modulo two with diagonal congruent to one
modulo four, the group of the sphere with three punctures, as a group of isometries. -/
def sanovGroup : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  (FareySet.Modular.sanov.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ))).map moebius

/-- The group of the sphere with three punctures is part of the modular group. -/
theorem sanovGroup_le_modularGroup : sanovGroup ≤ modularGroup :=
  Subgroup.map_mono (Subgroup.map_le_range _ _)

/-- The orbit of the base point under the group of the sphere with three punctures accumulates at
each real number. -/
theorem coe_mem_limitSet {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hΓ : sanovGroup ≤ Γ) (x : ℝ) : ((x : ℂ) : OnePoint ℂ) ∈ limitSet Γ := by
  let m : ℕ → ℤ := fun n => 2 * ⌊x * (n + 1)⌋
  let A : ℕ → SL(2, ℤ) := fun n =>
    ⟨!![2 * (n + 1) * m n + 1, -(m n ^ 2); (2 * (n + 1)) ^ 2, 1 - 2 * (n + 1) * m n],
      by rw [Matrix.det_fin_two_of]; ring⟩
  let g : ℕ → SL(2, ℂ) := fun n => Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) (A n)
  have hmem : ∀ n, moebius (g n) ∈ Γ := fun n =>
    hΓ (Subgroup.mem_map_of_mem _ (Subgroup.mem_map_of_mem _ (FareySet.Modular.mem_sanov.2
      ⟨⟨(n + 1) * ⌊x * (n + 1)⌋, by simp [A, m]; ring⟩, ⟨-(2 * ⌊x * (n + 1)⌋ ^ 2), by
        simp [A, m]; ring⟩, ⟨2 * (n + 1) ^ 2, by simp [A]; ring⟩,
        ⟨-((n + 1) * ⌊x * (n + 1)⌋), by simp [A, m]; ring⟩⟩)))
  suffices h : Tendsto (fun n => g n • basePoint) atTop (idealNhds ((x : ℂ) : OnePoint ℂ)) from
    h.frequently (Eventually.frequently (Eventually.of_forall fun n => ⟨_, hmem n, rfl⟩))
  rw [tendsto_idealNhds_coe_iff]
  have hN : Tendsto (fun n : ℕ => (3 : ℝ) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3 : ℝ))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hN
  set N : ℝ := 2 * ((n : ℝ) + 1) with hNdef
  set M : ℝ := (m n : ℝ) with hMdef
  have hN1 : 1 ≤ N := by
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have hN0 : 0 < N := zero_lt_one.trans_le hN1
  have he : ∀ i j, g n i j = ((A n i j : ℤ) : ℂ) := fun _ _ => rfl
  have hden : denom (g n) basePoint = (N ^ 2) ^ 2 + (1 - N * M) ^ 2 := by
    simp [denom, he, A, basePoint_z, basePoint_t, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im, hNdef, hMdef, sq]
    ring
  have hz : (g n • basePoint).z =
      ((((N * M + 1) * N ^ 2 - M ^ 2 * (1 - N * M)) / ((N ^ 2) ^ 2 + (1 - N * M) ^ 2) : ℝ) : ℂ)
      := by
    rw [smul_z, hden]
    simp [he, A, basePoint_z, basePoint_t, hNdef, hMdef, map_ofNat]
    ring_nf
  have ht : (g n • basePoint).t = 1 / ((N ^ 2) ^ 2 + (1 - N * M) ^ 2) := by
    rw [smul_t, hden, basePoint_t]
  have hD : 0 < (N ^ 2) ^ 2 + (1 - N * M) ^ 2 := by positivity
  have hf : M ≤ x * N ∧ x * N < M + 2 := by
    have h1 := Int.floor_le (x * ((n : ℝ) + 1))
    have h2 := Int.lt_floor_add_one (x * ((n : ℝ) + 1))
    simp only [hMdef, m, Int.cast_mul, Int.cast_ofNat, hNdef]
    constructor <;> linarith
  have e : ((N * M + 1) * N ^ 2 - M ^ 2 * (1 - N * M)) / ((N ^ 2) ^ 2 + (1 - N * M) ^ 2) - x =
      -(1 - N * M) / (N ^ 2 * ((N ^ 2) ^ 2 + (1 - N * M) ^ 2)) + (1 / N ^ 2 + (M / N - x)) := by
    field_simp
    ring
  have hb1 : |-(1 - N * M) / (N ^ 2 * ((N ^ 2) ^ 2 + (1 - N * M) ^ 2))| ≤ 1 / N := by
    rw [abs_div, abs_neg, abs_of_pos (mul_pos (pow_pos hN0 2) hD),
      div_le_div_iff₀ (mul_pos (pow_pos hN0 2) hD) hN0, one_mul]
    have h1 : |1 - N * M| ≤ (N ^ 2) ^ 2 + (1 - N * M) ^ 2 := by
      nlinarith [sq_abs (1 - N * M), abs_nonneg (1 - N * M), one_le_pow₀ (n := 4) hN1,
        sq_nonneg (|1 - N * M| - 1)]
    calc |1 - N * M| * N ≤ ((N ^ 2) ^ 2 + (1 - N * M) ^ 2) * N :=
          mul_le_mul_of_nonneg_right h1 hN0.le
      _ ≤ N ^ 2 * ((N ^ 2) ^ 2 + (1 - N * M) ^ 2) := by nlinarith [mul_le_mul_of_nonneg_left hN1 hN0.le]
  have hb2 : |1 / N ^ 2 + (M / N - x)| ≤ 3 / N := by
    have a1 : 1 / N ^ 2 ≤ 1 / N := by
      gcongr
      nlinarith
    have a2 : 0 ≤ x - M / N ∧ x - M / N ≤ 2 / N := by
      constructor
      · rw [sub_nonneg, div_le_iff₀ hN0]
        exact hf.1
      · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN0]
        linarith [hf.2]
    have a3 : 0 ≤ 1 / N ^ 2 := by positivity
    have a4 : 3 / N = 1 / N + 2 / N := by ring
    rw [abs_le]
    constructor <;> linarith [a2.1, a2.2, hf.2]
  rw [Prod.dist_eq, max_le_iff, hz, ht, Complex.dist_eq, Real.dist_0_eq_abs,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨?_, ?_⟩
  · rw [e]
    refine (abs_add_le _ _).trans ((add_le_add hb1 hb2).trans ?_)
    rw [hNdef]
    field_simp
    norm_num
  · rw [abs_of_pos (div_pos one_pos hD)]
    calc 1 / ((N ^ 2) ^ 2 + (1 - N * M) ^ 2) ≤ 1 / N := by
          refine one_div_le_one_div_of_le hN0 ?_
          nlinarith [sq_nonneg (1 - N * M), le_self_pow₀ (a := N) hN1 (n := 4) (by norm_num)]
      _ ≤ 3 * ((n : ℝ) + 1)⁻¹ := by
          rw [hNdef]
          field_simp
          norm_num

/-- The integer translation by `n`, as a matrix. -/
def translation (n : ℤ) : SL(2, ℂ) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) (ModularGroup.T ^ n)

/-- The translation by `n` takes the base point to `(n, 1)`. -/
theorem translation_smul (n : ℤ) :
    (translation n • basePoint).z = n ∧ (translation n • basePoint).t = 1 := by
  rw [smul_z, smul_t]
  have he : ∀ i j, translation n i j = (((ModularGroup.T ^ n) i j : ℤ) : ℂ) := fun _ _ => rfl
  simp [he, denom, ModularGroup.coe_T_zpow, basePoint_z, basePoint_t]

/-- The point `∞` is a limit point of a group with all the integer translations. -/
theorem infty_mem_limitSet {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hΓ : ∀ n : ℤ, moebius (translation (2 * n)) ∈ Γ) : (∞ : OnePoint ℂ) ∈ limitSet Γ := by
  suffices h : Tendsto (fun n : ℕ => translation (2 * n) • basePoint) atTop (idealNhds ∞) from
    h.frequently (Eventually.frequently (Eventually.of_forall fun n => ⟨_, hΓ n, rfl⟩))
  rw [tendsto_idealNhds_infty_iff, ← Metric.cobounded_eq_cocompact,
    ← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
  refine le_trans ?_ (norm_fst_le _)
  rw [(translation_smul _).1]
  simp
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- A group between the modular group and the isometries of the plane over the real line has
limit set the whole extended real line. -/
theorem limitSet_eq_realCircle {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (h₁ : sanovGroup ≤ Γ) (h₂ : ∀ g ∈ Γ, (g basePoint).z.im = 0) :
    limitSet Γ = realCircle := by
  refine (limitSet_subset h₂).antisymm ?_
  rintro _ ⟨x, rfl⟩
  induction x using OnePoint.rec with
  | infty =>
    rw [OnePoint.map_infty]
    exact infty_mem_limitSet fun n => h₁ (Subgroup.mem_map_of_mem _ (Subgroup.mem_map_of_mem _
      (FareySet.Modular.mem_sanov.2 (by simp [ModularGroup.coe_T_zpow]))))
  | coe x =>
    rw [OnePoint.map_some]
    exact coe_mem_limitSet h₁ x

/-- The orbit of the base point under a group of matrices of `planeGroup` is over the real
line. -/
theorem im_basePoint_of_le {G : Subgroup SL(2, ℂ)} (hG : G ≤ planeGroup) :
    ∀ g ∈ G.map moebius, (g basePoint).z.im = 0 := by
  rintro _ ⟨g, hg, rfl⟩
  exact smul_z_im (hG hg) (by simp [basePoint_z])

/-- The half-planes of positive and of negative imaginary part on the sphere. -/
def halfPlane (s : ℝ) : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' {z | 0 < s * z.im}

/-- A half-plane is open. -/
theorem isOpen_halfPlane (s : ℝ) : IsOpen (halfPlane s) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _
    (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im))

/-- A real matrix keeps a point off the extended real line in its component of the
complement. -/
theorem component_eq_of_real {g : SL(2, ℂ)} (hg : ∀ i j, (g i j).im = 0) {p : OnePoint ℂ}
    (hp : p ∈ realCircleᶜ) :
    connectedComponentIn realCircleᶜ (moebiusAtInfinity g p) =
      connectedComponentIn realCircleᶜ p := by
  rw [compl_realCircle] at hp
  obtain ⟨z, hz, rfl⟩ := hp
  have hz' : z.im ≠ 0 := hz
  have hd := HalfSpaceAux.det_entries g
  have hdr := congrArg Complex.re hd
  simp [Complex.mul_re, hg] at hdr
  have hne : g 1 0 * z + g 1 1 ≠ 0 := by
    intro h
    have h1 := congrArg Complex.im h
    have h2 := congrArg Complex.re h
    simp [Complex.mul_im, Complex.mul_re, hg] at h1 h2
    rcases h1 with h1 | h1
    · rw [h1] at h2 hdr
      simp [show (g 1 1).re = 0 by linarith] at hdr
    · exact hz' h1
  have hw : moebiusAtInfinity g z = (((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1) : ℂ) : OnePoint ℂ) :=
    OnePoint.smul_some_eq_ite.trans (if_neg hne)
  have him : ((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1)).im =
      z.im / Complex.normSq (g 1 0 * z + g 1 1) := by
    rw [Complex.div_im, ← sub_div]
    simp [Complex.mul_im, Complex.mul_re, hg]
    linear_combination (z.im / Complex.normSq (g 1 0 * z + g 1 1)) * hdr
  have hconn : IsPreconnected (halfPlane z.im) := by
    refine IsPreconnected.image ?_ _ OnePoint.continuous_coe.continuousOn
    exact (convex_halfSpace_gt (f := fun w : ℂ => z.im * w.im)
      ⟨fun a b => by simp [mul_add], fun c a => by simp; ring⟩ 0).isPreconnected
  have hsub : halfPlane z.im ⊆ realCircleᶜ := by
    rw [compl_realCircle]
    exact Set.image_mono fun w hw h0 => by simp [h0] at hw
  have h1 : (z : OnePoint ℂ) ∈ halfPlane z.im := ⟨z, mul_self_pos.2 hz', rfl⟩
  have h2 : moebiusAtInfinity g z ∈ halfPlane z.im := by
    refine ⟨_, ?_, hw.symm⟩
    show 0 < z.im * ((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1)).im
    rw [him, ← mul_div_assoc]
    exact div_pos (mul_self_pos.2 hz') (Complex.normSq_pos.2 hne)
  exact (connectedComponentIn_eq
    ((hconn.subset_connectedComponentIn h1 hsub) h2)).symm

/-- The matrices of the modular group are real, also up to sign. -/
theorem im_eq_zero_of_moebius_mem {g : SL(2, ℂ)} (hg : moebius g ∈ modularGroup) (i j : Fin 2) :
    (g i j).im = 0 := by
  obtain ⟨h, hh, e⟩ := hg
  rcases eq_or_eq_neg e with rfl | rfl
  · exact im_eq_zero_of_mem hh i j
  · simpa using im_eq_zero_of_mem hh i j

/-- The half-plane matrices with Gaussian entries: the modular group and the half turn
`z ↦ -z`. -/
def swappingGroup : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  (planeGroup ⊓ picardMatrices).map moebius

/-- The group of real affine maps of the plane at infinity, as matrices. -/
def affineMatrices : Subgroup SL(2, ℂ) where
  carrier := {g | (∀ i j, (g i j).im = 0) ∧ g 1 0 = 0}
  one_mem' := ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp, by simp⟩
  mul_mem' {g h} hg hh := ⟨fun i j => by
    simp [Matrix.mul_apply, Fin.sum_univ_two, hg.1, hh.1], by
    simp [Matrix.mul_apply, Fin.sum_univ_two, hg.2, hh.2]⟩
  inv_mem' {g} hg := by
    refine ⟨fun i j => ?_, ?_⟩ <;>
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    · fin_cases i <;> fin_cases j <;> simp [hg.1]
    · simp [hg.2]

/-- The reflection `(z, t) ↦ (z̄, t)` in the plane over the real line. -/
def reflection : UpperHalfSpace ≃ᵢ UpperHalfSpace := planar Complex.conjLIE.toIsometryEquiv

/-- A real matrix commutes with the reflection in the plane over the real line. -/
theorem reflection_comm {g : SL(2, ℂ)} (hg : ∀ i j, (g i j).im = 0) :
    reflection * moebius g = moebius g * reflection := by
  have hc : ∀ i j, conj (g i j) = g i j := fun i j => Complex.conj_eq_iff_im.2 (hg i j)
  refine IsometryEquiv.ext fun p => ?_
  have hr : ∀ q, (reflection q).z = conj q.z := fun q => rfl
  have hden : denom g (reflection p) = denom g p := by
    rw [denom, denom, hr, ← Complex.normSq_conj (g 1 0 * p.z + g 1 1)]
    simp [hc, reflection]
  refine ext ?_ ?_
  · show (reflection (g • p)).z = (g • reflection p).z
    rw [hr, smul_z, smul_z, hden, hr]
    simp [hc, reflection]
  · show (g • p).t = (g • reflection p).t
    rw [smul_t, smul_t, hden]
    rfl


/-- The isometries of a matrix group are orientation preserving. -/
theorem map_le_orientationPreserving (G : Subgroup SL(2, ℂ)) :
    G.map moebius ≤ orientationPreserving := by
  rintro _ ⟨g, _, rfl⟩
  exact ⟨g, rfl⟩

/-- The modular group has limit set the extended real line. -/
theorem limitSet_modularGroup : limitSet modularGroup = realCircle :=
  limitSet_eq_realCircle sanovGroup_le_modularGroup (im_basePoint_of_le modularMatrices_le_planeGroup)

/-- The group of integer translations of the plane at infinity. -/
def translationGroup : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  ((Subgroup.zpowers ModularGroup.T).map
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ))).map moebius

/-- An element of the translation group is the isometry of an integer translation. -/
theorem exists_eq_translation {f : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hf : f ∈ translationGroup) :
    ∃ n : ℤ, f = moebius (translation n) := by
  obtain ⟨_, ⟨A, ⟨n, rfl⟩, rfl⟩, rfl⟩ := hf
  exact ⟨n, rfl⟩

/-- Each integer translation is in the translation group. -/
theorem translation_mem (n : ℤ) : moebius (translation n) ∈ translationGroup :=
  Subgroup.mem_map_of_mem _ (Subgroup.mem_map_of_mem _ ⟨n, rfl⟩)

/-- Each closed ball meets finitely many of its integer translates. -/
theorem finite_translationGroup (c : UpperHalfSpace) (r : ℝ) :
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace | g ∈ translationGroup ∧
      (g '' Metric.closedBall c r ∩ Metric.closedBall c r).Nonempty}.Finite :=
  finite_of_le_picard (le_trans (Subgroup.map_le_range _ _) modularMatrices_le_picard) c r

/-- The integer translations have `∞` as their only limit point. -/
theorem limitSet_translationGroup : limitSet translationGroup = {∞} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨infty_mem_limitSet fun n => translation_mem _, fun w hw => ?_⟩
  induction w using OnePoint.rec with
  | infty => rfl
  | coe b =>
    have hF := tendsto_idealNhds_coe_iff.1
      (tendsto_id : Tendsto id (idealNhds (b : OnePoint ℂ)) _)
    have ho : IsOpen {q : ℂ × ℝ | q.2 < 1} := isOpen_lt continuous_snd continuous_const
    obtain ⟨p, hp, g, hg, rfl⟩ :=
      ((hF.eventually (ho.mem_nhds (show ((b, 0) : ℂ × ℝ).2 < 1 from one_pos))).and_frequently
        hw).exists
    obtain ⟨n, rfl⟩ := exists_eq_translation hg
    exact absurd (show (translation n • basePoint).t < 1 from hp)
      (by rw [(translation_smul n).2]; exact lt_irrefl 1)

/-- An element that fixes `∞` keeps every finite point in the complement of `{∞}`, which is
connected. -/
theorem component_eq_translation {g : SL(2, ℂ)} (hg : moebius g ∈ translationGroup)
    {p : OnePoint ℂ} (hp : p ∈ ({∞} : Set (OnePoint ℂ))ᶜ) :
    connectedComponentIn ({∞} : Set (OnePoint ℂ))ᶜ (moebiusAtInfinity g p) =
      connectedComponentIn ({∞} : Set (OnePoint ℂ))ᶜ p := by
  have hc : IsPreconnected ({∞} : Set (OnePoint ℂ))ᶜ := by
    rw [OnePoint.compl_infty, ← Set.image_univ]
    exact isPreconnected_univ.image _ OnePoint.continuous_coe.continuousOn
  have hmem : moebiusAtInfinity g p ∈ ({∞} : Set (OnePoint ℂ))ᶜ := by
    obtain ⟨n, hn⟩ := exists_eq_translation hg
    induction p using OnePoint.rec with
    | infty => exact absurd rfl hp
    | coe z =>
      have he : ∀ i j, translation n i j = (((ModularGroup.T ^ n) i j : ℤ) : ℂ) :=
        fun _ _ => rfl
      have hd : g 1 0 * z + g 1 1 ≠ 0 := by
        rcases eq_or_eq_neg hn with rfl | rfl <;> simp [he, ModularGroup.coe_T_zpow]
      have hw : moebiusAtInfinity g z =
          (((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1) : ℂ) : OnePoint ℂ) :=
        OnePoint.smul_some_eq_ite.trans (if_neg hd)
      rw [hw]
      exact OnePoint.coe_ne_infty _
  rw [hc.connectedComponentIn hmem, hc.connectedComponentIn hp]

/-- The modular group with the half turn has limit set the extended real line. -/
theorem limitSet_swappingGroup : limitSet swappingGroup = realCircle :=
  limitSet_eq_realCircle
    (sanovGroup_le_modularGroup.trans
      (Subgroup.map_mono (le_inf modularMatrices_le_planeGroup modularMatrices_le_picard)))
    (im_basePoint_of_le inf_le_left)

/-- Each closed ball meets finitely many of its translates under the modular group with the half
turn. -/
theorem finite_swappingGroup (c : UpperHalfSpace) (r : ℝ) :
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace | g ∈ swappingGroup ∧
      (g '' Metric.closedBall c r ∩ Metric.closedBall c r).Nonempty}.Finite :=
  finite_of_le_picard inf_le_right c r

/-- The real affine group, as a group of isometries. -/
def affineGroup : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) := affineMatrices.map moebius

/-- The real affine matrices are real, also up to sign. -/
theorem im_eq_zero_of_moebius_mem_affine {g : SL(2, ℂ)} (hg : moebius g ∈ affineGroup)
    (i j : Fin 2) : (g i j).im = 0 := by
  obtain ⟨h, hh, e⟩ := hg
  rcases eq_or_eq_neg e with rfl | rfl
  · exact hh.1 i j
  · simpa using hh.1 i j

/-- The real affine group has limit set the extended real line. -/
theorem limitSet_affineGroup : limitSet affineGroup = realCircle := by
  have h₂ : ∀ g ∈ affineGroup, (g basePoint).z.im = 0 :=
    im_basePoint_of_le fun _ hg => Or.inl hg.1
  refine (limitSet_subset h₂).antisymm ?_
  rintro _ ⟨x, rfl⟩
  induction x using OnePoint.rec with
  | infty =>
    rw [OnePoint.map_infty]
    refine infty_mem_limitSet fun k => Subgroup.mem_map_of_mem _ ?_
    have he : ∀ i j, translation (2 * k) i j = (((ModularGroup.T ^ (2 * k)) i j : ℤ) : ℂ) :=
      fun _ _ => rfl
    exact ⟨fun i j => by rw [he]; exact Complex.intCast_im _,
      by simp [he, ModularGroup.coe_T_zpow]⟩
  | coe x =>
    rw [OnePoint.map_some]
    let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have ha : ∀ n, a n ≠ 0 := fun n => by positivity
    let g : ℕ → SL(2, ℂ) := fun n => ⟨!![(a n : ℂ), ((x / a n : ℝ) : ℂ); 0, (((a n)⁻¹ : ℝ) : ℂ)],
      by rw [Matrix.det_fin_two_of, mul_zero, sub_zero, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (ha n), Complex.ofReal_one]⟩
    have hmem : ∀ n, moebius (g n) ∈ affineGroup := fun n => Subgroup.mem_map_of_mem _
      ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [g], rfl⟩
    suffices h : Tendsto (fun n => g n • basePoint) atTop (idealNhds ((x : ℂ) : OnePoint ℂ)) from
      h.frequently (Eventually.frequently (Eventually.of_forall fun n => ⟨_, hmem n, rfl⟩))
    rw [tendsto_idealNhds_coe_iff]
    have hpt : (fun n => ((g n • basePoint).z, (g n • basePoint).t)) =
        fun n => ((x : ℂ), a n ^ 2) := by
      funext n
      have hn := ha n
      rw [smul_z, smul_t]
      simp [g, denom, basePoint_z, basePoint_t, ← sq]
      field_simp
      exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 hn)
    rw [hpt]
    refine (tendsto_const_nhds).prodMk_nhds ?_
    simpa [a] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2

/-- Only the identity of the real affine group fixes a point of hyperbolic space. -/
theorem eq_one_of_fixed_affine {f : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hf : f ∈ affineGroup)
    {c : UpperHalfSpace} (hc : f c = c) : f = 1 := by
  obtain ⟨g, ⟨hi, h10⟩, rfl⟩ := hf
  have hd := HalfSpaceAux.det_entries g
  rw [h10, mul_zero, sub_zero] at hd
  have ht : (g • c).t = c.t := congrArg UpperHalfSpace.t hc
  have hz : (g • c).z = c.z := congrArg UpperHalfSpace.z hc
  rw [smul_t] at ht
  have hden : denom g c = 1 := by
    have h0 := denom_pos g c
    rw [div_eq_iff h0.ne'] at ht
    exact mul_left_cancel₀ c.t_pos.ne' (by linarith)
  rw [smul_z, hden] at hz
  simp [denom, h10, Complex.normSq_apply, hi] at hden
  simp [h10] at hz
  have h11 : g 1 1 = 1 ∨ g 1 1 = -1 := by
    rcases mul_self_eq_one_iff.1 hden with h | h
    · exact Or.inl (Complex.ext h (hi 1 1))
    · exact Or.inr (Complex.ext (by simpa using h) (by simpa using hi 1 1))
  refine (moebius_eq_one_iff g).2 ?_
  rcases h11 with h | h <;> simp [h] at hz hd
  · exact Or.inl (Matrix.SpecialLinearGroup.ext _ _ fun i j => by
      fin_cases i <;> fin_cases j <;> simp_all)
  · have ha : g 0 0 = -1 := by linear_combination -hd
    exact Or.inr (Matrix.SpecialLinearGroup.ext _ _ fun i j => by
      fin_cases i <;> fin_cases j <;> simp_all)

/-- The reflection in the plane over the real line is no Möbius transformation. -/
theorem moebius_ne_reflection (g : SL(2, ℂ)) : moebius g ≠ reflection := by
  intro hg
  have e : ∀ p, g • p = reflection p := fun p => DFunLike.congr_fun hg p
  have hd := HalfSpaceAux.det_entries g
  have h0 := congrArg UpperHalfSpace.z (e basePoint)
  have hI := congrArg UpperHalfSpace.z (e (mk Complex.I 1 one_pos))
  have h2 := congrArg UpperHalfSpace.z (e (mk 1 1 one_pos))
  have h3 := congrArg UpperHalfSpace.z (e (mk 0 2 two_pos))
  have t0 := congrArg UpperHalfSpace.t (e basePoint)
  have t3 := congrArg UpperHalfSpace.t (e (mk 0 2 two_pos))
  have tI := congrArg UpperHalfSpace.t (e (mk Complex.I 1 one_pos))
  rw [smul_t] at t0 t3 tI
  simp [reflection, denom, basePoint_z, basePoint_t] at t0 t3 tI
  have n0 : Complex.normSq (g 1 0) = 0 := by
    have hX : Complex.normSq (g 1 1) + Complex.normSq (g 1 0) * 2 ^ 2 ≠ 0 := by
      intro h4
      rw [h4] at t3
      norm_num at t3
    rw [div_eq_iff hX] at t3
    linarith
  have hc : g 1 0 = 0 := Complex.normSq_eq_zero.1 n0
  rw [smul_z] at h0 hI h2
  simp [reflection, denom, basePoint_z, basePoint_t, hc] at h0 hI h2
  rw [hc, mul_zero, sub_zero] at hd
  have hd0 : g 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hd
  have hb : g 0 1 = 0 := by simpa [hd0] using h0
  rw [hb, add_zero] at hI h2
  have hn : ((Complex.normSq (g 1 1) : ℝ) : ℂ) ≠ 0 := by simpa using hd0
  field_simp at hI h2
  exact hn (by linear_combination (hI - h2) / 2)

/-- The reflection is an involution. -/
theorem reflection_mul_self : reflection * reflection = 1 :=
  IsometryEquiv.ext fun p => UpperHalfSpace.ext (Complex.conj_conj p.z) rfl

/-- The modular group and the reflection in the plane over the real line: the isometries of the
modular group and their products with the reflection. -/
def reflectedGroup : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) where
  carrier := {f | f ∈ modularGroup ∨ reflection * f ∈ modularGroup}
  one_mem' := Or.inl (one_mem _)
  mul_mem' {f f'} hf hf' := by
    have comm : ∀ h ∈ modularGroup, reflection * h = h * reflection := by
      rintro _ ⟨g, hg, rfl⟩
      exact reflection_comm (im_eq_zero_of_mem hg)
    rcases hf with hf | hf <;> rcases hf' with hf' | hf'
    · exact Or.inl (mul_mem hf hf')
    · refine Or.inr ?_
      rw [← mul_assoc, comm f hf, mul_assoc]
      exact mul_mem hf hf'
    · exact Or.inr (by rw [← mul_assoc]; exact mul_mem hf hf')
    · refine Or.inl ?_
      have e : f * f' = (reflection * f) * (reflection * f') := by
        rw [← mul_assoc, ← comm _ hf, ← mul_assoc, reflection_mul_self, one_mul]
      rw [e]
      exact mul_mem hf hf'
  inv_mem' {f} hf := by
    rcases hf with hf | hf
    · exact Or.inl (inv_mem hf)
    · refine Or.inr ?_
      obtain ⟨g, hg, e⟩ := inv_mem hf
      have h1 : reflection * moebius g = moebius g * reflection :=
        reflection_comm (im_eq_zero_of_mem hg)
      have e2 : reflection * f⁻¹ = moebius g := by
        have e1 : f⁻¹ = moebius g * reflection := by
          rw [e, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
        rw [e1, ← mul_assoc, h1, mul_assoc, reflection_mul_self, mul_one]
      exact e2 ▸ Subgroup.mem_map_of_mem _ hg

/-- Each closed ball meets finitely many of its translates under the reflected modular group. -/
theorem finite_reflectedGroup (c : UpperHalfSpace) (r : ℝ) :
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace | g ∈ reflectedGroup ∧
      (g '' Metric.closedBall c r ∩ Metric.closedBall c r).Nonempty}.Finite := by
  have hfin := finite_of_le_picard modularMatrices_le_picard c (r + dist c (reflection c))
  refine (hfin.union (hfin.image (reflection * ·))).subset ?_
  rintro f ⟨hf, _, ⟨y, hy, rfl⟩, hfy⟩
  have h0 : (0 : ℝ) ≤ dist c (reflection c) := dist_nonneg
  rw [Metric.mem_closedBall] at hy hfy
  rcases hf with hf | hf
  · exact Or.inl ⟨hf, f y, ⟨y, Metric.mem_closedBall.2 (by linarith), rfl⟩,
      Metric.mem_closedBall.2 (by linarith)⟩
  · refine Or.inr ⟨reflection * f, ⟨hf, _, ⟨y, Metric.mem_closedBall.2 (by linarith), rfl⟩,
      Metric.mem_closedBall.2 ?_⟩, ?_⟩
    · have h1 : dist (reflection (f y)) (reflection c) = dist (f y) c :=
        reflection.isometry.dist_eq _ _
      have h2 := dist_triangle (reflection (f y)) (reflection c) c
      rw [dist_comm (reflection c) c] at h2
      show dist (reflection (f y)) c ≤ _
      linarith
    · show reflection * (reflection * f) = f
      rw [← mul_assoc, reflection_mul_self, one_mul]

/-- The reflected modular group has limit set the extended real line. -/
theorem limitSet_reflectedGroup : limitSet reflectedGroup = realCircle := by
  refine limitSet_eq_realCircle (fun f hf => Or.inl (sanovGroup_le_modularGroup hf))
    fun f hf => ?_
  rcases hf with hf | hf
  · exact im_basePoint_of_le modularMatrices_le_planeGroup f hf
  · have h := im_basePoint_of_le modularMatrices_le_planeGroup _ hf
    have h' : (conj (f basePoint).z).im = 0 := h
    simpa using h'

/-- The Möbius transformations in the reflected modular group are real. -/
theorem im_eq_zero_of_moebius_mem_reflected {g : SL(2, ℂ)} (hg : moebius g ∈ reflectedGroup)
    (i j : Fin 2) : (g i j).im = 0 := by
  rcases hg with hg | hg
  · exact im_eq_zero_of_moebius_mem hg i j
  · obtain ⟨h, -, e⟩ := hg
    refine absurd ?_ (moebius_ne_reflection (h * g⁻¹))
    rw [map_mul, map_inv, e, mul_assoc, mul_inv_cancel, mul_one]

/-- An element of the modular group with the half turn carries a point off the extended real line
into another component. -/
theorem exists_component_ne_swappingGroup : ∃ g : SL(2, ℂ), moebius g ∈ swappingGroup ∧
    ∃ p ∈ realCircleᶜ, connectedComponentIn realCircleᶜ (moebiusAtInfinity g p) ≠
      connectedComponentIn realCircleᶜ p := by
  let A : SL(2, GaussianInt) := ⟨!![⟨0, 1⟩, 0; 0, ⟨0, -1⟩], by
    rw [Matrix.det_fin_two_of]; ext <;> simp⟩
  let w : SL(2, ℂ) := Matrix.SpecialLinearGroup.map GaussianInt.toComplex A
  have he : ∀ i j, w i j = GaussianInt.toComplex (A i j) := fun _ _ => rfl
  have hw : moebius w ∈ swappingGroup := by
    refine Subgroup.mem_map_of_mem _ ⟨Or.inr fun i j => ?_, A, rfl⟩
    fin_cases i <;> fin_cases j <;> simp [he, A, GaussianInt.toComplex_def]
  have hI : ((Complex.I : ℂ) : OnePoint ℂ) ∈ realCircleᶜ := by
    simp [coe_mem_realCircle]
  have himg : moebiusAtInfinity w (Complex.I : OnePoint ℂ) = ((-Complex.I : ℂ) : OnePoint ℂ) := by
    refine OnePoint.smul_some_eq_ite.trans ?_
    simp [he, A, GaussianInt.toComplex_def]
  refine ⟨w, hw, _, hI, ?_⟩
  rw [himg]
  intro this
  have hm : ((-Complex.I : ℂ) : OnePoint ℂ) ∈
      connectedComponentIn realCircleᶜ (Complex.I : OnePoint ℂ) := by
    rw [← this]
    exact mem_connectedComponentIn (by simp [coe_mem_realCircle])
  have hcover : connectedComponentIn realCircleᶜ (Complex.I : OnePoint ℂ) ⊆
      halfPlane 1 ∪ halfPlane (-1) := by
    refine (connectedComponentIn_subset _ _).trans ?_
    rw [compl_realCircle, halfPlane, halfPlane, ← Set.image_union]
    refine Set.image_mono fun z hz => ?_
    rcases lt_or_gt_of_ne (show z.im ≠ 0 from hz) with h' | h'
    · exact Or.inr (show 0 < -1 * z.im by linarith)
    · exact Or.inl (show 0 < 1 * z.im by linarith)
  have hdisj : Disjoint (halfPlane 1) (halfPlane (-1)) := by
    rw [halfPlane, halfPlane, Set.disjoint_image_iff OnePoint.coe_injective,
      Set.disjoint_left]
    intro z h1 h2
    simp at h1 h2
    linarith
  have := isPreconnected_connectedComponentIn.subset_left_of_subset_union (isOpen_halfPlane 1)
    (isOpen_halfPlane (-1)) hdisj hcover
    ⟨_, mem_connectedComponentIn hI, Complex.I, by simp, rfl⟩ hm
  obtain ⟨z, hz, e⟩ := this
  rw [OnePoint.coe_eq_coe] at e
  simp [e] at hz
  linarith

/-- The unit ball about the base point meets infinitely many of its translates under the real
affine group. -/
theorem infinite_affineGroup : {g : UpperHalfSpace ≃ᵢ UpperHalfSpace | g ∈ affineGroup ∧
    (g '' Metric.closedBall basePoint 1 ∩ Metric.closedBall basePoint 1).Nonempty}.Infinite := by
  let s : ℕ → SL(2, ℂ) := fun n =>
    ⟨!![1, ((1 / ((n : ℝ) + 1) : ℝ) : ℂ); 0, 1], by rw [Matrix.det_fin_two_of]; ring⟩
  have hmem : ∀ n, moebius (s n) ∈ affineGroup := fun n =>
    Subgroup.mem_map_of_mem _ ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [s], rfl⟩
  have hz : ∀ n, (s n • basePoint).z = ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) ∧
      (s n • basePoint).t = 1 := fun n => by
    rw [smul_z, smul_t]
    simp [s, denom, basePoint_z, basePoint_t]
  have hinj : Function.Injective fun n => moebius (s n) := by
    intro a b e
    have := congrArg (fun f : UpperHalfSpace ≃ᵢ UpperHalfSpace => (f basePoint).z) e
    simp only [moebius_apply, (hz a).1, (hz b).1] at this
    simpa using this
  have hlim : Tendsto (fun n => s n • basePoint) atTop (𝓝 basePoint) := by
    refine tendsto_subtype_rng.2 ?_
    have : (fun n => ((s n • basePoint).1 : ℂ × ℝ)) =
        fun n : ℕ => (((1 / ((n : ℝ) + 1) : ℝ) : ℂ), (1 : ℝ)) :=
      funext fun n => Prod.ext (hz n).1 (hz n).2
    rw [this]
    have h0 := (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [basePoint, UpperHalfSpace.mk] using h0.prodMk_nhds (tendsto_const_nhds (x := (1 : ℝ)))
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hlim.eventually (Metric.closedBall_mem_nhds basePoint one_pos))
  refine ((Set.Ici_infinite N).image hinj.injOn).mono ?_
  rintro _ ⟨n, hn, rfl⟩
  exact ⟨hmem n, _, ⟨basePoint, Metric.mem_closedBall_self zero_le_one, rfl⟩, hN n hn⟩

end Hyperbolic.QuasiFuchsianExamples

end
