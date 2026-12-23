/-
The invariant inner product in the torsion of a flat connection.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Positivity
import Canon.Lemmas.Gauge.ReidemeisterTorsion.GaugeInvariance
import Canon.Lemmas.Gauge.ReidemeisterTorsion.SuTwoFrame
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Torsion
import Canon.Lemmas.Gauge.ReidemeisterTorsion.PointTorsion
import Canon.Lemmas.Gauge.SU2
import Canon.Lemmas.Gauge.ParallelStabilizer

/-!
# The invariant inner product of the Lie algebra

The torsion of a flat connection is read in frames that are orthonormal for an invariant inner
product of the Lie algebra, a datum.  For a group of unitary matrices the form `-Re tr (X Y)` is
one.  Scaling the inner product scales the frames and leaves the transition matrices alone.  On
the Lie algebra of `SU(2)` every invariant inner product is a positive multiple of
`-Re tr (X Y)`.
-/

namespace Gauge

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

open IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section General

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {r : ℕ}
  {A : Connection I M G} {B B' : LinearMap.BilinForm ℝ 𝔸} {T : TriangulationB M}
  {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
  {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}

/-- The values of the sections of a system of frames, on their open stars, lie in the Lie
algebra. -/
theorem IsReidemeisterTorsion.IsFrameSystem.apply_mem_span (hFS : IsFrameSystem A B T e g)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ faces T) (i : Fin r) {x : M}
    (hx : x ∈ openStarB T s) : e s i x ∈ Submodule.span ℝ (lieAlgebra G) :=
  (((hFS.mem_parallelSections hs i) x).2 hx).1

/-- Scaling the frames: if the frames `e` are orthonormal for `B`, the frames `a • e`, for a
non-zero number `a`, are orthonormal for `(a ^ 2)⁻¹ • B`, with the same transition matrices. -/
theorem IsReidemeisterTorsion.IsFrameSystem.smul_frame (hFS : IsFrameSystem A B T e g) {a : ℝ}
    (ha : a ≠ 0) : IsFrameSystem A ((a ^ 2)⁻¹ • B) T (fun s j => a • e s j) g := by
  refine ⟨fun s hs => ⟨?_, ?_, fun x hx i j => ?_⟩, fun s hs s' hs' hss' x hx j => ?_⟩
  · exact (hFS.1 s hs).1.units_smul fun _ => Units.mk0 a ha
  · rw [← (hFS.1 s hs).2.1]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨j, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨j, rfl⟩
      have h : e s j = a⁻¹ • (a • e s j) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · have h := (hFS.1 s hs).2.2 x hx i j
    simp only [Pi.smul_apply, LinearMap.smul_apply, map_smul, smul_eq_mul, h]
    split_ifs
    · field_simp
    · simp
  · have h := hFS.2 s hs s' hs' hss' x hx j
    simp only [Pi.smul_apply, h, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]

/-- Scaling the frames and the forms by the same number: the cochain that corresponds to the
forms `η` in the frames `e` corresponds to the forms `a • η` in the frames `a • e`. -/
theorem IsReidemeisterTorsion.IsDeRhamCocycle.smul_frame {p q : ℕ}
    {η : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    {c : Finset (Fin T.numVertices) → Fin r → ℝ} (a : ℝ) (h : IsDeRhamCocycle A T e p q η c) :
    IsDeRhamCocycle A T (fun s j => a • e s j) p q (a • η) c := by
  induction p generalizing q with
  | zero =>
    intro s hs hc x hx
    rw [Pi.smul_apply, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, h s hs hc x hx,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm a (c s j) (e s j x)
  | succ p ih =>
    obtain ⟨θ, hθ, hc⟩ := h
    refine ⟨a • θ, fun s hs hcard x hx => ?_, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hθ s hs hcard x hx
      refine ⟨?_, fun v => Submodule.smul_mem _ a (h2 v), ?_⟩
      · rw [Pi.smul_apply, Manifold.formInChart_smul]
        exact h1.const_smul a
      · rw [Pi.smul_apply, A.covariantExtDeriv_smul_apply, h3]
        rfl
    · have h0 : (fun s : Finset (Fin T.numVertices) => ∑ v ∈ s,
          (-1 : ℝ) ^ (s.filter (· < v)).card • (a • θ) (s.erase v)) =
          a • fun s => ∑ v ∈ s, (-1 : ℝ) ^ (s.filter (· < v)).card • θ (s.erase v) := by
        funext s
        simp [Finset.smul_sum, smul_comm a]
      rw [h0]
      exact ih hc

/-- Scaling the frames and the bases of the cohomology by the same non-zero number: the
harmonic cocycles of the classes `a • h q j` in the frames `a • e` are those of the classes
`h q j` in the frames `e`. -/
theorem IsReidemeisterTorsion.IsHarmonicBasis.smul_frame {k : ℕ → ℕ}
    {h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)}
    {Z : ∀ q, Matrix (Face (faces T) q × Fin r) (Fin (k q)) ℝ}
    (hZ : IsHarmonicBasis A T e g h Z) (a : ℝˣ) :
    IsHarmonicBasis A T (fun s j => (a : ℝ) • e s j) g
      (fun q => (h q).unitsSMul fun _ => a) Z := by
  intro q
  obtain ⟨hc, hrep⟩ := hZ q
  refine ⟨hc, fun j => ?_⟩
  obtain ⟨η, hη1, hη2⟩ := hrep j
  refine ⟨(a : ℝ) • η, ?_, ?_⟩
  · rw [Module.Basis.unitsSMul_apply, ← hη1]
    rfl
  · exact hη2.smul_frame (a : ℝ)

end General

variable {n : ℕ}

/-- A positive multiple of an invariant inner product is an invariant inner product. -/
theorem IsReidemeisterTorsion.IsInvariantInnerProduct.smul
    {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)} (hB : IsInvariantInnerProduct G B)
    {c : ℝ} (hc : 0 < c) : IsInvariantInnerProduct G (c • B) := by
  refine ⟨fun X hX Y hY => ?_, fun X hX h0 => ?_, fun a ha X hX Y hY => ?_⟩
  · simp only [LinearMap.smul_apply, hB.1 X hX Y hY]
  · simp only [LinearMap.smul_apply, smul_eq_mul]
    exact mul_pos hc (hB.2.1 X hX h0)
  · simp only [LinearMap.smul_apply, hB.2.2 a ha X hX Y hY]

/-- A form that is not positive on a non-zero element of the Lie algebra is not an invariant
inner product. -/
theorem not_isInvariantInnerProduct_of_nonpos {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)} {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ Submodule.span ℝ (lieAlgebra G)) (h0 : X ≠ 0) (h : B X X ≤ 0) :
    ¬ IsInvariantInnerProduct G B :=
  fun hB => absurd (hB.2.1 X hX h0) (not_lt.2 h)


section SuTwo

open SU2Rep

/-- The matrix of `su(2)` with coordinates `a`, `b`, `c` in the basis of the matrices with
coordinates `(1, 0, 0)`, `(0, 1, 0)` and `(0, 0, 1)`. -/
theorem su2Mat_eq_basis_sum (a b c : ℝ) :
    su2Mat a b c = a • su2Mat 1 0 0 + b • su2Mat 0 1 0 + c • su2Mat 0 0 1 := by
  simp only [smul_su2Mat]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2Mat]

/-- The form `-Re tr (X Y)` on `su(2)` in coordinates: twice the dot product. -/
theorem traceForm_two_su2Mat (a b c a' b' c' : ℝ) :
    traceForm 2 (su2Mat a b c) (su2Mat a' b' c') = 2 * (a * a' + b * b' + c * c') := by
  rw [traceForm_apply, su2Mat_mul]
  simp [Matrix.trace_fin_two, su2Mat]
  ring

/-- The adjoint of a matrix of `su(2)` in coordinates. -/
theorem star_su2Mat (a b c : ℝ) : star (su2Mat a b c) = su2Mat (-a) (-b) (-c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2Mat, Matrix.star_apply]

/-- Conjugation by the matrix with coordinates `(1, 0, 0)`, a matrix of `SU(2)`: the coordinates
`b` and `c` change sign. -/
theorem su2Mat_one_zero_zero_conj (a b c : ℝ) :
    su2Mat 1 0 0 * su2Mat a b c * star (su2Mat 1 0 0) = su2Mat a (-b) (-c) := by
  rw [star_su2Mat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2Mat, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]

/-- Conjugation by the matrix with coordinates `(0, 1, 0)`, a matrix of `SU(2)`: the coordinates
`a` and `c` change sign. -/
theorem su2Mat_zero_one_zero_conj (a b c : ℝ) :
    su2Mat 0 1 0 * su2Mat a b c * star (su2Mat 0 1 0) = su2Mat (-a) b (-c) := by
  rw [star_su2Mat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2Mat, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]

/-- The matrix `(1 + k) / √2` of `SU(2)`, where `k` has the coordinates `(0, 0, 1)`, conjugates
the matrix with coordinates `(1, 0, 0)` to the matrix with coordinates `(0, 1, 0)`. -/
theorem smul_one_add_su2Mat_zero_zero_one_conj {s : ℝ} (hs : s * s * 2 = 1) :
    s • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + su2Mat 0 0 1) * su2Mat 1 0 0 *
      star (s • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + su2Mat 0 0 1)) = su2Mat 0 1 0 := by
  have h : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + su2Mat 0 0 1) * su2Mat 1 0 0 *
      star ((1 : Matrix (Fin 2) (Fin 2) ℂ) + su2Mat 0 0 1) = (2 : ℝ) • su2Mat 0 1 0 := by
    rw [star_add, star_one, star_su2Mat]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [su2Mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Complex.ext_iff] <;>
      norm_num
  rw [star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, h, smul_smul, smul_smul]
  simp only [star_trivial]
  rw [hs, one_smul]

/-- The matrix `(1 + i) / √2` of `SU(2)`, where `i` has the coordinates `(1, 0, 0)`, conjugates
the matrix with coordinates `(0, 1, 0)` to the matrix with coordinates `(0, 0, 1)`. -/
theorem smul_one_add_su2Mat_one_zero_zero_conj {s : ℝ} (hs : s * s * 2 = 1) :
    s • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + su2Mat 1 0 0) * su2Mat 0 1 0 *
      star (s • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + su2Mat 1 0 0)) = su2Mat 0 0 1 := by
  have h : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + su2Mat 1 0 0) * su2Mat 0 1 0 *
      star ((1 : Matrix (Fin 2) (Fin 2) ℂ) + su2Mat 1 0 0) = (2 : ℝ) • su2Mat 0 0 1 := by
    rw [star_add, star_one, star_su2Mat]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [su2Mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Complex.ext_iff] <;>
      norm_num
  rw [star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, h, smul_smul, smul_smul]
  simp only [star_trivial]
  rw [hs, one_smul]

/-- **On the Lie algebra of `SU(2)` every invariant inner product is a positive multiple of
`-Re tr (X Y)`.**  Conjugation by the matrices `i` and `j` of `SU(2)` changes the sign of two of
the three coordinates, so that the coordinate axes are orthogonal, and conjugation by
`(1 + k) / √2` and `(1 + i) / √2` carries the first axis to the second and the second to the
third, so that the three basis vectors have the same length. -/
theorem exists_pos_forall_eq_mul_traceForm
    {B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ)}
    (hB : IsInvariantInnerProduct (Matrix.specialUnitaryGroup (Fin 2) ℂ) B) :
    ∃ c : ℝ, 0 < c ∧
      ∀ X ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
      ∀ Y ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
        B X Y = c * traceForm 2 X Y := by
  obtain ⟨hsym, hpos, hinv⟩ := hB
  have hmem : ∀ a b c : ℝ,
      su2Mat a b c ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :=
    fun a b c => Submodule.subset_span (su2Mat_mem_lieAlgebra a b c)
  have hi : su2Mat 1 0 0 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    su2Mat_mem_specialUnitaryGroup (by norm_num)
  have hj : su2Mat 0 1 0 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    su2Mat_mem_specialUnitaryGroup (by norm_num)
  have hs : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hk' : (Real.sqrt 2)⁻¹ • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + su2Mat 0 0 1) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    smul_one_add_su2Mat_mem_specialUnitaryGroup (by linarith)
  have hi' : (Real.sqrt 2)⁻¹ • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + su2Mat 1 0 0) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    smul_one_add_su2Mat_mem_specialUnitaryGroup (by linarith)
  -- the coordinate axes are orthogonal
  have h12 : B (su2Mat 1 0 0) (su2Mat 0 1 0) = 0 := by
    have h := hinv _ hi _ (hmem 1 0 0) _ (hmem 0 1 0)
    rw [su2Mat_one_zero_zero_conj, su2Mat_one_zero_zero_conj] at h
    have e : su2Mat 0 (-1) (-0) = -su2Mat 0 1 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [su2Mat]
    rw [e, show su2Mat 1 (-0) (-0) = su2Mat 1 0 0 by simp, map_neg] at h
    linarith
  have h13 : B (su2Mat 1 0 0) (su2Mat 0 0 1) = 0 := by
    have h := hinv _ hi _ (hmem 1 0 0) _ (hmem 0 0 1)
    rw [su2Mat_one_zero_zero_conj, su2Mat_one_zero_zero_conj] at h
    have e : su2Mat 0 (-0) (-1) = -su2Mat 0 0 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [su2Mat]
    rw [e, show su2Mat 1 (-0) (-0) = su2Mat 1 0 0 by simp, map_neg] at h
    linarith
  have h23 : B (su2Mat 0 1 0) (su2Mat 0 0 1) = 0 := by
    have h := hinv _ hj _ (hmem 0 1 0) _ (hmem 0 0 1)
    rw [su2Mat_zero_one_zero_conj, su2Mat_zero_one_zero_conj] at h
    have e : su2Mat (-0) 0 (-1) = -su2Mat 0 0 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [su2Mat]
    rw [e, show su2Mat (-0) 1 (-0) = su2Mat 0 1 0 by simp, map_neg] at h
    linarith
  -- the basis vectors have the same length
  have h22 : B (su2Mat 0 1 0) (su2Mat 0 1 0) = B (su2Mat 1 0 0) (su2Mat 1 0 0) := by
    have h := hinv _ hk' _ (hmem 1 0 0) _ (hmem 1 0 0)
    rwa [smul_one_add_su2Mat_zero_zero_one_conj hs] at h
  have h33 : B (su2Mat 0 0 1) (su2Mat 0 0 1) = B (su2Mat 1 0 0) (su2Mat 1 0 0) := by
    have h := hinv _ hi' _ (hmem 0 1 0) _ (hmem 0 1 0)
    rw [smul_one_add_su2Mat_one_zero_zero_conj hs] at h
    rw [h, h22]
  have h0 : su2Mat 1 0 0 ≠ 0 := fun h => by simpa using (su2Mat_eq_zero_iff.1 h).1
  refine ⟨B (su2Mat 1 0 0) (su2Mat 1 0 0) / 2, half_pos (hpos _ (hmem 1 0 0) h0),
    fun X hX Y hY => ?_⟩
  rw [span_lieAlgebra_specialUnitaryGroup_two] at hX hY
  obtain ⟨a, b, c, rfl⟩ := mem_su2_iff_exists.1 hX
  obtain ⟨a', b', c', rfl⟩ := mem_su2_iff_exists.1 hY
  rw [traceForm_two_su2Mat, su2Mat_eq_basis_sum a b c, su2Mat_eq_basis_sum a' b' c']
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hsym _ (hmem 0 1 0) _ (hmem 1 0 0), hsym _ (hmem 0 0 1) _ (hmem 1 0 0),
    hsym _ (hmem 0 0 1) _ (hmem 0 1 0), h12, h13, h23, h22, h33]
  ring

end SuTwo

section NonInvariant

open SU2Rep

/-- The form `-Re tr (X Y) + Im X₀₀ Im Y₀₀` on the complex matrices of size two: on `su(2)`, in
the coordinates `a`, `b`, `c`, it is `3 a a' + 2 b b' + 2 c c'`, an inner product that is not
invariant. -/
noncomputable def stretchedForm : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
  traceForm 2 + LinearMap.BilinForm.linMulLin
    (Complex.imLm ∘ₗ Matrix.entryLinearMap ℝ ℂ (0 : Fin 2) (0 : Fin 2))
    (Complex.imLm ∘ₗ Matrix.entryLinearMap ℝ ℂ (0 : Fin 2) (0 : Fin 2))

/-- The stretched form on `su(2)` in coordinates. -/
theorem stretchedForm_su2Mat (a b c a' b' c' : ℝ) :
    stretchedForm (su2Mat a b c) (su2Mat a' b' c') = 3 * a * a' + 2 * b * b' + 2 * c * c' := by
  rw [stretchedForm, LinearMap.add_apply, LinearMap.add_apply, traceForm_two_su2Mat,
    LinearMap.BilinForm.linMulLin_apply]
  simp [su2Mat]
  ring

/-- The stretched form is symmetric and positive definite on `su(2)`. -/
theorem stretchedForm_symm_pos :
    (∀ X ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
      ∀ Y ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
        stretchedForm X Y = stretchedForm Y X) ∧
    ∀ X ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)), X ≠ 0 →
      0 < stretchedForm X X := by
  refine ⟨fun X hX Y hY => ?_, fun X hX h0 => ?_⟩
  · rw [span_lieAlgebra_specialUnitaryGroup_two] at hX hY
    obtain ⟨a, b, c, rfl⟩ := mem_su2_iff_exists.1 hX
    obtain ⟨a', b', c', rfl⟩ := mem_su2_iff_exists.1 hY
    rw [stretchedForm_su2Mat, stretchedForm_su2Mat]
    ring
  · rw [span_lieAlgebra_specialUnitaryGroup_two] at hX
    obtain ⟨a, b, c, rfl⟩ := mem_su2_iff_exists.1 hX
    rw [stretchedForm_su2Mat]
    have h : ¬ (a = 0 ∧ b = 0 ∧ c = 0) := fun h => h0 (su2Mat_eq_zero_iff.2 h)
    by_contra hle
    have h1 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have h2 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have h3 : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    exact h ⟨h1, h2, h3⟩

/-- The stretched form is not invariant: conjugation by `(1 + k) / √2` carries the matrix with
coordinates `(1, 0, 0)`, of square length `3`, to the matrix with coordinates `(0, 1, 0)`, of
square length `2`. -/
theorem not_isInvariantInnerProduct_stretchedForm :
    ¬ IsInvariantInnerProduct (Matrix.specialUnitaryGroup (Fin 2) ℂ) stretchedForm := by
  intro hB
  have hs : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hk' : (Real.sqrt 2)⁻¹ • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + su2Mat 0 0 1) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    smul_one_add_su2Mat_mem_specialUnitaryGroup (by linarith)
  have hmem : su2Mat 1 0 0 ∈
      Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :=
    Submodule.subset_span (su2Mat_mem_lieAlgebra 1 0 0)
  have h := hB.2.2 _ hk' _ hmem _ hmem
  rw [smul_one_add_su2Mat_zero_zero_one_conj hs, stretchedForm_su2Mat, stretchedForm_su2Mat] at h
  norm_num at h

/-- The zero form is not an invariant inner product on the Lie algebra of `SU(2)`. -/
theorem not_isInvariantInnerProduct_zero :
    ¬ IsInvariantInnerProduct (Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (0 : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ)) :=
  not_isInvariantInnerProduct_of_nonpos (Submodule.subset_span (su2Mat_mem_lieAlgebra 1 0 0))
    (fun h => by simpa using (su2Mat_eq_zero_iff.1 h).1) le_rfl

end NonInvariant

section Torsion

variable {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} {A : Connection I M G}
  {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)} {k : ℕ → ℕ}
  {h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)} {t : ℝ}

/-- Scaling the frames: a torsion for the form `B` in the bases `h` is a torsion for the form
`(a ^ 2)⁻¹ • B` in the bases `a • h`, for every non-zero number `a`. -/
theorem IsReidemeisterTorsion.smul_frame (ht : IsReidemeisterTorsion A B h t) (a : ℝˣ) :
    IsReidemeisterTorsion A (((a : ℝ) ^ 2)⁻¹ • B) (fun q => (h q).unitsSMul fun _ => a) t := by
  obtain ⟨hG, hcpt, hB, hflat, r, T, e, g, Z, hFS, hZ, hdet, hval⟩ := ht
  exact ⟨hG, hcpt, hB.smul (inv_pos.2 (sq_pos_of_ne_zero a.ne_zero)), hflat, r, T, _, g, Z,
    hFS.smul_frame a.ne_zero, hZ.smul_frame a, hdet, hval⟩

/-- **Scaling the inner product is scaling the bases of the cohomology.**  For `c > 0` the
number `t` is a torsion for the form `c • B` in the bases `h` exactly when it is a torsion for
the form `B` in the bases `√c • h`: the frames orthonormal for `c • B` are the frames
orthonormal for `B` divided by `√c`, with the same transition matrices. -/
theorem isReidemeisterTorsion_smul_iff_unitsSMul {c : ℝ} (hc : 0 < c) :
    IsReidemeisterTorsion A (c • B) h t ↔
      IsReidemeisterTorsion A B (fun q => (h q).unitsSMul fun _ =>
        Units.mk0 (Real.sqrt c) (Real.sqrt_ne_zero'.2 hc)) t := by
  have hs : Real.sqrt c ≠ 0 := Real.sqrt_ne_zero'.2 hc
  constructor
  · intro ht
    have h1 := ht.smul_frame (Units.mk0 (Real.sqrt c) hs)
    rwa [Units.val_mk0, Real.sq_sqrt hc.le, smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h1
  · intro ht
    have h1 := ht.smul_frame (Units.mk0 (Real.sqrt c)⁻¹ (inv_ne_zero hs))
    rw [Units.val_mk0, inv_pow, inv_inv, Real.sq_sqrt hc.le] at h1
    have hb : (fun q => ((h q).unitsSMul fun _ => Units.mk0 (Real.sqrt c) hs).unitsSMul
        fun _ => Units.mk0 (Real.sqrt c)⁻¹ (inv_ne_zero hs)) = h := by
      funext q
      refine Module.Basis.eq_of_apply_eq fun j => ?_
      rw [Module.Basis.unitsSMul_apply, Module.Basis.unitsSMul_apply, Units.smul_def,
        Units.smul_def, Units.val_mk0, Units.val_mk0, smul_smul, inv_mul_cancel₀ hs, one_smul]
    rwa [hb] at h1

/-- **How the torsion depends on the scale of the inner product.**  A torsion `t` for the form
`B` gives a torsion for the form `c • B`, `c > 0`, in the same bases: `t` times the product of
the `(√c ^ k q) ^ ((-1) ^ (q + 1))`, where `k q` is the dimension of `H^q(M, d_A)`. -/
theorem IsReidemeisterTorsion.smul_form (ht : IsReidemeisterTorsion A B h t) {c : ℝ}
    (hc : 0 < c) :
    IsReidemeisterTorsion A (c • B) h
      (t * ∏ᶠ q, (Real.sqrt c ^ k q) ^ ((-1 : ℤ) ^ (q + 1))) := by
  rw [isReidemeisterTorsion_smul_iff_unitsSMul hc]
  have h1 := ht.basis_change
    (fun q => (h q).unitsSMul fun _ => Units.mk0 (Real.sqrt c) (Real.sqrt_ne_zero'.2 hc))
  have h2 : ∀ q, |((h q).toMatrix ((h q).unitsSMul fun _ =>
      Units.mk0 (Real.sqrt c) (Real.sqrt_ne_zero'.2 hc))).det| = Real.sqrt c ^ k q := by
    intro q
    rw [Module.Basis.toMatrix_unitsSMul, Matrix.det_diagonal]
    simp [Finset.prod_const, abs_of_nonneg (Real.sqrt_nonneg c)]
  simpa only [h2] using h1

/-- **The torsion does not depend on the scale of the inner product when the cohomology
vanishes**: in empty bases, the torsions for the form `c • B`, `c > 0`, are the torsions for the
form `B`. -/
theorem isReidemeisterTorsion_smul_iff (h : ∀ q, Module.Basis (Fin 0) ℝ (A.twistedCohomology q))
    (t : ℝ) {c : ℝ} (hc : 0 < c) :
    IsReidemeisterTorsion A (c • B) h t ↔ IsReidemeisterTorsion A B h t := by
  have hb : (fun q => (h q).unitsSMul fun _ =>
      Units.mk0 (Real.sqrt c) (Real.sqrt_ne_zero'.2 hc)) = h :=
    funext fun q => Module.Basis.eq_of_apply_eq fun j => j.elim0
  rw [isReidemeisterTorsion_smul_iff_unitsSMul hc, hb]

/-- **For `SU(2)` the torsion does not depend on the invariant inner product** when the
cohomology vanishes. -/
theorem isReidemeisterTorsion_specialUnitaryGroup_two_iff
    {A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)}
    {B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ)}
    (h : ∀ q, Module.Basis (Fin 0) ℝ (A.twistedCohomology q)) (t : ℝ) :
    IsReidemeisterTorsion A B h t ↔
      IsInvariantInnerProduct (Matrix.specialUnitaryGroup (Fin 2) ℂ) B ∧
        IsReidemeisterTorsion A (traceForm 2) h t := by
  constructor
  · intro ht
    obtain ⟨c, hc, hBc⟩ := exists_pos_forall_eq_mul_traceForm ht.isInvariantInnerProduct
    exact ⟨ht.isInvariantInnerProduct, (isReidemeisterTorsion_smul_iff h t hc).1
      ((isReidemeisterTorsion_congr fun X hX Y hY => by rw [hBc X hX Y hY]; rfl).1 ht)⟩
  · rintro ⟨hB, ht⟩
    obtain ⟨c, hc, hBc⟩ := exists_pos_forall_eq_mul_traceForm hB
    exact (isReidemeisterTorsion_congr fun X hX Y hY => by rw [hBc X hX Y hY]; rfl).2
      ((isReidemeisterTorsion_smul_iff h t hc).2 ht)

end Torsion

section Point

/-- The Gram matrix, for the form `-Re tr (X Y)`, of the values of the constant functions
`√c • η j` on the point is the Gram matrix of the values of the `η j` for a form that is
`c` times `-Re tr (X Y)` on the Lie algebra of `SU(2)`. -/
theorem gram_traceForm_sqrt_smul_pointConnection
    {B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ)} {c : ℝ} (hc : 0 < c)
    (hBc : ∀ X ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
      ∀ Y ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
        B X Y = c * traceForm 2 X Y) {m : ℕ}
    (η : Fin m → LinearMap.ker (pointConnection.covariantExtDerivLinear 0)) :
    (Matrix.of fun i j => traceForm 2 ((Real.sqrt c • η i).1.1 0 0)
      ((Real.sqrt c • η j).1.1 0 0)) =
      Matrix.of fun i j => B ((η i).1.1 0 0) ((η j).1.1 0 0) := by
  have hmem : ∀ j, (η j).1.1 0 0 ∈
      Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) := fun j =>
    (η j).1.2.2 0 0
  have e : ∀ j, (Real.sqrt c • η j).1.1 0 0 = Real.sqrt c • ((η j).1.1 0 0) := fun _ => rfl
  funext i j
  change traceForm 2 ((Real.sqrt c • η i).1.1 0 0) ((Real.sqrt c • η j).1.1 0 0) =
    B ((η i).1.1 0 0) ((η j).1.1 0 0)
  rw [hBc _ (hmem i) _ (hmem j), e i, e j]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc, Real.mul_self_sqrt hc.le]

variable {k : ℕ → ℕ}

/-- **The torsion of the point for an invariant inner product.**  Let `B` be an invariant inner
product of the Lie algebra of `SU(2)`, let `h` be bases of the cohomology of the trivial
`SU(2)`-connection on the point, and let the constant functions `η j` represent the classes of
the basis of degree zero.  Then the connection has one torsion in the bases `h` for `B`:
`(det Γ) ^ (-1 / 2)` for the Gram matrix `Γ` of the values of the `η j` for the form `B`, the
inverse of the volume of the basis `h 0` measured by `B`. -/
theorem isReidemeisterTorsion_pointConnection_bilin_iff
    {B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ)}
    (hB : IsInvariantInnerProduct (Matrix.specialUnitaryGroup (Fin 2) ℂ) B)
    (h : ∀ q, Module.Basis (Fin (k q)) ℝ (pointConnection.twistedCohomology q))
    (η : Fin (k 0) → LinearMap.ker (pointConnection.covariantExtDerivLinear 0))
    (hη : ∀ j, (Submodule.Quotient.mk (η j) : pointConnection.twistedCohomology 0) = h 0 j)
    (t : ℝ) :
    IsReidemeisterTorsion pointConnection B h t ↔
      t = (Matrix.of fun i j => B ((η i).1.1 0 0) ((η j).1.1 0 0)).det ^ (-(1 / 2) : ℝ) := by
  obtain ⟨c, hc, hBc⟩ := exists_pos_forall_eq_mul_traceForm hB
  have hs : Real.sqrt c ≠ 0 := Real.sqrt_ne_zero'.2 hc
  have hη' : ∀ j, (Submodule.Quotient.mk (Real.sqrt c • η j) :
      pointConnection.twistedCohomology 0) =
      ((h 0).unitsSMul fun _ => Units.mk0 (Real.sqrt c) hs) j := fun j => by
    rw [Module.Basis.unitsSMul_apply, ← hη j]
    rfl
  have h1 : IsReidemeisterTorsion pointConnection B h t ↔
      IsReidemeisterTorsion pointConnection (c • traceForm 2) h t :=
    isReidemeisterTorsion_congr fun X hX Y hY => by rw [hBc X hX Y hY]; rfl
  have h2 := isReidemeisterTorsion_pointConnection_iff
    (fun q => (h q).unitsSMul fun _ => Units.mk0 (Real.sqrt c) hs)
    (fun j => Real.sqrt c • η j) hη' t
  rw [h1, isReidemeisterTorsion_smul_iff_unitsSMul hc, h2,
    gram_traceForm_sqrt_smul_pointConnection hc hBc η]

end Point

end Gauge
