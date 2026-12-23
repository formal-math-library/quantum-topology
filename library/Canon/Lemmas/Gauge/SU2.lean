/-
The Lie algebra of `SU(2)` inside the complex matrices, in coordinates.
-/
import Canon.Gauge.Connection
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.SU2Rep.Coordinates
import Canon.Lemmas.SU2Rep.SU2
import Canon.Lemmas.Gauge.SU2.Basic

/-!
# The Lie algebra of `SU(2)`

The Lie algebra `Gauge.lieAlgebra` of the matrix group `SU(2)` is the real vector space
`SU2Rep.su2` of traceless skew-Hermitian matrices, with coordinates `SU2Rep.su2Mat a b c`.  The
commutator of two such matrices is twice the cross product of their coordinates.  The Lie algebra
of a trivial group is zero.  The matrices of `su(2)` of square `-1` lie in `SU(2)`, the centre of
`SU(2)` is `{1, -1}`, and the `su(2)`-part of a matrix is a continuous real linear map.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Gauge

/-- The real span of the Lie algebra of `SU(2)` is the Lie algebra itself. -/
theorem span_lieAlgebra_specialUnitaryGroup_two :
    Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) = SU2Rep.su2 := by
  rw [lieAlgebra_specialUnitaryGroup_two]
  exact Submodule.span_eq _

/-- The commutator of two matrices of the Lie algebra of `SU(2)` has as coordinates twice the
cross product of their coordinates. -/
theorem su2Mat_commutator (a b c a' b' c' : ℝ) :
    SU2Rep.su2Mat a b c * SU2Rep.su2Mat a' b' c' - SU2Rep.su2Mat a' b' c' * SU2Rep.su2Mat a b c =
      SU2Rep.su2Mat (2 * (b * c' - c * b')) (2 * (c * a' - a * c')) (2 * (a * b' - b * a')) := by
  rw [SU2Rep.su2Mat_mul, SU2Rep.su2Mat_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SU2Rep.su2Mat, Complex.ext_iff] <;> constructor <;> ring

/-- The Lie algebra of the trivial group is zero. -/
theorem lieAlgebra_bot_eq_singleton_zero {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] :
    lieAlgebra (⊥ : Submonoid 𝔸) = {0} := by
  ext X
  constructor
  · intro hX
    have hconst : (fun t : ℝ => NormedSpace.exp (t • X)) = fun _ => (1 : 𝔸) :=
      funext fun t => Submonoid.mem_bot.mp (hX t)
    have hf : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
      simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
    rw [hconst] at hf
    exact hf.unique (hasDerivAt_const (0 : ℝ) (1 : 𝔸))
  · rintro rfl t
    simp

open SU2Rep

/-- The matrix of `su(2)` with coordinates `(1, 0, 0)` is `diag(i, -i)`. -/
theorem su2Mat_one_zero_zero :
    su2Mat 1 0 0 = (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2Mat]

/-- The matrix of `su(2)` with coordinates `(0, 1, 0)` is the rotation matrix of rows `0, 1` and
`-1, 0`. -/
theorem su2Mat_zero_one_zero :
    su2Mat 0 1 0 = (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2Mat]

/-- The matrix of `su(2)` with coordinates `(0, 0, c)` has rows `0, c i` and `c i, 0`. -/
theorem su2Mat_zero_zero (c : ℝ) :
    su2Mat 0 0 c = (!![0, c * Complex.I; c * Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2Mat]

/-- A matrix of `su(2)` is its own `su(2)`-part. -/
theorem vecPart_of_mem_su2 {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2) : vecPart X = X :=
  (eq_su2Mat_of_mem hX).symm

/-- The matrix with coordinates `a`, `b`, `c` lies in `SU(2)` when `a² + b² + c² = 1`. -/
theorem su2Mat_mem_specialUnitaryGroup {a b c : ℝ} (h : a * a + b * b + c * c = 1) :
    su2Mat a b c ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_fin_two_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp [su2Mat]
  · simp [su2Mat]
    ring
  · simp only [su2Mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one]
    rw [← Complex.ofReal_add]
    have : Complex.normSq ((a : ℂ) * Complex.I) + Complex.normSq ((b : ℂ) + (c : ℂ) * Complex.I) =
        a * a + b * b + c * c := by
      simp [Complex.normSq_apply]
      ring
    rw [this, h]
    simp

/-- The square of the matrix with coordinates `a`, `b`, `c` is `-(a² + b² + c²)`. -/
theorem su2Mat_mul_self (a b c : ℝ) :
    su2Mat a b c * su2Mat a b c =
      (-(a * a + b * b + c * c) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [su2Mat_mul]
  have h0 : su2Mat (b * c - c * b) (c * a - a * c) (a * b - b * a) = 0 := by
    rw [su2Mat_eq_zero_iff]
    refine ⟨by ring, by ring, by ring⟩
  rw [h0, add_zero]

/-- The commutator of two matrices of `su(2)` lies in `su(2)`. -/
theorem mul_sub_mul_mem_su2 {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2) (hY : Y ∈ su2) :
    X * Y - Y * X ∈ su2 := by
  obtain ⟨a, b, c, rfl⟩ := mem_su2_iff_exists.mp hX
  obtain ⟨a', b', c', rfl⟩ := mem_su2_iff_exists.mp hY
  rw [su2Mat_commutator]
  exact su2Mat_mem _ _ _

/-- A matrix of `SU(2)` commutes with every matrix of `SU(2)` exactly when it is `1` or `-1`:
the centre of `SU(2)` is `{1, -1}`. -/
theorem forall_commute_specialUnitaryGroup_iff {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (∀ h ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, U * h = h * U) ↔ U = 1 ∨ U = -1 := by
  constructor
  · intro h
    have h1 := (commute_iff_commute_vecPart ⟨U, hU⟩ (su2Mat 1 0 0)).mp
      (h _ (su2Mat_mem_specialUnitaryGroup (by norm_num)))
    have h2 := (commute_iff_commute_vecPart ⟨U, hU⟩ (su2Mat 0 1 0)).mp
      (h _ (su2Mat_mem_specialUnitaryGroup (by norm_num)))
    exact (vecPart_eq_zero_iff ⟨U, hU⟩).mp (eq_zero_of_mem_su2_of_commute (vecPart_mem U) h1 h2)
  · rintro (rfl | rfl) h -
    · rw [one_mul, mul_one]
    · rw [neg_one_mul, mul_neg_one]

/-- The matrix `-1` lies in `SU(2)`. -/
theorem neg_one_mem_specialUnitaryGroup_two :
    (-1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_fin_two_iff]
  simp

/-- The matrices of `SU(n)` are invertible. -/
theorem isUnit_of_mem_specialUnitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.specialUnitaryGroup n ℂ) : IsUnit U := by
  have h1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU.1
  have h2 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU.1
  exact ⟨⟨U, star U, h2, h1⟩, rfl⟩

/-- The matrices of `SU(n)` are invertible, with inverse in `SU(n)`. -/
theorem isUnit_and_inverse_mem_specialUnitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.specialUnitaryGroup n ℂ) :
    IsUnit U ∧ Ring.inverse U ∈ Matrix.specialUnitaryGroup n ℂ := by
  have h1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU.1
  have h2 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU.1
  refine ⟨⟨⟨U, star U, h2, h1⟩, rfl⟩, ?_⟩
  have h3 : Ring.inverse U = star U :=
    Ring.inverse_unit (⟨U, star U, h2, h1⟩ : (Matrix n n ℂ)ˣ)
  rw [h3]
  exact (star (⟨U, hU⟩ : Matrix.specialUnitaryGroup n ℂ)).2

/-- The `su(2)`-part of a matrix as a real linear map. -/
def vecPartLinear : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun := vecPart
  map_add' X Y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vecPart, su2Mat, Complex.ext_iff] <;> ring
  map_smul' r X := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vecPart, su2Mat, Complex.ext_iff]

/-- The `su(2)`-part of a matrix as a continuous real linear map. -/
def vecPartCLM : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap vecPartLinear

end Gauge
