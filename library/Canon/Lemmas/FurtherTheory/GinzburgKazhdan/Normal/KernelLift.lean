import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

/-!
# Kernels of families of matrices

Let `M` be a matrix over a domain `O` that is an algebra over a field `k`.  At a `k`-point of `O`
where the rank of `M` is not smaller than the generic one, every vector of the kernel extends to a
vector over `O` in the kernel.  The points where the rank drops are the zeros of a non-zero
element.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_mulVec_eq_zero`: the extension.
* `FurtherTheory.GinzburgKazhdan.exists_forall_rank_le`: the rank at general points.
-/

open Matrix

namespace FurtherTheory.GinzburgKazhdan

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Over a field a matrix has a unit matrix of the size of its rank as a product. -/
theorem exists_mul_mul_eq_one {F : Type*} [Field F] (A : Matrix m n F) :
    ∃ (P : Matrix (Fin A.rank) m F) (R : Matrix n (Fin A.rank) F), P * A * R = 1 := by
  classical
  let f := A.mulVecLin
  let b : Module.Basis (Fin A.rank) F (LinearMap.range f) := Module.finBasis F (LinearMap.range f)
  choose r hr using fun j ↦ (b j).2
  choose p hp using fun i ↦ (b.coord i).exists_extend
  refine ⟨Matrix.of fun i l ↦ p i (Pi.single l 1), Matrix.of fun l j ↦ r j l, ?_⟩
  ext i j
  have h1 : ∀ w, p i w = ∑ l, p i (Pi.single l 1) * w l := fun w ↦ by
    conv_lhs => rw [pi_eq_sum_univ' w, map_sum]
    simp [mul_comm]
  have h2 : p i (b j) = (1 : Matrix (Fin A.rank) (Fin A.rank) F) i j := by
    rw [show p i (b j) = (p i ∘ₗ (LinearMap.range f).subtype) (b j) from rfl, hp, b.coord_apply,
      b.repr_self, Finsupp.single_apply, Matrix.one_apply]
    simp [eq_comm]
  rw [← h2, ← hr j, h1, Matrix.mul_assoc, Matrix.mul_apply]
  rfl

section Vector

variable {q : Type*} [Fintype q] [DecidableEq q] {A B : Type*} [CommRing A] [CommRing B]

/-- The product of a vector with the determinant of `P M R`, corrected by a combination of the
columns of `R` that depends only on its image under `M`. -/
def correctedVector (P : Matrix q m A) (M : Matrix m n A) (R : Matrix n q A) (v : n → A) : n → A :=
  (P * M * R).det • v - R *ᵥ ((P * M * R).adjugate *ᵥ (P *ᵥ (M *ᵥ v)))

omit [Fintype m] in
/-- Ring maps commute with products of matrices and vectors. -/
theorem comp_mulVec (f : A →+* B) (M : Matrix m n A) (v : n → A) :
    f ∘ (M *ᵥ v) = M.map f *ᵥ (f ∘ v) :=
  funext fun i ↦ f.map_mulVec M v i

/-- Ring maps commute with the correction. -/
theorem comp_correctedVector (f : A →+* B) (P : Matrix q m A) (M : Matrix m n A)
    (R : Matrix n q A) (v : n → A) :
    f ∘ correctedVector P M R v = correctedVector (P.map f) (M.map f) (R.map f) (f ∘ v) := by
  have h : (P * M * R).map f = P.map f * M.map f * R.map f := by
    rw [Matrix.map_mul, Matrix.map_mul]
  have h1 : f (P * M * R).det = (P.map f * M.map f * R.map f).det := by
    rw [← h, f.map_det, RingHom.mapMatrix_apply]
  have h2 : (P * M * R).adjugate.map f = (P.map f * M.map f * R.map f).adjugate := by
    rw [← h, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, f.map_adjugate]
  ext j
  have h3 : f ((R *ᵥ ((P * M * R).adjugate *ᵥ (P *ᵥ (M *ᵥ v)))) j) = (R.map f *ᵥ
      ((P.map f * M.map f * R.map f).adjugate *ᵥ (P.map f *ᵥ (M.map f *ᵥ (f ∘ v))))) j := by
    rw [← h2, ← comp_mulVec, ← comp_mulVec, ← comp_mulVec, ← comp_mulVec]
    rfl
  simp only [correctedVector, Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    map_sub, map_mul, h1, h3]

/-- Over a field the corrected vector is in the kernel, when the size of an invertible product is
at least the rank. -/
theorem mulVec_correctedVector {F : Type*} [Field F] (P : Matrix q m F) (M : Matrix m n F)
    (R : Matrix n q F) (hdet : (P * M * R).det ≠ 0) (hM : M.rank ≤ Fintype.card q) (v : n → F) :
    M *ᵥ correctedVector P M R v = 0 := by
  have hN : (P * M * R).rank = Fintype.card q :=
    rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 hdet.isUnit)
  have hrange : LinearMap.range (M * R).mulVecLin = LinearMap.range M.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rw [Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · refine hM.trans ?_
      rw [← hN, Matrix.mul_assoc]
      exact rank_mul_le_right P (M * R)
  obtain ⟨z, hz⟩ : M *ᵥ v ∈ LinearMap.range (M * R).mulVecLin := hrange ▸ ⟨v, rfl⟩
  rw [mulVecLin_apply] at hz
  have h : M * (R * ((P * M * R).adjugate * (P * (M * R)))) = (P * M * R).det • (M * R) := by
    rw [← Matrix.mul_assoc P, adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
  simp only [correctedVector, mulVec_sub, mulVec_smul]
  rw [← hz]
  simp only [mulVec_mulVec]
  rw [h, smul_mulVec, sub_self]

end Vector

variable {k O : Type*} [Field k] [CommRing O] [IsDomain O] [Algebra k O]

/-- At a point where the rank of a matrix is not smaller than the generic one, the vectors of the
kernel extend to vectors of functions in the kernel. -/
theorem exists_mulVec_eq_zero (M : Matrix m n O) (x : O →ₐ[k] k)
    (hx : (M.map (algebraMap O (FractionRing O))).rank ≤ (M.map x).rank) {v : n → k}
    (hv : M.map x *ᵥ v = 0) : ∃ y : n → O, M *ᵥ y = 0 ∧ ∀ j, x (y j) = v j := by
  classical
  obtain ⟨P, R, hPR⟩ := exists_mul_mul_eq_one (M.map x)
  let P' := P.map (algebraMap k O)
  let R' := R.map (algebraMap k O)
  have hxP : P'.map x = P := by ext; simp [P']
  have hxR : R'.map x = R := by ext; simp [R']
  have hc : x (P' * M * R').det = 1 := by
    have h := x.toRingHom.map_det (P' * M * R')
    rw [RingHom.mapMatrix_apply] at h
    refine h.trans ?_
    change ((P' * M * R').map x).det = 1
    rw [Matrix.map_mul, Matrix.map_mul, hxP, hxR, hPR, det_one]
  let v' : n → O := fun j ↦ algebraMap k O (v j)
  refine ⟨correctedVector P' M R' v', ?_, fun j ↦ ?_⟩
  · let φ := algebraMap O (FractionRing O)
    have hφ : Function.Injective φ := IsFractionRing.injective O (FractionRing O)
    have h0 : φ ∘ (M *ᵥ correctedVector P' M R' v') = 0 := by
      rw [comp_mulVec, comp_correctedVector]
      refine mulVec_correctedVector _ _ _ ?_ (by simpa using hx) _
      rw [← Matrix.map_mul, ← Matrix.map_mul, ← RingHom.mapMatrix_apply, ← φ.map_det]
      exact (map_ne_zero_iff φ hφ).2 fun h ↦ by simp [h] at hc
    exact funext fun i ↦ hφ (by simpa using congrFun h0 i)
  · have h := congrFun (comp_correctedVector x.toRingHom P' M R' v') j
    have hxv : x.toRingHom ∘ v' = v := by ext; simp [v']
    refine h.trans ?_
    rw [hxv]
    change correctedVector (P'.map x) (M.map x) (R'.map x) v j = v j
    simp [correctedVector, hxP, hxR, hPR, hv]

/-- The rank of a matrix is not smaller than the generic one where some non-zero function does not
vanish. -/
theorem exists_forall_rank_le (M : Matrix m n O) : ∃ q : O, q ≠ 0 ∧ ∀ x : O →ₐ[k] k, x q ≠ 0 →
    (M.map (algebraMap O (FractionRing O))).rank ≤ (M.map x).rank := by
  classical
  set φ := algebraMap O (FractionRing O)
  have hφ : Function.Injective φ := IsFractionRing.injective O (FractionRing O)
  obtain ⟨P, R, hPR⟩ := exists_mul_mul_eq_one (M.map φ)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O)
    fun p : Fin (M.map φ).rank × m ↦ P p.1 p.2
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O)
    fun p : n × Fin (M.map φ).rank ↦ R p.1 p.2
  choose P' hP' using hb
  choose R' hR' using hc
  let P₁ : Matrix (Fin (M.map φ).rank) m O := Matrix.of fun i j ↦ P' (i, j)
  let R₁ : Matrix n (Fin (M.map φ).rank) O := Matrix.of fun i j ↦ R' (i, j)
  have hP : P₁.map φ = φ b • P := by
    ext i j
    simpa [P₁, Algebra.smul_def] using hP' (i, j)
  have hR : R₁.map φ = φ c • R := by
    ext i j
    simpa [R₁, Algebra.smul_def] using hR' (i, j)
  have hPMR : P₁ * M * R₁ = ((b : O) * c) • (1 : Matrix _ _ O) := by
    refine Matrix.map_injective hφ ?_
    beta_reduce
    rw [Matrix.map_mul, Matrix.map_mul, hP, hR]
    simp only [Matrix.smul_mul, Matrix.mul_smul, hPR]
    ext i j
    simp [Matrix.one_apply, apply_ite φ, mul_comm]
  refine ⟨b * c, mul_ne_zero (nonZeroDivisors.ne_zero b.2) (nonZeroDivisors.ne_zero c.2),
    fun x hx ↦ ?_⟩
  have h1 : P₁.map x * M.map x * R₁.map x = x (b * c) • 1 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hPMR]
    ext i j
    simp [Matrix.one_apply, apply_ite x]
  have h2 : (P₁.map x * M.map x * R₁.map x).rank = (M.map φ).rank := by
    rw [h1, rank_of_isUnit, Fintype.card_fin]
    rw [isUnit_iff_isUnit_det, det_smul, det_one, mul_one]
    exact (pow_ne_zero _ hx).isUnit
  rw [← h2, Matrix.mul_assoc]
  exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)

end FurtherTheory.GinzburgKazhdan
