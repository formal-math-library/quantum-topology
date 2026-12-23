import Canon.Lemmas.LanglandsSatake.Fibre.FamilyFrame
import Canon.Lemmas.LanglandsSatake.Fibre.Translation
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Frames near frames

Let `h`, `f` be monic, `M` rows with `M D = 1` and `B` a matrix of polynomials over a ring, such
as the frame of a lattice in the coordinates of a chart, where `M` spans the lattice only at some
points.  Projecting to the span of `M` gives rows `[1 X; 0 Y]` that, whatever `B` is, take the
multiples of `f` in the window of `f` into the window of the span of `M` included in that of
`h f`, and that are the rows of the frame where `M` spans its lattice.

## Main definitions

* `LanglandsSatake.latticeRows`: the span of `M` in the window of `h f`.
* `LanglandsSatake.sliceRows`, `LanglandsSatake.sliceUpper`: `X` and `Y`.
* `LanglandsSatake.sliceChange`: the coordinates of `X` at the multiples of `f` and of `Y`.

## Main results

* `LanglandsSatake.sliceSection_mul`: they lie in the included span.
* `LanglandsSatake.sliceRows_eq_of_range`, `LanglandsSatake.sliceUpper_eq_of_range`: at frames.
* `LanglandsSatake.map_sliceRows`: change of rings.
-/

noncomputable section

open Polynomial Matrix

namespace LanglandsSatake

variable {R : Type*} [CommRing R] {n N a d : ℕ} {h f : R[X]}

/-- The multiples by `f` of the span of `M` and the top slots in the window of `h f`. -/
def latticeRows (h f : R[X]) (N a : ℕ) (M : Matrix (Fin d) (Fin n × Fin (2 * N)) R) :
    Matrix (Fin d ⊕ Fin n × Fin a) (Fin n × Fin (2 * (N + a))) R :=
  Matrix.fromBlocks M 0 0 1 * windowInclusion n N a h f

/-- The coordinates, in the rows of `latticeRows`, of the projection of `f w`. -/
def latticeCoordinates (f : R[X]) (hh : h.Monic) (N a : ℕ)
    (D : Matrix (Fin n × Fin (2 * N)) (Fin d) R) :
    (Fin n → R[X]) →ₗ[R] (Fin d ⊕ Fin n × Fin a → R) :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ R R).symm.toLinearMap ∘ₗ
    LinearMap.prod (D.vecMulLinear ∘ₗ windowRemainder (h ^ 2) n (2 * N))
      (windowRemainder f n a ∘ₗ LinearMap.pi fun b => divMonicLinear (hh.pow 2) ∘ₗ LinearMap.proj b)

/-- The values of the coordinates. -/
theorem latticeCoordinates_apply (hh : h.Monic) (D : Matrix (Fin n × Fin (2 * N)) (Fin d) R)
    (w : Fin n → R[X]) :
    latticeCoordinates f hh N a D w = Sum.elim (windowRemainder (h ^ 2) n (2 * N) w ᵥ* D)
      (windowRemainder f n a fun b => w b /ₘ h ^ 2) :=
  funext fun i => by rcases i with i | i <;> rfl

/-- A combination of the rows. -/
theorem vecMul_latticeRows (M : Matrix (Fin d) (Fin n × Fin (2 * N)) R) (c : Fin d → R)
    (z : Fin n × Fin a → R) :
    Sum.elim c z ᵥ* latticeRows h f N a M = windowRemainder ((h * f) ^ 2) n (2 * (N + a))
      (f • windowLift n (2 * N) (c ᵥ* M) + (h ^ 2 * f) • windowLift n a z) := by
  simp [latticeRows, ← Matrix.vecMul_vecMul, Matrix.vecMul_fromBlocks, vecMul_windowInclusion]

/-- Rows with a left inverse of their span include in the larger window with a right inverse. -/
theorem exists_rightInverse_latticeRows (hh : h.Monic) (hN : h.natDegree = N) (hf : f.Monic)
    (ha : f.natDegree = a) {M : Matrix (Fin d) (Fin n × Fin (2 * N)) R}
    {D : Matrix (Fin n × Fin (2 * N)) (Fin d) R} (hD : M * D = 1) :
    ∃ E, latticeRows h f N a M * E =
      (1 : Matrix (Fin d ⊕ Fin n × Fin a) (Fin d ⊕ Fin n × Fin a) R) := by
  obtain ⟨I, hI⟩ := exists_rightInverse_windowInclusion (n := n) hh hN hf ha
  refine ⟨I * Matrix.fromBlocks D 0 0 1, ?_⟩
  rw [latticeRows, Matrix.mul_assoc, ← Matrix.mul_assoc _ I, hI, Matrix.one_mul,
    Matrix.fromBlocks_multiply]
  simp [hD]

/-- A vector whose class is fixed by the projection keeps its multiple. -/
theorem latticeCoordinates_vecMul_latticeRows (hh : h.Monic) (hN : h.natDegree = N)
    (hf : f.Monic) (ha : f.natDegree = a) {M : Matrix (Fin d) (Fin n × Fin (2 * N)) R}
    {D : Matrix (Fin n × Fin (2 * N)) (Fin d) R} {w : Fin n → R[X]}
    (hw : windowRemainder (h ^ 2) n (2 * N) w ᵥ* D ᵥ* M = windowRemainder (h ^ 2) n (2 * N) w) :
    latticeCoordinates f hh N a D w ᵥ* latticeRows h f N a M =
      windowRemainder ((h * f) ^ 2) n (2 * (N + a)) (f • w) := by
  nontriviality R
  have hG : ((h * f) ^ 2).Monic := (hh.mul hf).pow 2
  have hGd : ((h * f) ^ 2).natDegree = 2 * (N + a) := by
    rw [(hh.mul hf).natDegree_pow, hh.natDegree_mul hf, hN, ha]
  rw [latticeCoordinates_apply, vecMul_latticeRows, hw,
    windowLift_windowRemainder (hh.pow 2) (by rw [hh.natDegree_pow, hN]),
    windowLift_windowRemainder hf ha]
  refine windowRemainder_congr hG hGd fun b => ⟨-((w b /ₘ h ^ 2) /ₘ f), ?_⟩
  have h1 := modByMonic_add_div (w b) (h ^ 2)
  have h2 := modByMonic_add_div (w b /ₘ h ^ 2) f
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination f * h1 + h ^ 2 * f * h2

/-- The image rows: `B` at the remainders modulo `f`, the projection of the rest. -/
def sliceRows (hh : h.Monic) (hf : f.Monic) (N a : ℕ) (B : Matrix (Fin n) (Fin n) R[X])
    (M : Matrix (Fin d) (Fin n × Fin (2 * N)) R) (D : Matrix (Fin n × Fin (2 * N)) (Fin d) R) :
    Matrix (Fin n × Fin (2 * a)) (Fin n × Fin (2 * (N + a))) R :=
  LinearMap.toMatrixRight' (windowRemainder ((h * f) ^ 2) n (2 * (N + a)) ∘ₗ polyMulVec B ∘ₗ
      windowLift n a ∘ₗ windowRemainder f n a ∘ₗ windowLift n (2 * a) +
    (latticeRows h f N a M).vecMulLinear ∘ₗ latticeCoordinates f hh N a D ∘ₗ polyMulVec B ∘ₗ
      (LinearMap.pi fun b => divMonicLinear hf ∘ₗ LinearMap.proj b) ∘ₗ windowLift n (2 * a))

/-- A combination of the image rows. -/
theorem vecMul_sliceRows (hh : h.Monic) (hf : f.Monic) (B : Matrix (Fin n) (Fin n) R[X])
    (M : Matrix (Fin d) (Fin n × Fin (2 * N)) R) (D : Matrix (Fin n × Fin (2 * N)) (Fin d) R)
    (x : Fin n × Fin (2 * a) → R) :
    x ᵥ* sliceRows hh hf N a B M D = windowRemainder ((h * f) ^ 2) n (2 * (N + a))
        (B *ᵥ windowLift n a (windowRemainder f n a (windowLift n (2 * a) x))) +
      latticeCoordinates f hh N a D (B *ᵥ fun b => windowLift n (2 * a) x b /ₘ f) ᵥ*
        latticeRows h f N a M := by
  rw [sliceRows, ← Matrix.toLinearMapRight'_apply]
  simp only [Matrix.toLinearMapRight', LinearEquiv.symm_apply_apply]
  rfl

/-- The coordinates of the rows of the image of zero: the span of `M` times `f`. -/
def upperCoordinates (hh : h.Monic) (f : R[X]) (N a : ℕ)
    (M : Matrix (Fin d) (Fin n × Fin (2 * N)) R) (D : Matrix (Fin n × Fin (2 * N)) (Fin d) R) :
    (Fin d → R) →ₗ[R] (Fin d ⊕ Fin n × Fin a → R) :=
  latticeCoordinates f hh N a D ∘ₗ (f • (1 : (Fin n → R[X]) →ₗ[R] _)) ∘ₗ windowLift n (2 * N) ∘ₗ
    M.vecMulLinear

/-- The rows of the image of zero. -/
def sliceUpper (hh : h.Monic) (f : R[X]) (N a : ℕ) (M : Matrix (Fin d) (Fin n × Fin (2 * N)) R)
    (D : Matrix (Fin n × Fin (2 * N)) (Fin d) R) :
    Matrix (Fin d) (Fin n × Fin (2 * (N + a))) R :=
  LinearMap.toMatrixRight' ((latticeRows h f N a M).vecMulLinear ∘ₗ upperCoordinates hh f N a M D)

/-- A combination of the rows of the image of zero. -/
theorem vecMul_sliceUpper (hh : h.Monic) (M : Matrix (Fin d) (Fin n × Fin (2 * N)) R)
    (D : Matrix (Fin n × Fin (2 * N)) (Fin d) R) (c : Fin d → R) :
    c ᵥ* sliceUpper hh f N a M D =
      latticeCoordinates f hh N a D (f • windowLift n (2 * N) (c ᵥ* M)) ᵥ*
        latticeRows h f N a M := by
  rw [sliceUpper, ← Matrix.toLinearMapRight'_apply]
  simp only [Matrix.toLinearMapRight', LinearEquiv.symm_apply_apply]
  rfl

/-- The multiples of `f` in the window of `f`. -/
def sliceSection (f : R[X]) (n a : ℕ) : Matrix (Fin n × Fin a) (Fin n × Fin (2 * a)) R :=
  windowMatrix (f ^ 2) a (2 * a) (f • 1)

/-- The lift of a multiple of `f` is the multiple. -/
theorem windowLift_vecMul_sliceSection (hf : f.Monic) (ha : f.natDegree = a)
    (y : Fin n × Fin a → R) :
    windowLift n (2 * a) (y ᵥ* sliceSection f n a) = f • windowLift n a y := by
  nontriviality R
  rw [sliceSection, vecMul_windowMatrix, Matrix.smul_mulVec, Matrix.one_mulVec,
    windowLift_windowRemainder (hf.pow 2) (by rw [hf.natDegree_pow, ha])]
  funext b
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [modByMonic_eq_self_iff (hf.pow 2), degree_eq_natDegree (hf.pow 2).ne_zero,
    hf.natDegree_pow, ha]
  calc (f * windowLift n a y b).degree
      ≤ f.degree + (windowLift n a y b).degree := degree_mul_le _ _
    _ < (a : WithBot ℕ) + (a : WithBot ℕ) := by
        rw [degree_eq_natDegree hf.ne_zero, ha]
        exact WithBot.add_lt_add_left (WithBot.natCast_ne_bot a) (degree_windowLift_lt y b)
    _ = ((2 * a : ℕ) : WithBot ℕ) := by rw [← Nat.cast_add, two_mul]

/-- The multiples of `f` in the window of `f` are independent over any ring. -/
theorem exists_rightInverse_sliceSection (hf : f.Monic) (ha : f.natDegree = a) :
    ∃ O, sliceSection f n a * O = (1 : Matrix (Fin n × Fin a) (Fin n × Fin a) R) := by
  classical
  refine exists_mul_eq_one_of_leftInverse _ (windowRemainder f n a ∘ₗ
    (LinearMap.pi fun b => divMonicLinear hf ∘ₗ LinearMap.proj b) ∘ₗ windowLift n (2 * a))
    fun y => ?_
  refine Eq.trans ?_ (windowRemainder_windowLift hf ha y)
  refine congrArg (windowRemainder f n a) (funext fun b => ?_)
  change windowLift n (2 * a) (y ᵥ* sliceSection f n a) b /ₘ f = _
  rw [windowLift_vecMul_sliceSection hf ha, Pi.smul_apply, smul_eq_mul,
    mul_divByMonic_cancel_left _ hf]

/-- The coordinates of the image of the multiples of `f` and of the image of zero. -/
def sliceChange (hh : h.Monic) (f : R[X]) (N a : ℕ) (B : Matrix (Fin n) (Fin n) R[X])
    (M : Matrix (Fin d) (Fin n × Fin (2 * N)) R) (D : Matrix (Fin n × Fin (2 * N)) (Fin d) R) :
    Matrix (Fin n × Fin a ⊕ Fin d) (Fin d ⊕ Fin n × Fin a) R :=
  Matrix.fromRows
    (LinearMap.toMatrixRight' (latticeCoordinates f hh N a D ∘ₗ polyMulVec B ∘ₗ windowLift n a))
    (LinearMap.toMatrixRight' (upperCoordinates hh f N a M D))

/-- **The multiples of `f` and zero go into the included span**, whatever `B` is. -/
theorem sliceSection_mul (hh : h.Monic) (hf : f.Monic) (ha : f.natDegree = a)
    (B : Matrix (Fin n) (Fin n) R[X]) (M : Matrix (Fin d) (Fin n × Fin (2 * N)) R)
    (D : Matrix (Fin n × Fin (2 * N)) (Fin d) R) :
    Matrix.fromRows (sliceSection f n a * sliceRows hh hf N a B M D) (sliceUpper hh f N a M D) =
      sliceChange hh f N a B M D * latticeRows h f N a M := by
  refine Matrix.ext_iff_vecMul.2 fun x => ?_
  obtain ⟨y, c, rfl⟩ : ∃ y c, x = Sum.elim y c := ⟨_, _, (Sum.elim_comp_inl_inr x).symm⟩
  rw [Matrix.sumElim_vecMul_fromRows, sliceChange, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
    Matrix.sumElim_vecMul_fromRows, vecMul_sliceRows, vecMul_sliceUpper,
    windowLift_vecMul_sliceSection hf ha, Matrix.add_vecMul]
  have h0 : windowRemainder f n a (f • windowLift n a y) = 0 :=
    (windowRemainder_eq_zero_iff hf ha _).2 fun b => ⟨windowLift n a y b, rfl⟩
  simp only [← Matrix.toLinearMapRight'_apply, Matrix.toLinearMapRight',
    LinearEquiv.symm_apply_apply]
  simp only [h0, map_zero, Matrix.mulVec_zero, zero_add, LinearMap.comp_apply, polyMulVec_apply,
    Pi.smul_apply, smul_eq_mul, mul_divByMonic_cancel_left _ hf]
  rfl

section Frame

variable (hh : h.Monic) (hN : h.natDegree = N) (hf : f.Monic) (ha : f.natDegree = a)
  {B : Matrix (Fin n) (Fin n) R[X]} {M : Matrix (Fin d) (Fin n × Fin (2 * N)) R}
  {D : Matrix (Fin n × Fin (2 * N)) (Fin d) R} (hD : M * D = 1)
  (hM : LinearMap.range M.vecMulLinear = frameWindow (h ^ 2) (2 * N) B)

include hD hM in
/-- The projection fixes the classes of the lattice. -/
theorem vecMul_projection_of_range (v : Fin n → R[X]) :
    windowRemainder (h ^ 2) n (2 * N) (B *ᵥ v) ᵥ* D ᵥ* M =
      windowRemainder (h ^ 2) n (2 * N) (B *ᵥ v) := by
  obtain ⟨c, hc⟩ := hM.ge ⟨v, rfl⟩
  rw [LinearMap.comp_apply, polyMulVec_apply, Matrix.vecMulLinear_apply] at hc
  rw [← hc, Matrix.vecMul_vecMul _ M D, hD, Matrix.vecMul_one]

include hN ha hD hM in
/-- **At a frame the image is multiplication by it.** -/
theorem sliceRows_eq_of_range :
    sliceRows hh hf N a B M D = windowMatrix ((h * f) ^ 2) (2 * a) (2 * (N + a)) B := by
  refine Matrix.ext_iff_vecMul.2 fun x => ?_
  rw [vecMul_sliceRows, vecMul_windowMatrix, latticeCoordinates_vecMul_latticeRows hh hN hf ha
    (vecMul_projection_of_range hD hM _), ← map_add, ← Matrix.mulVec_smul, ← Matrix.mulVec_add,
    windowLift_windowRemainder hf ha]
  refine congrArg (fun v => windowRemainder _ n _ (B *ᵥ v)) (funext fun b => ?_)
  simp [modByMonic_add_div]

include hN hf ha hD hM in
/-- **At a frame the image of zero is that of the frame.** -/
theorem sliceUpper_eq_of_range :
    sliceUpper hh f N a M D =
      frameRowsBottom (f ^ 2) (h ^ 2) (2 * N) (2 * (N + a)) M := by
  nontriviality R
  have hKd : (h ^ 2).natDegree = 2 * N := by rw [hh.natDegree_pow, hN]
  refine Matrix.ext_iff_vecMul.2 fun c => ?_
  rw [vecMul_sliceUpper, vecMul_frameRowsBottom, ← mul_pow]
  obtain ⟨lam, hlam⟩ := hM.le ⟨c, rfl⟩
  rw [LinearMap.comp_apply, polyMulVec_apply, Matrix.vecMulLinear_apply] at hlam
  have hw : windowRemainder (h ^ 2) n (2 * N) (f • windowLift n (2 * N) (c ᵥ* M)) =
      windowRemainder (h ^ 2) n (2 * N) (B *ᵥ (f • lam)) := by
    refine windowRemainder_congr (hh.pow 2) hKd fun b => ?_
    rw [← hlam, windowLift_windowRemainder (hh.pow 2) hKd, Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, modByMonic_eq_sub_mul_div, sub_sub_cancel_left,
      mul_neg, dvd_neg]
    exact (dvd_mul_right _ _).mul_left _
  rw [latticeCoordinates_vecMul_latticeRows hh hN hf ha
    (by rw [hw, vecMul_projection_of_range hD hM]), smul_smul, ← pow_two]

include hN hf ha hD hM in
/-- At a frame the coordinates are invertible. -/
theorem isUnit_det_sliceChange_of_range {B' : Matrix (Fin n) (Fin n) R[X]}
    (hB : B' * B = h ^ 2 • 1) :
    IsUnit ((sliceChange hh f N a B M D).submatrix id Sum.swap).det := by
  nontriviality R
  have hFd : (f ^ 2).natDegree = 2 * a := by rw [hf.natDegree_pow, ha]
  have hKd : (h ^ 2).natDegree = 2 * N := by rw [hh.natDegree_pow, hN]
  obtain ⟨D', hD'⟩ := exists_frame_rightInverse (hf.pow 2) hFd (hh.pow 2) hKd
    (p := 2 * (N + a))
    (by rw [(hh.pow 2).natDegree_mul (hf.pow 2), hKd, hFd, Nat.mul_add]) hB hM hD
  obtain ⟨O, hO⟩ := exists_rightInverse_sliceSection (n := n) hf ha
  have hE : Matrix.fromRows (sliceSection f n a * sliceRows hh hf N a B M D)
      (sliceUpper hh f N a M D) * (D' * Matrix.fromBlocks O 0 0 (1 : Matrix (Fin d) (Fin d) R)) = 1 := by
    have e : Matrix.fromRows (sliceSection f n a * sliceRows hh hf N a B M D)
        (sliceUpper hh f N a M D) = Matrix.fromBlocks (sliceSection f n a) 0 0 1 *
          Matrix.fromRows (frameRowsTop (f ^ 2) (h ^ 2) (2 * a) (2 * (N + a)) B)
            (frameRowsBottom (f ^ 2) (h ^ 2) (2 * N) (2 * (N + a)) M) := by
      rw [Matrix.fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.zero_mul, Matrix.one_mul,
        add_zero, zero_add, sliceRows_eq_of_range hh hN hf ha hD hM,
        sliceUpper_eq_of_range hh hN hf ha hD hM, frameRowsTop, mul_pow]
    rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc _ D', hD', Matrix.one_mul,
      Matrix.fromBlocks_multiply]
    simp [hO]
  rw [sliceSection_mul hh hf ha, Matrix.mul_assoc] at hE
  refine Matrix.isUnit_det_of_right_inverse (B := (latticeRows h f N a M *
    (D' * Matrix.fromBlocks O 0 0 (1 : Matrix (Fin d) (Fin d) R))).submatrix Sum.swap id) ?_
  exact (Matrix.submatrix_mul_equiv _ _ id (Equiv.sumComm (Fin n × Fin a) (Fin d)) id).trans
    (by rw [hE, Matrix.submatrix_id_id])

end Frame

section Map

variable {S : Type*} [CommRing S] (φ : R →+* S)

/-- Representatives commute with a change of rings. -/
theorem windowLift_map {m : ℕ} (x : Fin n × Fin m → R) :
    windowLift n m (φ ∘ x) = fun b => (windowLift n m x b).map φ :=
  funext fun b => by simp [windowLift_apply, Polynomial.map_sum, Polynomial.map_monomial]

/-- The span in the larger window commutes with a change of rings. -/
theorem map_latticeRows (hh : h.Monic) (hf : f.Monic)
    (M : Matrix (Fin d) (Fin n × Fin (2 * N)) R) :
    (latticeRows h f N a M).map φ = latticeRows (h.map φ) (f.map φ) N a (M.map φ) := by
  rw [latticeRows, latticeRows, Matrix.map_mul, Matrix.fromBlocks_map,
    Matrix.map_zero _ (map_zero φ), Matrix.map_zero _ (map_zero φ),
    Matrix.map_one _ (map_zero φ) (map_one φ)]
  congr 1
  refine Matrix.ext fun r q => ?_
  have hG : ((h * f) ^ 2).Monic := (hh.mul hf).pow 2
  simp only [Matrix.map_apply, windowInclusion, Matrix.of_apply]
  rw [← windowRemainder_map φ hG, Polynomial.map_pow, Polynomial.map_mul]
  refine congrArg (windowRemainder _ n _ · q) (funext fun b => ?_)
  rcases r with p | p <;> rcases eq_or_ne b p.1 with rfl | hb <;>
    simp_all [Pi.single_eq_of_ne]

/-- The coordinates commute with a change of rings. -/
theorem map_latticeCoordinates (hh : h.Monic) (hf : f.Monic)
    (D : Matrix (Fin n × Fin (2 * N)) (Fin d) R) (w : Fin n → R[X]) :
    φ ∘ latticeCoordinates f hh N a D w =
      latticeCoordinates (f.map φ) (hh.map φ) N a (D.map φ) fun b => (w b).map φ := by
  rw [latticeCoordinates_apply, latticeCoordinates_apply]
  funext i
  rcases i with i | i
  · simp only [Function.comp_apply, Sum.elim_inl]
    rw [RingHom.map_vecMul]
    congr 1
    funext p
    rw [Function.comp_apply, ← windowRemainder_map φ (hh.pow 2), Polynomial.map_pow]
  · simp only [Function.comp_apply, Sum.elim_inr]
    rw [← windowRemainder_map φ hf]
    refine congrArg (windowRemainder _ n _ · i) (funext fun b => ?_)
    rw [map_divByMonic φ (hh.pow 2), Polynomial.map_pow]

/-- The image commutes with a change of rings. -/
theorem map_sliceRows (hh : h.Monic) (hf : f.Monic) (B : Matrix (Fin n) (Fin n) R[X])
    (M : Matrix (Fin d) (Fin n × Fin (2 * N)) R) (D : Matrix (Fin n × Fin (2 * N)) (Fin d) R) :
    (sliceRows hh hf N a B M D).map φ =
      sliceRows (hh.map φ) (hf.map φ) N a (B.map (Polynomial.map φ)) (M.map φ) (D.map φ) := by
  refine Matrix.ext fun p q => ?_
  have hB : ∀ v : Fin n → R[X], (fun b => ((B *ᵥ v) b).map φ) =
      B.map (Polynomial.map φ) *ᵥ fun b => (v b).map φ := fun v => funext fun b => by
    simp [Matrix.mulVec, dotProduct, Polynomial.map_sum]
  have hs : φ ∘ (Pi.single p 1 : Fin n × Fin (2 * a) → R) = Pi.single p 1 :=
    funext fun r => by simp [Pi.single_apply, apply_ite φ]
  have h1 := congrFun (vecMul_sliceRows hh hf B M D (Pi.single p 1)) q
  have h2 := congrFun (vecMul_sliceRows (hh.map φ) (hf.map φ) (B.map (Polynomial.map φ))
    (M.map φ) (D.map φ) (Pi.single p 1)) q
  rw [Matrix.single_one_vecMul] at h1 h2
  rw [Matrix.map_apply, show sliceRows hh hf N a B M D p q = _ from h1,
    show sliceRows (hh.map φ) (hf.map φ) N a _ _ _ p q = _ from h2, ← hs, windowLift_map]
  simp only [Pi.add_apply, map_add, ← Polynomial.map_mul, ← Polynomial.map_pow,
    ← windowRemainder_map φ ((hh.mul hf).pow 2), RingHom.map_vecMul, hB,
    map_latticeCoordinates φ hh hf, map_latticeRows φ hh hf, ← map_divByMonic φ hf]
  rw [← windowLift_map]
  refine congrArg (fun v => windowRemainder _ n _ (B.map (Polynomial.map φ) *ᵥ windowLift n a v) q +
    _) (funext fun i => ?_)
  exact (windowRemainder_map φ hf _ i).symm

/-- The image of zero commutes with a change of rings. -/
theorem map_sliceUpper (hh : h.Monic) (hf : f.Monic)
    (M : Matrix (Fin d) (Fin n × Fin (2 * N)) R) (D : Matrix (Fin n × Fin (2 * N)) (Fin d) R) :
    (sliceUpper hh f N a M D).map φ =
      sliceUpper (hh.map φ) (f.map φ) N a (M.map φ) (D.map φ) := by
  refine Matrix.ext fun p q => ?_
  have h1 := congrFun (vecMul_sliceUpper (f := f) (a := a) hh M D (Pi.single p 1)) q
  have h2 := congrFun (vecMul_sliceUpper (f := f.map φ) (a := a) (hh.map φ) (M.map φ) (D.map φ)
    (Pi.single p 1)) q
  simp only [Matrix.single_one_vecMul] at h1 h2
  rw [Matrix.map_apply, show sliceUpper hh f N a M D p q = _ from h1,
    show sliceUpper (hh.map φ) (f.map φ) N a _ _ p q = _ from h2, RingHom.map_vecMul,
    map_latticeCoordinates φ hh hf, map_latticeRows φ hh hf,
    show (M.map φ).row p = φ ∘ M.row p from rfl, windowLift_map]
  refine congrArg (fun v => (latticeCoordinates (f.map φ) (hh.map φ) N a (D.map φ) v ᵥ*
    latticeRows (h.map φ) (f.map φ) N a (M.map φ)) q) (funext fun b => ?_)
  simp

end Map

end LanglandsSatake

end
