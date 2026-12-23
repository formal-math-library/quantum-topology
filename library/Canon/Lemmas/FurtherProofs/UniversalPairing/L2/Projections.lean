/-
Projections onto kernels of integral matrices over finite quotients.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.Eigenvalues
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.KernelImage
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.Steps

/-!
# Projections are approximable

An integral matrix over a group gives operators in all finite quotients.  The projections onto
their kernels, and onto the images of the kernels under a second operator of this kind, are
approximable, because small eigenvalues are rare.

## Main results

* `Canon.ProfiniteBoundary.exists_norm_starProjection_ker_sub_le`: the limit is uniform;
* `Canon.ProfiniteBoundary.isApprox_starProjection_ker`: kernels;
* `Canon.ProfiniteBoundary.isApprox_starProjection_map`: images of kernels.
-/

open Finset Module
open scoped RealInnerProductSpace

namespace Canon.ProfiniteBoundary

variable {J : Type*} {G : J → Type} [∀ j, Group (G j)] [∀ j, DecidableEq (G j)]
  [∀ j, Fintype (G j)] {Y : Type*} [Group Y] {φ : ∀ j, Y →* G j}
  {ι κ ρ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ] [Fintype ι] [Fintype κ]
  [Fintype ρ]

/-- Operators made of steps are approximable. -/
theorem isApprox_op {D : ∀ j, Matrix (κ × G j) (ι × G j) ℤ} (hD : D ∈ stencils φ) :
    IsApprox φ fun j => op (D j) := by
  induction hD using AddSubgroup.closure_induction with
  | mem D hD =>
    obtain ⟨⟨i, k, y⟩, rfl⟩ := hD
    intro i' ε hε
    refine ⟨if i' = i then Finsupp.single (k, y) 1 else 0, fun j g => ?_⟩
    rw [op_step_single]
    split_ifs <;> simp [spread_single, hε.le]
  | zero => exact fun i ε hε => ⟨0, fun j g => by simp [op_zero, hε.le]⟩
  | add D D' _ _ h h' => simpa only [Pi.add_apply, op_add] using h.add h'
  | neg D _ h => simpa only [Pi.neg_apply, op_neg] using h.neg

omit [DecidableEq κ] in
/-- An operator that commutes with left translations is small on each basis vector if it is small
on the average. -/
theorem norm_apply_single_le {j : J}
    (A : EuclideanSpace ℝ (ι × G j) →ₗ[ℝ] EuclideanSpace ℝ (κ × G j))
    (hA : ∀ h v, A (shift h v) = shift h (A v)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∑ a, ‖A (EuclideanSpace.basisFun (ι × G j) ℝ a)‖ ^ 2 ≤ c ^ 2 * Fintype.card (G j))
    (i : ι) (g : G j) : ‖A (EuclideanSpace.single (i, g) 1)‖ ≤ c := by
  have h1 : ∀ g', ‖A (EuclideanSpace.single (i, g') 1)‖ = ‖A (EuclideanSpace.single (i, g) 1)‖ :=
    fun g' => by
      rw [← (shift (ι := κ) (g' * g⁻¹)).norm_map (A (EuclideanSpace.single (i, g) 1)), ← hA,
        shift_single, inv_mul_cancel_right]
  have h2 : Fintype.card (G j) * ‖A (EuclideanSpace.single (i, g) 1)‖ ^ 2 ≤
      c ^ 2 * Fintype.card (G j) := by
    refine le_trans ?_ h
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ (single_le_sum (f := fun i => ∑ g,
      ‖A (EuclideanSpace.basisFun (ι × G j) ℝ (i, g))‖ ^ 2)
      (fun i _ => sum_nonneg fun g _ => sq_nonneg _) (mem_univ i))
    simp [h1]
  have h3 : (0 : ℝ) < Fintype.card (G j) := by exact_mod_cast Fintype.card_pos
  exact pow_le_pow_iff_left₀ (norm_nonneg _) hc two_ne_zero |>.1
    (le_of_mul_le_mul_right (by linarith) h3)

/-- The adjoint of the operator of an integral matrix. -/
theorem adjoint_op {m n : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (D : Matrix m n ℤ) : (op D).adjoint = op D.transpose := by
  rw [op, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, op]
  congr 1

/-- The operator of a product. -/
theorem op_mul {l m n : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (D : Matrix l m ℤ) (D' : Matrix m n ℤ) : op (D * D') = op D ∘ₗ op D' := by
  have : (D * D').map (Int.cast : ℤ → ℝ) = D.map Int.cast * D'.map Int.cast :=
    Matrix.map_mul (f := Int.castRingHom ℝ)
  rw [op, this, Matrix.toLpLin_mul 2 2 2]
  rfl

/-- The quadratic form of `Dᵀ * D`. -/
theorem inner_op_transpose_mul {m n : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (D : Matrix m n ℤ) (v w : EuclideanSpace ℝ n) :
    ⟪op (D.transpose * D) v, w⟫ = ⟪op D v, op D w⟫ := by
  rw [op_mul, ← adjoint_op, LinearMap.comp_apply, LinearMap.adjoint_inner_left]

/-- Eigenvectors of a symmetric integral matrix between `0` and `K`, whose small eigenvalues are
rare. -/
theorem exists_eigenvectors {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) :
    ∃ q₀ : ℕ, ∀ q ≥ q₀, ∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℤ),
      A.transpose = A → (∀ v, 0 ≤ ⟪op A v, v⟫) → (∀ v, ⟪op A v, v⟫ ≤ K * ‖v‖ ^ 2) →
      ∃ (f : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) (μ : n → ℝ),
        (∀ i, op A (f i) = μ i • f i) ∧ (∀ i, μ i ≤ K) ∧
        ∑ i, (if μ i = 0 then 0 else (1 - μ i / K) ^ q) ≤ ε * Fintype.card n := by
  obtain ⟨q₀, h⟩ := exists_sum_eigenvalues_pow_le hK hε
  refine ⟨q₀, fun q hq n _ _ A hA h0 h1 => ?_⟩
  have hH : (A.map (Int.cast : ℤ → ℝ)).IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    simpa using congrFun₂ hA i j
  have hf : ∀ i, op A (hH.eigenvectorBasis i) = hH.eigenvalues i • hH.eigenvectorBasis i :=
    fun i => by
      rw [op, Matrix.toLpLin_apply, hH.mulVec_eigenvectorBasis]
      rfl
  have hq' : ∀ i, hH.eigenvalues i = ⟪op A (hH.eigenvectorBasis i), hH.eigenvectorBasis i⟫ :=
    fun i => by simp [hf, inner_smul_left]
  have hle : ∀ i, hH.eigenvalues i ≤ K := fun i => by
    rw [hq']
    simpa using h1 (hH.eigenvectorBasis i)
  exact ⟨hH.eigenvectorBasis, hH.eigenvalues, hf, hle,
    h q hq n A hH (fun i => (hq' i).symm ▸ h0 _) hle⟩

omit [∀ j, DecidableEq (G j)] [DecidableEq ι] in
/-- The projection onto an invariant subspace commutes with left translations. -/
theorem starProjection_shift {j : J} (Z : Submodule ℝ (EuclideanSpace ℝ (ι × G j)))
    (hZ : ∀ h, ∀ v ∈ Z, shift h v ∈ Z) (h : G j) (v : EuclideanSpace ℝ (ι × G j)) :
    Z.starProjection (shift h v) = shift h (Z.starProjection v) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hZ h _ (Submodule.starProjection_apply_mem _ _)) fun z hz => ?_
  have : z = shift h (shift h⁻¹ z) := by
    ext p
    simp [shift_apply]
  rw [← map_sub, this, LinearIsometryEquiv.inner_map_map]
  exact Submodule.starProjection_inner_eq_zero _ _ (hZ _ _ hz)

/-- The kernel of a family made of steps is invariant. -/
theorem shift_mem_ker {D : ∀ j, Matrix (κ × G j) (ι × G j) ℤ} (hD : D ∈ stencils φ) {j : J}
    (h : G j) {v : EuclideanSpace ℝ (ι × G j)} (hv : v ∈ LinearMap.ker (op (D j))) :
    shift h v ∈ LinearMap.ker (op (D j)) := by
  rw [LinearMap.mem_ker, op_shift hD, LinearMap.mem_ker.1 hv, map_zero]

omit [∀ j, DecidableEq (G j)] [DecidableEq ι] in
/-- Powers commute with left translations. -/
theorem pow_shift {j : J} {A : End ℝ (EuclideanSpace ℝ (ι × G j))}
    (hA : ∀ h v, A (shift h v) = shift h (A v)) (q : ℕ) (h : G j) (v : EuclideanSpace ℝ (ι × G j)) :
    (A ^ q) (shift h v) = shift h ((A ^ q) v) := by
  induction q with
  | zero => rfl
  | succ q ih => rw [pow_succ', Module.End.mul_apply, ih, hA, Module.End.mul_apply]

/-- The kernel of `Dᵀ * D`. -/
theorem ker_op_transpose_mul {m n : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (D : Matrix m n ℤ) :
    LinearMap.ker (op (D.transpose * D)) = LinearMap.ker (op D) := by
  ext v
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [LinearMap.mem_ker, ← inner_self_eq_zero (𝕜 := ℝ), ← inner_op_transpose_mul,
      LinearMap.mem_ker.1 h, inner_zero_left]
  · rw [LinearMap.mem_ker, op_mul, LinearMap.comp_apply, LinearMap.mem_ker.1 h, map_zero]

/-- `Dᵀ * D` commutes with left translations. -/
theorem op_transpose_mul_shift {D : ∀ j, Matrix (κ × G j) (ι × G j) ℤ} (hD : D ∈ stencils φ) (j : J)
    (h : G j) (v : EuclideanSpace ℝ (ι × G j)) :
    op ((D j).transpose * D j) (shift h v) = shift h (op ((D j).transpose * D j) v) := by
  rw [op_mul, LinearMap.comp_apply, op_shift hD, op_shift (transpose_mem hD), LinearMap.comp_apply]

/-- **Powers of `1 - Dᵀ * D / K` converge to the projection onto the kernel**, uniformly in all
finite quotients. -/
theorem exists_norm_starProjection_ker_sub_le {D : ∀ j, Matrix (κ × G j) (ι × G j) ℤ}
    (hD : D ∈ stencils φ) {K : ℝ} (hK : 1 ≤ K) (hDK : ∀ j v, ‖op (D j) v‖ ^ 2 ≤ K * ‖v‖ ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q₀ : ℕ, ∀ q ≥ q₀, ∀ j i g,
      ‖(LinearMap.ker (op (D j))).starProjection (EuclideanSpace.single (i, g) 1) -
        ((1 - K⁻¹ • op ((D j).transpose * D j)) ^ q) (EuclideanSpace.single (i, g) 1)‖ ≤ ε := by
  obtain ⟨q₀, hq₀⟩ := exists_eigenvectors hK
    (show (0 : ℝ) < ε ^ 2 / (Fintype.card ι + 1) by positivity)
  refine ⟨q₀, fun q hq j i g => ?_⟩
  let A : End ℝ (EuclideanSpace ℝ (ι × G j)) :=
    ((LinearMap.ker (op (D j))).starProjection : EuclideanSpace ℝ (ι × G j) →ₗ[ℝ] _) -
      (1 - K⁻¹ • op ((D j).transpose * D j)) ^ q
  refine norm_apply_single_le A (fun h v => ?_) hε.le ?_ i g
  · simp only [A, LinearMap.sub_apply, map_sub]
    congr 1
    · exact starProjection_shift _ (fun h v hv => shift_mem_ker hD h hv) h v
    · exact pow_shift (fun h v => by simp [op_transpose_mul_shift hD]) q h v
  · obtain ⟨f, μ, hf, -, hμ⟩ := hq₀ (2 * q) (by lia) (ι × G j) ((D j).transpose * D j)
      (by rw [Matrix.transpose_mul, Matrix.transpose_transpose])
      (fun v => by rw [inner_op_transpose_mul]; exact real_inner_self_nonneg) fun v => by
        rw [inner_op_transpose_mul, real_inner_self_eq_norm_sq]
        exact hDK j v
    rw [sum_norm_sq_eq _ f A]
    have hsymm : (op ((D j).transpose * D j)).IsSymmetric := fun v w => by
      rw [inner_op_transpose_mul, real_inner_comm, ← inner_op_transpose_mul, real_inner_comm]
    have := sum_norm_sq_starProjection_ker_sub hsymm f hf K q
    rw [ker_op_transpose_mul] at this
    refine this.le.trans (hμ.trans ?_)
    rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    gcongr
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity)).2 (by gcongr; linarith)

/-- The projection onto the kernels of integral matrices made of steps is approximable. -/
theorem isApprox_starProjection_ker {D : ∀ j, Matrix (κ × G j) (ι × G j) ℤ}
    (hD : D ∈ stencils φ) :
    IsApprox φ fun j => ((LinearMap.ker (op (D j))).starProjection :
      EuclideanSpace ℝ (ι × G j) →ₗ[ℝ] EuclideanSpace ℝ (ι × G j)) := by
  obtain ⟨C, hC, hDC⟩ := exists_norm_op_le hD
  obtain ⟨C', hC', hDC'⟩ := exists_norm_op_le (transpose_mem hD)
  set K : ℝ := C ^ 2 + 1
  have hK : 1 ≤ K := by simp only [K]; nlinarith
  have hT : IsApprox φ fun j => op ((D j).transpose * D j) := by
    simp_rw [op_mul]
    exact (isApprox_op (transpose_mem hD)).comp (isApprox_op hD) hDC'
  refine IsApprox.of_forall_exists fun i ε hε => ?_
  obtain ⟨q, hq⟩ := exists_norm_starProjection_ker_sub_le hD hK (fun j v => by
    calc ‖op (D j) v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by gcongr; exact hDC j v
      _ ≤ K * ‖v‖ ^ 2 := by rw [mul_pow]; gcongr; simp [K]) hε
  refine ⟨fun j => (1 - K⁻¹ • op ((D j).transpose * D j)) ^ q,
    (IsApprox.id.sub (hT.smul K⁻¹)).pow (C := 1 + |K⁻¹| * (C' * C)) (fun j v => ?_) q,
    fun j g => hq q le_rfl j i g⟩
  calc ‖v - K⁻¹ • op ((D j).transpose * D j) v‖
      ≤ ‖v‖ + |K⁻¹| * (C' * C * ‖v‖) := by
        refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
        rw [norm_smul, Real.norm_eq_abs, op_mul, LinearMap.comp_apply, mul_assoc]
        gcongr
        exact (hDC' j _).trans (by gcongr; exact hDC j v)
    _ = _ := by ring

/-- **The projection onto the images of kernels is approximable**, for two families of integral
matrices made of steps. -/
theorem isApprox_starProjection_map {D : ∀ j, Matrix (κ × G j) (ι × G j) ℤ} (hD : D ∈ stencils φ)
    {R : ∀ j, Matrix (ρ × G j) (ι × G j) ℤ} (hR : R ∈ stencils φ) :
    IsApprox φ fun j => (((LinearMap.ker (op (D j))).map (op (R j))).starProjection :
      EuclideanSpace ℝ (ρ × G j) →ₗ[ℝ] EuclideanSpace ℝ (ρ × G j)) := by
  obtain ⟨C, hC, hDC⟩ := exists_norm_op_le hD
  obtain ⟨B, hB, hRB⟩ := exists_norm_op_le hR
  obtain ⟨B', hB', hRB'⟩ := exists_norm_op_le (transpose_mem hR)
  set K : ℝ := C ^ 2 + B ^ 2 + 1
  have hK : 1 ≤ K := by simp only [K]; nlinarith
  let p : ∀ j, End ℝ (EuclideanSpace ℝ (ι × G j)) := fun j =>
    ((LinearMap.ker (op (D j))).starProjection : EuclideanSpace ℝ (ι × G j) →ₗ[ℝ] _)
  let b : ∀ j, End ℝ (EuclideanSpace ℝ (ρ × G j)) := fun j =>
    op (R j) ∘ₗ p j ∘ₗ (op (R j)).adjoint
  have hp : ∀ j v, ‖p j v‖ ≤ 1 * ‖v‖ := fun j v => by
    rw [one_mul]
    exact Submodule.norm_starProjection_apply_le _ _
  have hb : IsApprox φ b := by
    simp only [b, adjoint_op]
    exact (isApprox_op hR).comp ((isApprox_starProjection_ker hD).comp
      (isApprox_op (transpose_mem hR)) hp) hRB
  have hbC : ∀ j v, ‖b j v‖ ≤ B * B' * ‖v‖ := fun j v => by
    simp only [b, adjoint_op, LinearMap.comp_apply, mul_assoc]
    refine (hRB j _).trans (mul_le_mul_of_nonneg_left ((hp j _).trans ?_) hB)
    rw [one_mul]
    exact hRB' j v
  have hbs : ∀ j h v, b j (shift h v) = shift h (b j v) := fun j h v => by
    simp only [b, p, adjoint_op, LinearMap.comp_apply]
    rw [op_shift (transpose_mem hR), ← op_shift hR]
    congr 1
    exact starProjection_shift _ (fun h v hv => shift_mem_ker hD h hv) h _
  refine IsApprox.of_forall_exists fun i ε hε => ?_
  obtain ⟨q, hq⟩ := exists_eigenvectors hK
    (show (0 : ℝ) < ε ^ 2 / (Fintype.card ι + 1) by positivity)
  refine ⟨fun j => 1 - (1 - K⁻¹ • b j) ^ q, IsApprox.id.sub
    ((IsApprox.id.sub (hb.smul K⁻¹)).pow (C := 1 + |K⁻¹| * (B * B')) (fun j v => ?_) q),
    fun j g => ?_⟩
  · calc ‖v - K⁻¹ • b j v‖
        ≤ ‖v‖ + |K⁻¹| * (B * B' * ‖v‖) := by
          refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hbC j v) (abs_nonneg _)
      _ = _ := by ring
  · let A : End ℝ (EuclideanSpace ℝ (ρ × G j)) :=
      (((LinearMap.ker (op (D j))).map (op (R j))).starProjection :
        EuclideanSpace ℝ (ρ × G j) →ₗ[ℝ] _) - (1 - (1 - K⁻¹ • b j) ^ q)
    refine norm_apply_single_le A (fun h v => ?_) hε.le ?_ i g
    · simp only [A, LinearMap.sub_apply, map_sub, Module.End.one_apply]
      congr 1
      · refine starProjection_shift _ (fun h v hv => ?_) h v
        obtain ⟨z, hz, rfl⟩ := hv
        exact ⟨shift h z, shift_mem_ker hD h hz, op_shift hR j h z⟩
      · congr 1
        exact pow_shift (fun h v => by simp [hbs]) q h v
    · have hS : ∀ v, ⟪op ((D j).transpose * D j + (R j).transpose * R j) v, v⟫ =
          ‖op (D j) v‖ ^ 2 + ‖op (R j) v‖ ^ 2 := fun v => by
        rw [op_add, LinearMap.add_apply, inner_add_left, inner_op_transpose_mul,
          inner_op_transpose_mul, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      obtain ⟨f, μ, hf, hμK, hμ⟩ := hq (2 * q) (by lia) (ι × G j)
        ((D j).transpose * D j + (R j).transpose * R j)
        (by simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose])
        (fun v => by rw [hS]; positivity) fun v => by
          rw [hS]
          calc ‖op (D j) v‖ ^ 2 + ‖op (R j) v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 + (B * ‖v‖) ^ 2 := by
                gcongr
                exacts [hDC j v, hRB j v]
            _ ≤ K * ‖v‖ ^ 2 := by simp only [K]; nlinarith [sq_nonneg ‖v‖]
      have := sum_norm_sq_starProjection_map_sub_le f hf (one_pos.trans_le hK) hμK
        (LinearMap.ker (op (D j))) (op (R j)) (fun z hz => ?_) (fun v hv => ?_)
        (EuclideanSpace.basisFun (ρ × G j) ℝ) q
      · refine this.trans (hμ.trans ?_)
        rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
        gcongr
        rw [div_mul_eq_mul_div]
        exact (div_le_iff₀ (by positivity)).2 (by gcongr; linarith)
      · rw [hS, LinearMap.mem_ker.1 hz]
        simp
      · have h := hS v
        rw [hv, inner_zero_left] at h
        have h1 : ‖op (D j) v‖ ^ 2 = 0 := by
          nlinarith [sq_nonneg ‖op (D j) v‖, sq_nonneg ‖op (R j) v‖]
        have h2 : ‖op (R j) v‖ ^ 2 = 0 := by
          nlinarith [sq_nonneg ‖op (D j) v‖, sq_nonneg ‖op (R j) v‖]
        exact ⟨by simpa using h1, by simpa using h2⟩

end Canon.ProfiniteBoundary
