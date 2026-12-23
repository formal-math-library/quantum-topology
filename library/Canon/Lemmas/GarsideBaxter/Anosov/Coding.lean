/-
The coding of a cocompact Fuchsian group by nested intervals.
-/
import Canon.Lemmas.GarsideBaxter.Anosov.Endpoints
import Canon.Lemmas.GarsideBaxter.Anosov.Rotation
import Canon.Lemmas.GarsideBaxter.Anosov.WordLength
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Coding of a cocompact group by nested intervals

Cut the segment from the base frame to its image under an element into equal steps.  Finitely
many intervals with ends and an inner point in `G_∞` serve all frames, each step carries the
closed interval of its end into the open interval of its start, and only finitely many elements
occur as steps.  So every element is a bounded element, times steps at least linear in number in
its word length, times a bounded element.

## Main statements

* `GarsideBaxter.Anosov.exists_coding`: the coding.
-/

open Matrix FockGoncharov Projectivization Topology Pointwise
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace GarsideBaxter.Anosov

variable {Γ : Type*} [Group Γ] {ρ₀ : Γ →* PSL(2, ℝ)} {C : Set SL(2, ℝ)}

/-- In the frame `c` the three vectors have slopes in `(-2, -1/2)`, `(1/2, 2)` and `(3, 4)`. -/
def InWindow (c : SL(2, ℝ)) (v : Fin 3 → Fin 2 → ℝ) : Prop :=
  ∀ i, (((c⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v i) 1 ≠ 0 ∧
    (((c⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v i) 0 /
        (((c⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v i) 1 ∈
      Set.Ioo (![-2, 1 / 2, 3] i) (![-(1 / 2), 2, 4] i)

/-- The frames that see three given vectors in the windows form an open set. -/
theorem isOpen_inWindow (v : Fin 3 → Fin 2 → ℝ) : IsOpen {c | InWindow c v} := by
  simp only [InWindow, Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  have hinv : Continuous fun c : SL(2, ℝ) => c⁻¹ := continuous_inv
  have h : ∀ j, Continuous fun c : SL(2, ℝ) =>
      (((c⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v i) j := fun j =>
    (continuous_apply j).comp ((continuous_subtype_val.comp hinv).matrix_mulVec continuous_const)
  exact ((h 0).continuousOn.div (h 1).continuousOn fun c hc => hc).isOpen_inter_preimage
    (isOpen_ne_fun (h 1) continuous_const) isOpen_Ioo

/-- Finitely many windows of endpoints serve a compact set of frames. -/
theorem exists_windows (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C) :
    ∃ V : Finset (Fin 3 → Fin 2 → ℝ),
      (∀ v ∈ V, ∀ i, ∃ h : v i ≠ 0, mk ℝ (v i) h ∈ geodesicEndpoints ρ₀) ∧
      ∀ c ∈ C, ∃ v ∈ V, InWindow c v := by
  classical
  have hlt : ∀ i : Fin 3, ![(-2 : ℝ), 1 / 2, 3] i < ![-(1 / 2), 2, 4] i := fun i => by
    fin_cases i <;> norm_num
  choose v hv hmem hne hIoo using fun (c : SL(2, ℝ)) i => exists_endpoint_slope hC hcov c (hlt i)
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun c => {c' | InWindow c' (v c)})
    (fun c => isOpen_inWindow (v c)) fun c _ => Set.mem_iUnion.2 ⟨c, fun i => ⟨hne c i, hIoo c i⟩⟩
  refine ⟨s.image v, fun w hw i => ?_, fun c hc => ?_⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hw
    exact ⟨hv c i, hmem c i⟩
  · obtain ⟨c', hc', h⟩ := Set.mem_iUnion₂.1 (hs hc)
    exact ⟨_, Finset.mem_image_of_mem v hc', h⟩

/-- A line is that of its slope in a frame. -/
theorem mk_eq_mk_slope (c : SL(2, ℝ)) {v : Fin 2 → ℝ} (hv : v ≠ 0)
    (h1 : (((c⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) 1 ≠ 0) (s : ℝ) (hs : s ≠ 0) :
    mk ℝ v hv = mk ℝ ((c : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        ![s * ((((c⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) 0 /
          (((c⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) 1), s])
      (mulVec_ne_zero c fun h => hs (congrFun h 1)) := by
  refine mk_eq_of_eq_smul _ _ ((((c⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) 1 / s) ?_
  conv_lhs => rw [← Matrix.one_mulVec v, ← Matrix.SpecialLinearGroup.coe_one, ← mul_inv_cancel c,
    Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
  rw [← Matrix.mulVec_smul]
  congr 1
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    field_simp
  · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp

/-- **A step maps the closed interval of its end into the open interval of its start.** -/
theorem isInPositiveOrder_step {c c' M : SL(2, ℝ)} (hM : M * c' = c * stretch)
    {v v' : Fin 3 → Fin 2 → ℝ} (hv : InWindow c v) (hv' : InWindow c' v') (h : ∀ i, v i ≠ 0)
    (h' : ∀ i, v' i ≠ 0) :
    IsInPositiveOrder ![mk ℝ (v 0) (h 0), mk ℝ (v 1) (h 1), mk ℝ (v 2) (h 2),
      M • mk ℝ (v' 1) (h' 1), M • mk ℝ (v' 2) (h' 2), M • mk ℝ (v' 0) (h' 0)] := by
  have hcoord : ∀ u : Fin 2 → ℝ,
      ((c⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ((M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u) =
        ![4 * (((c'⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u) 0,
          1 / 4 * (((c'⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u) 1] := fun u => by
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul,
      show c⁻¹ * M = stretch * c'⁻¹ by
        rw [eq_mul_inv_iff_mul_eq, mul_assoc, hM, inv_mul_cancel_left],
      Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
    ext i
    fin_cases i <;> simp [stretch, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  set x : Fin 3 → ℝ := fun i => (((c⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v i) 0 /
    (((c⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v i) 1 with hx
  set y : Fin 3 → ℝ := fun i =>
    16 * ((((c'⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v' i) 0 /
      (((c'⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v' i) 1) with hy
  have hy1 : ∀ i, (((c⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
      ((M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v' i)) 1 ≠ 0 ∧
      (((c⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        ((M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v' i)) 0 /
        (((c⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
          ((M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v' i)) 1 = y i := fun i => by
    have hne := (hv' i).1
    simp only [hcoord, hy, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨mul_ne_zero (by norm_num) hne, by field_simp; ring⟩
  have key : ∀ i (r : ℝ) (hr : r ≠ 0), M • mk ℝ (v' i) (h' i) =
      mk ℝ ((c : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![r * y i, r])
        (mulVec_ne_zero c fun e => hr (congrFun e 1)) := fun i r hr => by
    rw [smul_mk_eq, mk_eq_mk_slope c (mulVec_ne_zero M (h' i)) (hy1 i).1 r hr]
    congr 4
    exact (hy1 i).2
  refine (isInPositiveOrder_iff _).2 ⟨fun i => (c : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
    ![![x 0, 1], ![x 1, 1], ![x 2, 1], ![y 1, 1], ![y 2, 1], ![-1 * y 0, -1]] i, fun i => ?_,
    fun i j hij => ?_⟩
  · refine ⟨mulVec_ne_zero c (by fin_cases i <;> simp), ?_⟩
    fin_cases i
    · simpa [hx] using mk_eq_mk_slope c (h 0) (hv 0).1 1 one_ne_zero
    · simpa [hx] using mk_eq_mk_slope c (h 1) (hv 1).1 1 one_ne_zero
    · simpa [hx] using mk_eq_mk_slope c (h 2) (hv 2).1 1 one_ne_zero
    · simpa using key 1 1 one_ne_zero
    · simpa using key 2 1 one_ne_zero
    · simpa using key 0 (-1) (by norm_num)
  · rw [crossValue_mulVec, c.2, one_mul]
    have b0 := (hv 0).2
    have b1 := (hv 1).2
    have b2 := (hv 2).2
    have d0 := (hv' 0).2
    have d1 := (hv' 1).2
    have d2 := (hv' 2).2
    simp only [Set.mem_Ioo, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at b0 b1 b2 d0 d1 d2
    fin_cases i <;> fin_cases j <;> simp [crossValue] at hij ⊢ <;> simp only [hx, hy] at * <;>
      linarith

/-- The elements of `SL₂(ℝ)` with entries of absolute value at most `4`. -/
theorem isCompact_box :
    IsCompact {g : SL(2, ℝ) | ∀ i j, |(g : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 4} := by
  have h : IsClosedEmbedding ((↑) : SL(2, ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :=
    IsClosed.isClosedEmbedding_subtypeVal
      (isClosed_eq continuous_id.matrix_det continuous_const)
  have hbox : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.univ.pi fun _ : Fin 2 =>
      Set.Icc (-4 : ℝ) 4) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine (h.isCompact_preimage hbox).of_isClosed_subset ?_ fun g hg => ?_
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
      ((h.continuous.matrix_elem i j).abs)
      continuous_const
  · exact fun i _ j _ => abs_le.1 (hg i j)

/-- Every element is a rotation, a diagonal and a rotation. -/
theorem exists_rotation_diagonal (M : SL(2, ℝ)) : ∃ (φ θ : ℝ) (D : SL(2, ℝ)) (s : ℝ), 0 < s ∧
    (D : Matrix (Fin 2) (Fin 2) ℝ) = !![s, 0; 0, 1 / s] ∧
      M = planeRotation φ * D * planeRotation θ := by
  set f : ℝ → ℝ := fun θ => (fun P : Matrix (Fin 2) (Fin 2) ℝ => P 0 0 * P 0 1 + P 1 0 * P 1 1)
    ((M : Matrix (Fin 2) (Fin 2) ℝ) * !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]) with hf'
  have hf : Continuous f := by
    simp only [f, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    fun_prop
  have hflip : f (Real.pi / 2) = -f 0 := by
    simp only [f, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.cos_pi_div_two,
      Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero]
    ring
  obtain ⟨θ, hθ⟩ : ∃ θ, f θ = 0 := by
    rcases le_total (f 0) 0 with h | h
    · obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc (div_nonneg Real.pi_pos.le zero_le_two)
        hf.continuousOn ⟨h, by rw [hflip]; linarith⟩
      exact ⟨θ, hθ⟩
    · obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc' (div_nonneg Real.pi_pos.le zero_le_two)
        hf.continuousOn ⟨by rw [hflip]; linarith, h⟩
      exact ⟨θ, hθ⟩
  set P : Matrix (Fin 2) (Fin 2) ℝ :=
    ((M * planeRotation θ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) with hP
  have horth : P 0 0 * P 0 1 + P 1 0 * P 1 1 = 0 := hθ
  have hdet : P 0 0 * P 1 1 - P 0 1 * P 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact (M * planeRotation θ).2
  obtain ⟨s, φ, hs, h0, h1⟩ := exists_eq_smul_sin_cos (w := ![P 1 0, P 0 0]) fun h => by
    have e1 : P 1 0 = 0 := congrFun h 0
    have e0 : P 0 0 = 0 := congrFun h 1
    simp [e0, e1] at hdet
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  obtain ⟨D, hD⟩ : ∃ D : SL(2, ℝ), (D : Matrix (Fin 2) (Fin 2) ℝ) = !![s, 0; 0, 1 / s] :=
    ⟨⟨!![s, 0; 0, 1 / s], by rw [Matrix.det_fin_two_of]; field_simp; ring⟩, rfl⟩
  refine ⟨φ, -θ, D, s, hs, hD, Subtype.ext ?_⟩
  rw [← planeRotation_inv, eq_comm]
  refine congrArg Subtype.val ((mul_inv_eq_iff_eq_mul (G := SL(2, ℝ))).2 (Subtype.ext ?_))
  change _ = P
  rw [h1, h0] at hdet horth
  rw [Matrix.SpecialLinearGroup.coe_mul, hD, coe_planeRotation]
  have k0 : Real.cos φ * P 0 1 + Real.sin φ * P 1 1 = 0 := by
    have : s * (Real.cos φ * P 0 1 + Real.sin φ * P 1 1) = s * 0 := by linear_combination horth
    exact mul_left_cancel₀ hs.ne' this
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -h1
  · field_simp
    linear_combination Real.sin φ * hdet - s * Real.cos φ * k0 +
      s * P 0 1 * Real.sin_sq_add_cos_sq φ
  · linear_combination -h0
  · field_simp
    linear_combination (-Real.cos φ) * hdet - s * Real.sin φ * k0 +
      s * P 1 1 * Real.sin_sq_add_cos_sq φ

/-- The entries of a rotation are at most `1` in absolute value. -/
theorem abs_planeRotation_le (θ : ℝ) (i j : Fin 2) :
    |(planeRotation θ : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 := by
  fin_cases i <;> fin_cases j <;>
    simp [coe_planeRotation, Real.abs_cos_le_one, Real.abs_sin_le_one]

/-- **Cartan decomposition, in steps**: every element is a bounded one, times a power of the
stretch, times a bounded one. -/
theorem exists_cartan (M : SL(2, ℝ)) : ∃ (k k' : SL(2, ℝ)) (n : ℕ), M = k * stretch ^ n * k' ∧
    (∀ i j, |(k : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 4) ∧
      ∀ i j, |(k' : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 4 := by
  -- with the larger stretch first
  obtain ⟨φ, θ, D, r, hr, hD, hM⟩ : ∃ (φ θ : ℝ) (D : SL(2, ℝ)) (r : ℝ), 1 ≤ r ∧
      (D : Matrix (Fin 2) (Fin 2) ℝ) = !![r, 0; 0, 1 / r] ∧
        M = planeRotation φ * D * planeRotation θ := by
    obtain ⟨φ, θ, D, s, hs, hD, hM⟩ := exists_rotation_diagonal M
    rcases le_total 1 s with h | h
    · exact ⟨φ, θ, D, s, h, hD, hM⟩
    obtain ⟨D', hD'⟩ : ∃ D' : SL(2, ℝ),
        (D' : Matrix (Fin 2) (Fin 2) ℝ) = !![1 / s, 0; 0, 1 / (1 / s)] :=
      ⟨⟨!![1 / s, 0; 0, 1 / (1 / s)], by rw [Matrix.det_fin_two_of]; field_simp; ring⟩, rfl⟩
    refine ⟨φ + Real.pi / 2, θ - Real.pi / 2, D', 1 / s, one_le_one_div hs h, hD',
      hM.trans (Subtype.ext ?_)⟩
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hD, hD',
      coe_planeRotation, coe_planeRotation, coe_planeRotation, coe_planeRotation,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_sub_pi_div_two,
      Real.sin_sub_pi_div_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hr (show (1 : ℝ) < 4 by norm_num)
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  refine ⟨planeRotation φ, (stretch ^ n)⁻¹ * D * planeRotation θ, n,
    hM.trans (by simp [mul_assoc]), fun i j => (abs_planeRotation_le φ i j).trans (by norm_num),
    fun i j => ?_⟩
  have hval : ((((stretch ^ n)⁻¹ * D : SL(2, ℝ))) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![r / 4 ^ n, 0; 0, 4 ^ n / r] := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, coe_stretch_pow, hD,
      Matrix.adjugate_fin_two_of, one_div, inv_pow]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have h1 : 1 ≤ r / 4 ^ n := (one_le_div h4).2 hn
  have h2 : r / 4 ^ n ≤ 4 := (div_le_iff₀ h4).2 (by rw [pow_succ] at hn'; linarith)
  have h3 : |r / 4 ^ n| ≤ 4 := abs_le.2 ⟨by linarith, h2⟩
  have h5 : |4 ^ n / r| ≤ 4 := by
    rw [abs_of_pos (by positivity)]
    exact ((div_le_one (by linarith)).2 hn).trans (by norm_num)
  have hk := abs_planeRotation_le θ
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hval]
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero, abs_mul]
    exact (mul_le_mul h3 (hk 0 j) (abs_nonneg _) (by norm_num)).trans_eq (mul_one 4)
  · simp only [Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add, abs_mul]
    exact (mul_le_mul h5 (hk 1 j) (abs_nonneg _) (by norm_num)).trans_eq (mul_one 4)

/-- Only finitely many elements have a lift in a compact set. -/
theorem finite_setOf_exists_lift (h₀ : IsDiscreteFaithful ρ₀) {S : Set SL(2, ℝ)}
    (hS : IsCompact S) : {γ : Γ | ∃ M ∈ S, (M : PSL(2, ℝ)) = ρ₀ γ}.Finite := by
  have : IsClosed (Subgroup.center SL(2, ℝ) : Set SL(2, ℝ)) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : DiscreteTopology ρ₀.range := h₀.2
  have hK : IsCompact ((QuotientGroup.mk '' S) ∩ (ρ₀.range : Set PSL(2, ℝ))) :=
    (hS.image QuotientGroup.continuous_mk).inter_right Subgroup.isClosed_of_discrete
  have hfin : ((QuotientGroup.mk '' S) ∩ (ρ₀.range : Set PSL(2, ℝ))).Finite :=
    hK.finite ((isDiscrete_iff_discreteTopology.2 h₀.2).mono Set.inter_subset_right)
  refine (hfin.preimage h₀.1.injOn).subset ?_
  rintro γ ⟨M, hMS, hM⟩
  exact ⟨⟨M, hMS, hM⟩, γ, rfl⟩

/-- A product of the steps from one frame to the next telescopes. -/
theorem prod_range_steps (h : ℕ → Γ) (n : ℕ) :
    ((List.range n).map fun i => (h i)⁻¹ * h (i + 1)).prod = (h 0)⁻¹ * h n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih]; simp [mul_assoc]

/-- **The coding.**  There are finitely many triples of endpoints, an end `q`, an end `p` and an
inner point `z` of an interval, and finitely many elements, such that every element is one of
these times steps that each carry the closed interval of its end into the open one of its start,
times one of these, with as many steps as its word length asks up to a factor. -/
theorem exists_coding (h₀ : IsDiscreteFaithful ρ₀) (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C)
    {gens : Set Γ} (hgens : Subgroup.closure gens = ⊤) :
    ∃ (T : Finset (Fin 3 → ℙ ℝ (Fin 2 → ℝ))) (Δ : Finset Γ) (L : ℕ),
      (∀ t ∈ T, ∀ i, t i ∈ geodesicEndpoints ρ₀) ∧
      ∀ γ : Γ, ∃ (n : ℕ) (δ δ' : Γ) (ε : ℕ → Γ) (t : ℕ → Fin 3 → ℙ ℝ (Fin 2 → ℝ)),
        δ ∈ Δ ∧ δ' ∈ Δ ∧ (∀ i, t i ∈ T) ∧
        (∀ i, ε i ∈ Δ ∧ ∃ M : SL(2, ℝ), (M : PSL(2, ℝ)) = ρ₀ (ε i) ∧
          IsInPositiveOrder ![t i 0, t i 1, t i 2,
            M • t (i + 1) 1, M • t (i + 1) 2, M • t (i + 1) 0]) ∧
        γ = δ * ((List.range n).map ε).prod * δ' ∧ wordLength gens γ ≤ L * (n + 2) := by
  classical
  obtain ⟨V, hV, hVC⟩ := exists_windows hC hcov
  set B : Set SL(2, ℝ) := {g | ∀ i j, |(g : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 4}
  set Δ := (finite_setOf_exists_lift h₀ ((((isCompact_box.mul hC.inv).union
    ((hC.mul isCompact_singleton (t := {stretch})).mul hC.inv))).union
      (hC.mul isCompact_box))).toFinset with hΔ
  have hmem : ∀ (x : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ x →
      M ∈ B * C⁻¹ ∪ C * {stretch} * C⁻¹ ∪ C * B → x ∈ Δ := fun x M hx hM => by
    rw [hΔ, Set.Finite.mem_toFinset]
    exact ⟨M, hM, hx⟩
  obtain ⟨L, hL⟩ := exists_wordLength_prod_le hgens Δ
  refine ⟨V.attach.image fun v i => mk ℝ (v.1 i) (hV v.1 v.2 i).1, Δ, L, fun t ht i => ?_,
    fun γ => ?_⟩
  · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 ht
    exact (hV v.1 v.2 i).2
  obtain ⟨M₀, hM₀⟩ := QuotientGroup.mk_surjective (ρ₀ γ)
  obtain ⟨k, k', n, rfl, hk, hk'⟩ := exists_cartan M₀
  choose h M hM hMC using fun j : ℕ => hcov (k * stretch ^ j)
  choose v hv hwin using fun j => hVC _ (hMC j)
  have hstep : ∀ i, ((M i)⁻¹ * M (i + 1)) * ((M (i + 1))⁻¹ * (k * stretch ^ (i + 1))) =
      (M i)⁻¹ * (k * stretch ^ i) * stretch := fun i => by simp [pow_succ, mul_assoc]
  have hlift : ∀ i, (((M i)⁻¹ * M (i + 1) : SL(2, ℝ)) : PSL(2, ℝ)) = ρ₀ ((h i)⁻¹ * h (i + 1)) :=
    fun i => by
      rw [map_mul, map_inv, ← hM, ← hM]
      rfl
  have hd : h 0 ∈ Δ := hmem _ _ (hM 0) (.inl (.inl ⟨k, hk, _, Set.inv_mem_inv.2 (hMC 0), by simp⟩))
  have he : ∀ i, (h i)⁻¹ * h (i + 1) ∈ Δ := fun i => hmem _ _ (hlift i) <| .inl <| .inr
    ⟨_, ⟨_, hMC i, stretch, rfl, rfl⟩, _, Set.inv_mem_inv.2 (hMC (i + 1)),
      mul_inv_eq_iff_eq_mul.2 (hstep i).symm⟩
  have hd' : (h n)⁻¹ * γ ∈ Δ := hmem _ ((M n)⁻¹ * (k * stretch ^ n * k'))
    (by rw [map_mul, map_inv, ← hM, ← hM₀]; rfl) (.inr ⟨_, hMC n, k', hk', by simp [mul_assoc]⟩)
  refine ⟨n, h 0, (h n)⁻¹ * γ, fun i => (h i)⁻¹ * h (i + 1),
    fun j i => mk ℝ (v j i) (hV _ (hv j) i).1, hd, hd',
    fun j => Finset.mem_image.2 ⟨⟨_, hv j⟩, Finset.mem_attach _ _, rfl⟩,
    fun i => ⟨he i, _, hlift i, isInPositiveOrder_step (hstep i) (hwin i) (hwin (i + 1))
      (fun k => (hV _ (hv i) k).1) fun k => (hV _ (hv (i + 1)) k).1⟩,
    by simp [prod_range_steps], ?_⟩
  calc wordLength gens γ = wordLength gens
        (h 0 :: ((List.range n).map fun i => (h i)⁻¹ * h (i + 1)) ++ [(h n)⁻¹ * γ]).prod := by
        simp [prod_range_steps]
    _ ≤ L * (h 0 :: ((List.range n).map fun i => (h i)⁻¹ * h (i + 1)) ++ [(h n)⁻¹ * γ]).length :=
        hL _ fun x hx => by
          simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hx
          rcases hx with (rfl | ⟨i, -, rfl⟩) | rfl
          exacts [hd, he i, hd']
    _ = L * (n + 2) := by simp

end GarsideBaxter.Anosov
