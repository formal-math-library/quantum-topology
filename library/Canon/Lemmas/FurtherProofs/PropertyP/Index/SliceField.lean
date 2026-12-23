/-
The part of order zero of the deformation operator on a product.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Potential
import Canon.Lemmas.FurtherProofs.PropertyP.Index.CylinderFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Index.TwistedDirac
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SliceSymbol

/-!
# The deformation operator on the slices of a product

On the product of a line with a closed three-manifold the deformation operator is `d/dt` plus an
operator on the slices.  The latter is the symmetric operator given by its symbol plus fields of
symmetric linear maps: one which depends on the frame, and the bracket with the connection.

## Main definitions

* `FurtherProofs.PropertyP.sliceField hf`: the field which depends on the frame.

## Main results

* `FurtherProofs.PropertyP.inner_formBracket`, `FurtherProofs.PropertyP.inner_sliceField`: the
  fields are symmetric.
* `FurtherProofs.PropertyP.isTwistedField_sliceField`: the first one is compatible with a twist.
-/

open scoped Manifold ContDiff ENNReal Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed

/-- The inner product of the quaternions is invariant. -/
private theorem inner_lie_left (a b c : ℍ[ℝ]) : ⟪⁅a, b⁆, c⟫ = -⟪b, ⁅a, c⁆⟫ := by
  simp only [Ring.lie_def, Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_sub,
    Quaternion.re_star, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  ring

/-- The bracket with a form without component in the direction of time is symmetric. -/
theorem inner_formBracket {a : FormSpace} (ha : a 0 = 0) (b c : FormSpace) :
    ⟪formBracket a b, c⟫ = ⟪b, formBracket a c⟫ := by
  have h0 : ∀ v : ℍ[ℝ], ⁅(0 : ℍ[ℝ]), v⁆ = 0 := fun v => by simp [Ring.lie_def]
  have h1 : ∀ b : FormSpace, formBracket a b = WithLp.toLp 2
      ![⁅a 1, b 1⁆ + ⁅a 2, b 2⁆ + ⁅a 3, b 3⁆, -⁅a 1, b 0⁆ + (⁅a 2, b 3⁆ - ⁅a 3, b 2⁆),
        -⁅a 2, b 0⁆ + (⁅a 3, b 1⁆ - ⁅a 1, b 3⁆), -⁅a 3, b 0⁆ + (⁅a 1, b 2⁆ - ⁅a 2, b 1⁆)] :=
    fun b => by
      have h2 : formBracket a b = WithLp.toLp 2 ![⁅a 0, b 0⁆ + ⁅a 1, b 1⁆ + ⁅a 2, b 2⁆ + ⁅a 3, b 3⁆,
          ⁅a 0, b 1⁆ - ⁅a 1, b 0⁆ + (⁅a 2, b 3⁆ - ⁅a 3, b 2⁆),
          ⁅a 0, b 2⁆ - ⁅a 2, b 0⁆ + (⁅a 3, b 1⁆ - ⁅a 1, b 3⁆),
          ⁅a 0, b 3⁆ - ⁅a 3, b 0⁆ + (⁅a 1, b 2⁆ - ⁅a 2, b 1⁆)] := by
        ext i : 1
        fin_cases i
        · exact Fin.sum_univ_four fun k => ⁅a k, b k⁆
        · rfl
        · rfl
        · rfl
      rw [h2, ha, h0, h0, h0, h0]
      simp
  simp only [PiLp.inner_apply, Fin.sum_univ_four, h1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right,
    inner_lie_left]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {f : Fin 3 → (y : N) → TangentSpace I y}

/-- The part of order zero of the deformation operator of a product, less the part which belongs to
the symmetric operator on the slices. -/
def sliceField (hf : IsLocalFrameOn I E ∞ f univ) (y : N) : FormSpace →L[ℝ] FormSpace :=
  deformationPotential (isLocalFrameOn_cylinderFrame hf) 0 (0, y) - halfField hf sliceSymbol y

variable [FiniteDimensional ℝ E] [BoundarylessManifold I N] [CompactSpace N] [T2Space N]

/-- The part of order zero on a product in terms of the slices. -/
theorem deformationPotential_cylinderFrame (hf : IsLocalFrameOn I E ∞ f univ) (p : ℝ × N)
    (a : FormSpace) : deformationPotential (isLocalFrameOn_cylinderFrame hf) 0 p a = WithLp.toLp 2
      (Fin.cons (∑ k, frameDivergence hf k p.2 • a k.succ) fun i =>
        -∑ k, structureFunction hf (i + 1) (i + 2) k p.2 • a k.succ) := by
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [deformationPotential_apply_zero, Fin.sum_univ_succ]
    simp [frameDivergence_cylinderFrame hf, Ring.lie_def]
  · rw [deformationPotential_apply_succ, selfDual]
    simp only [Fin.sum_univ_succ, structureFunction_cylinderFrame_eq_zero hf (Or.inl rfl),
      structureFunction_cylinderFrame_time hf, structureFunction_cylinderFrame_succ hf]
    simp only [Pi.zero_apply, Ring.lie_def, zero_mul, mul_zero, sub_self, zero_smul, Fin.cons_succ,
      Fin.sum_univ_zero]
    abel

/-- **It is symmetric.** -/
theorem inner_sliceField (hf : IsLocalFrameOn I E ∞ f univ) (y : N) (a b : FormSpace) :
    ⟪sliceField hf y a, b⟫ = ⟪a, sliceField hf y b⟫ := by
  have hc : ∀ i j k, structureFunction hf i j k y = -structureFunction hf j i k y := fun i j k => by
    rw [structureFunction, structureFunction, VectorField.mlieBracket_swap_apply, map_neg]
  have hc0 : ∀ i k, structureFunction hf i i k y = 0 := fun i k => by linarith [hc i i k]
  set c := fun i j k => structureFunction hf i j k y
  set d := fun k => frameDivergence hf k y
  have hcons : ∀ (v : ℍ[ℝ]) (g : Fin 3 → ℍ[ℝ]), (Fin.cons v g : Fin 4 → ℍ[ℝ]) =
      ![v, g 0, g 1, g 2] := fun v g => by
    ext1 i
    fin_cases i <;> rfl
  have h1 : ∀ a : FormSpace, sliceField hf y a = WithLp.toLp 2
      ![(1 / 2 : ℝ) • (d 0 • a 1 + d 1 • a 2 + d 2 • a 3),
        -(c 1 2 0 • a 1 + c 1 2 1 • a 2 + c 1 2 2 • a 3) -
          (1 / 2 : ℝ) • (-d 0 • a 0 + d 1 • a 3 - d 2 • a 2),
        -(c 2 0 0 • a 1 + c 2 0 1 • a 2 + c 2 0 2 • a 3) -
          (1 / 2 : ℝ) • (-d 0 • a 3 - d 1 • a 0 + d 2 • a 1),
        -(c 0 1 0 • a 1 + c 0 1 1 • a 2 + c 0 1 2 • a 3) -
          (1 / 2 : ℝ) • (d 0 • a 2 - d 1 • a 1 - d 2 • a 0)] := fun a => by
    rw [sliceField, sub_apply, halfField, FunLike.coe_sum, Finset.sum_apply,
      deformationPotential_cylinderFrame hf, Fin.sum_univ_three, hcons]
    simp only [smul_apply, sliceSymbol_eq]
    ext i : 1
    fin_cases i <;> simp [Fin.sum_univ_three, d, c] <;> module
  have hd : ∀ k, d k = c 0 k 0 + c 1 k 1 + c 2 k 2 := fun k => Fin.sum_univ_three _
  simp only [h1, PiLp.inner_apply, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right,
    real_inner_smul_left, real_inner_smul_right, hd]
  have hc' : ∀ i j k, c i j k = -c j i k := hc
  have hc0' : ∀ i k, c i i k = 0 := hc0
  rw [hc' 1 0, hc' 2 1, hc' 0 2]
  simp only [hc0']
  ring

variable {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}

/-- **It is compatible with the action** of a twist. -/
theorem isTwistedField_sliceField (ht : IsTwist f q) (hf : IsLocalFrameOn I E ∞ f univ) :
    IsTwistedField (sliceField hf) (twistForm q) imaginaryForms (twistForm q) imaginaryForms := by
  have h1 := isTwistedField_halfField ht (isTwistedSymbol_sliceSymbol ht) hf
  refine ⟨fun y v hv => ?_, fun g y v => ?_⟩
  · rw [sliceField, sub_apply]
    refine imaginaryForms.sub_mem (fun i => ?_) (h1.mem y v hv)
    have hv' := mem_imaginaryForms.1 hv
    rw [deformationPotential_cylinderFrame hf]
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [Fin.sum_univ_three, hv']
  · rw [sliceField, sliceField, sub_apply, sub_apply, h1.smul, map_sub,
      deformationPotential_cylinderFrame hf, deformationPotential_cylinderFrame hf]
    congr 1
    ext i : 1
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [ht.frameDivergence_smul, Finset.mul_sum, Finset.sum_mul]
    · simp [ht.structureFunction_smul, Finset.mul_sum, Finset.sum_mul]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]

omit [T2Space N] in
theorem memLp_top_sliceField (hf : IsLocalFrameOn I E ∞ f univ) :
    MemLp (sliceField hf) ∞ (frameVolume f) := by
  have := SeibergWitten.secondCountableTopology_of_compact hf
  have h1 : Continuous fun y : N =>
      deformationPotential (isLocalFrameOn_cylinderFrame hf) 0 (0, y) :=
    (continuous_deformationPotential (isLocalFrameOn_cylinderFrame hf)
      (A := 0) fun i => continuous_const).comp (by fun_prop)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (E := FormSpace →L[ℝ] FormSpace)
    h1.continuousOn
  exact (memLp_top_of_bound h1.aestronglyMeasurable C (ae_of_all _ fun x => hC x (mem_univ x))).sub
    (memLp_top_halfField hf sliceSymbol)

/-- Multiplication by a field of symmetric maps is symmetric. -/
theorem twistedField_mem_symmOps {X V : Type*} [MeasurableSpace X] [MulAction G X] {μ : Measure X}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V}
    {A : X → V →L[ℝ] V} (hA : MemLp A ∞ μ) (h : IsTwistedField A r V₀ r V₀)
    (hs : ∀ x v w, ⟪A x v, w⟫ = ⟪v, A x w⟫) :
    (twistedField μ A hA h : ↥(twistedLp r V₀ 2 μ) →L[ℝ] ↥(twistedLp r V₀ 2 μ)) ∈
      symmOps ↥(twistedLp r V₀ 2 μ) := fun v w => by
  show ⟪fieldMulL μ A hA v.1, w.1⟫ = ⟪v.1, fieldMulL μ A hA w.1⟫
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fieldMulL hA v.1, coeFn_fieldMulL hA w.1] with x h1 h2
  rw [h1, h2, hs]

end FurtherProofs.PropertyP
