/-
The square integrable sections over the complement of a surface and a sheet in the product of the
line and the three-sphere, over an orbifold.
-/
import Canon.InstantonFloer.CobordismSign
import Canon.Lemmas.FurtherProofs.SingularCobordism.Classes
import Canon.Lemmas.FurtherProofs.SingularSigns.NormFrames

/-!
# Square integrable sections over a cobordism

The product `ℝ × S³` with a metric which has cone angle `π` along a surface is a four-orbifold.
The square integrable one-forms over the complement of the surface and a sheet, and the square
integrable pairs of a function and a self-dual two-form, are square integrable one-forms over the
orbifold.

## Main definition

* `FurtherProofs.Orbifold.valueScale`: the factor `√2` on two-forms.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.isNormFrame_formNorm`,
  `FurtherProofs.Orbifold.IsCobordism.isNormFrame_selfDualNorm`: the norms in orthonormal frames.
* `FurtherProofs.Orbifold.IsCobordism.exists_formSpace`: **square integrable one-forms**.
* `FurtherProofs.Orbifold.IsCobordism.exists_valueSpace`: **square integrable values**.
-/

open scoped Quaternion RealInnerProductSpace Matrix
open SingularInstanton MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (ImaginaryForm IsSmoothOver component imaginary readPath
  readValue)

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
  {T : MetricFrame I X 4} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ : PairPath}
  {F : QuaternionBundle T} {r : X → ℝ × ℍ[ℝ]}

/-- The square of the norm of a one-form in the frame of the matrices `M`. -/
private theorem norm_readPath_sq (M : Gram4) (u : PairPath) (t : ℝ) (x : ℍ[ℝ]) :
    ‖readPath M id u (t, x)‖ ^ 2 =
      ∑ i, ∑ j, ((M t x)ᵀ * M t x) i j * ⟪component u i t x, component u j t x⟫ := by
  have h1 (k : Fin 4) : ‖readPath M id u (t, x) k‖ ^ 2 =
      ∑ i, ∑ j, M t x k i * M t x k j * ⟪component u i t x, component u j t x⟫ := by
    change ‖∑ i, M t x k i • component u i t x‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [h1, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

namespace IsCobordism

/-- The metric is smooth over the complement of surface and sheet. -/
theorem isSmoothPart (h : IsCobordism V G A₀ R F r) : (cobordismSpaces V G).IsSmoothPart where
  norm_eq_one hx := by
    obtain ⟨y, hy⟩ := h.mem_range hx
    have h1 := h.norm_eq_one y
    rwa [hy] at h1
  isOpen := h.isReading.isOpen
  isSmoothOver_density := by
    have h1 : IsSmoothOver V fun t x => (R t x).det := contMDiffOn_iff_contDiffOn.1
      (Manifold.contMDiffOn_det (A := fun q : ℝ × ℍ[ℝ] => R q.1 (‖q.2‖⁻¹ • q.2))
        fun i j => contMDiffOn_iff_contDiffOn.2 (h.isReading.isSmoothOver i j))
    exact (ContDiffOn.inv h1 fun q hq => (h.isReading.det_pos hq).ne').congr fun q hq =>
      h.isReading.sqrt_det hq
  density_pos hx := by
    change 0 < √(G _ _).det
    rw [h.isReading.sqrt_det hx]
    exact inv_pos.2 (h.isReading.det_pos hx)

/-- The orbifold is the complement with its volume. -/
theorem isVolume [I.Boundaryless] [MeasurableSpace X] [BorelSpace X]
    (h : IsCobordism V G A₀ R F r) : (cobordismSpaces V G).IsVolume T.volume r where
  toIsSmoothPart := h.isSmoothPart
  measurableEmbedding := h.measurableEmbedding
  map_eq := h.map_volume

/-- The norm of one-forms is that of their components in the orthonormal frame. -/
theorem isNormFrame_formNorm (h : IsCobordism V G A₀ R F r) :
    (cobordismSpaces V G).IsNormFrame (formNorm G) R where
  toIsSmoothPart := h.isSmoothPart
  isSmoothOver := h.isReading.isSmoothOver
  det_ne_zero hx := (h.isReading.det_pos hx).ne'
  norm_eq u t x hx := by
    refine (congrArg Real.sqrt ?_).trans (Real.sqrt_sq (norm_nonneg _))
    have h1 (l : Fin 3) : (G t x)⁻¹ l.succ 0 = (G t x)⁻¹ 0 l.succ := by
      rw [← h.isReading.transpose_mul_self hx, ← Matrix.transpose_apply ((R t x)ᵀ * R t x),
        Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [norm_readPath_sq, h.isReading.transpose_mul_self hx]
    simp only [Fin.sum_univ_succ (n := 3), h1, component, Fin.cons_zero, Fin.cons_succ,
      real_inner_self_eq_norm_sq, Finset.sum_add_distrib, real_inner_comm ((u t).1 x)]
    ring
  congr h1 h2 := by simp only [formNorm, h1, h2]
  zero t x := by simp [formNorm]

end IsCobordism

/-- The factor `√2` on the two-forms among the pairs of a function and a self-dual two-form. -/
def valueScale : ImaginaryForm 4 ≃L[ℝ] ImaginaryForm 4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun a => ⟨WithLp.toLp 2 (Fin.cons (a.1 0) fun i : Fin 3 => √2 • a.1 i.succ),
        Fin.cases (a.2 0) fun i => imaginary.smul_mem _ (a.2 i.succ)⟩
      invFun := fun a => ⟨WithLp.toLp 2 (Fin.cons (a.1 0) fun i : Fin 3 => (√2)⁻¹ • a.1 i.succ),
        Fin.cases (a.2 0) fun i => imaginary.smul_mem _ (a.2 i.succ)⟩
      map_add' := fun _ _ => Subtype.ext (PiLp.ext (Fin.cases rfl fun _ => smul_add _ _ _))
      map_smul' := fun c a => Subtype.ext (PiLp.ext (Fin.cases rfl fun i =>
        smul_comm √2 c (a.1 i.succ)))
      left_inv := fun _ => Subtype.ext (PiLp.ext (Fin.cases rfl fun _ =>
        inv_smul_smul₀ (Real.sqrt_pos.2 two_pos).ne' _))
      right_inv := fun _ => Subtype.ext (PiLp.ext (Fin.cases rfl fun _ =>
        smul_inv_smul₀ (Real.sqrt_pos.2 two_pos).ne' _)) }

/-- The matrices of the frame for the pairs of a function and of the electric part of a self-dual
two-form: the norm of a two-form is `√2` times that of its components. -/
def valueFrame (R : Gram4) : Gram4 := fun t x => Matrix.of (Fin.cons (Fin.cons 1 0) fun i =>
  Fin.cons 0 fun a => √2 * (R t x 0 0 * R t x i.succ a.succ))

/-- The values in the frame of the matrices `valueFrame R`. -/
theorem toForm_symm_valueScale_iff {Y : Type*} {p : Y → ℝ × ℍ[ℝ]} {x : Y} {y : ImaginaryForm 4}
    {w : PairPath} {c : ℝ} :
    InstantonKnot.toForm (valueScale.symm y) = c • readValue R p w x ↔
      InstantonKnot.toForm y = c • readPath (valueFrame R) p w x := by
  have h1 (i : Fin 3) : readPath (valueFrame R) p w x i.succ = √2 • readValue R p w x i.succ := by
    simp [readPath, readValue, valueFrame, Fin.sum_univ_succ (n := 3), InstantonKnot.component,
      Finset.smul_sum, mul_smul]
  have h2 : readPath (valueFrame R) p w x 0 = readValue R p w x 0 := by
    simp [readPath, readValue, valueFrame, Fin.sum_univ_succ (n := 3), InstantonKnot.component]
  rw [PiLp.ext_iff, PiLp.ext_iff]
  refine (Fin.forall_fin_succ.trans (and_congr ?_ (forall_congr' fun i => ?_))).trans
    Fin.forall_fin_succ.symm
  · rw [PiLp.smul_apply, PiLp.smul_apply, h2]
    rfl
  · rw [PiLp.smul_apply, PiLp.smul_apply, h1, smul_comm c, ← inv_smul_eq_iff₀
      (Real.sqrt_pos.2 two_pos).ne']
    rfl

namespace IsCobordism

/-- The norm of the values is that of their components in the orthonormal frame. -/
theorem isNormFrame_selfDualNorm (h : IsCobordism V G A₀ R F r) :
    (cobordismSpaces V G).IsNormFrame (selfDualNorm G) (valueFrame R) where
  toIsSmoothPart := h.isSmoothPart
  isSmoothOver i j := by
    refine Fin.cases (Fin.cases contDiffOn_const (fun a => contDiffOn_const) j) (fun i =>
      Fin.cases contDiffOn_const (fun a => ?_) j) i
    exact contDiffOn_const.mul ((h.isReading.isSmoothOver 0 0).mul
      (h.isReading.isSmoothOver i.succ a.succ))
  det_ne_zero {t x} hx := by
    have h1 (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : ∀ a : Fin 3, M 0 a.succ = 0) :
        M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ,
        Finset.sum_eq_zero fun a _ => by rw [hM, mul_zero, zero_mul]]
      simp
    have h2 := (h.isReading.det_pos hx).ne'
    rw [h1 _ fun a => h.isReading.apply_zero_succ a hx, mul_ne_zero_iff] at h2
    have h3 : (valueFrame R t x).submatrix Fin.succ Fin.succ =
        (√2 * R t x 0 0) • (R t x).submatrix Fin.succ Fin.succ := by
      ext i a
      simp [valueFrame, mul_assoc]
    rw [h1 _ fun a => rfl, h3, Matrix.det_smul]
    exact mul_ne_zero one_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero
      (Real.sqrt_pos.2 two_pos).ne' h2.1)) h2.2)
  norm_eq w t x hx := by
    refine (congrArg Real.sqrt ?_).trans (Real.sqrt_sq (norm_nonneg _))
    have h0 : R t x 0 0 * R t x 0 0 = (G t x 0 0)⁻¹ := by
      have h1 := congrFun (congrFun (h.isReading.mul_mul_transpose hx) 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_succ (n := 3), Matrix.transpose_apply,
        h.isReading.apply_zero_succ _ hx, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
        Matrix.one_apply_eq] at h1
      exact eq_inv_of_mul_eq_one_left (by linarith)
    have h1 (a b : Fin 3) : (G t x)⁻¹ a.succ b.succ =
        ∑ i : Fin 3, R t x i.succ a.succ * R t x i.succ b.succ := by
      rw [← h.isReading.transpose_mul_self hx, Matrix.mul_apply, Fin.sum_univ_succ,
        Matrix.transpose_apply, h.isReading.apply_zero_succ _ hx, zero_mul, zero_add]
      rfl
    have h2 (a b : Fin 3) : ((valueFrame R t x)ᵀ * valueFrame R t x) a.succ b.succ =
        2 * (G t x)⁻¹ a.succ b.succ / G t x 0 0 := by
      rw [h1, Matrix.mul_apply, Fin.sum_univ_succ, div_eq_mul_inv, ← h0, Finset.mul_sum,
        Finset.sum_mul]
      simp only [valueFrame, Matrix.transpose_apply, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ,
        Pi.zero_apply, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (R t x 0 0 * R t x i.succ a.succ * (R t x 0 0 * R t x i.succ b.succ)) *
        Real.mul_self_sqrt zero_le_two
    have h3 (a : Fin 3) : ((valueFrame R t x)ᵀ * valueFrame R t x) 0 a.succ = 0 ∧
        ((valueFrame R t x)ᵀ * valueFrame R t x) a.succ 0 = 0 := by
      constructor <;> simp [valueFrame, Matrix.mul_apply, Fin.sum_univ_succ]
    have h4 : ((valueFrame R t x)ᵀ * valueFrame R t x) 0 0 = 1 := by
      simp [valueFrame, Matrix.mul_apply, Fin.sum_univ_succ]
    rw [norm_readPath_sq]
    simp only [Fin.sum_univ_succ (n := 3), h2, h3, h4, component, Fin.cons_zero, Fin.cons_succ,
      real_inner_self_eq_norm_sq, zero_mul, one_mul, Finset.sum_const_zero, add_zero, zero_add,
      Finset.mul_sum, Finset.sum_div]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring)
  congr h1 h2 := by simp only [selfDualNorm, h1, h2]
  zero t x := by simp [selfDualNorm]

variable [I.Boundaryless] [MeasurableSpace X] [BorelSpace X]

/-- **Square integrable one-forms** over the complement are forms over the orbifold. -/
theorem exists_formSpace (h : IsCobordism V G A₀ R F r) (ε : ℝ) :
    ∃ A : (cobordismSpaces V G).SquareSpace (formNorm G) ε (Lp (ImaginaryForm 4) 2 T.volume),
      ∀ u ∈ A.space, ∀ y, A.Is u y ↔ ∀ᵐ x ∂T.volume,
        InstantonKnot.toForm (y x) = Real.exp (ε * (r x).1) • readPath R r (ofClass u) x :=
  h.isNormFrame_formNorm.exists_squareSpace h.isVolume ε

/-- **Square integrable values** over the complement are pairs over the orbifold. -/
theorem exists_valueSpace (h : IsCobordism V G A₀ R F r) (ε : ℝ) :
    ∃ B : (cobordismSpaces V G).SquareSpace (selfDualNorm G) ε (Lp (ImaginaryForm 4) 2 T.volume),
      ∀ w ∈ B.space, ∀ y, B.Is w y ↔ ∀ᵐ x ∂T.volume,
        InstantonKnot.toForm (valueScale.symm (y x)) =
          Real.exp (ε * (r x).1) • readValue R r (ofClass w) x := by
  simp only [toForm_symm_valueScale_iff]
  exact h.isNormFrame_selfDualNorm.exists_squareSpace h.isVolume ε

end IsCobordism

end FurtherProofs.Orbifold
