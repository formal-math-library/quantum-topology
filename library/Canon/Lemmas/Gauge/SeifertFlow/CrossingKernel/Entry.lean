/-
The entries of invariant matrix forms in the frames of two configurations.
-/
import Canon.Lemmas.Gauge.SeifertFlow.Configurations.Reading
import Canon.Lemmas.Gauge.SeifertFlow.CrossingKernel.Reading

/-!
# Entries in frames

For coefficients read as configurations of lines in frames `g` and `g'` the twisted derivative of
a section `X` acts on each entry of `g* X g'` as the derivative plus `I` times the difference of
the forms of the two lines. So an entry that is constant along the fibre turns with the difference
of the fibre components, and on a periodic section it vanishes unless this difference is integral.

* `Gauge.SeifertFlow.frameEntry`: the entries.
* `Gauge.SeifertFlow.frameEntry_chartDeriv`: the twisted derivative.
* `Gauge.SeifertFlow.eq_exp_mul_of_fibre`, `Gauge.SeifertFlow.eq_zero_of_fibre`: along the fibre.
-/

open Set Function Filter Topology Manifold3.SeifertBlocks
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

/-- The entry `(i, j)` of a value in the frames `g` and `g'`. -/
def frameEntry (g g' : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) : MatrixValues →L[ℝ] ℂ :=
  (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).comp
    (((ContinuousLinearMap.mul ℝ _).flip g').comp
      (((ContinuousLinearMap.mul ℝ _) (star g)).comp valueMatrix.toContinuousLinearMap))

/-- The entries are those of the matrix between the frames. -/
theorem frameEntry_apply (g g' : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) (X : MatrixValues) :
    frameEntry g g' i j X = (star g * valueMatrix X * g') i j :=
  rfl

/-- The value with given entries in unitary frames. -/
def frameValue (g g' : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] MatrixValues :=
  valueMatrix.symm.toContinuousLinearMap.comp
    (((ContinuousLinearMap.mul ℝ _).flip (star g')).comp ((ContinuousLinearMap.mul ℝ _) g))

variable {g g' : Matrix (Fin 2) (Fin 2) ℂ}

/-- The value with given entries has these entries. -/
theorem frameEntry_frameValue (hg : g ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hg' : g' ∈ Matrix.unitaryGroup (Fin 2) ℂ) (Y : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    frameEntry g g' i j (frameValue g g' Y) = Y i j := by
  rw [frameEntry_apply]
  change (star g * valueMatrix (valueMatrix.symm (g * Y * star g')) * g') i j = _
  rw [valueMatrix.apply_symm_apply, mul_assoc g, ← mul_assoc (star g),
    Matrix.mem_unitaryGroup_iff'.1 hg, one_mul, mul_assoc, Matrix.mem_unitaryGroup_iff'.1 hg',
    mul_one]

/-- A value is determined by its entries in unitary frames. -/
theorem eq_of_frameEntry_eq (hg : g ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hg' : g' ∈ Matrix.unitaryGroup (Fin 2) ℂ) {X X' : MatrixValues}
    (h : ∀ i j, frameEntry g g' i j X = frameEntry g g' i j X') : X = X' := by
  have h2 : star g * valueMatrix X * g' = star g * valueMatrix X' * g' := Matrix.ext h
  refine valueMatrix.injective ?_
  have h3 := congrArg (fun Z => g * Z * star g') h2
  simp only [← mul_assoc, Matrix.mem_unitaryGroup_iff.1 hg, one_mul] at h3
  simpa [mul_assoc, Matrix.mem_unitaryGroup_iff.1 hg'] using h3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  {B : Manifold3.SeifertBlocks o α β a b} {n n' : Fin 3 → Fin 2 → ℤ} {c c' : Fin 2 → ℝ}
  {G G' : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}

/-- The form of the line between the lines `i` and `j` of two configurations. -/
def entryForm (α β : Fin 3 → ℤ) (n n' : Fin 3 → Fin 2 → ℤ) (c c' : Fin 2 → ℝ) (i j : Fin 2)
    (z : ℂ) (v : ℝ × ℂ) : ℝ :=
  (c i - c' j) * (v.1 + connectionForm α β z v.2) +
    connectionForm (fun l => n l i - n' l j) β z v.2

/-- The forms of two configurations differ on an entry by the form of the line between them. -/
theorem lineForm_entry_sub (i j : Fin 2) (p v : ℝ × ℂ) :
    lineForm α β n c p v i i - lineForm α β n' c' p v j j =
      (entryForm α β n n' c c' i j p.2 v : ℂ) * Complex.I := by
  simp only [lineForm_apply, imagDiag_apply, Matrix.diagonal_apply_eq]
  rw [← sub_mul, ← Complex.ofReal_sub]
  congr 2
  simp only [entryForm, connectionForm, sum_apply, ContinuousLinearMap.comp_apply,
    _root_.smul_apply, smul_eq_mul, Int.cast_sub, sub_div, mul_sub, sub_mul,
    Finset.sum_sub_distrib]
  ring

/-- **The twisted derivative on the entries.** -/
theorem frameEntry_chartDeriv (hG : IsPantsFrame α β a b n G) (hG' : IsPantsFrame α β a b n' G')
    {f f' : skewHermitianForms (𝓡 3) M} (hf : HasReading B G (lineForm α β n c) f.1)
    (hf' : HasReading B G' (lineForm α β n' c') f'.1) {s : ℝ × ℂ → MatrixValues} {p : ℝ × ℂ}
    (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) (hs : DifferentiableAt ℝ s p) (i j : Fin 2) (v : ℝ × ℂ) :
    frameEntry (G p) (G' p) i j (chartDeriv B (matrixPair (𝓡 3) M (f, f')).1 s p v) =
      fderiv ℝ (fun q => frameEntry (G q) (G' q) i j (s q)) p v +
        (entryForm α β n n' c c' i j p.2 v : ℂ) * Complex.I *
          frameEntry (G p) (G' p) i j (s p) := by
  have hnhds : (univ : Set ℝ) ×ˢ ({0, 1} : Set ℂ)ᶜ ∈ 𝓝 p :=
    (isOpen_univ.prod (toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl).mem_nhds ⟨trivial, hp⟩
  have hd : DifferentiableAt ℝ G p := (hG.contDiffOn.contDiffAt hnhds).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ G' p := (hG'.contDiffOn.contDiffAt hnhds).differentiableAt (by simp)
  have hX : HasFDerivAt (fun q => valueMatrix (s q))
      (valueMatrix.toContinuousLinearMap.comp (fderiv ℝ s p)) p :=
    valueMatrix.toContinuousLinearMap.hasFDerivAt.comp p hs.hasFDerivAt
  have hF := ((hd.hasFDerivAt.star).fun_mul' hX).fun_mul' hd'.hasFDerivAt
  have he : fderiv ℝ (fun q => frameEntry (G q) (G' q) i j (s q)) p v =
      (star (fderiv ℝ G p v) * valueMatrix (s p) * G' p +
        star (G p) * valueMatrix (fderiv ℝ s p v) * G' p +
        star (G p) * valueMatrix (s p) * fderiv ℝ G' p v) i j := by
    have h := ((LinearMap.toContinuousLinearMap
      (Matrix.entryLinearMap ℝ ℂ i j : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℂ)).hasFDerivAt.comp p
        hF).fderiv
    refine (congrArg (fun L : ℝ × ℂ →L[ℝ] ℂ => L v) h).trans ?_
    simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearEquiv.coe_coe, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      LinearMap.coe_toContinuousLinearMap', Matrix.entryLinearMap_apply, add_mul]
    refine congrFun (congrFun ?_ i) j
    change star (G p) * valueMatrix (s p) * fderiv ℝ G' p v +
      (star (G p) * valueMatrix (fderiv ℝ s p v) * G' p +
        star (fderiv ℝ G p v) * valueMatrix (s p) * G' p) = _
    abel
  have hu := Matrix.mem_unitaryGroup_iff'.1 (hG.mem_unitaryGroup p.1 p.2 hp)
  have hu' := Matrix.mem_unitaryGroup_iff'.1 (hG'.mem_unitaryGroup p.1 p.2 hp)
  have hstar : star (fderiv ℝ G p v) = -(star (G p) * fderiv ℝ G p v * star (G p)) := by
    have hev : (fun q => star (G q) * G q) =ᶠ[𝓝 p] fun _ => 1 := by
      filter_upwards [hnhds] with q hq using
        Matrix.mem_unitaryGroup_iff'.1 (hG.mem_unitaryGroup q.1 q.2 hq.2)
    have h1 : fderiv ℝ (fun q => star (G q) * G q) p v = 0 := by
      rw [hev.fderiv_eq]
      simp
    rw [fderiv_fun_mul' hd.star hd, fderiv_star] at h1
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, ContinuousLinearMap.comp_apply] at h1
    change star (G p) * fderiv ℝ G p v + star (fderiv ℝ G p v) * G p = 0 at h1
    have h2 := congrArg (· * star (G p)) (eq_neg_of_add_eq_zero_right h1)
    simpa [mul_assoc, Matrix.mem_unitaryGroup_iff.1 (hG.mem_unitaryGroup p.1 p.2 hp)] using h2
  rw [he, ← lineForm_entry_sub, frameEntry_apply, frameEntry_apply, hstar, chartDeriv, map_add]
  rw [coe_matrixPair, valueMatrix_matrixPairForm, hf p hp v, hf' p hp v, gaugeForm_apply,
    gaugeForm_apply]
  have hD : ∀ Z : Matrix (Fin 2) (Fin 2) ℂ,
      (lineForm α β n c p v * Z - Z * lineForm α β n' c' p v) i j =
        (lineForm α β n c p v i i - lineForm α β n' c' p v j j) * Z i j := fun Z => by
    rw [Matrix.sub_apply, lineForm_apply, lineForm_apply, imagDiag_apply, imagDiag_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    ring
  rw [← hD, ← Matrix.add_apply]
  refine congrFun (congrFun ?_ i) j
  simp only [mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_assoc, hu', mul_one]
  simp only [← mul_assoc, hu, one_mul]
  abel

variable {s : ℝ → ℂ} {κ : ℝ}

/-- A function that turns with the rate `κ` along a line. -/
theorem eq_exp_mul_of_fibre (hs : Differentiable ℝ s)
    (h : ∀ φ, deriv s φ + (κ : ℂ) * Complex.I * s φ = 0) (φ : ℝ) :
    s φ = Complex.exp (-(κ * φ : ℝ) * Complex.I) * s 0 := by
  have hd : ∀ ψ : ℝ, HasDerivAt (fun ψ : ℝ => Complex.exp ((κ * ψ : ℝ) * Complex.I) * s ψ) 0 ψ :=
    fun ψ => by
      have h1 := ((((hasDerivAt_id ψ).const_mul κ).ofReal_comp).mul_const Complex.I).cexp.mul
        (hs ψ).hasDerivAt
      refine h1.congr_deriv ?_
      simp only [id, mul_one]
      linear_combination Complex.exp (((κ * ψ : ℝ) : ℂ) * Complex.I) * h ψ
  have hc := is_const_of_deriv_eq_zero (fun ψ => (hd ψ).differentiableAt) (fun ψ => (hd ψ).deriv)
    φ 0
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at hc
  rw [← hc, ← mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, one_mul]

/-- A periodic function that turns with a rate that is no integer vanishes. -/
theorem eq_zero_of_fibre (hs : Differentiable ℝ s)
    (h : ∀ φ, deriv s φ + (κ : ℂ) * Complex.I * s φ = 0) (hper : ∀ φ, s (φ + 2 * Real.pi) = s φ)
    (hκ : ∀ k : ℤ, κ ≠ k) (φ : ℝ) : s φ = 0 := by
  have h1 := eq_exp_mul_of_fibre hs h (0 + 2 * Real.pi)
  rw [hper] at h1
  rw [eq_exp_mul_of_fibre hs h φ]
  rcases mul_left_eq_self₀.1 h1.symm with h2 | h2
  · obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h2
    have h3 := congrArg Complex.im hk
    simp at h3
    exact absurd (mul_right_cancel₀ (by positivity : (2 * Real.pi) ≠ 0)
      (show κ * (2 * Real.pi) = ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; linarith)) (hκ _)
  · rw [h2, mul_zero]

end Gauge.SeifertFlow

end
