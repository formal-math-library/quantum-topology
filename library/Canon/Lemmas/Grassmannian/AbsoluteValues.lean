/-
A continuous map of the projective line that is not regular.
-/
import Canon.Lemmas.Grassmannian.CoframeSection
import Mathlib.Algebra.Polynomial.Roots

/-!
# The absolute values of the coordinates of the projective line

The map `[x : y] ↦ [|x| : |y|]` of the complex projective line to itself is continuous for the
classical topology.  The inverse image of the point `[1 : 1]` is a circle, which is not closed in
the Zariski topology.

## Main results

* `Module.Grassmannian.exists_continuous_not_isZariskiClosedPair_preimage`: some continuous map of
  the projective line pulls a closed set back to one that is not closed.
-/

open Set Topology MvPolynomial

namespace Module.Grassmannian

attribute [local instance] Grassmannian.classicalTopology

/-- The absolute values of the coefficients of a form. -/
private noncomputable def absForm (φ : Fin 1 → Dual ℂ (Fin 2 → ℂ)) : Matrix (Fin 1) (Fin 2) ℂ :=
  Matrix.of fun _ j => (‖φ 0 (Pi.single j 1)‖ : ℂ)

private theorem rowForms_absForm_smul (c : ℂ) {φ ψ : Fin 1 → Dual ℂ (Fin 2 → ℂ)}
    (h : ∀ v, ψ 0 v = c * φ 0 v) (i : Fin 1) (v : Fin 2 → ℂ) :
    rowForms (Pi.basisFun ℂ (Fin 2)) (absForm ψ) i v =
      ‖c‖ * rowForms (Pi.basisFun ℂ (Fin 2)) (absForm φ) i v := by
  simp only [rowForms_apply, Matrix.mulVec, dotProduct, absForm, Matrix.of_apply, h, norm_mul,
    Finset.mul_sum, Complex.ofReal_mul, mul_assoc]

/-- The points of the projective line with the absolute values as coordinates. -/
private theorem exists_isCoframe_absForm (W : Grassmannian ℂ (Fin 2 → ℂ) 1) :
    ∃ W' : Grassmannian ℂ (Fin 2 → ℂ) 1, ∀ φ, W.IsCoframe φ →
      W'.IsCoframe (rowForms (Pi.basisFun ℂ (Fin 2)) (absForm φ)) := by
  obtain ⟨φ, hφ⟩ := Grassmannian.exists_isCoframe W
  have hφ0 : ∃ j, φ 0 (Pi.single j 1) ≠ 0 := by
    by_contra! h
    exact hφ.linearIndependent.ne_zero 0 ((Pi.basisFun ℂ (Fin 2)).ext fun j => by simpa using h j)
  obtain ⟨W', hW'⟩ := exists_isCoframe_rowForms (B := Pi.basisFun ℂ (Fin 2)) (A := absForm φ)
    (linearIndependent_unique_iff.2 fun h => by
      obtain ⟨j, hj⟩ := hφ0
      have := LinearMap.congr_fun h (Pi.single j 1)
      simp [absForm, Pi.single_apply] at this
      exact hj this)
  refine ⟨W', fun ψ hψ => ?_⟩
  obtain ⟨c, hc⟩ := hφ.pluckerCoord_proportional hψ
  have hc' : ∀ v, ψ 0 v = c * φ 0 v := fun v => by simpa [pluckerCoord] using hc fun _ => v
  have hc0 : c ≠ 0 := fun h0 => hψ.linearIndependent.ne_zero 0 (LinearMap.ext fun v => by
    rw [hc', h0, zero_mul, LinearMap.zero_apply])
  ext x
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, hW'.mem_iff, rowForms_absForm_smul c hc',
    mul_eq_zero, Complex.ofReal_eq_zero, norm_eq_zero, hc0, false_or]

/-- The map `[x : y] ↦ [|x| : |y|]`. -/
private noncomputable def absMap (W : Grassmannian ℂ (Fin 2 → ℂ) 1) :
    Grassmannian ℂ (Fin 2 → ℂ) 1 :=
  (exists_isCoframe_absForm W).choose

private theorem isCoframe_absMap {W : Grassmannian ℂ (Fin 2 → ℂ) 1}
    {φ : Fin 1 → Dual ℂ (Fin 2 → ℂ)} (h : W.IsCoframe φ) :
    (absMap W).IsCoframe (rowForms (Pi.basisFun ℂ (Fin 2)) (absForm φ)) :=
  (exists_isCoframe_absForm W).choose_spec φ h

private theorem continuous_absMap : Continuous absMap := by
  refine continuous_iff_continuousAt.2 fun W => ?_
  obtain ⟨N, σ, hN, hW, hσ, hco⟩ := exists_section_coframe W
  refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt (hN.mem_nhds hW)
  refine continuous_of_isCoframe (A := fun W : N =>
    absForm (rowForms (Pi.basisFun ℂ (Fin 2)) (σ W))) (continuous_matrix fun i j => ?_)
    fun W => isCoframe_absMap (hco W W.2)
  simp only [absForm, Matrix.of_apply, rowForms_apply, Matrix.mulVec, dotProduct]
  fun_prop

/-- The row `(1, t)`. -/
private def lineRow (t : ℂ) : Matrix (Fin 1) (Fin 2) ℂ :=
  Matrix.of fun _ => ![1, t]

private theorem rowForms_lineRow (t : ℂ) (v : Fin 2 → ℂ) (i : Fin 1) :
    rowForms (Pi.basisFun ℂ (Fin 2)) (lineRow t) i v = v 0 + t * v 1 := by
  simp [lineRow, mul_comm]

/-- The point `[1 : t]`. -/
private theorem exists_linePoint (t : ℂ) : ∃ W : Grassmannian ℂ (Fin 2 → ℂ) 1,
    W.IsCoframe (rowForms (Pi.basisFun ℂ (Fin 2)) (lineRow t)) :=
  exists_isCoframe_rowForms (linearIndependent_unique_iff.2 fun h => by
    simpa [lineRow] using LinearMap.congr_fun h (Pi.single 0 1))

/-- The values of a polynomial in the Plücker coordinates of `[1 : t]` are polynomial in `t`. -/
private theorem eval_line (ψ : Fin 0 → Dual ℂ (Fin 2 → ℂ))
    (p : MvPolynomial ((Fin 1 → Fin 2 → ℂ) ⊕ (Fin 0 → Fin 2 → ℂ)) ℂ) :
    ∃ q : Polynomial ℂ, ∀ t,
      eval (pairCoord (rowForms (Pi.basisFun ℂ (Fin 2)) (lineRow t)) ψ) p = q.eval t := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C c, fun t => by simp⟩
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    exact ⟨p' + q', fun t => by simp [hp', hq']⟩
  | mul_X p s hp =>
    obtain ⟨p', hp'⟩ := hp
    rcases s with v | w
    · refine ⟨p' * (Polynomial.C (v 0 0) + Polynomial.X * Polynomial.C (v 0 1)), fun t => ?_⟩
      rw [map_mul, hp', eval_X, pairCoord, Sum.elim_inl, pluckerCoord, Matrix.det_fin_one,
        Matrix.of_apply, rowForms_lineRow, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    · refine ⟨p', fun t => ?_⟩
      rw [map_mul, hp', eval_X, pairCoord, Sum.elim_inr, pluckerCoord, Matrix.det_isEmpty, mul_one]

/-- **A continuous map of the projective line that is not regular**: it pulls some closed set back
to one that is not closed. -/
theorem exists_continuous_not_isZariskiClosedPair_preimage :
    ∃ (f : Grassmannian ℂ (Fin 2 → ℂ) 1 × Grassmannian ℂ (Fin 2 → ℂ) 0 →
        Grassmannian ℂ (Fin 2 → ℂ) 1 × Grassmannian ℂ (Fin 2 → ℂ) 0)
      (T : Set (Grassmannian ℂ (Fin 2 → ℂ) 1 × Grassmannian ℂ (Fin 2 → ℂ) 0)),
      Continuous f ∧ IsZariskiClosedPair T ∧ ¬ IsZariskiClosedPair (f ⁻¹' T) := by
  -- the point `[1 : 1]`, whose subspace contains `(-1, 1)`
  refine ⟨Prod.map absMap id, {W | ![-1, 1] ∈ W.1.toSubmodule}, continuous_absMap.prodMap
    continuous_id, ⟨{X (Sum.inl fun _ => ![-1, 1])}, fun W φ ψ hφ _ => by
      simp [hφ.mem_iff, pairCoord, pluckerCoord]⟩, fun ⟨P, hP⟩ => ?_⟩
  choose L hL using exists_linePoint
  obtain ⟨W', hW'⟩ := exists_isCoframe_rowForms (B := Pi.basisFun ℂ (Fin 2))
    (A := (0 : Matrix (Fin 0) (Fin 2) ℂ)) linearIndependent_empty_type
  have hpre : ∀ t : ℂ, (L t, W') ∈ Prod.map absMap id ⁻¹'
      {W : Grassmannian ℂ (Fin 2 → ℂ) 1 × Grassmannian ℂ (Fin 2 → ℂ) 0 |
        ![-1, 1] ∈ W.1.toSubmodule} ↔ ‖t‖ = 1 := by
    intro t
    have hval : ∀ i, rowForms (Pi.basisFun ℂ (Fin 2))
        (absForm (rowForms (Pi.basisFun ℂ (Fin 2)) (lineRow t))) i ![-1, 1] =
          ((-1 + ‖t‖ : ℝ) : ℂ) := fun i => by simp [absForm, lineRow, Fin.sum_univ_two]
    show ![-1, 1] ∈ (absMap (L t)).toSubmodule ↔ ‖t‖ = 1
    rw [(isCoframe_absMap (hL t)).mem_iff]
    simp only [hval, Complex.ofReal_eq_zero, neg_add_eq_zero, forall_const]
    exact eq_comm
  have h0 := (hpre 0).1 ((hP _ _ _ (hL 0) hW').2 fun p hp => ?_)
  · simp at h0
  obtain ⟨q, hq⟩ := eval_line _ p
  -- the rational parametrisation of the circle
  have hne : ∀ n : ℕ, (1 - n * Complex.I : ℂ) ≠ 0 := fun n h => by
    simpa using congrArg Complex.re h
  have hq0 : q = 0 := Polynomial.eq_zero_of_infinite_isRoot _ <|
    Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => (1 + n * Complex.I) / (1 - n * Complex.I)) (fun m n hmn => by
        rw [div_eq_div_iff (hne m) (hne n)] at hmn
        have : (m : ℂ) = n := by
          refine mul_right_cancel₀ Complex.I_ne_zero ?_
          linear_combination hmn / 2
        exact_mod_cast this) fun n => by
        show q.eval _ = 0
        rw [← hq]
        refine (hP (L _, W') _ _ (hL _) hW').1 ((hpre _).2 ?_) p hp
        have hconj : starRingEnd ℂ (1 - n * Complex.I) = 1 + n * Complex.I := by simp
        rw [← hconj, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 (hne n))]
  rw [hq, hq0, Polynomial.eval_zero]

end Module.Grassmannian
