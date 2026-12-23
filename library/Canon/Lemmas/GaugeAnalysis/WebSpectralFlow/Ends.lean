/-
The extended Hessians along the path: non-degenerate away from time zero, with crossing eigenvalues.
-/
import Canon.Lemmas.GaugeAnalysis.WebSpectralFlow.Index

/-!
# The eigenvalues that cross zero along the path

At each time the extended Hessian along `WebSpectralFlow.path` has the constant pairs of the two
eigenbases as eigenvectors, with eigenvalues `2 slope tanh t` (four) and `-slope tanh t` (eight).
Away from time zero it has no kernel, so these twelve are the eigenvalues that cross zero, four
upwards and eight downwards, and the index `-4` is their signed count.

## Main results

* `GaugeAnalysis.WebSpectralFlow.extendedHessian_rising`,
  `GaugeAnalysis.WebSpectralFlow.extendedHessian_falling`: the eigenvalues.
* `GaugeAnalysis.WebSpectralFlow.isNondegenerate_path`: no kernel away from time zero.
-/

open Set MeasureTheory InstantonWeb EllipticTorus
open scoped ContDiff
open InstantonFloer.Admissible.TorusModel (atlas bundle metric self_mem_domain Torus)
open GaugeAnalysis.WebIndexValue

noncomputable section

namespace GaugeAnalysis.WebSpectralFlow

/-- The constant quadruple of triples. -/
def constantQuad (v : Fin 4 → Fin 3 → ℝ) : Quadruples := fun k l _ => v k l

variable {U w : Set Torus} (L : SpinLift bundle (U \ (∅ ∪ w)))

/-- On a path of pairs that is constant in time the linearised operator is the Hessian. -/
theorem linearizedOperator_const (u : FramePair atlas) (t : ℝ) :
    linearizedOperator metric ([] : Perturbation atlas U w) L path (fun _ => u) t =
      extendedHessian metric ([] : Perturbation atlas U w) L (path t) u := by
  simp only [linearizedOperator, deriv_const']
  exact zero_add _

/-- The Hessian on the constant pairs of an eigenvector of the bracket part. -/
theorem extendedHessian_constantQuad {v : Fin 4 → Fin 3 → ℝ} {r : ℝ} (h : bracketMap v = r • v)
    (t : ℝ) {i : atlas.Index} {x : Coord 3} (hx : x ∈ atlas.domain i) :
    (extendedHessian metric ([] : Perturbation atlas U w) L (path t)
        (pairOf (constantQuad v) t)).1 i x =
        (r * (slope * Real.tanh t)) • (pairOf (constantQuad v) t).1 i x ∧
      (extendedHessian metric ([] : Perturbation atlas U w) L (path t)
        (pairOf (constantQuad v) t)).2 i x =
        (r * (slope * Real.tanh t)) • (pairOf (constantQuad v) t).2 i x := by
  have hc : pairOf (constantQuad v) = fun _ => pairOf (constantQuad v) t := by
    funext s
    refine Prod.ext (funext fun j => funext fun y => ?_)
      (funext fun j => funext fun y => funext fun μ => ?_) <;>
    simp [pairOf, fieldOf, valueAt, constantQuad]
  have hop := agree_pairOf_path L (F := constantQuad v) (fun k l => contDiff_const) t i x hx
  rw [hc, linearizedOperator_const] at hop
  have he : ∀ k l, flowOp (constantQuad v) k l (toPlain (t, x)) =
      r * (slope * Real.tanh t) * v k l := fun k l => by
    rw [flowOp_apply_real, show (fun a b => constantQuad v a b (toPlain (t, x))) = v from rfl, h]
    have hd : ∀ a b (z p : ℝ × (Fin 3 → ℝ)), dirDeriv z (constantQuad v a b) p = 0 :=
      fun a b z p => by
        show fderiv ℝ (fun _ => v a b) p z = 0
        simp
    refine Fin.cases ?_ (fun μ => ?_) k <;>
      simp [cylinderOp, timeDiff, spaceDiff, hd, toPlain] <;> ring
  have hv : ∀ k, fieldOf (flowOp (constantQuad v) k) t i x =
      (r * (slope * Real.tanh t)) • fieldOf (constantQuad v k) t i x := fun k => by
    simp only [fieldOf, if_pos hx, valueAt, he, ← map_smul ofEntries]
    exact congrArg ofEntries (funext fun l => rfl)
  exact ⟨hop.1.trans (hv 0), hop.2.trans (funext fun μ => hv μ.succ)⟩

/-- **Four eigenvalues rise through zero.** -/
theorem extendedHessian_rising (j : Fin 4) (t : ℝ) {i : atlas.Index} {x : Coord 3}
    (hx : x ∈ atlas.domain i) :
    (extendedHessian metric ([] : Perturbation atlas U w) L (path t)
        (pairOf (constantQuad (risingVector j)) t)).1 i x =
        (2 * (slope * Real.tanh t)) • (pairOf (constantQuad (risingVector j)) t).1 i x ∧
      (extendedHessian metric ([] : Perturbation atlas U w) L (path t)
        (pairOf (constantQuad (risingVector j)) t)).2 i x =
        (2 * (slope * Real.tanh t)) • (pairOf (constantQuad (risingVector j)) t).2 i x :=
  extendedHessian_constantQuad L (bracketMap_risingVector j) t hx

/-- **Eight eigenvalues fall through zero.** -/
theorem extendedHessian_falling (j : Fin 8) (t : ℝ) {i : atlas.Index} {x : Coord 3}
    (hx : x ∈ atlas.domain i) :
    (extendedHessian metric ([] : Perturbation atlas U w) L (path t)
        (pairOf (constantQuad (fallingVector j)) t)).1 i x =
        (-1 * (slope * Real.tanh t)) • (pairOf (constantQuad (fallingVector j)) t).1 i x ∧
      (extendedHessian metric ([] : Perturbation atlas U w) L (path t)
        (pairOf (constantQuad (fallingVector j)) t)).2 i x =
        (-1 * (slope * Real.tanh t)) • (pairOf (constantQuad (fallingVector j)) t).2 i x :=
  extendedHessian_constantQuad L (by rw [bracketMap_fallingVector, neg_one_smul]) t hx

/-- A path of sections that is constant in time has components bounded with all derivatives. -/
theorem isDecaying_component_const {θ : FrameZeroForm atlas} (hθ : bundle.IsZeroForm θ)
    (l : Fin 3) :
    IsDecaying 0 (component (fun _ => θ) l) ∧ IsSlicePeriodic (component (fun _ => θ) l) := by
  have hs : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => θ i p.2) (univ ×ˢ atlas.domain i) :=
    fun i => (hθ.1 i).comp contDiffOn_snd fun p hp => hp.2
  refine ⟨WebObstructed.isDecaying_component (fun _ => hθ) hs (fun i C hC hCi k => ?_) l,
    WebObstructed.isSlicePeriodic_component (fun _ => hθ) l⟩
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ atlas.domain i) := isOpen_univ.prod (atlas.isOpen_domain i)
  have hcont : ContinuousOn (iteratedFDeriv ℝ k fun p : ℝ × Coord 3 => θ i p.2)
      ((univ : Set ℝ) ×ˢ atlas.domain i) :=
    ((hs i).continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hopen.uniqueDiffOn).congr
      fun p hp => (iteratedFDerivWithin_of_isOpen k hopen hp).symm
  obtain ⟨c, hc⟩ := (isCompact_singleton.prod hC : IsCompact (({0} : Set ℝ) ×ˢ C))
    |>.exists_bound_of_continuousOn (hcont.mono (prod_mono (subset_univ _) hCi))
  refine ⟨c, fun t x hx => ?_⟩
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
  set f : ℝ × Coord 3 → End3 := fun p => θ i p.2 with hf
  have e : f = fun p => f (p + (-t, 0)) := funext fun p => by simp [hf]
  rw [e, iteratedFDeriv_comp_add_right]
  simpa using hc (0, x) ⟨rfl, hx⟩

/-- **Away from time zero the Hessian along the path has no kernel.** -/
theorem isNondegenerate_path {t : ℝ} (ht : t ≠ 0) :
    IsNondegenerate metric ([] : Perturbation atlas U w) L (path t) := by
  intro u hu₁ hu₂ h
  set F : Quadruples := fun k => component (slot (fun _ => u) k) with hFdef
  have hz : ∀ k, (slot (fun _ => u) k = fun _ => slot (fun _ => u) k t) ∧
      bundle.IsZeroForm (slot (fun _ => u) k t) := fun k => by
    refine Fin.cases ⟨rfl, hu₁⟩ (fun μ => ⟨rfl, WebObstructed.isOneForm_iff.1 hu₂ μ⟩) k
  have hF : ∀ k l, IsDecaying 0 (F k l) ∧ IsSlicePeriodic (F k l) := fun k l => by
    simp only [hFdef]
    rw [(hz k).1]
    exact isDecaying_component_const (hz k).2 l
  have hconst : ∀ k l (s : ℝ) (y : Fin 3 → ℝ), F k l (s, y) = F k l (t, y) := fun k l s y => by
    simp only [hFdef]
    rw [(hz k).1]
    rfl
  have hu : pairOf F = fun _ => u := by
    funext s
    refine Prod.ext (congrFun (WebObstructed.fieldOf_component
      (h := slot (fun _ => u) 0) fun _ => hu₁) s) (funext fun i => funext fun x => funext fun μ =>
        congrFun (congrFun (congrFun (WebObstructed.fieldOf_component
          (h := slot (fun _ => u) μ.succ)
          fun _ => WebObstructed.isOneForm_iff.1 hu₂ μ) s) i) x)
  have hop : ∀ k l y, flowOp F k l (t, y) = 0 := by
    intro k l y
    let z : Coord 3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm y
    have e : toPlain (t, z) = (t, y) := Prod.ext rfl
      ((EuclideanSpace.equiv (Fin 3) ℝ).apply_symm_apply y)
    have ha := agree_pairOf_path L (fun a b => (hF a b).1.1) t z z (self_mem_domain z)
    rw [hu, linearizedOperator_const] at ha
    have hf : fieldOf (flowOp F k) t z z = 0 := by
      refine Fin.cases ?_ (fun μ => ?_) k
      exacts [ha.1.symm.trans (h z z (self_mem_domain z)).1,
        congrFun (ha.2.symm.trans (h z z (self_mem_domain z)).2) μ]
    simp only [fieldOf, if_pos (self_mem_domain z)] at hf
    have := congrArg (TwistedTorus.coordinate l) hf
    simpa [valueAt, coordinate_ofEntries, e] using this
  have hs : slope * Real.tanh t ≠ 0 := mul_ne_zero slope_pos.ne' fun h0 => ht <| by
    rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h0
    exact Real.sinh_eq_zero.1 (h0.resolve_right (Real.cosh_pos t).ne')
  have hzero : ∀ n s, coeffVec (toComplex F) n s = 0 := by
    intro n
    have hi : ∀ s, coeffVec (toComplex F) n s = coeffVec (toComplex F) n t := fun s => by
      funext a b
      simp [coeffVec, sliceCoeff, toComplex, hconst a b s]
    intro s
    rw [hi]
    set c := coeffVec (toComplex F) n t with hc
    have he := coeffVec_flowOp le_rfl (toComplex_spec hF) n t
    rw [flowOp_toComplex fun a b => (hF a b).1.1,
      show coeffVec (toComplex (flowOp F)) n t = 0 from funext fun a => funext fun b => by
        simp [coeffVec, sliceCoeff, coeff, toComplex, hop],
      show coeffVec (toComplex F) n = fun _ => c from funext hi, deriv_const', zero_add,
      smallTerm] at he
    by_cases hn : n = 0
    · subst hn
      rw [symbolCLM_zero, zero_add, eq_comm, smul_eq_zero, or_iff_right hs] at he
      have h2 := bracketMap_bracketMap c
      rw [he, show bracketMap (0 : Mode) = 0 from map_zero (bracketLin ℂ), zero_add, eq_comm] at h2
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    · have hl := one_le_modeLength hn
      have hA : ‖symbolCLM (gradient n) c‖ ≤ 6 * slope * ‖c‖ := by
        rw [eq_neg_of_add_eq_zero_left he.symm, norm_neg]
        exact norm_smallTerm_le (fun _ => c) t
      have h3 := (norm_symbolCLM_le n (symbolCLM (gradient n) c)).trans
        (mul_le_mul_of_nonneg_left hA (by positivity))
      rw [symbolCLM_sq, norm_smul, Real.norm_of_nonneg (sq_nonneg _)] at h3
      refine norm_le_zero_iff.1 (le_of_mul_le_mul_left ?_ (mul_pos (by linarith : 0 < modeLength n)
        (show 0 < modeLength n - 18 * slope by norm_num [slope]; linarith)))
      rw [mul_zero]
      nlinarith
  have hFz : toComplex F = 0 := eq_of_coeffVec_eq
    (fun a b => ⟨((toComplex_spec hF) a b).1.1, ((toComplex_spec hF) a b).2⟩)
    (fun a b => ⟨contDiff_const, fun s x n => rfl⟩) fun n s => by
      rw [hzero]
      funext a b
      simp [coeffVec, sliceCoeff, coeff]
  have hF0 : F = 0 := funext fun a => funext fun b => funext fun p =>
    Complex.ofReal_injective (congrFun (congrFun (congrFun hFz a) b) p)
  have := congrFun hu t
  rw [hF0, pairOf_zero] at this
  exact this.symm

end GaugeAnalysis.WebSpectralFlow

end
