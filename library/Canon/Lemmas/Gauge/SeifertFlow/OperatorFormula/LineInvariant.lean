/-
The invariance of the star under a unit field that is a coordinate field.
-/
import Canon.Lemmas.Gauge.SeifertFlow.OperatorFormula.Affine
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold3.SolidTorusOrientation

/-!
# The star along a coordinate field

Let `φ` be coordinates in which the unit field is the constant vector `X` and the metric and the
orientation are constant along the lines of direction `X`.  At the points of these coordinates the
Lie derivative along the field is the derivative of the coefficients, so it commutes with the Hodge
star.

## Main results

* `Gauge.extDeriv_curry_add`: the Lie derivative along a constant vector on a normed space.
* `Gauge.FibreData.lie_apply_line`, `lieZero_apply_line`: the Lie derivative in the coordinates.
* `Gauge.FibreData.lie_star_line`, `lieZero_star_line`: the invariance.
-/

open Module Set Filter Topology Manifold3
open scoped Manifold ContDiff Bundle

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

/-- **The Lie derivative along a constant vector.** -/
theorem extDeriv_curry_add {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ} {γ : P → P [⋀^Fin (k + 1)]→L[ℝ] W} {p : P}
    (h : DifferentiableAt ℝ γ p) (X : P) (v : Fin (k + 1) → P) :
    _root_.extDeriv γ p (Matrix.vecCons X v) + _root_.extDeriv (fun q => (γ q).curryLeft X) p v =
      fderiv ℝ (fun q => γ q v) p X := by
  have hc : DifferentiableAt ℝ (fun q => (γ q).curryLeft X) p :=
    ((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := P) (F := W) (n := k))
      |>.toContinuousLinearMap.differentiableAt.comp p h).clm_apply (differentiableAt_const X)
  rw [_root_.extDeriv_apply h, _root_.extDeriv_apply hc, Fin.sum_univ_succ]
  have h0 : Fin.removeNth 0 (Matrix.vecCons X v) = v := by ext j; simp [Fin.removeNth]
  have hs : ∀ i : Fin (k + 1), Fin.removeNth i.succ (Matrix.vecCons X v) =
      Matrix.vecCons X (Fin.removeNth i v) := fun i => by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [Fin.removeNth]
  simp only [h0, hs, Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul,
    ContinuousAlternatingMap.curryLeft_apply_apply, Finset.sum_neg_distrib]
  abel

namespace FibreData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  (D : FibreData g o)
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {φ : P → M} {p X : P}

variable (W) in
/-- The calculus of the zero coefficient form. -/
abbrev zeroCalculus : CircleCalculus fun k => valuedForms (𝓡 3) M W k :=
  D.circleCalculus (W := W) D.twistedCurvature_zero Manifold.isSmoothForm_zero

variable (hφ : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, P) (𝓡 3) ∞ φ q)

include hφ in
omit [FiniteDimensional ℝ W] in
/-- The pull-back of a smooth form to the coordinates is differentiable. -/
theorem differentiableAt_pullback {k : ℕ} {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] W}
    (hβ : Manifold.IsSmoothForm (𝓡 3) β) :
    DifferentiableAt ℝ
      (show P → P [⋀^Fin k]→L[ℝ] W from Manifold.pullback 𝓘(ℝ, P) (𝓡 3) φ β) p := by
  have h := Manifold.contDiffWithinAt_formInChart_pullback hφ (hβ.contDiffWithinAt (φ p))
  rw [Manifold.formInChart_modelSpace] at h
  have h' := h.differentiableWithinAt (by simp)
  simp [chartAt_self_eq] at h'
  exact differentiableWithinAt_univ.1 h' 

variable (hX : ∀ᶠ q in 𝓝 p, mfderiv 𝓘(ℝ, P) (𝓡 3) φ q X = D.field (φ q))

include hφ hX in
/-- **The Lie derivative in the coordinates.** -/
theorem lie_apply_line (k : ℕ) (β : valuedForms (𝓡 3) M W (k + 1)) (v : Fin (k + 1) → P) :
    ((D.zeroCalculus W).lie k β).1 (φ p) (fun i => mfderiv 𝓘(ℝ, P) (𝓡 3) φ p (v i)) =
      fderiv ℝ (fun q => β.1 (φ q) (fun i => mfderiv 𝓘(ℝ, P) (𝓡 3) φ q (v i))) p X := by
  have hd : ∀ (j : ℕ) (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin j]→L[ℝ] W),
      twistedExtDeriv 0 η = Manifold.extDeriv (𝓡 3) η := fun j η => by
    funext x
    ext w
    simp [twistedExtDeriv, Manifold.wedgeOne_apply]
  change D.contractForm (k + 1) (twistedExtDeriv 0 β.1) (φ p) _ +
    twistedExtDeriv 0 (D.contractForm k β.1) (φ p) _ = _
  rw [hd, hd, contractForm_apply, ← hX.self_of_nhds]
  obtain ⟨γ, hγ⟩ : ∃ γ : P → P [⋀^Fin (k + 1)]→L[ℝ] W,
      γ = Manifold.pullback 𝓘(ℝ, P) (𝓡 3) φ β.1 := ⟨_, rfl⟩
  have h1 := Manifold.extDeriv_pullback_apply hφ (Manifold.IsSmoothForm.differentiableWithinAt
    β.2 (φ p))
  have h2 := Manifold.extDeriv_pullback_apply hφ (Manifold.IsSmoothForm.differentiableWithinAt
    (isSmoothForm_contractForm (D := D) finrank_euclideanSpace_fin (hasSmoothStar g o W) k
      β.1 β.2) (φ p))
  have he : Manifold.extDeriv 𝓘(ℝ, P)
      (Manifold.pullback 𝓘(ℝ, P) (𝓡 3) φ (D.contractForm k β.1)) p =
        Manifold.extDeriv 𝓘(ℝ, P) (M := P) (fun q => (γ q).curryLeft X) p :=
    Manifold.extDeriv_congr_of_eventuallyEq (hX.mono fun q hq => by
      ext w
      rw [hγ, Manifold.pullback_apply]
      refine (D.contractForm_apply _ _ _).trans ?_
      rw [← hq]
      refine (congrArg _ ?_).trans rfl
      funext j
      exact Fin.cases rfl (fun _ => rfl) j)
  have key := extDeriv_curry_add (γ := γ) (p := p)
    (hγ ▸ differentiableAt_pullback hφ β.2) X v
  rw [← Manifold.extDeriv_self (η := γ), ← Manifold.extDeriv_self
    (η := fun q => (γ q).curryLeft X), ← he, hγ, h1, h2] at key
  refine Eq.trans ?_ key
  refine congrArg₂ (· + ·) ?_ rfl
  refine congrArg (fun w : Fin (k + 2) → TangentSpace (𝓡 3) (φ p) =>
    Manifold.extDeriv (𝓡 3) β.1 (φ p) w) ?_
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

include hφ hX in
/-- **The Lie derivative of functions in the coordinates.** -/
theorem lieZero_apply_line (h : valuedForms (𝓡 3) M W 0) :
    ((D.zeroCalculus W).lieZero h).1 (φ p) ![] = fderiv ℝ (fun q => h.1 (φ q) ![]) p X := by
  have hd : twistedExtDeriv 0 h.1 = Manifold.extDeriv (𝓡 3) h.1 := by
    funext x
    ext w
    simp [twistedExtDeriv, Manifold.wedgeOne_apply]
  change D.contractForm 0 (twistedExtDeriv 0 h.1) (φ p) ![] = _
  rw [hd, contractForm_apply, ← hX.self_of_nhds]
  have h1 := Manifold.extDeriv_pullback_apply hφ
    (Manifold.IsSmoothForm.differentiableWithinAt h.2 (φ p))
  obtain ⟨γ, hγ⟩ : ∃ γ : P → P [⋀^Fin 0]→L[ℝ] W,
      γ = Manifold.pullback 𝓘(ℝ, P) (𝓡 3) φ h.1 := ⟨_, rfl⟩
  have hdiff : DifferentiableAt ℝ γ p := hγ ▸ differentiableAt_pullback hφ h.2
  have key := _root_.extDeriv_apply hdiff ![X]
  rw [← Manifold.extDeriv_self (η := γ), hγ, h1, Fin.sum_univ_one] at key
  refine (Eq.trans ?_ key).trans ?_
  · refine congrArg (fun w : Fin 1 → TangentSpace (𝓡 3) (φ p) =>
      Manifold.extDeriv (𝓡 3) h.1 (φ p) w) ?_
    funext j
    fin_cases j
    rfl
  · simp only [Fin.val_zero, pow_zero, one_smul]
    exact congrArg (fun f => fderiv ℝ f p X) (funext fun q =>
      congrArg (fun w : Fin 0 → TangentSpace (𝓡 3) (φ q) => h.1 (φ q) w)
        (funext fun j => j.elim0))

end FibreData

section Line

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  (D : FibreData g o)
  {φ : ℝ × ℂ → M} {p X : ℝ × ℂ}

variable (hp : ∀ s : ℝ, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      stdOrientationRealComplex).PreservesAt o φ (p + s • X))
  (hg : ∀ (s : ℝ) (u v : ℝ × ℂ), g.inner (φ (p + s • X))
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) φ (p + s • X) u) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) φ (p + s • X) v) =
    g.inner (φ p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) φ p u) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) φ p v))

include D hp hg in
/-- A constant family of vectors which is a positive orthonormal frame along the line. -/
theorem exists_frame_line : ∃ u : Fin 3 → ℝ × ℂ, ∀ s : ℝ,
    ∃ F : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (φ (p + s • X))),
      (∀ i j, g.inner (φ (p + s • X)) (F i) (F j) = if i = j then 1 else 0) ∧
      (F.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        o.toFun (φ (p + s • X)) ∧
      ∀ i, F i = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) φ (p + s • X) (u i) := by
  have h0 : p + (0 : ℝ) • X = p := by simp
  obtain ⟨A₀, hA₀, hAo₀⟩ := h0 ▸ hp 0
  obtain ⟨B, hB, hBo, -⟩ := D.exists_frame finrank_euclideanSpace_fin (φ p)
  let A₀' : (ℝ × ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := A₀
  let B' : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := B
  let b : Basis (Fin 3) ℝ (ℝ × ℂ) := B'.map A₀'.symm
  have h3 : 3 = finrank ℝ (ℝ × ℂ) := by simp
  have hr : ∀ (A : (ℝ × ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)),
      ((b.map A).reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (finCongr A.finrank_eq)
          (_root_.Orientation.map (Fin (finrank ℝ (ℝ × ℂ))) A
            (b.reindex (finCongr h3)).orientation) := fun A => by
    rw [← Basis.orientation_map, ← Basis.orientation_reindex]
    congr 1
    exact Basis.eq_of_apply_eq fun i => by simp
  have hb : b.map A₀' = B' := Basis.eq_of_apply_eq fun i => by simp [b]
  have hstd : (b.reindex (finCongr h3)).orientation = stdOrientationRealComplex := by
    have hAo' : _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (finCongr A₀'.finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ (ℝ × ℂ))) A₀' stdOrientationRealComplex) =
          (o.toFun (φ p) : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
            (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))) := hAo₀
    have h := hr A₀'
    rw [hb] at h
    exact (_root_.Orientation.map (Fin (finrank ℝ (ℝ × ℂ))) A₀').injective
      ((_root_.Orientation.reindex ℝ _ (finCongr A₀'.finrank_eq)).injective
        (h.symm.trans (hBo.trans hAo'.symm)))
  refine ⟨b, fun s => ?_⟩
  obtain ⟨A, hA, hAo⟩ := hp s
  let A' : (ℝ × ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := A
  refine ⟨b.map A', fun i j => ?_, ?_, fun i => hA (b i)⟩
  · refine Eq.trans (congrArg₂ (fun v w : EuclideanSpace ℝ (Fin 3) =>
      g.inner (φ (p + s • X)) v w) (hA (b i)) (hA (b j))) ((hg s (b i) (b j)).trans ?_)
    refine Eq.trans (congrArg₂ (fun v w : EuclideanSpace ℝ (Fin 3) => g.inner (φ p) v w)
      ((hA₀ (b i)).symm.trans ?_) ((hA₀ (b j)).symm.trans ?_)) (hB i j)
    · exact congrArg (fun c : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) => c i) hb
    · exact congrArg (fun c : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) => c j) hb
  · have hAo' : _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (finCongr A'.finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ (ℝ × ℂ))) A' stdOrientationRealComplex) =
          (o.toFun (φ (p + s • X)) : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
            (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))) := hAo
    rw [← hstd] at hAo'
    exact (hr A').trans hAo'

namespace FibreData

variable (hφ : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ φ q)
  (hX : ∀ᶠ q in 𝓝 p, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) φ q X = D.field (φ q))

include hφ in
omit hp hg hX in
omit [FiniteDimensional ℝ W] in
/-- Two functions of the coefficients which agree along the line have equal derivatives along
it. -/
theorem fderiv_eq_of_eqOn_line {k l : ℕ} {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] W}
    {β' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin l]→L[ℝ] W}
    (hβ : Manifold.IsSmoothForm (𝓡 3) β) (hβ' : Manifold.IsSmoothForm (𝓡 3) β')
    (v : Fin k → ℝ × ℂ) (v' : Fin l → ℝ × ℂ)
    (h : ∀ s : ℝ, β (φ (p + s • X)) (fun i => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) φ (p + s • X) (v i)) =
      β' (φ (p + s • X)) (fun i => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) φ (p + s • X) (v' i))) :
    fderiv ℝ (fun q => β (φ q) (fun i => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) φ q (v i))) p X =
      fderiv ℝ (fun q => β' (φ q) (fun i => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) φ q (v' i))) p X := by
  have h1 : DifferentiableAt ℝ
      (fun q => β (φ q) (fun i => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) φ q (v i))) p :=
    (differentiableAt_pullback hφ hβ).continuousAlternatingMap_apply_const v
  have h2 : DifferentiableAt ℝ
      (fun q => β' (φ q) (fun i => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) φ q (v' i))) p :=
    (differentiableAt_pullback hφ hβ').continuousAlternatingMap_apply_const v'
  rw [← h1.lineDeriv_eq_fderiv, ← h2.lineDeriv_eq_fderiv]
  exact congrArg (fun f => deriv f 0) (funext h)

include hp hg hφ hX in
/-- **The Lie derivative commutes with the star on one-forms** along the line. -/
theorem lie_star_line (a : valuedForms (𝓡 3) M W 1) :
    ((D.zeroCalculus W).lie 1 ((D.zeroCalculus W).star 1 2 a)).1 (φ p) =
      ((D.zeroCalculus W).star 1 2 ((D.zeroCalculus W).lie 0 a)).1 (φ p) := by
  obtain ⟨u, hu⟩ := exists_frame_line D hp hg
  have h0 : p + (0 : ℝ) • X = p := by simp
  obtain ⟨F, hF, hFo, hFu⟩ := h0 ▸ hu 0
  refine ext_two F fun i => ?_
  refine Eq.trans ?_ ((Manifold.hodgeStar_one_form_apply_orthonormal_basis g o
    finrank_euclideanSpace_fin F hF hFo ((D.zeroCalculus W).lie 0 a).1 i).symm)
  have e2 : (![F (i + 1), F (i + 2)] : Fin 2 → TangentSpace (𝓡 3) (φ p)) =
      fun j => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) φ p (![u (i + 1), u (i + 2)] j) := by
    funext j; fin_cases j <;> exact hFu _
  have e1 : (![F i] : Fin 1 → TangentSpace (𝓡 3) (φ p)) =
      fun j => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) φ p (![u i] j) := by
    funext j; fin_cases j; exact hFu _
  rw [e2, e1, D.lie_apply_line hφ hX, D.lie_apply_line hφ hX]
  refine fderiv_eq_of_eqOn_line hφ ((D.zeroCalculus W).star 1 2 a).2 a.2 _ _ fun s => ?_
  obtain ⟨G, hG, hGo, hGu⟩ := hu s
  refine Eq.trans ?_ ((Manifold.hodgeStar_one_form_apply_orthonormal_basis g o
    finrank_euclideanSpace_fin G hG hGo a.1 i).trans ?_)
  · exact congrArg _ (funext fun j => by fin_cases j <;> exact (hGu _).symm)
  · exact congrArg _ (funext fun j => by fin_cases j; exact hGu _)

include hp hg hφ hX in
/-- **The Lie derivative commutes with the star on three-forms** along the line. -/
theorem lieZero_star_line (b : valuedForms (𝓡 3) M W 3) :
    ((D.zeroCalculus W).lieZero ((D.zeroCalculus W).star 3 0 b)).1 (φ p) =
      ((D.zeroCalculus W).star 3 0 ((D.zeroCalculus W).lie 2 b)).1 (φ p) := by
  obtain ⟨u, hu⟩ := exists_frame_line D hp hg
  have h0 : p + (0 : ℝ) • X = p := by simp
  obtain ⟨F, hF, hFo, hFu⟩ := h0 ▸ hu 0
  refine ext_zero ?_
  refine Eq.trans ?_ ((Manifold.hodgeStar_three_form_apply_orthonormal_basis g o
    finrank_euclideanSpace_fin F hF hFo ((D.zeroCalculus W).lie 2 b).1).symm)
  have e3 : (![F 0, F 1, F 2] : Fin 3 → TangentSpace (𝓡 3) (φ p)) =
      fun j => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) φ p (u j) := by
    funext j; fin_cases j <;> exact hFu _
  rw [D.lieZero_apply_line hφ hX, e3, D.lie_apply_line hφ hX]
  have e0 : ∀ q, (![] : Fin 0 → TangentSpace (𝓡 3) (φ q)) =
      fun j => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) φ q ((![] : Fin 0 → ℝ × ℂ) j) := fun q =>
    funext fun j => j.elim0
  simp only [e0]
  refine fderiv_eq_of_eqOn_line hφ ((D.zeroCalculus W).star 3 0 b).2 b.2 _ _ fun s => ?_
  obtain ⟨G, hG, hGo, hGu⟩ := hu s
  rw [← e0]
  refine (Manifold.hodgeStar_three_form_apply_orthonormal_basis g o
    finrank_euclideanSpace_fin G hG hGo b.1).trans ?_
  exact congrArg _ (funext fun j => by fin_cases j <;> exact hGu _)

end FibreData

end Line

end Gauge

end
