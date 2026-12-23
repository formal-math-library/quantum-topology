/-
Constant forms at the constant connection on the flat torus.
-/
import Canon.Lemmas.InstantonFloer.Admissible.TorusKernel

/-!
# Constant forms on the flat torus

The constant connection on the trivial bundle of the flat torus is irreducible.  The constant forms
annihilated by its adjoint, their brackets and the sections with these as Laplacian are computed,
as are the integrals of constant top forms.
-/

open scoped Manifold ContDiff
open Set Module
open InstantonWeb

noncomputable section

namespace InstantonFloer.Admissible.TorusModel

/-- The standard orientation of the torus. -/
abbrev standard : Manifold.Orientation (𝓡 3) Torus := Manifold.FlatTorus.orientation 3

/-- The coordinate frame of a chart is positive. -/
theorem frameSign_chart (i : atlas.Index) (x : Coord 3) :
    Manifold.frameSign (standard.toFun (atlas.chart i x)) (fun k =>
      mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (atlas.chart i) x
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ))) = 1 := by
  set e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
  have he : ⇑e = fun k =>
      EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ) := by
    funext k
    simp [e]
  exact if_pos ⟨e, he.trans (funext fun k => (congrFun (chartFrame_eq i x)
    (Fin.cast finrank_euclideanSpace_fin k)).symm), Basis.orientation_reindex _ _⟩

/-- The integral of a top form with the constant value `r` on the coordinate frames. -/
theorem integral_of_apply_chart {Ω : (p : Torus) → TangentSpace (𝓡 3) p [⋀^Fin 3]→L[ℝ] ℝ} {r : ℝ}
    (h : ∀ i, ∀ x ∈ atlas.domain i, Ω (atlas.chart i x) (fun k =>
      mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (atlas.chart i) x (EuclideanSpace.single k 1)) = r) :
    Manifold.integral (𝓡 3) standard Ω = r := by
  have hd : Ω = fun _ : Torus => r • Manifold.spaceVolume := funext fun p =>
    (form_on_frames_iff (ρ := fun _ _ => r) (fun _ _ _ => rfl) p (Ω p)).1 fun i x hx e => by
      subst e
      exact h i x hx
  rw [hd, integral_smul_spaceVolume]

/-- A top form with the constant value `r` on the coordinate frames. -/
theorem exists_apply_chart (r : ℝ) : ∃ Ω : (p : Torus) → TangentSpace (𝓡 3) p [⋀^Fin 3]→L[ℝ] ℝ,
    ∀ i, ∀ x ∈ atlas.domain i, Ω (atlas.chart i x) (fun k =>
      mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (atlas.chart i) x (EuclideanSpace.single k 1)) = r :=
  ⟨fun _ => r • Manifold.spaceVolume, fun i x hx =>
    (form_on_frames_iff (ρ := fun _ _ => r) (fun _ _ _ => rfl) (atlas.chart i x) _).2 rfl i x hx
      rfl⟩

/-- A constant one-form is smooth and closed. -/
theorem isClosed_coordForm (l : Fin 3) (c : ℝ) :
    Manifold.IsSmoothForm (𝓡 3) (coordForm l c) ∧ Manifold.extDeriv (𝓡 3) (coordForm l c) = 0 := by
  have h : Manifold.FlatTorus.pullback (coordForm l c) = fun _ =>
      ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)
        (c • EuclideanSpace.proj l) := rfl
  refine ⟨(Manifold.FlatTorus.isSmoothForm_iff _).2 (h ▸ contDiff_const),
    Manifold.FlatTorus.pullback_injective ?_⟩
  rw [Manifold.FlatTorus.pullback_extDeriv, h, Manifold.FlatTorus.pullback_zero]
  funext x
  rw [_root_.extDeriv, fderiv_fun_const]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ _ ℝ)

/-- The product with `c dx_l` in the charts. -/
theorem sum_coordForm_mul (l : Fin 3) (c : ℝ) (w : Fin 3 → ℝ) (i : atlas.Index) (x : Coord 3) :
    ∑ k, coordForm l c (atlas.chart i x) (fun _ => mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (atlas.chart i) x
      (EuclideanSpace.single k 1)) * w k = c * w l := by
  simp [coordForm_apply]

/-- The one-form `cos (2π x₀) dx₁`. -/
def waveForm (p : Torus) : TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] ℝ :=
  coordForm 1 (AddCircle.toCircle ((show UnitAddTorus (Fin 3) from p) 0) : ℂ).re p

theorem pullback_waveForm :
    Manifold.FlatTorus.pullback waveForm = fun x => Real.cos (2 * Real.pi * x 0) •
      ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)
        (EuclideanSpace.proj 1) := by
  funext x
  have h : (AddCircle.toCircle ((show UnitAddTorus (Fin 3) from Manifold.FlatTorus.proj x) 0) :
      ℂ).re = Real.cos (2 * Real.pi * x 0) := by
    rw [show (show UnitAddTorus (Fin 3) from Manifold.FlatTorus.proj x) 0 =
      ((x 0 : ℝ) : AddCircle (1 : ℝ)) from rfl, AddCircle.toCircle_apply_mk, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, div_one]
  rw [Manifold.FlatTorus.pullback, waveForm, h]
  exact ContinuousAlternatingMap.ext fun v => rfl

theorem isSmoothForm_waveForm : Manifold.IsSmoothForm (𝓡 3) waveForm := by
  rw [Manifold.FlatTorus.isSmoothForm_iff, pullback_waveForm]
  fun_prop

/-- It is not closed. -/
theorem extDeriv_waveForm_ne_zero : Manifold.extDeriv (𝓡 3) waveForm ≠ 0 := by
  intro h
  have h2 := congrArg Manifold.FlatTorus.pullback h
  rw [Manifold.FlatTorus.pullback_extDeriv, pullback_waveForm,
    Manifold.FlatTorus.pullback_zero] at h2
  set y : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 / 4)
  have h3 := congrArg (fun f : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ =>
    f ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]) (congrFun h2 y)
  have h4 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => Real.cos (2 * Real.pi * x 0))
      (-Real.sin (2 * Real.pi * y 0) • (2 * Real.pi) • EuclideanSpace.proj (0 : Fin 3)) y :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := y)).const_mul _).cos
  have h5 : (Fin.removeNth 1 ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] 0 :
      EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 0 1 := rfl
  rw [_root_.extDeriv_apply (by fun_prop)] at h3
  have h6 : Real.sin (2 * Real.pi * y 0) = 1 := by
    rw [show 2 * Real.pi * y 0 = Real.pi / 2 by simp [y]; ring, Real.sin_pi_div_two]
  simp [h5, h4.fderiv, h6] at h3

/-- The product connection is a connection. -/
theorem isConnection_zero : bundle.IsConnection 0 := by
  have h0 : constOne (fun _ => so3 0 0 0) = 0 := funext fun i => funext fun x => funext fun μ => by
    simp [constOne, so3_zero]
  obtain ⟨h1, h2, h3, h4⟩ := isOneForm_constOne fun _ => star_so3 0 0 0
  rw [h0] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, fun i j U ψ hl r hr hf μ => by
    simpa [bundle, pderiv] using h4 i j U ψ hl r hr hf μ⟩

/-- Only the zero section is parallel for the constant connection. -/
theorem eq_zero_of_parallel {θ : FrameZeroForm atlas} (hθ : bundle.IsZeroForm θ)
    (h : ∀ i, ∀ x ∈ atlas.domain i, covDeriv connection θ i x = 0) : θ = 0 :=
  eq_zero_of_covAdjoint_covDeriv hθ fun i x hx => by
    rw [covAdjoint_of_eq (v := 0) (fun y hy μ => congrFun (h i y hy) μ) hx]
    simp

/-- The constant one-form with the components `v`, which are the vectors `v μ` of `so(3)`. -/
def constForm (v : Fin 3 → Fin 3 → ℝ) : FrameOneForm atlas :=
  constOne fun μ => so3 (v μ 0) (v μ 1) (v μ 2)

/-- Those constant forms with `d_B^* v = 0`. -/
def IsCoclosed (v : Fin 3 → Fin 3 → ℝ) : Prop :=
  v 1 2 = 0 ∧ v 0 2 = 0 ∧ v 0 1 = v 1 0

theorem isOneForm_constForm (v : Fin 3 → Fin 3 → ℝ) : bundle.IsOneForm (constForm v) :=
  isOneForm_constOne fun _ => star_so3 _ _ _

theorem constForm_apply (v : Fin 3 → Fin 3 → ℝ) {i : atlas.Index} {x : Coord 3}
    (hx : x ∈ atlas.domain i) (μ : Fin 3) :
    constForm v i x μ = so3 (v μ 0) (v μ 1) (v μ 2) :=
  constOne_apply _ hx μ

theorem covAdjoint_constForm {v : Fin 3 → Fin 3 → ℝ} (hv : IsCoclosed v) {i : atlas.Index}
    {x : Coord 3} (hx : x ∈ atlas.domain i) :
    covAdjoint metric connection (constForm v) i x = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := hv
  rw [covAdjoint_of_eq (fun y hy μ => constForm_apply v hy μ) hx]
  simp only [connection_apply hx, Fin.sum_univ_three, components, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, bracket_so3, add_so3, neg_so3]
  rw [← so3_zero]
  congr 1 <;> simp [h₁, h₂, h₃]

/-- A coclosed constant form differs from itself by an exact form, which is zero. -/
theorem exists_horizontal_constForm {v : Fin 3 → Fin 3 → ℝ} (hv : IsCoclosed v) :
    ∃ θ, bundle.IsZeroForm θ ∧ ∀ i, ∀ x ∈ atlas.domain i,
      (∀ μ, constForm v i x μ = constForm v i x μ - covDeriv connection θ i x μ) ∧
        covAdjoint metric connection (constForm v) i x = 0 :=
  ⟨constZero (so3 0 0 0), isZeroForm_constZero (star_so3 _ _ _), fun i x hx =>
    ⟨fun μ => by simp [covDeriv_constZero _ _ hx, so3_zero], covAdjoint_constForm hv hx⟩⟩

/-- The three components of `∑ [v_μ, u_μ]`. -/
def bracketSum (v u : Fin 3 → Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  ∑ μ, (v μ (k + 1) * u μ (k + 2) - v μ (k + 2) * u μ (k + 1))

theorem sum_gram_bracket_constForm (v u : Fin 3 → Fin 3 → ℝ) {i : atlas.Index} {x : Coord 3}
    (hx : x ∈ atlas.domain i) :
    ∑ μ, ∑ ν, (metric.gram i x)⁻¹ μ ν •
        (constForm v i x μ * constForm u i x ν - constForm u i x ν * constForm v i x μ) =
      so3 (bracketSum v u 0) (bracketSum v u 1) (bracketSum v u 2) := by
  simp [gram_metric, constForm_apply _ hx, Matrix.one_apply, Fin.sum_univ_three, bracket_so3,
    add_so3, bracketSum, InstantonWeb.FlatModel.zero_smul_end]
  ring_nf

/-- The constant section whose Laplacian is `-2 ∑ [v_μ, u_μ]`. -/
def verticalValue (v u : Fin 3 → Fin 3 → ℝ) : FrameZeroForm atlas :=
  constZero (so3 (-2 * bracketSum v u 0) (-2 * bracketSum v u 1) (-bracketSum v u 2))

theorem covAdjoint_covDeriv_verticalValue (v u : Fin 3 → Fin 3 → ℝ) {i : atlas.Index}
    {x : Coord 3} (hx : x ∈ atlas.domain i) :
    covAdjoint metric connection (covDeriv connection (verticalValue v u)) i x =
      (-2 : ℝ) • so3 (bracketSum v u 0) (bracketSum v u 1) (bracketSum v u 2) := by
  rw [smul_so3]
  exact (covAdjoint_covDeriv_so3 _ _ _ hx).trans (by ring_nf)

/-- Coclosed forms are coclosed for the metric of twice the lengths. -/
theorem exists_horizontal_wideMetric {v : Fin 3 → Fin 3 → ℝ} (hv : IsCoclosed v) :
    ∃ θ, bundle.IsZeroForm θ ∧ ∀ i, ∀ x ∈ atlas.domain i,
      (∀ μ, constForm v i x μ = constForm v i x μ - covDeriv connection θ i x μ) ∧
        covAdjoint wideMetric connection (constForm v) i x = 0 := by
  obtain ⟨θ, hθ, h⟩ := exists_horizontal_constForm hv
  refine ⟨θ, hθ, fun i x hx => ⟨(h i x hx).1, ?_⟩⟩
  rw [covAdjoint_wideMetric, (h i x hx).2, InstantonWeb.FlatModel.smul_zero_end]

/-- The same section is the curvature for the metric of twice the lengths. -/
theorem covAdjoint_covDeriv_wideMetric (v u : Fin 3 → Fin 3 → ℝ) {i : atlas.Index}
    {x : Coord 3} (hx : x ∈ atlas.domain i) :
    covAdjoint wideMetric connection (covDeriv connection (verticalValue v u)) i x =
      (-2 : ℝ) • ∑ μ, ∑ ν, (wideMetric.gram i x)⁻¹ μ ν •
        (constForm v i x μ * constForm u i x ν - constForm u i x ν * constForm v i x μ) := by
  have h : ∑ μ, ∑ ν, (wideMetric.gram i x)⁻¹ μ ν •
      (constForm v i x μ * constForm u i x ν - constForm u i x ν * constForm v i x μ) =
        (4 : ℝ)⁻¹ • so3 (bracketSum v u 0) (bracketSum v u 1) (bracketSum v u 2) := by
    rw [← sum_gram_bracket_constForm v u hx]
    simp [inv_gram_wideMetric, gram_metric, Matrix.one_apply, Fin.sum_univ_three,
      InstantonWeb.FlatModel.zero_smul_end]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [add_apply, sub_apply, smul_apply]
    module
  rw [covAdjoint_wideMetric, covAdjoint_covDeriv_verticalValue v u hx, h, smul_comm]

/-- The zero form has the adjoint zero at every connection. -/
theorem covAdjoint_zero (B : FrameOneForm atlas) {b : FrameOneForm atlas} {i : atlas.Index}
    {x : Coord 3} (hx : x ∈ atlas.domain i) (hb : ∀ y ∈ atlas.domain i, ∀ μ, b i y μ = 0) :
    covAdjoint metric B b i x = 0 := by
  rw [covAdjoint_of_eq (v := fun _ => 0) hb hx]
  simp

/-- The direction of the infinitesimal gauge transformation by a constant section. -/
def gaugeDirection (a b c : ℝ) : FrameOneForm atlas :=
  constOne fun μ => components μ * so3 a b c - so3 a b c * components μ

theorem isOneForm_gaugeDirection (a b c : ℝ) : bundle.IsOneForm (gaugeDirection a b c) := by
  refine isOneForm_constOne fun μ => ?_
  fin_cases μ <;> simp [components, bracket_so3, star_so3]

theorem gaugeDirection_apply (a b c : ℝ) {i : atlas.Index} {x : Coord 3}
    (hx : x ∈ atlas.domain i) (μ : Fin 3) :
    gaugeDirection a b c i x μ = covDeriv connection (constZero (so3 a b c)) i x μ := by
  simp [gaugeDirection, constOne_apply _ hx, covDeriv_constZero _ _ hx, connection_apply hx]

/-- Four coclosed constant forms: `(0, 0, e₀)`, `(0, 0, e₁)`, `(e₀, 0, 0)`, `(e₁, e₀, 0)`. -/
def direction : Fin 4 → Fin 3 → Fin 3 → ℝ :=
  ![![![0, 0, 0], ![0, 0, 0], ![1, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]],
    ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]]]

theorem isCoclosed_direction (k : Fin 4) : IsCoclosed (direction k) := by
  fin_cases k <;> simp [IsCoclosed, direction]

end InstantonFloer.Admissible.TorusModel
