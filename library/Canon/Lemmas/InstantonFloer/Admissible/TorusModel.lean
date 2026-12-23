/-
The flat three-torus as a bifold with a constant irreducible connection.
-/
import Canon.Manifold.Integral
import Canon.Manifold.SolidAngle
import Canon.Lemmas.InstantonFloer.Admissible.TorusAtlas
import Canon.Lemmas.Manifold.Integral.ModelSpace
import Mathlib.Tactic

/-!
# A constant connection on the flat torus

The trivial bundle on the flat torus.  Constant components give connections, forms and sections, on
which the covariant derivative and its adjoint are brackets.  The connection with the
components the first two generators of `so(3)` and zero is irreducible.  Also, integrals of
constant densities.
-/

open scoped Manifold ContDiff Matrix Topology
open Set Filter MeasureTheory
open InstantonWeb InstantonWeb.FlatModel

noncomputable section

namespace InstantonFloer.Admissible.TorusModel

theorem star_so3 (a b c : ℝ) : star (so3 a b c) = -so3 a b c := by
  rw [so3, ofMatrix, ← map_star, ← map_neg]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem neg_so3 (a b c : ℝ) : -so3 a b c = so3 (-a) (-b) (-c) := by
  rw [so3, so3, ofMatrix, ofMatrix, ← map_neg]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem add_so3 (a b c a' b' c' : ℝ) :
    so3 a b c + so3 a' b' c' = so3 (a + a') (b + b') (c + c') := by
  rw [so3, so3, so3, ofMatrix, ofMatrix, ofMatrix, ← map_add]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem smul_so3 (r a b c : ℝ) : r • so3 a b c = so3 (r * a) (r * b) (r * c) := by
  rw [so3, so3, ofMatrix, ofMatrix, ← map_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The bracket of `so(3)` is the cross product. -/
theorem bracket_so3 (a b c a' b' c' : ℝ) :
    so3 a b c * so3 a' b' c' - so3 a' b' c' * so3 a b c =
      so3 (b * c' - c * b') (c * a' - a * c') (a * b' - b * a') := by
  simp only [so3, ofMatrix]
  rw [← map_mul (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)),
    ← map_mul (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)), ← map_sub]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The inner product of `so(3)` is that of the vectors. -/
theorem innerEnd_so3 (a b c a' b' c' : ℝ) :
    innerEnd (so3 a b c) (so3 a' b' c') = a * a' + b * b' + c * c' := by
  simp [innerEnd, so3, PiLp.inner_apply, ofMatrix_apply, Fin.sum_univ_three]
  ring

theorem so3_injective {a b c a' b' c' : ℝ} (h : so3 a b c = so3 a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have h1 := congrArg (fun f => innerEnd f (so3 1 0 0)) h
  have h2 := congrArg (fun f => innerEnd f (so3 0 1 0)) h
  have h3 := congrArg (fun f => innerEnd f (so3 0 0 1)) h
  simp [innerEnd_so3] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- The trivial bundle. -/
def bundle : BifoldBundle atlas where
  transition _ _ _ _ := 1
  isRotation _ _ _ _ _ _ _ := isRotation_one
  transition_self _ _ _ := rfl
  transition_comp _ _ _ _ _ _ _ _ _ _ _ := one_mul 1
  exists_extension _ _ _ _ _ := ⟨fun _ => 1, contDiffOn_const, fun _ _ _ => rfl⟩
  nontrivial_action _ _ _ _ hs hs' := absurd (mem_signGroup_empty.1 hs) hs'

open Classical in
/-- The one-form with constant components. -/
def constOne (v : Fin 3 → End3) : FrameOneForm atlas :=
  fun i x μ => if x ∈ atlas.domain i then v μ else 0

open Classical in
/-- The constant section. -/
def constZero (a : End3) : FrameZeroForm atlas :=
  fun i x => if x ∈ atlas.domain i then a else 0

variable {i : atlas.Index} {x : Coord 3}

theorem constOne_apply (v : Fin 3 → End3) (hx : x ∈ atlas.domain i) (μ : Fin 3) :
    constOne v i x μ = v μ :=
  if_pos hx

theorem constZero_apply (a : End3) (hx : x ∈ atlas.domain i) : constZero a i x = a := if_pos hx

theorem isOneForm_constOne {v : Fin 3 → End3} (hv : ∀ μ, star (v μ) = -v μ) :
    bundle.IsOneForm (constOne v) := by
  refine ⟨fun i μ => contDiffOn_const.congr fun x hx => constOne_apply v hx μ,
    fun i x hx => funext fun μ => if_neg hx, fun i x μ => ?_, fun i j U ψ hl r hr _ μ => ?_⟩
  · by_cases hx : x ∈ atlas.domain i
    · rw [constOne_apply v hx, hv]
    · simp only [constOne, if_neg hx]
      rw [star_zero_end, neg_zero]
  · simp [bundle, jacobian_lift hl hr, constOne_apply v (hl.2.1 hr), Matrix.one_apply,
      constOne_apply v (hl.2.2.1 hr), ite_smul, zero_smul_end]

theorem isZeroForm_constZero {a : End3} (ha : star a = -a) :
    bundle.IsZeroForm (constZero a) := by
  refine ⟨fun i => contDiffOn_const.congr fun x hx => constZero_apply a hx,
    fun i x hx => if_neg hx, fun i x => ?_, fun i j U ψ hl r hr _ => ?_⟩
  · by_cases hx : x ∈ atlas.domain i
    · rw [constZero_apply a hx, ha]
    · simp only [constZero, if_neg hx]
      rw [star_zero_end, neg_zero]
  · simp [bundle, constZero_apply a (hl.2.1 hr), constZero_apply a (hl.2.2.1 hr)]

/-- A function constant on a chart has derivative zero there. -/
theorem pderiv_eq_zero {f : Coord 3 → End3} {a : End3} (h : ∀ y ∈ atlas.domain i, f y = a)
    (hx : x ∈ atlas.domain i) (μ : Fin 3) : pderiv μ f x = 0 := by
  have e : f =ᶠ[𝓝 x] fun _ => a := by
    filter_upwards [(atlas.isOpen_domain i).mem_nhds hx] with y hy
    exact h y hy
  simp [pderiv, e.fderiv_eq]

/-- The adjoint on a form that is constant on a chart. -/
theorem covAdjoint_of_eq {B b : FrameOneForm atlas} {v : Fin 3 → End3}
    (hb : ∀ y ∈ atlas.domain i, ∀ μ, b i y μ = v μ) (hx : x ∈ atlas.domain i) :
    covAdjoint metric B b i x = -∑ μ, (B i x μ * v μ - v μ * B i x μ) := by
  have h : ∀ μ, pderiv μ (raised metric b i μ) x = 0 := fun μ =>
    pderiv_eq_zero (fun y hy => (raised_metric b i μ y).trans (hb y hy μ)) hx μ
  simp [covAdjoint, h, raised_metric, gram_metric, hb x hx]

/-- The derivative of a constant section. -/
theorem covDeriv_constZero (B : FrameOneForm atlas) (a : End3) (hx : x ∈ atlas.domain i)
    (μ : Fin 3) : covDeriv B (constZero a) i x μ = B i x μ * a - a * B i x μ := by
  simp [covDeriv, pderiv_eq_zero (fun y hy => constZero_apply a hy) hx μ, constZero_apply a hx]

/-- The components of the connection. -/
def components : Fin 3 → End3 := ![so3 1 0 0, so3 0 1 0, so3 0 0 0]

/-- The irreducible connection. -/
def connection : FrameOneForm atlas := constOne components

theorem isConnection_connection : bundle.IsConnection connection := by
  obtain ⟨h1, h2, h3, h4⟩ := isOneForm_constOne
    (show ∀ μ, star (components μ) = -components μ by
      intro μ; fin_cases μ <;> exact star_so3 _ _ _)
  exact ⟨h1, h2, h3, fun i j U ψ hl r hr hf μ => by
    simpa [bundle, pderiv, connection] using h4 i j U ψ hl r hr hf μ⟩

theorem connection_apply (hx : x ∈ atlas.domain i) (μ : Fin 3) :
    connection i x μ = components μ :=
  constOne_apply _ hx μ

/-- The curvature of the connection. -/
theorem curvature_connection (hx : x ∈ atlas.domain i) (μ ν : Fin 3) :
    curvature connection i x μ ν =
      components μ * components ν - components ν * components μ := by
  simp [curvature, connection_apply hx,
    pderiv_eq_zero (fun y hy => connection_apply hy ν) hx μ,
    pderiv_eq_zero (fun y hy => connection_apply hy μ) hx ν]

/-- The Laplacian of the connection on constant sections. -/
theorem covAdjoint_covDeriv_so3 (a b c : ℝ) (hx : x ∈ atlas.domain i) :
    covAdjoint metric connection (covDeriv connection (constZero (so3 a b c))) i x =
      so3 a b (2 * c) := by
  rw [covAdjoint_of_eq (v := fun μ => components μ * so3 a b c - so3 a b c * components μ)
    (fun y hy μ => by rw [covDeriv_constZero _ _ hy, connection_apply hy]) hx]
  simp only [connection_apply hx, Fin.sum_univ_three, components, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, bracket_so3, add_so3, neg_so3]
  congr 1 <;> ring

/-- The determinant is one on the coordinate frame. -/
theorem spaceVolume_single :
    Manifold.spaceVolume (fun k => EuclideanSpace.single k (1 : ℝ)) = 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) := ⟨finrank_euclideanSpace_fin⟩
  show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeForm _ = _
  rw [Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin 3) ℝ) rfl]
  have hb : (fun k => EuclideanSpace.single k (1 : ℝ)) =
      ⇑(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
    funext k
    simp
  rw [hb, Module.Basis.det_self]

/-- A top form of space is a multiple of the determinant. -/
theorem eq_smul_spaceVolume (Ω : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ) :
    Ω = Ω (fun k => EuclideanSpace.single k (1 : ℝ)) • Manifold.spaceVolume := by
  set e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis with he
  have hb : ⇑e = fun k => EuclideanSpace.single k (1 : ℝ) := by
    funext k
    simp [he]
  have key : ∀ (f : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ)
      (v : Fin 3 → EuclideanSpace ℝ (Fin 3)),
      f v = f (fun k => EuclideanSpace.single k (1 : ℝ)) * e.det v := by
    intro f v
    have h := DFunLike.congr_fun (f.toAlternatingMap.eq_smul_basis_det e) v
    rw [← hb]
    simpa using h
  ext v
  rw [ContinuousAlternatingMap.smul_apply, key Ω v, key Manifold.spaceVolume v, spaceVolume_single,
    one_mul, smul_eq_mul]

/-- The coordinate frame of a chart is the standard frame. -/
theorem chartFrame_eq (i : atlas.Index) (x : Coord 3) :
    (fun k => show EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (atlas.chart i) x (EuclideanSpace.single k 1)) =
      fun k => EuclideanSpace.single k (1 : ℝ) := by
  funext k
  exact DFunLike.congr_fun (Manifold.FlatTorus.mfderiv_proj x) (EuclideanSpace.single k 1)

/-- There is exactly one top form at a point with the constant value `r` on the coordinate
frames: `r` times the determinant. -/
theorem form_on_frames_iff {ρ : atlas.Index → Coord 3 → ℝ} {r : ℝ}
    (h : ∀ i, ∀ x ∈ atlas.domain i, ρ i x = r) (p : Torus)
    (Ω : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ) :
    (∀ i, ∀ x ∈ atlas.domain i, atlas.chart i x = p →
      Ω (fun k => show EuclideanSpace ℝ (Fin 3) from
        mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (atlas.chart i) x (EuclideanSpace.single k 1)) = ρ i x) ↔
      Ω = r • Manifold.spaceVolume := by
  constructor
  · intro hΩ
    obtain ⟨i, x, hx, hp⟩ := atlas.exists_chart p
    have h0 := hΩ i x hx hp
    rw [chartFrame_eq, h i x hx] at h0
    rw [eq_smul_spaceVolume Ω, h0]
  · rintro rfl i x hx -
    rw [chartFrame_eq, h i x hx, ContinuousAlternatingMap.smul_apply, spaceVolume_single,
      smul_eq_mul, mul_one]

/-- The integral of the constant multiple `r` of the determinant is `r`. -/
theorem integral_smul_spaceVolume (r : ℝ) :
    Manifold.integral (𝓡 3) (Manifold.FlatTorus.orientation 3)
      (fun _ : Torus => r • Manifold.spaceVolume) = r := by
  unfold Manifold.integral
  rw [dif_pos finrank_euclideanSpace_fin.symm]
  refine (Manifold.chartSum_flatTorus 3 (α := fun _ : Torus => r • Manifold.spaceVolume)
    continuous_const
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3)))
    (Manifold.chartPartition (𝓡 3) Torus).1.toPartitionOfUnity id
    (Manifold.chartPartition_isSubordinate (𝓡 3))).trans ?_
  show ∫ _ in {z : EuclideanSpace ℝ (Fin 3) | ∀ i, z i ∈ Ico (0 : ℝ) 1},
    (r • Manifold.spaceVolume) (fun i => EuclideanSpace.single i (1 : ℝ)) = _
  rw [setIntegral_const, measureReal_def, Manifold.volume_unitCube, ENNReal.toReal_one, one_smul,
    ContinuousAlternatingMap.smul_apply, spaceVolume_single, smul_eq_mul, mul_one]

/-- The flat metric of twice the lengths. -/
def wideMetric : BifoldMetric atlas where
  gram _ _ := (4 : ℝ) • 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.PosDef.one.smul (by norm_num)
  gram_lift i j U ψ hl r hr := by simp [jacobian_lift hl hr]

/-- The volume density of the wide metric. -/
theorem sqrt_det_wideMetric (i : atlas.Index) (x : Coord 3) :
    Real.sqrt (wideMetric.gram i x).det = 8 := by
  show Real.sqrt ((4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 8
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
    show (4 : ℝ) ^ 3 = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem inv_gram_wideMetric (i : atlas.Index) (x : Coord 3) :
    (wideMetric.gram i x)⁻¹ = (4 : ℝ)⁻¹ • 1 := by
  refine Matrix.inv_eq_right_inv ?_
  show ((4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * ((4 : ℝ)⁻¹ • 1) = 1
  rw [smul_mul_smul_comm, one_mul, mul_inv_cancel₀ (by norm_num), one_smul]

/-- The adjoint of the wide metric is a quarter of that of the flat one. -/
theorem covAdjoint_wideMetric (B b : FrameOneForm atlas) (i : atlas.Index) (x : Coord 3) :
    covAdjoint wideMetric B b i x = (4 : ℝ)⁻¹ • covAdjoint metric B b i x := by
  have hr : ∀ μ, raised wideMetric b i μ = (2 : ℝ) • raised metric b i μ := by
    intro μ
    funext y
    rw [Pi.smul_apply, raised_metric]
    simp only [raised, sqrt_det_wideMetric, inv_gram_wideMetric, Matrix.smul_apply,
      Matrix.one_apply, Fin.sum_univ_three, smul_eq_mul]
    fin_cases μ <;> simp [smul_smul, zero_smul_end] <;> norm_num
  have hm : ∀ (a c : End3), a * ((2 : ℝ) • c) - ((2 : ℝ) • c) * a = (2 : ℝ) • (a * c - c * a) :=
    fun a c => ContinuousLinearMap.ext fun v => by simp [smul_sub]
  have hd : ∀ μ, pderiv μ ((2 : ℝ) • raised metric b i μ) x =
      (2 : ℝ) • pderiv μ (raised metric b i μ) x := fun μ => by
    exact congrArg (fun L : Coord 3 →L[ℝ] End3 => L (EuclideanSpace.single μ 1))
      (congrFun (fderiv_const_smul_field (𝕜 := ℝ) (2 : ℝ) (f := raised metric b i μ)) x)
  simp only [covAdjoint, sqrt_det_wideMetric, gram_metric, Matrix.det_one, Real.sqrt_one, inv_one,
    one_smul, hr, hd, Pi.smul_apply, hm, Fin.sum_univ_three, smul_neg]
  refine congrArg Neg.neg (ContinuousLinearMap.ext fun v => ?_)
  simp only [smul_apply, add_apply]
  module

/-- The constant one-form `c dx_l`. -/
def coordForm (l : Fin 3) (c : ℝ) (p : Torus) : TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] ℝ :=
  show EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ from
    ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)
      (c • EuclideanSpace.proj l)

/-- The components of `c dx_l` in the charts. -/
theorem coordForm_apply (l : Fin 3) (c : ℝ) (x : Coord 3) (μ : Fin 3) (i : atlas.Index) :
    coordForm l c (atlas.chart i x) (fun _ => mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (atlas.chart i) x
      (EuclideanSpace.single μ 1)) = if μ = l then c else 0 := by
  have h : (fun _ : Fin 1 => show EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (atlas.chart i) x (EuclideanSpace.single μ 1)) =
      fun _ => EuclideanSpace.single μ (1 : ℝ) :=
    funext fun _ => congrFun (chartFrame_eq i x) μ
  refine (congrArg (fun v => (show EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ from
    coordForm l c (atlas.chart i x)) v) h).trans ?_
  simp [coordForm, eq_comm]

end InstantonFloer.Admissible.TorusModel
