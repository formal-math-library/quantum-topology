import Canon.Manifold.ConeAnglePiMetric
import Canon.AlgebraicTopology.InstantonFloer.Singular.Category
import Canon.Lemmas.InstantonFloer.TorusCylinder
import Canon.Lemmas.InstantonFloer.TorusManifold
import Canon.Lemmas.Manifold.PullbackBilinearSection
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# A cone metric on the torus and the cylinder over it

On the flat three-torus the metric `dx₀² + φ (dx₁² + dx₂²)`, with `φ = 1 / (4ρ)` at distance
`ρ ≤ 1/8` from the circle `x₁ = x₂ = 0` and `φ = 1` for `ρ ≥ 1/4`, has cone angle `π` along that
circle.  For any such metric `g` the metric `dt² + g`, where `t = log (s / (1 - s))`, of
`(0, 1) × T³` has cone angle `π` along the product of the singular set with the interval.

## Main definitions

* `InstantonFloer.TorusConeCylinder.coneMetric`: the cone metric on the torus.
* `InstantonFloer.TorusConeCylinder.cylinderMetric g`: the metric `dt² + g` on the cylinder.
* `InstantonFloer.TorusConeCylinder.inCollar`, `InstantonFloer.TorusConeCylinder.outCollar`: the collars
  `s = r / (1 + r)` and `s = 1 / (1 - r)`.
-/

open Bundle Filter Set Topology
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace InstantonFloer.TorusConeCylinder

open Manifold InstantonFloer.TorusAxis

/-- The model space of the torus. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The model space of the cylinder. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin (3 + 1))

/-- The circle `x₁ = x₂ = 0` of the torus. -/
def axisCircle : Set (FlatTorus 3) := {q | q 1 = 0 ∧ q 2 = 0}

/-- The distance from `axisCircle`. -/
def axisDist (q : FlatTorus 3) : ℝ :=
  √(‖(q 1 : AddCircle (1 : ℝ))‖ ^ 2 + ‖(q 2 : AddCircle (1 : ℝ))‖ ^ 2)

/-- The factor `φ` of the cone metric in the directions normal to the circle. -/
def coneFactor (q : FlatTorus 3) : ℝ :=
  (1 - Real.smoothTransition (2 - 8 * axisDist q)) +
    Real.smoothTransition (2 - 8 * axisDist q) * (4 * axisDist q)⁻¹

/-- The form `(a₀ + t a₁) (b₀ + t b₁)`. -/
def alongForm (t : ℝ) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
    (EuclideanSpace.proj (0 : Fin 3) + t • EuclideanSpace.proj (1 : Fin 3))
    (EuclideanSpace.proj (0 : Fin 3) + t • EuclideanSpace.proj (1 : Fin 3))

/-- The form `a₁ b₁ + a₂ b₂`. -/
def acrossForm : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (EuclideanSpace.proj 1) (EuclideanSpace.proj 1) +
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (EuclideanSpace.proj 2) (EuclideanSpace.proj 2)

/-- A metric of the torus with cone angle `π` along `axisCircle`, sheared by `t`: the image of
`dx₀² + φ (dx₁² + dx₂²)` when `x₀` is replaced by `x₀ + t x₁`. -/
def shearConeMetric (t : ℝ) (q : FlatTorus 3) :
    TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q →L[ℝ] ℝ :=
  (alongForm t + coneFactor q • acrossForm : E3 →L[ℝ] E3 →L[ℝ] ℝ)

/-- A metric of the torus with cone angle `π` along `axisCircle`. -/
def coneMetric : ∀ q : FlatTorus 3, TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q →L[ℝ] ℝ :=
  shearConeMetric 0

/-- The value of the sheared cone metric on two vectors. -/
theorem shearConeMetric_apply (t : ℝ) (q : FlatTorus 3) (v w : E3) :
    shearConeMetric t q v w =
      (v 0 + t * v 1) * (w 0 + t * w 1) + coneFactor q * (v 1 * w 1 + v 2 * w 2) := rfl

/-- The distance from the circle is continuous. -/
theorem continuous_axisDist : Continuous axisDist :=
  Real.continuous_sqrt.comp
    ((((continuous_apply (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) 1)).norm.pow 2).add
      (((continuous_apply (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) 2)).norm.pow 2))

/-- The distance vanishes exactly on the circle. -/
theorem axisDist_eq_zero_iff {q : FlatTorus 3} : axisDist q = 0 ↔ q ∈ axisCircle := by
  rw [axisDist, Real.sqrt_eq_zero (by positivity),
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity)]
  simp only [sq_eq_zero_iff, norm_eq_zero]
  rfl

/-- The distance is positive off the circle. -/
theorem axisDist_pos {q : FlatTorus 3} (hq : q ∉ axisCircle) : 0 < axisDist q :=
  (Real.sqrt_nonneg _).lt_of_ne fun h => hq (axisDist_eq_zero_iff.1 h.symm)

/-- The normal factor is positive off the circle. -/
theorem coneFactor_pos {q : FlatTorus 3} (hq : q ∉ axisCircle) : 0 < coneFactor q := by
  have h := axisDist_pos hq
  have hle := Real.smoothTransition.le_one (2 - 8 * axisDist q)
  rcases (Real.smoothTransition.nonneg (2 - 8 * axisDist q)).lt_or_eq with hb | hb
  · exact add_pos_of_nonneg_of_pos (by linarith) (mul_pos hb (by positivity))
  · simp [coneFactor, ← hb]

/-- The normal factor is one at distance at least a quarter. -/
theorem coneFactor_eq_one {q : FlatTorus 3} (hq : 1 / 4 ≤ axisDist q) : coneFactor q = 1 := by
  simp [coneFactor, Real.smoothTransition.zero_of_nonpos (x := 2 - 8 * axisDist q) (by linarith)]

/-- The normal factor is `1 / (4ρ)` at distance at most an eighth. -/
theorem coneFactor_eq_inv {q : FlatTorus 3} (hq : axisDist q ≤ 1 / 8) :
    coneFactor q = (4 * axisDist q)⁻¹ := by
  simp [coneFactor, Real.smoothTransition.one_of_one_le (x := 2 - 8 * axisDist q) (by linarith)]

/-- In lifted coordinates close to the circle the distance is the Euclidean one. -/
theorem axisDist_proj {x : E3} (h₁ : |x 1| ≤ 1 / 2) (h₂ : |x 2| ≤ 1 / 2) :
    axisDist (FlatTorus.proj x) = √(x 1 ^ 2 + x 2 ^ 2) := by
  have h : ∀ i, |x i| ≤ 1 / 2 → ‖((x i : ℝ) : AddCircle (1 : ℝ))‖ = |x i| := fun i hi =>
    (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by simpa using hi)
  change √(‖((x 1 : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 + ‖((x 2 : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) = _
  rw [h 1 h₁, h 2 h₂, sq_abs, sq_abs]

/-- The factor is smooth off the circle. -/
theorem contDiffAt_coneFactor_proj {x : E3} (hx : FlatTorus.proj x ∉ axisCircle) :
    ContDiffAt ℝ ∞ (fun z => coneFactor (FlatTorus.proj z)) x := by
  rcases lt_or_ge (1 / 4) (axisDist (FlatTorus.proj x)) with h | h
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_axisDist.comp FlatTorus.continuous_proj).continuousAt.eventually
      (lt_mem_nhds h)] with z hz
    exact coneFactor_eq_one hz.le
  set n : E3 := WithLp.toLp 2 fun i => (round (x i) : ℝ)
  have hn : ∀ z, FlatTorus.proj (z - n) = FlatTorus.proj z := fun z =>
    FlatTorus.proj_eq_proj_iff.2 fun i => ⟨round (x i), by simp [n]⟩
  have hsmall : ∀ i : Fin 3, i ≠ 0 → |(x - n) i| ≤ 1 / 4 := fun i hi => by
    have e : |(x - n) i| = ‖((x i : ℝ) : AddCircle (1 : ℝ))‖ := by
      rw [AddCircle.norm_eq]
      simp [n]
    refine le_trans ?_ h
    rw [e]
    refine Real.le_sqrt_of_sq_le ?_
    fin_cases i
    · exact absurd rfl hi
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
  have hev : ∀ i : Fin 3, i ≠ 0 → ∀ᶠ z in 𝓝 x, |(z - n) i| ≤ 1 / 2 := fun i hi =>
    ((by fun_prop : Continuous fun z : E3 => |(z - n) i|).continuousAt.eventually
      (gt_mem_nhds (show |(x - n) i| < 1 / 2 by linarith [hsmall i hi]))).mono fun z hz => hz.le
  have hpos : 0 < √((x - n) 1 ^ 2 + (x - n) 2 ^ 2) := by
    rw [← axisDist_proj (by linarith [hsmall 1 (by decide)]) (by linarith [hsmall 2 (by decide)]),
      hn]
    exact axisDist_pos hx
  have hd : ContDiffAt ℝ ∞ (fun z : E3 => √((z - n) 1 ^ 2 + (z - n) 2 ^ 2)) x :=
    ContDiffAt.sqrt (by fun_prop) (Real.sqrt_pos.1 hpos).ne'
  have hst : ContDiffAt ℝ ∞
      (fun z : E3 => Real.smoothTransition (2 - 8 * √((z - n) 1 ^ 2 + (z - n) 2 ^ 2))) x :=
    Real.smoothTransition.contDiffAt.comp x (contDiffAt_const.sub (contDiffAt_const.mul hd))
  refine (((contDiffAt_const (c := (1 : ℝ))).sub hst).add
    (hst.mul (((contDiffAt_const (c := (4 : ℝ))).mul hd).inv
    (mul_pos four_pos hpos).ne'))).congr_of_eventuallyEq ?_
  filter_upwards [hev 1 (by decide), hev 2 (by decide)] with z h₁ h₂
  rw [coneFactor, ← hn z, axisDist_proj h₁ h₂]
  rfl

/-- A field of forms on the torus is a smooth section where its lift is smooth. -/
theorem contMDiffAt_torusSection
    {g : ∀ q : FlatTorus 3, TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q →L[ℝ] ℝ} {x : E3}
    (hg : ContDiffAt ℝ ∞ (fun z : E3 => (show E3 →L[ℝ] E3 →L[ℝ] ℝ from g (FlatTorus.proj z))) x) :
    ContMDiffAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, E3 →L[ℝ] E3 →L[ℝ] ℝ)) ∞
      (fun q : FlatTorus 3 => TotalSpace.mk' (E3 →L[ℝ] E3 →L[ℝ] ℝ)
        (E := fun q : FlatTorus 3 => TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q →L[ℝ] ℝ)
        q (g q)) (FlatTorus.proj x) :=
  contMDiffAt_bilinearSection_of_pullback (T := FlatTorus.proj)
    ((FlatTorus.isLocalDiffeomorph_proj ∞) x) hg
    (Eventually.of_forall fun z u u' => by rw [FlatTorus.mfderiv_proj]; rfl)

/-- The lift of a smooth section of forms on the torus is smooth. -/
theorem contDiffAt_lift
    {g : ∀ q : FlatTorus 3, TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q →L[ℝ] ℝ} {x : E3}
    (hg : ContMDiffAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, E3 →L[ℝ] E3 →L[ℝ] ℝ)) ∞
      (fun q : FlatTorus 3 => TotalSpace.mk' (E3 →L[ℝ] E3 →L[ℝ] ℝ)
        (E := fun q : FlatTorus 3 => TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q →L[ℝ] ℝ)
        q (g q)) (FlatTorus.proj x)) :
    ContDiffAt ℝ ∞ (fun z : E3 => (show E3 →L[ℝ] E3 →L[ℝ] ℝ from g (FlatTorus.proj z))) x := by
  rw [contMDiffAt_section] at hg
  refine contMDiffAt_iff_contDiffAt.1
    ((hg.comp x ((FlatTorus.contMDiff_proj ∞) x)).congr_of_eventuallyEq ?_)
  filter_upwards [FlatTorus.continuous_proj.continuousAt.eventually_mem
    ((chartAt E3 (FlatTorus.proj x)).open_source.mem_nhds (mem_chart_source _ _))] with z hz
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, hz]
  rw [TangentBundle.symmL_trivializationAt_eq_core hz]
  change _ = g (FlatTorus.proj z)
    (tangentCoordChange (𝓡 3) (FlatTorus.proj x) (FlatTorus.proj z) (FlatTorus.proj z) v)
    (tangentCoordChange (𝓡 3) (FlatTorus.proj x) (FlatTorus.proj z) (FlatTorus.proj z) w)
  rw [FlatTorus.tangentCoordChange_eq_id (by simpa using hz) (mem_extChartAt_source _)]
  rfl

/-- The linear chart `ℝ¹ × ℂ → ℝ³`. -/
def axisChart (t : ℝ) : EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] E3 :=
  ((EuclideanSpace.proj (0 : Fin 1)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) ℂ) -
    t • Complex.reCLM.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℂ)).smulRight
      (EuclideanSpace.single 0 1) +
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℂ)).smulRight
      (EuclideanSpace.single 1 1) +
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℂ)).smulRight
      (EuclideanSpace.single 2 1)

/-- The coordinate along the circle of the linear chart. -/
theorem axisChart_zero (t : ℝ) (u : EuclideanSpace ℝ (Fin 1) × ℂ) : (axisChart t) u 0 = u.1 0 - t * u.2.re := by
  simp [axisChart]

/-- The first normal coordinate of the linear chart. -/
theorem axisChart_one (t : ℝ) (u : EuclideanSpace ℝ (Fin 1) × ℂ) : (axisChart t) u 1 = u.2.re := by
  simp [axisChart]

/-- The second normal coordinate of the linear chart. -/
theorem axisChart_two (t : ℝ) (u : EuclideanSpace ℝ (Fin 1) × ℂ) : (axisChart t) u 2 = u.2.im := by
  simp [axisChart]

/-- The linear chart is bijective. -/
theorem bijective_axisChart (t : ℝ) : Function.Bijective (axisChart t) := by
  have hinj : Function.Injective (axisChart t) := fun u v h => by
    have h0 := congrArg (fun z : E3 => z 0) h
    have h1 := congrArg (fun z : E3 => z 1) h
    have h2 := congrArg (fun z : E3 => z 2) h
    simp only [axisChart_zero, axisChart_one, axisChart_two] at h0 h1 h2
    rw [h1, sub_left_inj] at h0
    exact Prod.ext (PiLp.ext fun i => by rw [Subsingleton.elim i 0]; exact h0)
      (Complex.ext h1 h2)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Complex.finrank_real_complex]) (f := (axisChart t).toLinearMap)).1 hinj⟩

/-- The model value of the cone metric under the branched double cover. -/
theorem coneMetric_pullback {a : E3} (t : ℝ) (ha₁ : a 1 = 0) (ha₂ : a 2 = 0)
    {q : EuclideanSpace ℝ (Fin 1) × ℂ} (hq : q.2 ≠ 0) (hq8 : ‖q.2 ^ 2‖ < 1 / 8)
    (v w : EuclideanSpace ℝ (Fin 1) × ℂ) :
    coneFactor (FlatTorus.proj (a + (axisChart t) (branchedSquare 1 q))) *
      ⟪2 * q.2 * v.2, 2 * q.2 * w.2⟫ = ⟪v.2, w.2⟫ := by
  set y := a + (axisChart t) (branchedSquare 1 q)
  have hb : ∀ b : ℝ, |b| ≤ ‖q.2 ^ 2‖ → |b| ≤ 1 / 2 := fun b hb => by linarith
  have hd : axisDist (FlatTorus.proj y) = ‖q.2 ^ 2‖ := by
    have e₁ : y 1 = (q.2 ^ 2).re := by simp [y, ha₁, axisChart_one, branchedSquare]
    have e₂ : y 2 = (q.2 ^ 2).im := by simp [y, ha₂, axisChart_two, branchedSquare]
    rw [axisDist_proj (hb _ (e₁ ▸ Complex.abs_re_le_norm _))
      (hb _ (e₂ ▸ Complex.abs_im_le_norm _)), e₁, e₂, Complex.norm_eq_sqrt_sq_add_sq]
  rw [coneFactor_eq_inv (by rw [hd]; linarith), hd, norm_pow]
  have hi : ⟪2 * q.2 * v.2, 2 * q.2 * w.2⟫ = 4 * ‖q.2‖ ^ 2 * ⟪v.2, w.2⟫ := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hn : ‖q.2‖ ≠ 0 := norm_ne_zero_iff.2 hq
  rw [hi]
  field_simp

/-- The sheared cone metrics are orbifold metrics with cone angle `π` along the circle. -/
theorem isConeAnglePiMetric_shearConeMetric {t : ℝ} (ht : |t| ≤ 1) :
    IsConeAnglePiMetric 1 (𝓡 3) axisCircle (shearConeMetric t) := by
  refine ⟨fun q hq => ?_, fun q _ (v : E3) (w : E3) => ?_, fun q hq (v : E3) hv => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := FlatTorus.proj_surjective q
    refine (contMDiffAt_torusSection ?_).contMDiffWithinAt
    have : IsBoundedSMul ℝ (E3 →L[ℝ] E3 →L[ℝ] ℝ) :=
      @NormedSpace.toIsBoundedSMul ℝ _ _ ContinuousLinearMap.toSeminormedAddCommGroup
        ContinuousLinearMap.toNormedSpace
    exact contDiffAt_const.add ((contDiffAt_coneFactor_proj hq.2).smul contDiffAt_const)
  · rw [shearConeMetric_apply, shearConeMetric_apply]; ring
  · rw [shearConeMetric_apply]
    have hc := coneFactor_pos hq.2
    have h0 : v ≠ 0 := hv
    have hne : v 0 + t * v 1 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨e0, e1, e2⟩ := hcon
      rw [e1, mul_zero, add_zero] at e0
      exact h0 (PiLp.ext fun i => by fin_cases i <;> simp [e0, e1, e2])
    have hs := mul_self_nonneg (v 0 + t * v 1)
    rcases hne with h | h | h
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.2 h)
        (mul_nonneg hc.le (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)))
    · exact add_pos_of_nonneg_of_pos hs
        (mul_pos hc (add_pos_of_pos_of_nonneg (mul_self_pos.2 h) (mul_self_nonneg _)))
    · exact add_pos_of_nonneg_of_pos hs
        (mul_pos hc (add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.2 h)))
  rintro p ⟨-, hp⟩
  obtain ⟨a, ha₁, ha₂, rfl⟩ : ∃ a : E3, a 1 = 0 ∧ a 2 = 0 ∧ FlatTorus.proj a = p := by
    refine ⟨WithLp.toLp 2 ![FlatTorus.lift p 0, 0, 0], rfl, rfl, funext fun i => ?_⟩
    fin_cases i
    · exact congrFun (FlatTorus.proj_lift p) 0
    · exact hp.1.symm
    · exact hp.2.symm
  set V : Set (EuclideanSpace ℝ (Fin 1) × ℂ) := {u | |u.1 0| < 1 / 4 ∧ ‖u.2‖ < 1 / 8} with hV
  set ψ : EuclideanSpace ℝ (Fin 1) × ℂ → FlatTorus 3 := fun u => FlatTorus.proj (a + (axisChart t) u)
  have hVo : IsOpen V :=
    (isOpen_lt (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin 1) × ℂ => |u.1 0|)
      continuous_const).inter (isOpen_lt (by fun_prop :
        Continuous fun u : EuclideanSpace ℝ (Fin 1) × ℂ => ‖u.2‖) continuous_const)
  have hsm : ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin 1) × ℂ => a + (axisChart t) u :=
    contDiff_const.add (axisChart t).contDiff
  have hd : ∀ u, fderiv ℝ (fun u => a + (axisChart t) u) u = (axisChart t) := fun u => by
    rw [fderiv_const_add, ContinuousLinearMap.fderiv]
  have hdψ : ∀ u, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℂ) (𝓡 3) ψ u = (axisChart t) := fun u => by
    rw [show ψ = FlatTorus.proj ∘ fun u => a + (axisChart t) u from rfl,
      mfderiv_comp u ((FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero)
        ((hsm.differentiable (by simp)) u).mdifferentiableAt, FlatTorus.mfderiv_proj,
      mfderiv_eq_fderiv, hd]
    exact ContinuousLinearMap.id_comp _
  have hdiff : ∀ u ∈ V, ∀ u' ∈ V, ∀ i : Fin 3, |(axisChart t) u' i - (axisChart t) u i| < 1 := by
    intro u hu u' hu' i
    fin_cases i
    · have hb : ∀ w ∈ V, |axisChart t w 0| < 1 / 2 := fun w hw => by
        have h1 : |t * w.2.re| ≤ 1 / 8 := by
          rw [abs_mul]
          exact (mul_le_mul ht (Complex.abs_re_le_norm w.2) (abs_nonneg _) zero_le_one).trans
            (by linarith [hw.2])
        rw [axisChart_zero]
        linarith [abs_sub (w.1 0) (t * w.2.re), hw.1]
      exact (abs_sub _ _).trans_lt (show |axisChart t u' 0| + |axisChart t u 0| < 1 by
        linarith [hb u hu, hb u' hu'])
    · have := abs_sub u'.2.re u.2.re
      simpa [axisChart_one] using this.trans_lt (by
        linarith [hu.2, hu'.2, Complex.abs_re_le_norm u.2, Complex.abs_re_le_norm u'.2])
    · have := abs_sub u'.2.im u.2.im
      simpa [axisChart_two] using this.trans_lt (by
        linarith [hu.2, hu'.2, Complex.abs_im_le_norm u.2, Complex.abs_im_le_norm u'.2])
  refine ⟨V, ψ, fun _ =>
    (innerSL ℝ : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).bilinearComp
        (ContinuousLinearMap.fst ℝ _ ℂ) (ContinuousLinearMap.fst ℝ _ ℂ) +
      (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ).bilinearComp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℂ)
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℂ),
    hVo, ?_, ?_, fun u _ => BoundarylessManifold.isInteriorPoint, ?_, ?_, ?_, fun u _ => ?_,
    fun u hu => ?_, contDiffOn_const, fun u _ => ⟨fun v w => ?_, fun v hv => ?_⟩,
    fun u hu hu0 v w => ?_⟩
  · simp [hV]
  · simp [ψ]
  · rw [show ψ = FlatTorus.proj ∘ fun u => a + (axisChart t) u from rfl, image_comp]
    refine FlatTorus.isOpenMap_proj _ ?_
    have : IsOpenMap fun u => a + (axisChart t) u :=
      (isOpenMap_add_left a).comp ((axisChart t).isOpenMap (bijective_axisChart t).2)
    exact this _ hVo
  · intro u hu u' hu' h
    refine (bijective_axisChart t).1 (PiLp.ext fun i => ?_)
    obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 h i
    have h1 := hdiff u hu u' hu' i
    simp only [PiLp.add_apply, add_sub_add_left_eq_sub] at hn
    rw [hn, ← Int.cast_abs] at h1
    have : n = 0 := Int.abs_lt_one_iff.1 (Int.cast_lt.1 (h1.trans_eq Int.cast_one.symm))
    rw [this, Int.cast_zero, sub_eq_zero] at hn
    exact hn.symm
  · exact fun u _ => ((FlatTorus.contMDiff_proj ∞).comp hsm.contMDiff u).contMDiffWithinAt
  · rw [hdψ]; exact (bijective_axisChart t)
  · have e : ∀ i : Fin 3, a i = 0 → |(axisChart t) u i| < 1 →
        ((FlatTorus.proj (a + (axisChart t) u)) i = 0 ↔ (axisChart t) u i = 0) := fun i hi hlt => by
      have h := FlatTorus.proj_apply_eq_iff (x := a + (axisChart t) u) (y := (0 : E3)) (i := i)
        (by simpa [hi] using hlt)
      simp [hi, FlatTorus.proj_zero] at h
      exact h
    change _ ∧ _ ↔ u.2 = 0
    rw [e 1 ha₁ ?_, e 2 ha₂ ?_, axisChart_one, axisChart_two]
    · exact ⟨fun h => Complex.ext h.1 h.2, fun h => by simp [h]⟩
    · rw [axisChart_two]; linarith [Complex.abs_im_le_norm u.2, hu.2]
    · rw [axisChart_one]; linarith [Complex.abs_re_le_norm u.2, hu.2]
  · change ⟪v.1, w.1⟫ + ⟪v.2, w.2⟫ = ⟪w.1, v.1⟫ + ⟪w.2, v.2⟫
    simp only [real_inner_comm]
  · change 0 < ⟪v.1, v.1⟫ + ⟪v.2, v.2⟫
    rcases eq_or_ne v.1 0 with h1 | h1
    · have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext h1 h2)
      exact add_pos_of_nonneg_of_pos real_inner_self_nonneg (real_inner_self_pos.2 h2)
    · exact add_pos_of_pos_of_nonneg (real_inner_self_pos.2 h1) real_inner_self_nonneg
  · have hb : ∀ v, fderiv ℝ (branchedSquare 1) u v = (v.1, 2 * u.2 * v.2) := fun v => by
      have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := u)).prodMk
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := u)).pow 2)
      rw [show fderiv ℝ (branchedSquare 1) u = _ from h.fderiv]
      simp [two_mul, add_mul]
    have hbs : ContDiff ℝ ∞ (branchedSquare 1) := contDiff_fst.prodMk (contDiff_snd.pow 2)
    have hD : ∀ v, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℂ) (𝓡 3)
        (fun q => ψ (branchedSquare 1 q)) u v = (axisChart t) (v.1, 2 * u.2 * v.2) := fun v => by
      refine (congrArg (fun L : (EuclideanSpace ℝ (Fin 1) × ℂ) →L[ℝ] E3 => L v) (mfderiv_comp
        (g := ψ) u (((FlatTorus.contMDiff_proj ∞).comp hsm.contMDiff _).mdifferentiableAt
          (by simp)) (hbs.differentiable (by simp) u).mdifferentiableAt)).trans ?_
      rw [hdψ, mfderiv_eq_fderiv]
      exact congrArg (axisChart t) (hb v)
    refine Eq.trans ?_ (congrArg₂
      (fun x y : E3 => shearConeMetric t (ψ (branchedSquare 1 u)) x y) (hD v) (hD w)).symm
    refine Eq.trans ?_ (shearConeMetric_apply t _ _ _).symm
    rw [axisChart_zero, axisChart_zero, axisChart_one, axisChart_one, axisChart_two, axisChart_two]
    change ⟪v.1, w.1⟫ + ⟪v.2, w.2⟫ = _
    rw [← coneMetric_pullback t ha₁ ha₂ hu0 hu.2 v w]
    simp only [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial,
      Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring!

/-- The cone metric of the torus is an orbifold metric with cone angle `π` along the circle. -/
theorem isConeAnglePiMetric_coneMetric :
    IsConeAnglePiMetric 1 (𝓡 3) axisCircle coneMetric :=
  isConeAnglePiMetric_shearConeMetric (by norm_num)

/-- The cylinder over the torus. -/
abbrev Cyl : Type := Cobordism.W (OrientedCobordism.toCobordism TorusAxis.cylinder)

/-- The level `s` of a point of the cylinder. -/
def level (p : Cyl) : ℝ := ((cylinderDiffeomorph p).2 : ℝ)

/-- The point of the torus under a point of the cylinder. -/
def side (p : Cyl) : FlatTorus 3 := (cylinderDiffeomorph p).1

/-- The point of the cylinder over `y` at the level `s`, cut off to `[0, 1]`. -/
def pointAt (q : FlatTorus 3 × ℝ) : Cyl :=
  cylinderDiffeomorph.symm (q.1, projIcc 0 1 zero_le_one q.2)

/-- The level is smooth. -/
theorem contMDiff_level : ContMDiff (𝓡∂ (3 + 1)) 𝓘(ℝ) ∞ level :=
  contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp cylinderDiffeomorph.contMDiff_toFun)

/-- The projection to the torus is smooth. -/
theorem contMDiff_side : ContMDiff (𝓡∂ (3 + 1)) (𝓡 3) ∞ side :=
  contMDiff_fst.comp cylinderDiffeomorph.contMDiff_toFun

/-- Points of the cylinder depend smoothly on their two coordinates. -/
theorem contMDiffOn_pointAt :
    ContMDiffOn ((𝓡 3).prod 𝓘(ℝ)) (𝓡∂ (3 + 1)) ∞ pointAt (univ ×ˢ Icc (0 : ℝ) 1) :=
  cylinderDiffeomorph.contMDiff_invFun.comp_contMDiffOn (contMDiff_fst.contMDiffOn.prodMk
    (contMDiffOn_projIcc.comp contMDiff_snd.contMDiffOn fun _ hp => hp.2))

/-- Levels lie in the unit interval. -/
theorem level_mem (p : Cyl) : level p ∈ Icc (0 : ℝ) 1 := (cylinderDiffeomorph p).2.2

/-- The point at given coordinates lies over the given point of the torus. -/
theorem side_pointAt (q : FlatTorus 3 × ℝ) : side (pointAt q) = q.1 := by
  simp [side, pointAt]

/-- The point at given coordinates has the given level. -/
theorem level_pointAt {q : FlatTorus 3 × ℝ} (h : q.2 ∈ Icc (0 : ℝ) 1) :
    level (pointAt q) = q.2 := by
  simp [level, pointAt, projIcc_of_mem zero_le_one h]

/-- A point is the point at its coordinates. -/
theorem pointAt_side_level (p : Cyl) : pointAt (side p, level p) = p := by
  have h : ((side p, projIcc 0 1 zero_le_one (level p)) : FlatTorus 3 × Icc (0 : ℝ) 1) =
      cylinderDiffeomorph p := Prod.ext rfl (projIcc_val zero_le_one _)
  exact (congrArg cylinderDiffeomorph.symm h).trans (cylinderDiffeomorph.symm_apply_apply p)

/-- A point is fixed by its level and its projection. -/
theorem ext_level_side {p q : Cyl} (h : level p = level q) (h' : side p = side q) : p = q := by
  rw [← pointAt_side_level p, ← pointAt_side_level q, h, h']

/-- The incoming end has level zero. -/
theorem level_incl_inl (y : FlatTorus 3) : level (cylinder.incl (Sum.inl y)) = 0 := by
  rw [level, TorusAxis.cylinder_incl_inl]; rfl

/-- The outgoing end has level one. -/
theorem level_incl_inr (y : FlatTorus 3) : level (cylinder.incl (Sum.inr y)) = 1 := by
  rw [level, TorusAxis.cylinder_incl_inr]; rfl

/-- The incoming end projects by the identity. -/
theorem side_incl_inl (y : FlatTorus 3) : side (cylinder.incl (Sum.inl y)) = y := by
  rw [side, TorusAxis.cylinder_incl_inl]; rfl

/-- The outgoing end projects by the identity. -/
theorem side_incl_inr (y : FlatTorus 3) : side (cylinder.incl (Sum.inr y)) = y := by
  rw [side, TorusAxis.cylinder_incl_inr]; rfl

/-- The interior consists of the points of level strictly between zero and one. -/
theorem mem_interior_iff {p : Cyl} :
    p ∈ (𝓡∂ (3 + 1)).interior Cyl ↔ 0 < level p ∧ level p < 1 := by
  rw [← ModelWithCorners.compl_boundary, ← cylinder.range_incl, mem_compl_iff]
  constructor
  · intro h
    refine ⟨(level_mem p).1.lt_of_ne fun h0 => h ⟨.inl (side p), ?_⟩,
      (level_mem p).2.lt_of_ne fun h1 => h ⟨.inr (side p), ?_⟩⟩
    · exact ext_level_side ((level_incl_inl _).trans h0) (side_incl_inl _)
    · exact ext_level_side ((level_incl_inr _).trans h1.symm) (side_incl_inr _)
  · rintro ⟨h0, h1⟩ ⟨y | y, rfl⟩
    · exact h0.ne' (level_incl_inl y)
    · exact h1.ne (level_incl_inr y)

/-- The differential of the level. -/
def dLevel (p : Cyl) : E4 →L[ℝ] ℝ := mfderiv (𝓡∂ (3 + 1)) 𝓘(ℝ) level p

/-- The differential of the projection to the torus. -/
def dSide (p : Cyl) : E4 →L[ℝ] E3 := mfderiv (𝓡∂ (3 + 1)) (𝓡 3) side p

/-- The form `(dt)² + g` of the cylinder, for `t = log (s / (1 - s))`. -/
def cylinderMetric
    (g : ∀ q : FlatTorus 3, TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q →L[ℝ] ℝ) (p : Cyl) :
    TangentSpace (𝓡∂ (3 + 1)) p →L[ℝ] TangentSpace (𝓡∂ (3 + 1)) p →L[ℝ] ℝ :=
  (((level p * (1 - level p)) ^ 2)⁻¹ • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      (dLevel p)
      (dLevel p) +
    (g (side p) : E3 →L[ℝ] E3 →L[ℝ] ℝ).bilinearComp
      (dSide p)
      (dSide p) : E4 →L[ℝ] E4 →L[ℝ] ℝ)

/-- The value of the cylinder metric on two vectors. -/
theorem cylinderMetric_apply
    (g : ∀ q : FlatTorus 3, TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q →L[ℝ] ℝ) (p : Cyl)
    (v w : E4) :
    cylinderMetric g p v w = ((level p * (1 - level p)) ^ 2)⁻¹ *
        ((dLevel p) v *
          (dLevel p) w) +
      (g (side p) : E3 →L[ℝ] E3 →L[ℝ] ℝ) ((dSide p) v)
        ((dSide p) w) := rfl

/-- A tangent vector at an interior point killed by both projections is zero. -/
theorem eq_zero_of_mfderiv {p : Cyl} (hp : p ∈ (𝓡∂ (3 + 1)).interior Cyl) {v : E4}
    (h₁ : (dLevel p) v = 0)
    (h₂ : (dSide p) v = 0) : v = 0 := by
  obtain ⟨h0, h1⟩ := mem_interior_iff.1 hp
  have hat : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡∂ (3 + 1)) pointAt (side p, level p) :=
    (contMDiffOn_pointAt.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show (side p, level p) ∈ univ ×ˢ Ioo (0 : ℝ) 1 from ⟨trivial, h0, h1⟩) |>
        Filter.mem_of_superset <| Set.prod_mono subset_rfl Ioo_subset_Icc_self)).mdifferentiableAt
      (by simp)
  have hF := ((contMDiff_side p).mdifferentiableAt (by simp)).hasMFDerivAt.prodMk
    ((contMDiff_level p).mdifferentiableAt (by simp)).hasMFDerivAt
  have hc := (hat.hasMFDerivAt.comp p hF).mfderiv
  rw [show pointAt ∘ (fun x => (side x, level x)) = id from funext pointAt_side_level,
    mfderiv_id] at hc
  have := congrArg (fun L : E4 →L[ℝ] E4 => L v) hc
  refine this.trans ?_
  change mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡∂ (3 + 1)) pointAt (side p, level p)
    ((dSide p) v,
      (dLevel p) v) = (0 : E4)
  rw [h₁, h₂]
  exact map_zero _

/-- The forms `(s (1 - s))⁻² e² + P^* G` depend smoothly on the point. -/
theorem contDiffAt_cylinderForm {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (e : F →L[ℝ] ℝ) (P : F →L[ℝ] F')
    {G : F → F' →L[ℝ] F' →L[ℝ] ℝ} {s : F → ℝ} {z : F} (hG : ContDiffAt ℝ ∞ G z)
    (hs : ContDiffAt ℝ ∞ s z) (hne : (s z * (1 - s z)) ^ 2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => ((s z * (1 - s z)) ^ 2)⁻¹ •
      (ContinuousLinearMap.mul ℝ ℝ).bilinearComp e e + (G z).bilinearComp P P) z := by
  have h₁ : ContDiffAt ℝ ∞ (fun z => ((s z * (1 - s z)) ^ 2)⁻¹) z :=
    ((hs.mul ((contDiffAt_const (c := (1 : ℝ))).sub hs)).pow 2).inv hne
  refine ContDiffAt.add ?_ ?_
  · have : IsBoundedSMul ℝ (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) :=
      @NormedSpace.toIsBoundedSMul ℝ _ _ ContinuousLinearMap.toSeminormedAddCommGroup
        ContinuousLinearMap.toNormedSpace
    have h₂ := (contDiff_bilinearComp_self (E := F) (F := ℝ)).contDiffAt.comp z
      ((h₁.smul (contDiffAt_const (c := (ContinuousLinearMap.mul ℝ ℝ)))).prodMk
        (contDiffAt_const (c := e)))
    convert h₂ using 1
    funext y
    ext a b
    simp
  · have h := (contDiff_bilinearComp_self (E := F) (F := F')
      (n := (∞ : WithTop ℕ∞))).contDiffAt
      (x := ((G z, P) : (F' →L[ℝ] F' →L[ℝ] ℝ) × (F →L[ℝ] F')))
    have h₂ := h.comp z (hG.prodMk (contDiffAt_const (c := P)))
    exact h₂

/-- The cylinder metric is smooth off the product of the singular set with the interval. -/
theorem contMDiffWithinAt_cylinderMetric {K : Set (FlatTorus 3)} (hK : IsClosed K)
    {g : ∀ q : FlatTorus 3, TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q →L[ℝ] ℝ}
    (hg : IsConeAnglePiMetric 1 (𝓡 3) K g) {p : Cyl}
    (hp : p ∈ (𝓡∂ (3 + 1)).interior Cyl \ {p : Cyl | side p ∈ K}) :
    ContMDiffWithinAt (𝓡∂ (3 + 1)) ((𝓡∂ (3 + 1)).prod 𝓘(ℝ, E4 →L[ℝ] E4 →L[ℝ] ℝ)) ∞
      (fun x : Cyl => TotalSpace.mk' (E4 →L[ℝ] E4 →L[ℝ] ℝ)
        (E := fun x : Cyl => TangentSpace (𝓡∂ (3 + 1)) x →L[ℝ] TangentSpace (𝓡∂ (3 + 1)) x →L[ℝ] ℝ)
        x (cylinderMetric g x)) ((𝓡∂ (3 + 1)).interior Cyl \ {p : Cyl | side p ∈ K}) p := by
  have hi : ∀ q : FlatTorus 3, q ∈ (𝓡 3).interior (FlatTorus 3) :=
    fun _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨h0, h1⟩ := mem_interior_iff.1 hp.1
  have hs : side p ∈ (𝓡 3).interior (FlatTorus 3) \ K := ⟨hi _, hp.2⟩
  set c := chartAt E3 (side p)
  have hin : ∀ᶠ x in 𝓝 p, side x ∈ c.source :=
    contMDiff_side.continuous.continuousAt.eventually_mem
      (c.open_source.mem_nhds (mem_chart_source _ _))
  have hf : ∀ᶠ x in 𝓝 p, ContMDiffAt (𝓡∂ (3 + 1)) 𝓘(ℝ, E3 × ℝ) ∞
      (fun x => (c (side x), level x)) x := hin.mono fun x hx =>
    ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (n := ∞) _) hx).comp x
      (contMDiff_side x)).prodMk_space (contMDiff_level x)
  have hproj : ∀ y ∈ c.source, FlatTorus.proj (c y) = y := fun y hy =>
    FlatTorus.proj_extChartAt (side p) (q' := y) (by simpa [c] using hy)
  have hlift : ContDiffAt ℝ ∞
      (fun z : E3 => (show E3 →L[ℝ] E3 →L[ℝ] ℝ from g (FlatTorus.proj z))) (c (side p)) := by
    refine contDiffAt_lift ?_
    rw [hproj _ (mem_chart_source _ _)]
    exact hg.contMDiffOn.contMDiffAt
      (Filter.mem_of_superset (hK.isOpen_compl.mem_nhds hs.2) fun y hy => ⟨hi y, hy⟩)
  have : IsBoundedSMul ℝ ((E3 × ℝ) →L[ℝ] (E3 × ℝ) →L[ℝ] ℝ) :=
    @NormedSpace.toIsBoundedSMul ℝ _ _ ContinuousLinearMap.toSeminormedAddCommGroup
      ContinuousLinearMap.toNormedSpace
  set β : E3 × ℝ → (E3 × ℝ) →L[ℝ] (E3 × ℝ) →L[ℝ] ℝ := fun z =>
    ((z.2 * (1 - z.2)) ^ 2)⁻¹ • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
        (ContinuousLinearMap.snd ℝ E3 ℝ) (ContinuousLinearMap.snd ℝ E3 ℝ) +
      (show E3 →L[ℝ] E3 →L[ℝ] ℝ from g (FlatTorus.proj z.1)).bilinearComp
        (ContinuousLinearMap.fst ℝ E3 ℝ) (ContinuousLinearMap.fst ℝ E3 ℝ) with hβ
  have hne : (level p * (1 - level p)) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero h0.ne' (sub_ne_zero.2 h1.ne'))
  have hβs : ContDiffAt ℝ ∞ β (c (side p), level p) :=
    contDiffAt_cylinderForm (ContinuousLinearMap.snd ℝ E3 ℝ) (ContinuousLinearMap.fst ℝ E3 ℝ)
      (s := Prod.snd) (z := (c (side p), level p))
      (G := fun z : E3 × ℝ => (show E3 →L[ℝ] E3 →L[ℝ] ℝ from g (FlatTorus.proj z.1)))
      (ContDiffAt.comp (g := fun z : E3 => (show E3 →L[ℝ] E3 →L[ℝ] ℝ from g (FlatTorus.proj z)))
        (f := (Prod.fst : E3 × ℝ → E3)) (c (side p), level p) hlift contDiffAt_fst)
      contDiffAt_snd hne
  refine ((contMDiffAt_bilinearComp_mfderiv (β := fun x => β (c (side x), level x))
    (hβs.contMDiffAt.comp p hf.self_of_nhds) hf.self_of_nhds).congr_of_eventuallyEq
      ?_).contMDiffWithinAt
  filter_upwards [hin, eventually_eventually_nhds.2 hin, hf] with x hx hxn hfx
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  refine ContinuousLinearMap.ext fun (v : E4) => ContinuousLinearMap.ext fun (w : E4) => ?_
  have hfx' := hfx.mdifferentiableAt (by simp)
  have e₂ : ∀ u : E4, ((mfderiv (𝓡∂ (3 + 1)) 𝓘(ℝ, E3 × ℝ)
      (fun x => (c (side x), level x)) x : E4 →L[ℝ] E3 × ℝ) u).2 =
        (dLevel x) u := fun u => by
    have h := mfderiv_comp x ((ContinuousLinearMap.snd ℝ E3 ℝ).contMDiff.mdifferentiableAt
      (one_ne_zero : (1 : WithTop ℕ∞) ≠ 0)) hfx'
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
    exact (congrArg (fun L : E4 →L[ℝ] ℝ => L u) h).symm
  have e₁ : ∀ u : E4, ((mfderiv (𝓡∂ (3 + 1)) 𝓘(ℝ, E3 × ℝ)
      (fun x => (c (side x), level x)) x : E4 →L[ℝ] E3 × ℝ) u).1 =
        (dSide x) u := fun u => by
    have hcs := mfderiv_comp x ((ContinuousLinearMap.fst ℝ E3 ℝ).contMDiff.mdifferentiableAt
      (one_ne_zero : (1 : WithTop ℕ∞) ≠ 0)) hfx'
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hcs
    have hcd : MDifferentiableAt (𝓡∂ (3 + 1)) (𝓡 3) (c ∘ side) x :=
      ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (n := ∞) _) hx).comp x
        (contMDiff_side x)).mdifferentiableAt (by simp)
    have hp2 := mfderiv_comp x ((FlatTorus.contMDiff_proj ∞ _).mdifferentiableAt (by simp)) hcd
    rw [Filter.EventuallyEq.mfderiv_eq (f₁ := FlatTorus.proj ∘ c ∘ side) (f := side) (hxn.mono fun z hz => hproj _ hz),
      FlatTorus.mfderiv_proj] at hp2
    exact (congrArg (fun L : E4 →L[ℝ] E3 => L u) hcs).symm.trans
      (congrArg (fun L : E4 →L[ℝ] E3 => L u) hp2).symm
  refine (cylinderMetric_apply g x v w).trans ?_
  rw [← e₁, ← e₁, ← e₂, ← e₂]
  change _ = β (c (side x), level x) _ _
  simp only [hβ]
  conv_lhs => rw [show side x = FlatTorus.proj (c (side x)) from (hproj _ hx).symm]
  rfl

/-- The branched double cover commutes with forgetting a coordinate along the surface. -/
theorem fderiv_branchedSquare_comp {j k : ℕ}
    (P : EuclideanSpace ℝ (Fin k) × ℂ →L[ℝ] EuclideanSpace ℝ (Fin j) × ℂ)
    (hP : ∀ q, P (branchedSquare k q) = branchedSquare j (P q))
    (u v : EuclideanSpace ℝ (Fin k) × ℂ) :
    P (fderiv ℝ (branchedSquare k) u v) = fderiv ℝ (branchedSquare j) (P u) (P v) := by
  have hd : ∀ n, Differentiable ℝ (branchedSquare n) := fun n =>
    differentiable_fst.prodMk (differentiable_snd.pow 2)
  have h := HasFDerivAt.comp (g := fun q => P q) u P.hasFDerivAt (hd k u).hasFDerivAt
  have h' := HasFDerivAt.comp (f := fun q => P q) u (hd j (P u)).hasFDerivAt P.hasFDerivAt
  rw [show (fun q => P q) ∘ branchedSquare k = branchedSquare j ∘ (fun q => P q) from funext hP] at h
  exact DFunLike.congr_fun (h.unique h') v

/-- The branched double cover does not change the coordinates along the surface. -/
theorem fderiv_branchedSquare_fst {k : ℕ} (u v : EuclideanSpace ℝ (Fin k) × ℂ) :
    (fderiv ℝ (branchedSquare k) u v).1 = v.1 := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := u)).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := u)).pow 2)
  rw [show fderiv ℝ (branchedSquare k) u = _ from h.fderiv]
  rfl

/-- Orbifold charts of the product of the singular set with the interval. -/
theorem exists_chart_cylinderMetric {K : Set (FlatTorus 3)}
    {g : ∀ q : FlatTorus 3, TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q →L[ℝ] ℝ}
    (hg : IsConeAnglePiMetric 1 (𝓡 3) K g) :
    ∀ p ∈ (𝓡∂ (3 + 1)).interior Cyl ∩ {p : Cyl | side p ∈ K},
    ∃ (V : Set (EuclideanSpace ℝ (Fin 2) × ℂ)) (ψ : EuclideanSpace ℝ (Fin 2) × ℂ → Cyl)
      (Q : EuclideanSpace ℝ (Fin 2) × ℂ →
        (EuclideanSpace ℝ (Fin 2) × ℂ) →L[ℝ] (EuclideanSpace ℝ (Fin 2) × ℂ) →L[ℝ] ℝ),
      IsOpen V ∧ 0 ∈ V ∧ ψ 0 = p ∧ MapsTo ψ V ((𝓡∂ (3 + 1)).interior Cyl) ∧ IsOpen (ψ '' V) ∧
      InjOn ψ V ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℂ) (𝓡∂ (3 + 1)) ∞ ψ V ∧
      (∀ q ∈ V, Function.Bijective
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℂ) (𝓡∂ (3 + 1)) ψ q)) ∧
      (∀ q ∈ V, ψ q ∈ {p : Cyl | side p ∈ K} ↔ q.2 = 0) ∧
      ContDiffOn ℝ ∞ Q (branchedSquare 2 ⁻¹' V) ∧
      (∀ q ∈ branchedSquare 2 ⁻¹' V,
        (∀ v w, Q q v w = Q q w v) ∧ ∀ v, v ≠ 0 → 0 < Q q v v) ∧
      ∀ q ∈ branchedSquare 2 ⁻¹' V, q.2 ≠ 0 → ∀ v w,
        Q q v w = cylinderMetric g (ψ (branchedSquare 2 q))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℂ) (𝓡∂ (3 + 1))
            (fun q => ψ (branchedSquare 2 q)) q v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℂ) (𝓡∂ (3 + 1))
            (fun q => ψ (branchedSquare 2 q)) q w) := by
  have hi : ∀ q : FlatTorus 3, q ∈ (𝓡 3).interior (FlatTorus 3) :=
    fun _ => BoundarylessManifold.isInteriorPoint
  rintro p ⟨hp, hpK⟩
  obtain ⟨h0, h1⟩ := mem_interior_iff.1 hp
  obtain ⟨V, ψ, Q, hV, hV0, hψ0, -, hVim, hinj, hψ, hbij, hmem, hQ, hQp, hpull⟩ :=
    hg.exists_chart (side p) ⟨hi _, hpK⟩
  set prj : EuclideanSpace ℝ (Fin 2) × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
    (((EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 1) 1)).comp
      (ContinuousLinearMap.fst ℝ _ ℂ)).prod (ContinuousLinearMap.snd ℝ _ ℂ) with hprj
  set e : EuclideanSpace ℝ (Fin 2) × ℂ →L[ℝ] ℝ :=
    (EuclideanSpace.proj (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ ℂ) with he
  have hprj1 : ∀ u, (prj u).1 0 = u.1 0 := fun u => by simp [hprj]
  have hker : ∀ u, prj u = 0 → e u = 0 → u = 0 := fun u hu hu' => by
    refine Prod.ext (PiLp.ext fun i => ?_) (congrArg Prod.snd hu :)
    fin_cases i
    · have := hprj1 u; rw [hu] at this; simpa using this.symm
    · simpa [he] using hu'
  have hsurj : ∀ (a : EuclideanSpace ℝ (Fin 1) × ℂ) (s : ℝ), ∃ u, prj u = a ∧ e u = s := fun a s =>
    ⟨(WithLp.toLp 2 ![a.1 0, s], a.2), Prod.ext (PiLp.ext fun i => by
      rw [Subsingleton.elim i 0]; simp [hprj]) rfl, by simp [he]⟩
  have hbs : ∀ u, prj (branchedSquare 2 u) = branchedSquare 1 (prj u) := fun u => rfl
  set V' : Set (EuclideanSpace ℝ (Fin 2) × ℂ) :=
    prj ⁻¹' V ∩ (fun u => level p + e u) ⁻¹' Ioo 0 1 with hV'
  set ψ' : EuclideanSpace ℝ (Fin 2) × ℂ → Cyl := fun u => pointAt (ψ (prj u), level p + e u) with hψ'
  have hV'o : IsOpen V' := (hV.preimage prj.continuous).inter
    (isOpen_Ioo.preimage (by fun_prop))
  have hcd : ∀ u ∈ V', ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℂ) (𝓡∂ (3 + 1)) ∞ ψ' u := by
    intro u hu
    refine (contMDiffOn_pointAt.contMDiffAt (Filter.mem_of_superset
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds (show (ψ (prj u), level p + e u) ∈
        univ ×ˢ Ioo (0 : ℝ) 1 from ⟨trivial, hu.2⟩))
      (prod_mono subset_rfl Ioo_subset_Icc_self))).comp u
        (f := fun u => (ψ (prj u), level p + e u)) ?_
    exact ((hψ.contMDiffAt (hV.mem_nhds hu.1)).comp u prj.contMDiff.contMDiffAt).prodMk
      ((contDiff_const.add e.contDiff).contMDiff.contMDiffAt)
  have hside : ∀ u, side (ψ' u) = ψ (prj u) := fun u => side_pointAt _
  have hlevel : ∀ u ∈ V', level (ψ' u) = level p + e u := fun u hu =>
    level_pointAt (Ioo_subset_Icc_self hu.2)
  have hde : ∀ u, fderiv ℝ (fun u => level p + e u) u = e := fun u => by
    rw [fderiv_const_add, ContinuousLinearMap.fderiv]
  have hdψ : ∀ u ∈ V', ∀ v : EuclideanSpace ℝ (Fin 2) × ℂ,
      (dSide (ψ' u))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℂ) (𝓡∂ (3 + 1)) ψ' u v) =
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℂ) (𝓡 3) ψ (prj u) :
          EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] E3) (prj v) ∧
      (dLevel (ψ' u))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℂ) (𝓡∂ (3 + 1)) ψ' u v) = e v := by
    intro u hu v
    have hd := (hcd u hu).mdifferentiableAt (by simp)
    constructor
    · have h := mfderiv_comp u ((contMDiff_side _).mdifferentiableAt (by simp)) hd
      rw [show side ∘ ψ' = ψ ∘ prj from funext hside, mfderiv_comp u
        ((hψ.contMDiffAt (hV.mem_nhds hu.1)).mdifferentiableAt (by simp))
        (prj.contMDiff.contMDiffAt.mdifferentiableAt (one_ne_zero : (1 : WithTop ℕ∞) ≠ 0)),
        mfderiv_eq_fderiv,
        ContinuousLinearMap.fderiv] at h
      exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) × ℂ →L[ℝ] E3 => L v) h).symm
    · have h := mfderiv_comp u ((contMDiff_level _).mdifferentiableAt (by simp)) hd
      rw [Filter.EventuallyEq.mfderiv_eq (f₁ := level ∘ ψ') (f := fun u => level p + e u)
        (Filter.eventually_of_mem (hV'o.mem_nhds hu) hlevel), mfderiv_eq_fderiv, hde] at h
      exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) × ℂ →L[ℝ] ℝ => L v) h).symm
  have hbsd : ∀ k, ContDiff ℝ ∞ (branchedSquare k) :=
    fun k => contDiff_fst.prodMk (contDiff_snd.pow 2)
  refine ⟨V', ψ', fun q => (((level p + e q) * (1 - (level p + e q))) ^ 2)⁻¹ •
        (ContinuousLinearMap.mul ℝ ℝ).bilinearComp e e + (Q (prj q)).bilinearComp prj prj,
    hV'o, ⟨by simpa using hV0, by simpa using ⟨h0, h1⟩⟩, ?_,
    fun u hu => mem_interior_iff.2 (by rw [hlevel u hu]; exact hu.2), ?_, ?_,
    fun u hu => (hcd u hu).contMDiffWithinAt, fun u hu => ?_, fun u hu => ?_, ?_,
    fun u hu => ⟨fun v w => ?_, fun v hv => ?_⟩, fun u hu hu0 v w => ?_⟩
  · show pointAt (ψ (prj 0), level p + e 0) = p
    rw [map_zero, map_zero, add_zero, hψ0, pointAt_side_level]
  · have him : ψ' '' V' = {x | level x ∈ Ioo (0 : ℝ) 1 ∧ side x ∈ ψ '' V} := by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨by rw [hlevel u hu]; exact hu.2, by rw [hside]; exact mem_image_of_mem _ hu.1⟩
      · rintro ⟨hx, a, ha, hax⟩
        obtain ⟨u, rfl, hue⟩ := hsurj a (level x - level p)
        have hu : u ∈ V' := ⟨ha, by show level p + e u ∈ Ioo (0 : ℝ) 1; rw [hue]; simpa using hx⟩
        exact ⟨u, hu, ext_level_side (by rw [hlevel u hu, hue]; ring) (by rw [hside, hax])⟩
    rw [him]
    exact (isOpen_Ioo.preimage contMDiff_level.continuous).inter
      (hVim.preimage contMDiff_side.continuous)
  · intro u hu u' hu' h
    have h' := congrArg side h
    rw [hside, hside] at h'
    have he' : e u = e u' := by
      have := congrArg level h
      rwa [hlevel u hu, hlevel u' hu', add_right_inj] at this
    exact sub_eq_zero.1 (hker _ (by rw [map_sub, hinj hu.1 hu'.1 h', sub_self])
      (by rw [map_sub, he', sub_self]))
  · have hi' : Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℂ) (𝓡∂ (3 + 1)) ψ' u :
        EuclideanSpace ℝ (Fin 2) × ℂ →L[ℝ] E4) :=
      (injective_iff_map_eq_zero _).2 fun v hv => by
        obtain ⟨a, b⟩ := hdψ u hu v
        have a' := a.symm.trans ((congrArg (dSide (ψ' u)) hv).trans (map_zero _))
        have b' := b.symm.trans ((congrArg (dLevel (ψ' u)) hv).trans (map_zero _))
        exact hker v ((hbij _ hu.1).1 (a'.trans (map_zero _).symm)) b'
    exact ⟨hi', (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℂ) = Module.finrank ℝ E4 by
        simp [Complex.finrank_real_complex])
      (f := ((show EuclideanSpace ℝ (Fin 2) × ℂ →L[ℝ] E4 from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℂ) (𝓡∂ (3 + 1)) ψ' u)).toLinearMap)).1 hi'⟩
  · show side (ψ' u) ∈ K ↔ _
    rw [hside]; exact hmem _ hu.1
  · intro u hu
    exact (contDiffAt_cylinderForm e prj (G := fun q => Q (prj q))
      (s := fun q => level p + e q)
      ((hQ.contDiffAt ((hV.preimage (hbsd 1).continuous).mem_nhds hu.1)).comp u
        prj.contDiff.contDiffAt) (contDiffAt_const.add e.contDiff.contDiffAt)
      (pow_ne_zero _ (mul_ne_zero hu.2.1.ne' (sub_ne_zero.2 hu.2.2.ne')))).contDiffWithinAt
  · change _ * (e v * e w) + Q (prj u) (prj v) (prj w) = _ * (e w * e v) + Q (prj u) (prj w) (prj v)
    rw [(hQp (prj u) hu.1).1, mul_comm (e v)]
  · change 0 < _ * (e v * e v) + Q (prj u) (prj v) (prj v)
    have hc : 0 < (((level p + e u) * (1 - (level p + e u))) ^ 2)⁻¹ :=
      inv_pos.2 (pow_pos (mul_pos hu.2.1 (sub_pos.2 hu.2.2)) 2)
    rcases eq_or_ne (prj v) 0 with h | h
    · rw [h, map_zero, add_zero]
      exact mul_pos hc (mul_self_pos.2 fun he => hv (hker v h he))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hc.le (mul_self_nonneg _))
        ((hQp (prj u) hu.1).2 _ h)
  · have hd : ∀ v, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℂ) (𝓡∂ (3 + 1))
        (fun q => ψ' (branchedSquare 2 q)) u v =
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℂ) (𝓡∂ (3 + 1)) ψ' (branchedSquare 2 u)
            (fderiv ℝ (branchedSquare 2) u v) := fun v => by
      refine (congrArg (fun L : (EuclideanSpace ℝ (Fin 2) × ℂ) →L[ℝ] E4 => L v)
        (mfderiv_comp (g := ψ') u ((hcd _ hu).mdifferentiableAt (by simp))
          ((hbsd 2).differentiable (by simp) u).mdifferentiableAt)).trans ?_
      rw [mfderiv_eq_fderiv]; rfl
    have hprjd : ∀ v, prj (fderiv ℝ (branchedSquare 2) u v) =
        fderiv ℝ (branchedSquare 1) (prj u) (prj v) ∧ e (fderiv ℝ (branchedSquare 2) u v) = e v :=
      fun v => ⟨fderiv_branchedSquare_comp prj hbs u v,
        congrArg (fun a : EuclideanSpace ℝ (Fin 2) => a 1) (fderiv_branchedSquare_fst u v)⟩
    have hd1 : ∀ v, (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℂ) (𝓡 3)
        (fun q => ψ (branchedSquare 1 q)) (prj u) : _ →L[ℝ] E3) v =
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℂ) (𝓡 3) ψ (branchedSquare 1 (prj u)) :
          _ →L[ℝ] E3) (fderiv ℝ (branchedSquare 1) (prj u) v) := fun v => by
      refine (congrArg (fun L : (EuclideanSpace ℝ (Fin 1) × ℂ) →L[ℝ] E3 => L v)
        (mfderiv_comp (g := ψ) (prj u) ((hψ.contMDiffAt (hV.mem_nhds hu.1)).mdifferentiableAt
          (by simp)) ((hbsd 1).differentiable (by simp) _).mdifferentiableAt)).trans ?_
      rw [mfderiv_eq_fderiv]; rfl
    refine Eq.trans ?_ (congrArg₂ (fun x y : E4 =>
      cylinderMetric g (ψ' (branchedSquare 2 u)) x y) (hd v) (hd w)).symm
    refine Eq.trans ?_ (cylinderMetric_apply g _ _ _).symm
    obtain ⟨a₁, b₁⟩ := hdψ _ hu (fderiv ℝ (branchedSquare 2) u v)
    obtain ⟨a₂, b₂⟩ := hdψ _ hu (fderiv ℝ (branchedSquare 2) u w)
    rw [a₁, a₂, b₁, b₂, (hprjd v).1, (hprjd v).2, (hprjd w).1, (hprjd w).2, hside, hlevel _ hu]
    change _ + Q (prj u) (prj v) (prj w) = _
    rw [hpull (prj u) hu.1 hu0 (prj v) (prj w)]
    refine congrArg₂ (· + ·) rfl ?_
    exact congrArg₂ (fun x y : E3 => g (ψ (branchedSquare 1 (prj u))) x y) (hd1 _) (hd1 _)

/-- The cylinder on an orbifold metric of the torus with cone angle `π` along `K` has cone angle
`π` along `[0, 1] × K`. -/
theorem isConeAnglePiMetric_cylinderMetric {K : Set (FlatTorus 3)} (hK : IsClosed K)
    {g : ∀ q : FlatTorus 3, TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q →L[ℝ] ℝ}
    (hg : IsConeAnglePiMetric 1 (𝓡 3) K g) :
    IsConeAnglePiMetric 2 (𝓡∂ (3 + 1)) {p : Cyl | side p ∈ K} (cylinderMetric g) := by
  have hi : ∀ q : FlatTorus 3, q ∈ (𝓡 3).interior (FlatTorus 3) :=
    fun _ => BoundarylessManifold.isInteriorPoint
  refine ⟨fun p hp => ?_, fun p hp (v : E4) (w : E4) => ?_, fun p hp (v : E4) hv => ?_, ?_⟩
  · exact contMDiffWithinAt_cylinderMetric hK hg hp
  · rw [cylinderMetric_apply, cylinderMetric_apply, mul_comm
      ((dLevel p) v)]
    exact congrArg _ (hg.symm _ ⟨hi _, hp.2⟩ _ _)
  · rw [cylinderMetric_apply]
    obtain ⟨h0, h1⟩ := mem_interior_iff.1 hp.1
    have hc : 0 < ((level p * (1 - level p)) ^ 2)⁻¹ :=
      inv_pos.2 (pow_pos (mul_pos h0 (sub_pos.2 h1)) 2)
    rcases eq_or_ne ((dSide p) v) 0 with h | h
    · have hz : (g (side p) : E3 →L[ℝ] E3 →L[ℝ] ℝ) ((dSide p) v) ((dSide p) v) = 0 :=
        (congrArg (fun a : E3 => (g (side p) : E3 →L[ℝ] E3 →L[ℝ] ℝ) a a) h).trans (map_zero _)
      exact (mul_pos hc (mul_self_pos.2 fun hl => hv (eq_zero_of_mfderiv hp.1 hl h))).trans_eq
        ((add_zero _).symm.trans (congrArg _ hz.symm))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hc.le (mul_self_nonneg _))
        (hg.pos _ ⟨hi _, hp.2⟩ _ h)
  exact exists_chart_cylinderMetric hg

/-- The collar `(r, y) ↦ (f r, y)`. -/
def collarMap (f : ℝ → ℝ) (q : ℝ × FlatTorus 3) : Cyl := pointAt (q.2, f q.1)

/-- The collar `s = r / (1 + r)` of the incoming end. -/
def inCollar : ℝ × FlatTorus 3 → Cyl := collarMap fun r => r / (1 + r)

/-- The collar `s = 1 / (1 - r)` of the outgoing end. -/
def outCollar : ℝ × FlatTorus 3 → Cyl := collarMap fun r => 1 / (1 - r)

variable {f : ℝ → ℝ} {D : Set ℝ}

/-- The level along a collar. -/
theorem level_collarMap (hf : MapsTo f D (Icc 0 1)) {r : ℝ} (hr : r ∈ D) (y : FlatTorus 3) :
    level (collarMap f (r, y)) = f r :=
  level_pointAt (q := (y, f r)) (hf hr)

/-- A collar keeps the point of the torus. -/
theorem side_collarMap (q : ℝ × FlatTorus 3) : side (collarMap f q) = q.2 := side_pointAt _

/-- A collar with smooth level function is smooth. -/
theorem contMDiffOn_collarMap (hf : ContDiffOn ℝ ∞ f D) (hD : MapsTo f D (Icc 0 1)) :
    ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) ∞ (collarMap f) (D ×ˢ univ) :=
  contMDiffOn_pointAt.comp (f := fun q : ℝ × FlatTorus 3 => (q.2, f q.1))
    (contMDiff_snd.contMDiffOn.prodMk
      (hf.contMDiffOn.comp contMDiff_fst.contMDiffOn fun _ hq => hq.1))
    fun _ hq => ⟨trivial, hD hq.1⟩

/-- A collar with injective level function is injective. -/
theorem injOn_collarMap (hD : MapsTo f D (Icc 0 1)) (hi : InjOn f D) :
    InjOn (collarMap f) (D ×ˢ univ) := by
  rintro ⟨r, y⟩ ⟨hr, -⟩ ⟨r', y'⟩ ⟨hr', -⟩ h
  have h1 := congrArg level h
  have h2 := congrArg side h
  rw [level_collarMap hD hr, level_collarMap hD hr'] at h1
  rw [side_collarMap, side_collarMap] at h2
  exact Prod.ext (hi hr hr' h1) h2

/-- The differential of a collar, read through the level and the projection to the torus. -/
theorem mfderivWithin_collarMap (hf : ContDiffOn ℝ ∞ f D) (hD : MapsTo f D (Icc 0 1)) {r : ℝ}
    (hr : r ∈ D) (hu : UniqueDiffWithinAt ℝ D r) (y : FlatTorus 3) (v : ℝ × E3) :
    dLevel (collarMap f (r, y))
        ((mfderivWithin (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) (collarMap f) (D ×ˢ univ) (r, y) :
          ℝ × E3 →L[ℝ] E4) v) = derivWithin f D r * v.1 ∧
      dSide (collarMap f (r, y))
        ((mfderivWithin (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) (collarMap f) (D ×ˢ univ) (r, y) :
          ℝ × E3 →L[ℝ] E4) v) = v.2 := by
  have hmem : (r, y) ∈ D ×ˢ (univ : Set (FlatTorus 3)) := ⟨hr, trivial⟩
  have hus : UniqueMDiffWithinAt (𝓘(ℝ).prod (𝓡 3)) (D ×ˢ (univ : Set (FlatTorus 3))) (r, y) :=
    hu.uniqueMDiffWithinAt.prod (uniqueMDiffWithinAt_univ (𝓡 3))
  have hj := ((contMDiffOn_collarMap hf hD) _ hmem).mdifferentiableWithinAt
    (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hL := (((contMDiff_level _).mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt
    (r, y) hj.hasMFDerivWithinAt).mfderivWithin hus
  have hS := (((contMDiff_side _).mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt
    (r, y) hj.hasMFDerivWithinAt).mfderivWithin hus
  have hfd : HasMFDerivWithinAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) (f ∘ Prod.fst)
      (D ×ˢ (univ : Set (FlatTorus 3))) (r, y)
      ((ContinuousLinearMap.toSpanSingleton ℝ (derivWithin f D r)).comp
        (ContinuousLinearMap.fst ℝ ℝ E3)) :=
    ((hf r hr).differentiableWithinAt
      (by simp)).hasDerivWithinAt.hasFDerivWithinAt.hasMFDerivWithinAt.comp (r, y)
      (hasMFDerivWithinAt_fst _ (r, y)) fun q hq => hq.1
  have hLe := (hfd.congr_of_eventuallyEq (f₁ := level ∘ collarMap f)
    (eventually_nhdsWithin_of_forall fun q hq => level_collarMap hD hq.1 q.2)
    (level_collarMap hD hr y)).mfderivWithin hus
  have hSe := ((hasMFDerivWithinAt_snd _ (r, y)).congr_of_eventuallyEq (f₁ := side ∘ collarMap f)
    (eventually_nhdsWithin_of_forall fun q _ => side_collarMap q)
    (side_collarMap _)).mfderivWithin hus
  rw [hLe] at hL
  rw [hSe] at hS
  constructor
  · refine (congrArg (fun L : ℝ × E3 →L[ℝ] ℝ => L v) hL).symm.trans ?_
    change v.1 * derivWithin f D r = _
    exact mul_comm _ _
  · exact (congrArg (fun L : ℝ × E3 →L[ℝ] E3 => L v) hS).symm

/-- A collar is regular where its level function is. -/
theorem bijective_mfderivWithin_collarMap (hf : ContDiffOn ℝ ∞ f D) (hD : MapsTo f D (Icc 0 1))
    {r : ℝ} (hr : r ∈ D) (hu : UniqueDiffWithinAt ℝ D r) (hf' : derivWithin f D r ≠ 0)
    (y : FlatTorus 3) :
    Function.Bijective
      (mfderivWithin (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) (collarMap f) (D ×ˢ univ) (r, y)) := by
  set L : ℝ × E3 →L[ℝ] E4 :=
    mfderivWithin (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) (collarMap f) (D ×ˢ univ) (r, y)
  have hi : Function.Injective L := (injective_iff_map_eq_zero _).2 fun v hv => by
    obtain ⟨h1, h2⟩ := mfderivWithin_collarMap hf hD hr hu y v
    have h1' := h1.symm.trans ((congrArg (dLevel (collarMap f (r, y))) hv).trans (map_zero _))
    have h2' := h2.symm.trans ((congrArg (dSide (collarMap f (r, y))) hv).trans (map_zero _))
    exact Prod.ext ((mul_eq_zero.1 h1').resolve_left hf') h2'
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℝ (ℝ × E3) = Module.finrank ℝ E4 by simp) (f := L.toLinearMap)).1 hi⟩

/-- In a collar whose level has `(f' / (f (1 - f)))² = k / r²` the metric is `k dr² / r² + g`. -/
theorem cylinderMetric_collarMap
    (g : ∀ q : FlatTorus 3, TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q →L[ℝ] ℝ)
    (hf : ContDiffOn ℝ ∞ f D) (hD : MapsTo f D (Icc 0 1)) {r k : ℝ} (hr : D ∈ 𝓝 r)
    (hf' : ((f r * (1 - f r)) ^ 2)⁻¹ * deriv f r ^ 2 = k * (r ^ 2)⁻¹) (y : FlatTorus 3)
    (v w : ℝ × E3) :
    cylinderMetric g (collarMap f (r, y))
        (mfderiv (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) (collarMap f) (r, y) v)
        (mfderiv (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) (collarMap f) (r, y) w) =
      k * (v.1 * w.1 / r ^ 2) + (g y : E3 →L[ℝ] E3 →L[ℝ] ℝ) v.2 w.2 := by
  have hu' : UniqueDiffWithinAt ℝ D r := uniqueDiffWithinAt_of_mem_nhds hr
  have e := mfderivWithin_of_mem_nhds (I := 𝓘(ℝ).prod (𝓡 3)) (I' := 𝓡∂ (3 + 1))
    (f := collarMap f) (prod_mem_nhds hr (univ_mem : (univ : Set (FlatTorus 3)) ∈ 𝓝 y))
  obtain ⟨a₁, b₁⟩ := mfderivWithin_collarMap hf hD (mem_of_mem_nhds hr) hu' y v
  obtain ⟨a₂, b₂⟩ := mfderivWithin_collarMap hf hD (mem_of_mem_nhds hr) hu' y w
  rw [e] at a₁ b₁ a₂ b₂
  refine (cylinderMetric_apply g _ _ _).trans ?_
  rw [a₁, b₁, a₂, b₂, derivWithin_of_mem_nhds hr, level_collarMap hD (mem_of_mem_nhds hr),
    side_collarMap]
  rw [show ((f r * (1 - f r)) ^ 2)⁻¹ * (deriv f r * v.1 * (deriv f r * w.1)) =
      ((f r * (1 - f r)) ^ 2)⁻¹ * deriv f r ^ 2 * (v.1 * w.1) by ring, hf', mul_assoc, inv_mul_eq_div]

/-- The incoming level function has values in the unit interval. -/
theorem mapsTo_inLevel : MapsTo (fun r : ℝ => r / (1 + r)) (Ico 0 1) (Icc 0 1) := fun r hr =>
  ⟨div_nonneg hr.1 (by linarith [hr.1]), (div_le_one (by linarith [hr.1])).2 (by linarith)⟩

/-- The outgoing level function has values in the unit interval. -/
theorem mapsTo_outLevel : MapsTo (fun r : ℝ => 1 / (1 - r)) (Ioc (-1) 0) (Icc 0 1) := fun r hr =>
  ⟨div_nonneg zero_le_one (by linarith [hr.2]),
    (div_le_one (by linarith [hr.2])).2 (by linarith [hr.2])⟩

/-- The incoming level function is smooth. -/
theorem contDiffOn_inLevel : ContDiffOn ℝ ∞ (fun r : ℝ => r / (1 + r)) (Ico 0 1) :=
  contDiffOn_id.div (contDiffOn_const.add contDiffOn_id) fun r hr => by
    have := hr.1
    linarith

/-- The outgoing level function is smooth. -/
theorem contDiffOn_outLevel : ContDiffOn ℝ ∞ (fun r : ℝ => 1 / (1 - r)) (Ioc (-1) 0) :=
  contDiffOn_const.div (contDiffOn_const.sub contDiffOn_id) fun r hr => by
    have := hr.2
    linarith

/-- The derivative of `r / (1 + r)`. -/
theorem hasDerivAt_inLevel {r : ℝ} (h : 1 + r ≠ 0) :
    HasDerivAt (fun r : ℝ => r / (1 + r)) (1 / (1 + r) ^ 2) r := by
  refine ((hasDerivAt_id r).div ((hasDerivAt_id r).const_add 1) h).congr_deriv ?_
  simp

/-- The derivative of `1 / (1 - r)`. -/
theorem hasDerivAt_outLevel {r : ℝ} (h : 1 - r ≠ 0) :
    HasDerivAt (fun r : ℝ => 1 / (1 - r)) (1 / (1 - r) ^ 2) r := by
  refine ((hasDerivAt_const r (1 : ℝ)).div ((hasDerivAt_id r).const_sub 1) h).congr_deriv ?_
  simp

/-- The incoming collar has bijective differentials. -/
theorem bijective_mfderivWithin_inCollar (p : ℝ × FlatTorus 3) (hp : p ∈ Ico (0 : ℝ) 1 ×ˢ univ) :
    Function.Bijective
      (mfderivWithin (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) inCollar (Ico 0 1 ×ˢ univ) p) := by
  obtain ⟨r, y⟩ := p
  have hr : r ∈ Ico (0 : ℝ) 1 := hp.1
  have hu := uniqueDiffOn_Ico (0 : ℝ) 1 r hr
  refine bijective_mfderivWithin_collarMap contDiffOn_inLevel mapsTo_inLevel hr hu ?_ y
  rw [(hasDerivAt_inLevel (by linarith [hr.1])).hasDerivWithinAt.derivWithin hu]
  exact (by have := hr.1; positivity : (0 : ℝ) < 1 / (1 + r) ^ 2).ne'

/-- The outgoing collar has bijective differentials. -/
theorem bijective_mfderivWithin_outCollar (p : ℝ × FlatTorus 3)
    (hp : p ∈ Ioc (-1 : ℝ) 0 ×ˢ univ) :
    Function.Bijective
      (mfderivWithin (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) outCollar (Ioc (-1) 0 ×ˢ univ) p) := by
  obtain ⟨r, y⟩ := p
  have hr : r ∈ Ioc (-1 : ℝ) 0 := hp.1
  have hu := uniqueDiffOn_Ioc (-1 : ℝ) 0 r hr
  refine bijective_mfderivWithin_collarMap contDiffOn_outLevel mapsTo_outLevel hr hu ?_ y
  rw [(hasDerivAt_outLevel (by linarith [hr.2])).hasDerivWithinAt.derivWithin hu]
  have : (0 : ℝ) < 1 - r := by linarith [hr.2]
  exact (by positivity : (0 : ℝ) < 1 / (1 - r) ^ 2).ne'

/-- The incoming collar is injective. -/
theorem injOn_inCollar : InjOn inCollar (Ico 0 1 ×ˢ univ) :=
  injOn_collarMap mapsTo_inLevel fun a ha b hb h => by
    have h' : a / (1 + a) = b / (1 + b) := h
    rw [div_eq_div_iff (by linarith [ha.1]) (by linarith [hb.1])] at h'
    linarith

/-- The outgoing collar is injective. -/
theorem injOn_outCollar : InjOn outCollar (Ioc (-1) 0 ×ˢ univ) :=
  injOn_collarMap mapsTo_outLevel fun a ha b hb h => by
    have h' : 1 / (1 - a) = 1 / (1 - b) := h
    rw [div_eq_div_iff (by linarith [ha.2]) (by linarith [hb.2])] at h'
    linarith

/-- The incoming collar fills the levels below one half. -/
theorem image_inCollar : inCollar '' (Ico 0 1 ×ˢ univ) = {p : Cyl | level p < 1 / 2} := by
  ext p
  constructor
  · rintro ⟨⟨r, y⟩, ⟨hr, -⟩, rfl⟩
    change level (collarMap _ (r, y)) < 1 / 2
    rw [level_collarMap mapsTo_inLevel hr, div_lt_iff₀ (by linarith [hr.1])]
    linarith [hr.2]
  · intro (hp : level p < 1 / 2)
    have h0 := (level_mem p).1
    have h1 : 0 < 1 - level p := by linarith
    have hr : level p / (1 - level p) ∈ Ico (0 : ℝ) 1 :=
      ⟨div_nonneg h0 h1.le, (div_lt_one h1).2 (by linarith)⟩
    refine ⟨(level p / (1 - level p), side p), ⟨hr, trivial⟩,
      ext_level_side ((level_collarMap mapsTo_inLevel hr _).trans ?_) (side_collarMap _)⟩
    field_simp
    ring

/-- The outgoing collar fills the levels above one half. -/
theorem image_outCollar : outCollar '' (Ioc (-1) 0 ×ˢ univ) = {p : Cyl | 1 / 2 < level p} := by
  ext p
  constructor
  · rintro ⟨⟨r, y⟩, ⟨hr, -⟩, rfl⟩
    change 1 / 2 < level (collarMap _ (r, y))
    rw [level_collarMap mapsTo_outLevel hr, div_lt_div_iff₀ two_pos (by linarith [hr.2])]
    linarith [hr.1]
  · intro (hp : 1 / 2 < level p)
    have h1 := (level_mem p).2
    have h0 : 0 < level p := by linarith
    have hr : 1 - 1 / level p ∈ Ioc (-1 : ℝ) 0 := by
      constructor
      · rw [neg_lt_sub_iff_lt_add, div_lt_iff₀ h0]; linarith
      · rw [sub_nonpos, le_div_iff₀ h0]; linarith
    refine ⟨(1 - 1 / level p, side p), ⟨hr, trivial⟩,
      ext_level_side ((level_collarMap mapsTo_outLevel hr _).trans ?_) (side_collarMap _)⟩
    field_simp
    ring

/-- The incoming collar has open image. -/
theorem isOpen_image_inCollar : IsOpen (inCollar '' (Ico 0 1 ×ˢ univ)) := by
  rw [image_inCollar]
  exact isOpen_lt contMDiff_level.continuous continuous_const

/-- The outgoing collar has open image. -/
theorem isOpen_image_outCollar : IsOpen (outCollar '' (Ioc (-1) 0 ×ˢ univ)) := by
  rw [image_outCollar]
  exact isOpen_lt continuous_const contMDiff_level.continuous

/-- The two collars are disjoint. -/
theorem disjoint_collars :
    Disjoint (inCollar '' (Ico 0 1 ×ˢ univ)) (outCollar '' (Ioc (-1) 0 ×ˢ univ)) := by
  rw [image_inCollar, image_outCollar]
  exact disjoint_left.2 fun p (hp : level p < 1 / 2) (hp' : 1 / 2 < level p) => lt_asymm hp hp'

/-- The incoming collar starts at the incoming end. -/
theorem inCollar_zero (y : FlatTorus 3) : inCollar (0, y) = cylinder.incl (Sum.inl y) :=
  ext_level_side ((level_collarMap mapsTo_inLevel ⟨le_rfl, one_pos⟩ y).trans
    (by rw [level_incl_inl, zero_div])) ((side_collarMap _).trans (side_incl_inl y).symm)

/-- The outgoing collar starts at the outgoing end. -/
theorem outCollar_zero (y : FlatTorus 3) : outCollar (0, y) = cylinder.incl (Sum.inr y) :=
  ext_level_side ((level_collarMap mapsTo_outLevel ⟨by norm_num, le_rfl⟩ y).trans
    (by rw [level_incl_inr, sub_zero, div_one])) ((side_collarMap _).trans (side_incl_inr y).symm)

/-- The cylinder metric is `dr² / r² + g` in the incoming collar. -/
theorem cylinderMetric_inCollar
    (g : ∀ q : FlatTorus 3, TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q →L[ℝ] ℝ) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) (h0 : r ≠ 0) (y : FlatTorus 3) (v w : ℝ × E3) :
    cylinderMetric g (inCollar (r, y))
        (mfderiv (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) inCollar (r, y) v)
        (mfderiv (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) inCollar (r, y) w) =
      v.1 * w.1 / r ^ 2 + (g y : E3 →L[ℝ] E3 →L[ℝ] ℝ) v.2 w.2 := by
  have h1 : (1 : ℝ) + r ≠ 0 := by linarith [hr.1]
  refine (cylinderMetric_collarMap (k := 1) g contDiffOn_inLevel mapsTo_inLevel
    (Ico_mem_nhds (hr.1.lt_of_ne h0.symm) hr.2) ?_ y v w).trans (by rw [one_mul])
  rw [(hasDerivAt_inLevel h1).deriv]
  field_simp
  ring

/-- The cylinder metric is `dr² / r² + g` in the outgoing collar. -/
theorem cylinderMetric_outCollar
    (g : ∀ q : FlatTorus 3, TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q →L[ℝ] ℝ) {r : ℝ}
    (hr : r ∈ Ioc (-1 : ℝ) 0) (h0 : r ≠ 0) (y : FlatTorus 3) (v w : ℝ × E3) :
    cylinderMetric g (outCollar (r, y))
        (mfderiv (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) outCollar (r, y) v)
        (mfderiv (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) outCollar (r, y) w) =
      v.1 * w.1 / r ^ 2 + (g y : E3 →L[ℝ] E3 →L[ℝ] ℝ) v.2 w.2 := by
  have h1 : (1 : ℝ) - r ≠ 0 := by linarith [hr.2]
  refine (cylinderMetric_collarMap (k := 1) g contDiffOn_outLevel mapsTo_outLevel
    (Ioc_mem_nhds hr.1 (hr.2.lt_of_ne h0)) ?_ y v w).trans (by rw [one_mul])
  rw [(hasDerivAt_outLevel h1).deriv, show (1 / (1 - r) * (1 - 1 / (1 - r))) = -r / (1 - r) ^ 2 by
    field_simp; ring]
  field_simp

/-- Along any collar of the incoming end the radial direction has squared length asymptotic to
`dr² / r²` in the cylinder metric: `r² g(∂_r, ∂_r) → 1` off the singular set. -/
theorem tendsto_collar
    {g : ∀ q : FlatTorus 3, TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q →L[ℝ] ℝ}
    {y : FlatTorus 3}
    (hg : ContDiffAt ℝ ∞ (fun z : E3 => (show E3 →L[ℝ] E3 →L[ℝ] ℝ from g (FlatTorus.proj z)))
      (chartAt E3 y y))
    {j : ℝ × FlatTorus 3 → Cyl}
    (hj : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) ∞ j (Ico 0 1 ×ˢ univ))
    (hb : Function.Surjective
      (mfderivWithin (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) j (Ico 0 1 ×ˢ univ) (0, y)))
    (h0 : ∀ z, j (0, z) = TorusAxis.cylinder.incl (Sum.inl z)) :
    Tendsto (fun r => r ^ 2 * cylinderMetric g (j (r, y))
        (mfderiv (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) j (r, y) ((1, 0) : ℝ × E3))
        (mfderiv (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) j (r, y) ((1, 0) : ℝ × E3)))
      (𝓝[>] 0) (𝓝 1) := by
  set h : ℝ → ℝ := fun r => level (j (r, y)) with hh
  set s : Set (ℝ × FlatTorus 3) := Ico (0 : ℝ) 1 ×ˢ univ
  have hud : UniqueDiffOn ℝ (Ico (0 : ℝ) 1) := uniqueDiffOn_Ico 0 1
  have hD : ∀ r ∈ Ico (0 : ℝ) 1, ∀ z, HasMFDerivWithinAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) (level ∘ j) s
      (r, z) ((dLevel (j (r, z))).comp
        (mfderivWithin (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) j s (r, z) : ℝ × E3 →L[ℝ] E4)) :=
    fun r hr z => ((contMDiff_level _).mdifferentiableAt (by simp)).hasMFDerivAt
      |>.comp_hasMFDerivWithinAt (r, z) ((hj (r, z) ⟨hr, trivial⟩).mdifferentiableWithinAt
        (show (∞ : WithTop ℕ∞) ≠ 0 by simp)).hasMFDerivWithinAt
  have hsm : ContDiffOn ℝ ∞ h (Ico 0 1) :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiff_level.comp_contMDiffOn hj).comp
      (contMDiffOn_id.prodMk contMDiffOn_const) fun r hr => ⟨hr, trivial⟩)
  have hdh : ∀ r ∈ Ico (0 : ℝ) 1, derivWithin h (Ico 0 1) r = dLevel (j (r, y))
      ((mfderivWithin (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) j s (r, y) : ℝ × E3 →L[ℝ] E4) (1, 0)) := by
    intro r hr
    have hi : HasMFDerivWithinAt 𝓘(ℝ) (𝓘(ℝ).prod (𝓡 3)) (fun t : ℝ => (t, y)) (Ico 0 1) r
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E3)) :=
      (hasMFDerivAt_id r).hasMFDerivWithinAt.prodMk (hasMFDerivWithinAt_const y _ r)
    have hmaps : MapsTo (fun t : ℝ => (t, y)) (Ico 0 1) s := fun t ht => ⟨ht, trivial⟩
    have h1 := ((hD r hr y).comp r hi hmaps).mfderivWithin (hud r hr).uniqueMDiffWithinAt
    rw [mfderivWithin_eq_fderivWithin] at h1
    exact (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h1).trans rfl
  have hh0 : h 0 = 0 := (congrArg level (h0 y)).trans (level_incl_inl y)
  set a := derivWithin h (Ico 0 1) 0 with ha
  have ha0 : a ≠ 0 := by
    intro ha0
    have hmem : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
    have hy : ∀ u : E3, dLevel (j (0, y))
        ((mfderivWithin (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) j s (0, y) : ℝ × E3 →L[ℝ] E4) (0, u)) =
          0 := by
      intro u
      have hi : HasMFDerivWithinAt (𝓡 3) (𝓘(ℝ).prod (𝓡 3)) (fun z : FlatTorus 3 => ((0 : ℝ), z))
          univ y ((0 : E3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E3)) :=
        (hasMFDerivWithinAt_const (0 : ℝ) _ y).prodMk (hasMFDerivAt_id y).hasMFDerivWithinAt
      have h1 := ((hD 0 hmem y).comp y hi fun z _ => ⟨hmem, trivial⟩).mfderivWithin
        (uniqueMDiffWithinAt_univ (𝓡 3))
      rw [mfderivWithin_univ, show (level ∘ j) ∘ (fun z : FlatTorus 3 => ((0 : ℝ), z)) =
        fun _ => (0 : ℝ) from funext fun z => (congrArg level (h0 z)).trans (level_incl_inl z),
        mfderiv_const] at h1
      exact (congrArg (fun L : E3 →L[ℝ] ℝ => L u) h1).symm
    set Dj : ℝ × E3 →L[ℝ] E4 := mfderivWithin (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) j s (0, y)
    obtain ⟨v, hv⟩ : ∃ v : ℝ × E3, Dj v =
        (mfderivWithin (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) inCollar s (0, y) : ℝ × E3 →L[ℝ] E4)
          (1, 0) := hb _
    have hone := (mfderivWithin_collarMap contDiffOn_inLevel mapsTo_inLevel hmem
      (hud 0 hmem) y (1, 0)).1
    rw [(hasDerivAt_inLevel (by norm_num : (1 : ℝ) + 0 ≠ 0)).hasDerivWithinAt.derivWithin
      (hud 0 hmem)] at hone
    have hzero : dLevel (j (0, y)) (Dj v) = 0 := by
      have hsplit : v = v.1 • ((1, 0) : ℝ × E3) + ((0 : ℝ), v.2) :=
        Prod.ext (by simp) (by simp)
      have h10 : dLevel (j (0, y)) (Dj ((1, 0) : ℝ × E3)) = 0 := (hdh 0 hmem).symm.trans ha0
      rw [hsplit, map_add, map_add, map_smul, map_smul, h10, smul_zero, zero_add]
      exact hy v.2
    have e : j (0, y) = inCollar (0, y) := (h0 y).trans (inCollar_zero y).symm
    have h2 : (0 : ℝ) = 1 / (1 + 0) ^ 2 * ((1, 0) : ℝ × E3).1 := by
      refine Eq.trans ?_ hone
      refine hzero.symm.trans ?_
      rw [hv, e]
      rfl
    norm_num at h2
  have hdc : ContinuousWithinAt (derivWithin h (Ico 0 1)) (Ico 0 1) 0 :=
    hsm.continuousOn_derivWithin hud (by simp) 0 ⟨le_rfl, one_pos⟩
  have hd1 : Tendsto (derivWithin h (Ico 0 1)) (𝓝[>] 0) (𝓝 a) := by
    have := hdc.tendsto
    rw [nhdsWithin_Ico_eq_nhdsGE one_pos] at this
    exact this.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hh1 : Tendsto h (𝓝[>] 0) (𝓝 0) := by
    have := (hsm.continuousOn 0 ⟨le_rfl, one_pos⟩).tendsto
    rw [nhdsWithin_Ico_eq_nhdsGE one_pos, hh0] at this
    exact this.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hslope : Tendsto (fun r => h r / r) (𝓝[>] 0) (𝓝 a) := by
    have hd := hasDerivWithinAt_iff_tendsto_slope.1
      ((hsm 0 ⟨le_rfl, one_pos⟩).differentiableWithinAt (by simp)).hasDerivWithinAt
    rw [Ico_sdiff_left, nhdsWithin_Ioo_eq_nhdsGT one_pos] at hd
    exact hd.congr' (Eventually.of_forall fun r => by
      rw [slope_def_field, hh0, sub_zero, sub_zero])
  have hlim : Tendsto (fun r => (derivWithin h (Ico 0 1) r / (h r / r * (1 - h r))) ^ 2)
      (𝓝[>] 0) (𝓝 1) := by
    have := (hd1.div (hslope.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hh1))
      (by simpa using ha0)).pow 2
    simpa [div_self ha0] using this
  set c := chartAt E3 y
  set σ : ℝ → FlatTorus 3 := fun r => side (j (r, y))
  have hσ : ContMDiffOn 𝓘(ℝ) (𝓡 3) ∞ σ (Ico 0 1) :=
    (contMDiff_side.comp_contMDiffOn hj).comp (contMDiffOn_id.prodMk contMDiffOn_const)
      fun r hr => ⟨hr, trivial⟩
  have hσ0 : σ 0 = y := (congrArg side (h0 y)).trans (side_incl_inl y)
  have hev : ∀ᶠ r in 𝓝[≥] (0 : ℝ), σ r ∈ c.source := by
    rw [← nhdsWithin_Ico_eq_nhdsGE one_pos]
    exact ((hσ 0 ⟨le_rfl, one_pos⟩).continuousWithinAt).eventually_mem
      (c.open_source.mem_nhds (hσ0.symm ▸ mem_chart_source E3 y))
  obtain ⟨d, hd, hdsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
  set b := min d 1
  have hb0 : 0 < b := lt_min hd one_pos
  have hsub : Ico 0 b ⊆ Ico (0 : ℝ) 1 := Ico_subset_Ico_right (min_le_right _ _)
  set τ : ℝ → E3 := fun r => c (σ r)
  have hτ : ContDiffOn ℝ ∞ τ (Ico 0 b) :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (n := ∞) y)).comp (hσ.mono hsub) fun r hr =>
        hdsub ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩)
  have hτ1 : Tendsto τ (𝓝[>] 0) (𝓝 (c y)) := by
    have := (hτ.continuousOn 0 ⟨le_rfl, hb0⟩).tendsto
    rw [nhdsWithin_Ico_eq_nhdsGE hb0, show τ 0 = c y from congrArg c hσ0] at this
    exact this.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hτ2 : Tendsto (derivWithin τ (Ico 0 b)) (𝓝[>] 0) (𝓝 (derivWithin τ (Ico 0 b) 0)) := by
    have := (hτ.continuousOn_derivWithin (uniqueDiffOn_Ico 0 b) (by simp) 0 ⟨le_rfl, hb0⟩).tendsto
    rw [nhdsWithin_Ico_eq_nhdsGE hb0] at this
    exact this.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hr2 : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_pow 2).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hrest : Tendsto (fun r => r ^ 2 *
      (show E3 →L[ℝ] E3 →L[ℝ] ℝ from g (FlatTorus.proj (τ r))) (derivWithin τ (Ico 0 b) r)
        (derivWithin τ (Ico 0 b) r)) (𝓝[>] 0) (𝓝 0) := by
    have hB : Tendsto (fun r => (show E3 →L[ℝ] E3 →L[ℝ] ℝ from g (FlatTorus.proj (τ r)))) (𝓝[>] 0)
        (𝓝 (show E3 →L[ℝ] E3 →L[ℝ] ℝ from g (FlatTorus.proj (c y)))) :=
      hg.continuousAt.tendsto.comp hτ1
    have hF : Continuous fun p : (E3 →L[ℝ] E3 →L[ℝ] ℝ) × E3 => p.1 p.2 p.2 :=
      (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
    have hap : Tendsto (fun r => (show E3 →L[ℝ] E3 →L[ℝ] ℝ from g (FlatTorus.proj (τ r)))
        (derivWithin τ (Ico 0 b) r) (derivWithin τ (Ico 0 b) r)) (𝓝[>] 0)
        (𝓝 ((show E3 →L[ℝ] E3 →L[ℝ] ℝ from g (FlatTorus.proj (c y)))
          (derivWithin τ (Ico 0 b) 0) (derivWithin τ (Ico 0 b) 0))) :=
      (hF.tendsto _).comp (hB.prodMk_nhds hτ2)
    have := hr2.mul hap
    rwa [zero_mul] at this
  have hsum := hlim.add hrest
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hb0] with r hr
  have hr' : r ∈ Ico (0 : ℝ) 1 := hsub ⟨hr.1.le, hr.2⟩
  have hn : Ico (0 : ℝ) 1 ∈ 𝓝 r := Ico_mem_nhds hr.1 (hr.2.trans_le (min_le_right _ _))
  have hnb : Ico (0 : ℝ) b ∈ 𝓝 r := Ico_mem_nhds hr.1 hr.2
  have hsrc : ∀ t ∈ Ico (0 : ℝ) b, FlatTorus.proj (τ t) = σ t := fun t ht =>
    FlatTorus.proj_extChartAt y (q' := σ t)
      (by simpa [c] using hdsub ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩)
  have e := mfderivWithin_of_mem_nhds (I := 𝓘(ℝ).prod (𝓡 3)) (I' := 𝓡∂ (3 + 1)) (f := j)
    (prod_mem_nhds hn (univ_mem : (univ : Set (FlatTorus 3)) ∈ 𝓝 y))
  have hdh' := hdh r hr'
  rw [e] at hdh'
  have hds : dSide (j (r, y)) (mfderiv (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) j (r, y)
      ((1, 0) : ℝ × E3)) = derivWithin τ (Ico 0 b) r := by
    have hjd := ((hj (r, y) ⟨hr', trivial⟩).contMDiffAt (prod_mem_nhds hn
      (univ_mem : (univ : Set (FlatTorus 3)) ∈ 𝓝 y))).mdifferentiableAt
      (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
    have hi : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod (𝓡 3)) (fun t : ℝ => (t, y)) r
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E3)) :=
      (hasMFDerivAt_id r).prodMk (hasMFDerivAt_const y r)
    have h1 := ((((contMDiff_side _).mdifferentiableAt (by simp)).hasMFDerivAt.comp (r, y)
      hjd.hasMFDerivAt).comp r hi).mfderiv
    have hτd : HasMFDerivAt 𝓘(ℝ) (𝓡 3) (FlatTorus.proj ∘ τ) r
        ((ContinuousLinearMap.id ℝ E3).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (derivWithin τ (Ico 0 b) r))) := by
      have hp := ((FlatTorus.contMDiff_proj ∞ (τ r)).mdifferentiableAt (by simp)).hasMFDerivAt
      rw [FlatTorus.mfderiv_proj] at hp
      exact hp.comp r ((((hτ r ⟨hr.1.le, hr.2⟩).differentiableWithinAt
        (by simp)).hasDerivWithinAt.hasDerivAt hnb).hasFDerivAt.hasMFDerivAt)
    rw [(Filter.EventuallyEq.mfderiv_eq (f₁ := (side ∘ j) ∘ fun t : ℝ => (t, y))
      (f := FlatTorus.proj ∘ τ)
      (Filter.eventually_of_mem hnb fun t ht => (hsrc t ht).symm)), hτd.mfderiv] at h1
    exact ((congrArg (fun L : ℝ →L[ℝ] E3 => L 1) h1).trans rfl).symm.trans (one_smul ℝ _)
  refine Eq.trans ?_ (congrArg (r ^ 2 * ·) (cylinderMetric_apply g (j (r, y))
    (mfderiv (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) j (r, y) ((1, 0) : ℝ × E3))
    (mfderiv (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) j (r, y) ((1, 0) : ℝ × E3))).symm)
  rw [hds, ← hdh', hsrc r ⟨hr.1.le, hr.2⟩, mul_add]
  refine congrArg₂ (· + ·) ?_ rfl
  rw [div_mul_eq_mul_div, div_div_eq_mul_div, div_pow, mul_pow]
  ring

/-- The cone metric is smooth at the point used to test the collars. -/
theorem contDiffAt_coneMetric_chart {y : FlatTorus 3} (hy : y ∉ axisCircle) :
    ContDiffAt ℝ ∞ (fun z : E3 =>
      (show E3 →L[ℝ] E3 →L[ℝ] ℝ from coneMetric (FlatTorus.proj z))) (chartAt E3 y y) := by
  have : IsBoundedSMul ℝ (E3 →L[ℝ] E3 →L[ℝ] ℝ) :=
    @NormedSpace.toIsBoundedSMul ℝ _ _ ContinuousLinearMap.toSeminormedAddCommGroup
      ContinuousLinearMap.toNormedSpace
  refine contDiffAt_const.add ((contDiffAt_coneFactor_proj ?_).smul contDiffAt_const)
  have hp : FlatTorus.proj (chartAt E3 y y) = y :=
    FlatTorus.proj_extChartAt y (q' := y) (mem_extChartAt_source y)
  rwa [hp]

/-- The point `(0, 1/2, 0)` is off the circle. -/
theorem proj_half_notMem_axisCircle :
    FlatTorus.proj (EuclideanSpace.single 1 (1 / 2) : E3) ∉ axisCircle := by
  intro h
  have h1 := h.1
  change (((EuclideanSpace.single 1 (1 / 2) : E3) 1 : ℝ) : AddCircle (1 : ℝ)) = 0 at h1
  rw [PiLp.single_apply, if_pos rfl, AddCircle.coe_eq_zero_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have : (2 * n : ℤ) = 1 := by
    have : (2 * n : ℝ) = 1 := by
      simp only [zsmul_eq_mul, mul_one] at hn
      linarith
    exact_mod_cast this
  omega

/-- The cylinder metric, put to zero at the level `1/2`. -/
def middleMetric
    (g : ∀ q : FlatTorus 3, TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q →L[ℝ] ℝ) (p : Cyl) :
    TangentSpace (𝓡∂ (3 + 1)) p →L[ℝ] TangentSpace (𝓡∂ (3 + 1)) p →L[ℝ] ℝ :=
  if level p = 1 / 2 then 0 else cylinderMetric g p

/-- A point of the middle level off the surface. -/
def middlePoint : Cyl := pointAt (FlatTorus.proj (EuclideanSpace.single 1 (1 / 2) : E3), 1 / 2)

/-- The middle point has level one half. -/
theorem level_middlePoint : level middlePoint = 1 / 2 :=
  level_pointAt ⟨by norm_num, by norm_num⟩

/-- The middle point is interior. -/
theorem middlePoint_mem_interior : middlePoint ∈ (𝓡∂ (3 + 1)).interior Cyl :=
  mem_interior_iff.2 (by rw [level_middlePoint]; norm_num)

/-- The middle point is off the surface. -/
theorem middlePoint_notMem : side middlePoint ∉ axisCircle := by
  rw [middlePoint, side_pointAt]
  exact proj_half_notMem_axisCircle

/-- The middle metric vanishes at the middle point. -/
theorem middleMetric_middlePoint
    (g : ∀ q : FlatTorus 3, TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q →L[ℝ] ℝ)
    (v w : TangentSpace (𝓡∂ (3 + 1)) middlePoint) : middleMetric g middlePoint v w = 0 := by
  rw [middleMetric, if_pos level_middlePoint]
  rfl

/-- `axisCircle` is a smooth link. -/
theorem isSmoothLink_axisCircle : IsSmoothLink axisCircle := by
  refine ⟨1, fun _ => TorusAxis.circle 0 0, fun _ => TorusAxis.isSmoothEmbedding_circle 0 0,
    fun i j hij => absurd (Subsingleton.elim i j) hij, ?_⟩
  rw [iUnion_const, TorusAxis.range_circle_zero]
  simp [axisCircle]

/-- The flat torus with the link `axisCircle`. -/
def axisLink : ThreeManifoldWithLink :=
  ⟨TorusAxis.manifold, axisCircle, isSmoothLink_axisCircle⟩

/-- The product cobordism of `axisLink` with itself. -/
def productCobordism : LinkCobordism axisLink axisLink where
  toOrientedCobordism := TorusAxis.cylinder
  surface := {p : Cyl | side p ∈ axisCircle}
  isSmoothSubmanifold := TorusAxis.isSmoothSubmanifold_cylinderOver (by
    have h := TorusAxis.isSmoothSubmanifold_setOf 0
    simpa [axisCircle] using h)
  preimage_incl := TorusAxis.preimage_incl_cylinderOver axisCircle

/-- The cylinder over the torus is connected. -/
theorem connectedSpace_cylinder : ConnectedSpace Cyl := by
  have : Nonempty (FlatTorus 3) := ⟨0⟩
  have := TorusAxis.connectedSpace
  exact TorusAxis.cylinderDiffeomorph.toHomeomorph.connectedSpace_iff.2 inferInstance

/-- The circle is closed. -/
theorem axisCircle_isClosed : IsClosed axisCircle :=
  (isClosed_eq (continuous_apply (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) 1) continuous_const).inter
    (isClosed_eq (continuous_apply (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) 2) continuous_const)

/-- A positive multiple of an orbifold metric of cone angle `π` is one as well. -/
theorem isConeAnglePiMetric_smul {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {k : ℕ} {S : Set M}
    {g : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {c : ℝ} (hc : 0 < c)
    (hg : IsConeAnglePiMetric k I S g) :
    IsConeAnglePiMetric k I S fun x => c • g x := by
  refine ⟨ContMDiffOn.const_smul_section hg.contMDiffOn, fun x hx v w => ?_, fun x hx v hv => ?_,
    fun p hp => ?_⟩
  · exact congrArg (c * ·) (hg.symm x hx v w)
  · exact mul_pos hc (hg.pos x hx v hv)
  obtain ⟨V, ψ, Q, h1, h2, h3, h4, h5, h6, h7, h8, h9, hQ, hQp, hpull⟩ := hg.exists_chart p hp
  refine ⟨V, ψ, fun q => c • Q q, h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_,
    fun q hq => ⟨fun v w => congrArg (c * ·) ((hQp q hq).1 v w),
      fun v hv => mul_pos hc ((hQp q hq).2 v hv)⟩,
    fun q hq hq2 v w => congrArg (c * ·) (hpull q hq hq2 v w)⟩
  have : IsBoundedSMul ℝ ((EuclideanSpace ℝ (Fin k) × ℂ) →L[ℝ]
      (EuclideanSpace ℝ (Fin k) × ℂ) →L[ℝ] ℝ) :=
    @NormedSpace.toIsBoundedSMul ℝ _ _ ContinuousLinearMap.toSeminormedAddCommGroup
      ContinuousLinearMap.toNormedSpace
  exact (contDiffOn_const (c := c)).smul hQ

/-- The multiples of the cone metric. -/
theorem isConeAnglePiMetric_smul_coneMetric {c : ℝ} (hc : 0 < c) :
    IsConeAnglePiMetric 1 (𝓡 3) axisCircle fun q => c • coneMetric q :=
  isConeAnglePiMetric_smul hc isConeAnglePiMetric_coneMetric

/-- A quarter of the cone metric. -/
theorem isConeAnglePiMetric_quarter_coneMetric :
    IsConeAnglePiMetric 1 (𝓡 3) axisCircle fun q => (1 / 4 : ℝ) • coneMetric q :=
  isConeAnglePiMetric_smul_coneMetric (by norm_num)

/-- The level `r² / (1 + r²)`, whose collar of the incoming end is degenerate at `r = 0`. -/
theorem mapsTo_squareLevel : MapsTo (fun r : ℝ => r ^ 2 / (1 + r ^ 2)) univ (Icc 0 1) := fun r _ =>
  ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩

/-- The level `1 / (1 + r²)`, whose collar of the outgoing end is degenerate at `r = 0`. -/
theorem mapsTo_coSquareLevel : MapsTo (fun r : ℝ => 1 / (1 + r ^ 2)) univ (Icc 0 1) := fun r _ =>
  ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [sq_nonneg r])⟩

/-- Along any collar of the incoming end a tangent vector of the end keeps at least its length:
if its squared length is `A` for all `r > 0`, the metric of the end gives it at most `A`. -/
theorem le_of_collar
    {g : ∀ q : FlatTorus 3, TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q →L[ℝ] ℝ} {x : E3}
    (hg : ContDiffAt ℝ ∞ (fun z : E3 => (show E3 →L[ℝ] E3 →L[ℝ] ℝ from g (FlatTorus.proj z))) x)
    {j : ℝ × FlatTorus 3 → Cyl}
    (hj : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) ∞ j (Ico 0 1 ×ˢ univ))
    (h0 : ∀ z, j (0, z) = TorusAxis.cylinder.incl (Sum.inl z)) {u : E3} {A : ℝ}
    (hA : ∀ r ∈ Ioo (0 : ℝ) 1, cylinderMetric g (j (r, FlatTorus.proj x))
        (mfderiv (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) j (r, FlatTorus.proj x) ((0, u) : ℝ × E3))
        (mfderiv (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) j (r, FlatTorus.proj x) ((0, u) : ℝ × E3)) = A) :
    (show E3 →L[ℝ] E3 →L[ℝ] ℝ from g (FlatTorus.proj x)) u u ≤ A := by
  set y := FlatTorus.proj x
  set P : ℝ × ℝ → ℝ × FlatTorus 3 := fun p => (p.1, FlatTorus.proj (x + p.2 • u)) with hP
  have hPs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 3)) ∞ P :=
    (contDiff_fst.contMDiff).prodMk ((FlatTorus.contMDiff_proj ∞).comp
      (contDiff_const.add (contDiff_snd.smul contDiff_const)).contMDiff)
  set U : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ univ
  set F : ℝ × ℝ → FlatTorus 3 := fun p => side (j (P p))
  have hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ F U :=
    (contMDiff_side.comp_contMDiffOn hj).comp hPs.contMDiffOn fun p hp => ⟨hp.1, trivial⟩
  have hU : UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ) U :=
    ((uniqueDiffOn_Ico (0 : ℝ) 1).prod uniqueDiffOn_univ).uniqueMDiffOn
  have hcont := hF.continuousOn_tangentMapWithin (show (1 : WithTop ℕ∞) ≤ ∞ by decide) hU
  set D : ℝ → E3 := fun r => mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F U (r, 0) ((0, 1) : ℝ × ℝ)
  have hline : Continuous fun r : ℝ =>
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm (((r, 0) : ℝ × ℝ), ((0, 1) : ℝ × ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.comp (by fun_prop)
  have hD : ContinuousOn D (Ico 0 1) :=
    FlatTorus.continuous_tangentBundle_snd.comp_continuousOn
      (hcont.comp hline.continuousOn fun r hr => ⟨hr, trivial⟩)
  have hmem : ((0 : ℝ), (0 : ℝ)) ∈ U := ⟨⟨le_rfl, one_pos⟩, trivial⟩
  have hD0 : D 0 = u := by
    have hi : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => ((0 : ℝ), t)) univ 0
        (ContinuousLinearMap.inr ℝ ℝ ℝ) :=
      (ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
    have h1 := (((hF _ hmem).mdifferentiableWithinAt
      (show (∞ : WithTop ℕ∞) ≠ 0 by simp)).hasMFDerivWithinAt.comp (0 : ℝ) hi
      fun t _ => ⟨⟨le_rfl, one_pos⟩, trivial⟩).mfderivWithin (uniqueMDiffWithinAt_univ 𝓘(ℝ))
    have hl : F ∘ (fun t : ℝ => ((0 : ℝ), t)) = FlatTorus.proj ∘ fun t : ℝ => x + t • u :=
      funext fun t => (congrArg side (h0 _)).trans (side_incl_inl _)
    have hld : DifferentiableAt ℝ (fun t : ℝ => x + t • u) 0 :=
      (differentiableAt_fun_id.smul_const u).const_add x
    rw [mfderivWithin_univ, hl, mfderiv_comp (0 : ℝ)
      ((FlatTorus.contMDiff_proj ∞ _).mdifferentiableAt (by simp)) hld.mdifferentiableAt,
      FlatTorus.mfderiv_proj, mfderiv_eq_fderiv] at h1
    refine (congrArg (fun L : ℝ →L[ℝ] E3 => L 1) h1).symm.trans ?_
    change fderiv ℝ (fun t : ℝ => x + t • u) 0 1 = u
    rw [fderiv_const_add, fderiv_fun_smul differentiableAt_id (differentiableAt_const u)]
    simp
  have hG : Tendsto (fun r => (show E3 →L[ℝ] E3 →L[ℝ] ℝ from g (side (j (r, y)))))
      (𝓝[>] 0) (𝓝 (show E3 →L[ℝ] E3 →L[ℝ] ℝ from g y)) := by
    have hc : ContinuousAt (fun q : FlatTorus 3 => (show E3 →L[ℝ] E3 →L[ℝ] ℝ from g q)) y :=
      (FlatTorus.isLocalHomeomorph_proj.map_nhds_eq x ▸
        Filter.tendsto_map'_iff.2 hg.continuousAt : Tendsto _ (𝓝 (FlatTorus.proj x)) _)
    have hs : ContinuousWithinAt (fun r => side (j (r, y))) (Ico 0 1) 0 :=
      ((contMDiff_side.comp_contMDiffOn hj).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn fun r hr => ⟨hr, trivial⟩)
          0 ⟨le_rfl, one_pos⟩
    have ht := hs.tendsto
    rw [nhdsWithin_Ico_eq_nhdsGE one_pos, h0, side_incl_inl] at ht
    exact (hc.tendsto.comp ht).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hD1 : Tendsto D (𝓝[>] 0) (𝓝 u) := by
    have ht := (hD 0 ⟨le_rfl, one_pos⟩).tendsto
    rw [nhdsWithin_Ico_eq_nhdsGE one_pos, hD0] at ht
    exact ht.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hB : Continuous fun p : (E3 →L[ℝ] E3 →L[ℝ] ℝ) × E3 => p.1 p.2 p.2 :=
    (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
  refine le_of_tendsto_of_tendsto ((hB.tendsto _).comp (hG.prodMk_nhds hD1)) tendsto_const_nhds ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with r hr
  have hn : Ico (0 : ℝ) 1 ∈ 𝓝 r := Ico_mem_nhds hr.1 hr.2
  have hy : P (r, 0) = (r, y) := by simp [hP, y]
  have hPd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod (𝓡 3)) P (r, 0)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.id ℝ E3).comp
        ((ContinuousLinearMap.toSpanSingleton ℝ u).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)))) := by
    have hp := ((FlatTorus.contMDiff_proj ∞ (x + (0 : ℝ) • u)).mdifferentiableAt
      (by simp)).hasMFDerivAt
    rw [FlatTorus.mfderiv_proj] at hp
    exact (hasFDerivAt_fst.hasMFDerivAt).prodMk (hp.comp ((r, 0) : ℝ × ℝ)
      ((((ContinuousLinearMap.toSpanSingleton ℝ u).comp
        (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasFDerivAt.const_add x).hasMFDerivAt))
  have hjd : MDifferentiableAt (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) j (P (r, 0)) := by
    rw [hy]
    exact ((hj (r, y) ⟨Ioo_subset_Ico_self hr, trivial⟩).contMDiffAt (prod_mem_nhds hn
      (univ_mem : (univ : Set (FlatTorus 3)) ∈ 𝓝 y))).mdifferentiableAt
      (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hc := (((contMDiff_side _).mdifferentiableAt (by simp)).hasMFDerivAt.comp ((r, 0) : ℝ × ℝ)
    (hjd.hasMFDerivAt.comp ((r, 0) : ℝ × ℝ) hPd)).mfderiv
  rw [← mfderivWithin_of_mem_nhds (s := U) (prod_mem_nhds hn univ_mem)] at hc
  have hDr : D r = dSide (j (P (r, 0))) (mfderiv (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) j (P (r, 0))
      ((0, (1 : ℝ) • u) : ℝ × E3)) :=
    congrArg (fun L : ℝ × ℝ →L[ℝ] E3 => L ((0, 1) : ℝ × ℝ)) hc
  rw [hy, one_smul] at hDr
  rw [← hA r hr]
  refine le_trans ?_ (le_of_eq (cylinderMetric_apply g _ _ _).symm)
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (by positivity) (mul_self_nonneg _)))
  rw [← hDr]
  exact le_rfl

/-- The shear `(q₀, q₁, q₂) ↦ (q₀ + q₁, q₁, q₂)` of the torus. -/
def shear (q : FlatTorus 3) : FlatTorus 3 := Function.update q 0 (q 0 + q 1)

/-- The linear shear. -/
def shearLin : E3 →L[ℝ] E3 :=
  ContinuousLinearMap.id ℝ E3 +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single 0 1)

/-- The first coordinate of the linear shear. -/
theorem shearLin_zero (v : E3) : shearLin v 0 = v 0 + v 1 := by simp [shearLin]

/-- The second coordinate of the linear shear. -/
theorem shearLin_one (v : E3) : shearLin v 1 = v 1 := by simp [shearLin]

/-- The third coordinate of the linear shear. -/
theorem shearLin_two (v : E3) : shearLin v 2 = v 2 := by simp [shearLin]

/-- The linear shear is bijective. -/
theorem bijective_shearLin : Function.Bijective shearLin := by
  have hi : Function.Injective shearLin := fun u v h => by
    have h0 := congrArg (fun z : E3 => z 0) h
    have h1 := congrArg (fun z : E3 => z 1) h
    have h2 := congrArg (fun z : E3 => z 2) h
    simp only [shearLin_zero, shearLin_one, shearLin_two] at h0 h1 h2
    rw [h1, add_left_inj] at h0
    exact PiLp.ext fun i => by fin_cases i <;> assumption
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := shearLin.toLinearMap)).1 hi⟩

/-- The shear lifts to the linear shear. -/
theorem shear_proj (x : E3) : shear (FlatTorus.proj x) = FlatTorus.proj (shearLin x) := by
  funext i
  fin_cases i
  · change (x 0 : AddCircle (1 : ℝ)) + x 1 = ((shearLin x 0 : ℝ) : AddCircle (1 : ℝ))
    rw [shearLin_zero, AddCircle.coe_add]
  · exact (congrArg (fun a : ℝ => (a : AddCircle (1 : ℝ))) (shearLin_one x)).symm
  · exact (congrArg (fun a : ℝ => (a : AddCircle (1 : ℝ))) (shearLin_two x)).symm

/-- The shear is injective. -/
theorem injective_shear : Function.Injective shear := fun p q h => by
  have h1 : p 1 = q 1 := congrFun h 1
  have h2 : p 2 = q 2 := congrFun h 2
  have h0 : p 0 + p 1 = q 0 + q 1 := congrFun h 0
  rw [h1, add_left_inj] at h0
  funext i
  fin_cases i <;> assumption

/-- The shear is smooth. -/
theorem contMDiff_shear : ContMDiff (𝓡 3) (𝓡 3) ∞ shear := by
  intro q
  obtain ⟨x, rfl⟩ := FlatTorus.proj_surjective q
  obtain ⟨S, hS0, hS, -, hev⟩ := exists_local_inverse ((FlatTorus.isLocalDiffeomorph_proj ∞) x)
  refine ((((FlatTorus.contMDiff_proj ∞).comp shearLin.contDiff.contMDiff) _).comp _
    hS).congr_of_eventuallyEq ?_
  filter_upwards [hev] with z hz
  exact (congrArg shear hz.1).symm.trans (shear_proj _)

/-- The differential of the shear is the linear shear. -/
theorem mfderiv_shear (q : FlatTorus 3) : mfderiv (𝓡 3) (𝓡 3) shear q = shearLin := by
  obtain ⟨x, rfl⟩ := FlatTorus.proj_surjective q
  have h := mfderiv_comp x ((contMDiff_shear _).mdifferentiableAt (by simp))
    ((FlatTorus.contMDiff_proj ∞ x).mdifferentiableAt (by simp))
  rw [show shear ∘ FlatTorus.proj = FlatTorus.proj ∘ shearLin from funext shear_proj,
    mfderiv_comp x ((FlatTorus.contMDiff_proj ∞ _).mdifferentiableAt (by simp))
      shearLin.differentiableAt.mdifferentiableAt, FlatTorus.mfderiv_proj, FlatTorus.mfderiv_proj,
    mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
  exact h.symm.trans (ContinuousLinearMap.id_comp shearLin)

/-- The collar of the incoming end twisted by the shear. -/
def shearCollar (q : ℝ × FlatTorus 3) : Cyl := inCollar (q.1, shear q.2)

/-- The shear in the second factor is smooth. -/
theorem contMDiff_prodShear :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3)) ∞
      fun q : ℝ × FlatTorus 3 => (q.1, shear q.2) :=
  contMDiff_fst.prodMk (contMDiff_shear.comp contMDiff_snd)

/-- The sheared collar is smooth. -/
theorem contMDiffOn_shearCollar :
    ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) ∞ shearCollar (Ico 0 1 ×ˢ univ) :=
  (contMDiffOn_collarMap contDiffOn_inLevel mapsTo_inLevel).comp contMDiff_prodShear.contMDiffOn
    fun _ hq => ⟨hq.1, trivial⟩

/-- The sheared collar is injective. -/
theorem injOn_shearCollar : InjOn shearCollar (Ico 0 1 ×ˢ univ) := fun p hp q hq h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj (injOn_inCollar (x₁ := (p.1, shear p.2)) ⟨hp.1, trivial⟩
    (x₂ := (q.1, shear q.2)) ⟨hq.1, trivial⟩ h)
  exact Prod.ext h1 (injective_shear h2)

/-- The sheared collar lies in the incoming collar. -/
theorem image_shearCollar_subset :
    shearCollar '' (Ico 0 1 ×ˢ univ) ⊆ inCollar '' (Ico 0 1 ×ˢ univ) :=
  fun _ ⟨q, hq, e⟩ => ⟨(q.1, shear q.2), ⟨hq.1, trivial⟩, e⟩

/-- The differential of the shear in the second factor. -/
theorem hasMFDerivAt_prodShear (q : ℝ × FlatTorus 3) :
    HasMFDerivAt (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3))
      (fun q : ℝ × FlatTorus 3 => (q.1, shear q.2)) q
      ((ContinuousLinearMap.fst ℝ ℝ E3).prod (shearLin.comp (ContinuousLinearMap.snd ℝ ℝ E3))) := by
  have h := ((contMDiff_shear q.2).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [mfderiv_shear] at h
  exact (hasMFDerivAt_fst q).prodMk (h.comp q (hasMFDerivAt_snd q))

/-- The sheared collar has bijective differentials. -/
theorem bijective_mfderivWithin_shearCollar (p : ℝ × FlatTorus 3)
    (hp : p ∈ Ico (0 : ℝ) 1 ×ˢ univ) :
    Function.Bijective
      (mfderivWithin (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) shearCollar (Ico 0 1 ×ˢ univ) p) := by
  have hmem : (p.1, shear p.2) ∈ Ico (0 : ℝ) 1 ×ˢ (univ : Set (FlatTorus 3)) := ⟨hp.1, trivial⟩
  have h := (((contMDiffOn_collarMap contDiffOn_inLevel mapsTo_inLevel)
    (p.1, shear p.2) hmem).mdifferentiableWithinAt
      (show (∞ : WithTop ℕ∞) ≠ 0 by simp)).hasMFDerivWithinAt.comp p
    (f := fun q : ℝ × FlatTorus 3 => (q.1, shear q.2))
    (hasMFDerivAt_prodShear p).hasMFDerivWithinAt
    (show MapsTo _ (Ico (0 : ℝ) 1 ×ˢ (univ : Set (FlatTorus 3))) _ from
      fun _ hq => ⟨hq.1, trivial⟩)
  have e := h.mfderivWithin ((uniqueDiffOn_Ico (0 : ℝ) 1 p.1 hp.1).uniqueMDiffWithinAt.prod
    (uniqueMDiffWithinAt_univ (𝓡 3)) : UniqueMDiffWithinAt (𝓘(ℝ).prod (𝓡 3))
      (Ico (0 : ℝ) 1 ×ˢ (univ : Set (FlatTorus 3))) (p.1, p.2))
  have hL : Function.Bijective fun v : ℝ × E3 => ((v.1, shearLin v.2) : ℝ × E3) :=
    Function.bijective_id.prodMap bijective_shearLin
  have hb := (bijective_mfderivWithin_inCollar _ hmem).comp hL
  exact (congrArg (fun L : ℝ × E3 →L[ℝ] E4 => Function.Bijective L) e).mpr hb

/-- In the sheared collar the cylinder metric has the sheared end metric. -/
theorem cylinderMetric_shearCollar {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (h0 : r ≠ 0) (y : FlatTorus 3)
    (v w : ℝ × E3) :
    cylinderMetric coneMetric (shearCollar (r, y))
        (mfderiv (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) shearCollar (r, y) v)
        (mfderiv (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) shearCollar (r, y) w) =
      v.1 * w.1 / r ^ 2 + (shearConeMetric 1 y : E3 →L[ℝ] E3 →L[ℝ] ℝ) v.2 w.2 := by
  have hd := (((contMDiffOn_collarMap contDiffOn_inLevel mapsTo_inLevel)
    (r, shear y) ⟨hr, trivial⟩).contMDiffAt (prod_mem_nhds
      (Ico_mem_nhds (hr.1.lt_of_ne h0.symm) hr.2) univ_mem)).mdifferentiableAt
    (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have e := (hd.hasMFDerivAt.comp (f := fun q : ℝ × FlatTorus 3 => (q.1, shear q.2)) (r, y)
    (hasMFDerivAt_prodShear (r, y))).mfderiv
  refine (congrArg₂ (fun a b : E4 => cylinderMetric coneMetric (shearCollar (r, y)) a b)
    (congrArg (fun L : ℝ × E3 →L[ℝ] E4 => L v) e)
    (congrArg (fun L : ℝ × E3 →L[ℝ] E4 => L w) e)).trans ?_
  refine (cylinderMetric_inCollar coneMetric hr h0 (shear y) (v.1, shearLin v.2)
    (w.1, shearLin w.2)).trans (congrArg _ ?_)
  change (shearLin v.2 0 + 0 * shearLin v.2 1) * (shearLin w.2 0 + 0 * shearLin w.2 1) +
      coneFactor y * (shearLin v.2 1 * shearLin w.2 1 + shearLin v.2 2 * shearLin w.2 2) =
    (v.2 0 + 1 * v.2 1) * (w.2 0 + 1 * w.2 1) +
      coneFactor y * (v.2 1 * w.2 1 + v.2 2 * w.2 2)
  simp only [shearLin_zero, shearLin_one, shearLin_two]
  ring

/-- The collar `s = r² / (1 + r²)`, degenerate at `r = 0`. -/
def squareCollar : ℝ × FlatTorus 3 → Cyl := collarMap fun r => r ^ 2 / (1 + r ^ 2)

/-- The collar `s = 1 / (1 + r²)`, degenerate at `r = 0`. -/
def coSquareCollar : ℝ × FlatTorus 3 → Cyl := collarMap fun r => 1 / (1 + r ^ 2)

/-- The function `r² / (1 + r²)` is smooth. -/
theorem contDiff_squareLevel : ContDiff ℝ ∞ fun r : ℝ => r ^ 2 / (1 + r ^ 2) :=
  (contDiff_id.pow 2).div (contDiff_const.add (contDiff_id.pow 2)) fun r => by
    exact (by positivity : (0 : ℝ) < 1 + r ^ 2).ne'

/-- The function `1 / (1 + r²)` is smooth. -/
theorem contDiff_coSquareLevel : ContDiff ℝ ∞ fun r : ℝ => 1 / (1 + r ^ 2) :=
  contDiff_const.div (contDiff_const.add (contDiff_id.pow 2)) fun r => by
    exact (by positivity : (0 : ℝ) < 1 + r ^ 2).ne'

/-- The degenerate incoming collar is smooth. -/
theorem contMDiffOn_squareCollar (D : Set ℝ) :
    ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) ∞ squareCollar (D ×ˢ univ) :=
  contMDiffOn_collarMap contDiff_squareLevel.contDiffOn fun r _ => mapsTo_squareLevel (mem_univ r)

/-- The degenerate outgoing collar is smooth. -/
theorem contMDiffOn_coSquareCollar (D : Set ℝ) :
    ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) ∞ coSquareCollar (D ×ˢ univ) :=
  contMDiffOn_collarMap contDiff_coSquareLevel.contDiffOn
    fun r _ => mapsTo_coSquareLevel (mem_univ r)

/-- The degenerate incoming collar is injective. -/
theorem injOn_squareCollar : InjOn squareCollar (Ico 0 1 ×ˢ univ) :=
  injOn_collarMap (fun r _ => mapsTo_squareLevel (mem_univ r)) fun a ha b hb h => by
    have h' : a ^ 2 / (1 + a ^ 2) = b ^ 2 / (1 + b ^ 2) := h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h'
    exact (sq_eq_sq₀ ha.1 hb.1).1 (by linarith)

/-- The degenerate outgoing collar is injective. -/
theorem injOn_coSquareCollar : InjOn coSquareCollar (Ioc (-1) 0 ×ˢ univ) :=
  injOn_collarMap (fun r _ => mapsTo_coSquareLevel (mem_univ r)) fun a ha b hb h => by
    have h' : 1 / (1 + a ^ 2) = 1 / (1 + b ^ 2) := h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h'
    have := (sq_eq_sq₀ (neg_nonneg.2 ha.2) (neg_nonneg.2 hb.2)).1 (by linarith)
    linarith

/-- The degenerate incoming collar starts at its end. -/
theorem squareCollar_zero (y : FlatTorus 3) :
    squareCollar (0, y) = TorusAxis.cylinder.incl (Sum.inl y) :=
  ext_level_side ((level_collarMap mapsTo_squareLevel (mem_univ 0) y).trans
    (by rw [level_incl_inl]; simp)) ((side_collarMap _).trans (side_incl_inl y).symm)

/-- The degenerate outgoing collar starts at its end. -/
theorem coSquareCollar_zero (y : FlatTorus 3) :
    coSquareCollar (0, y) = TorusAxis.cylinder.incl (Sum.inr y) :=
  ext_level_side ((level_collarMap mapsTo_coSquareLevel (mem_univ 0) y).trans
    (by rw [level_incl_inr]; simp)) ((side_collarMap _).trans (side_incl_inr y).symm)

/-- The degenerate collars are disjoint. -/
theorem disjoint_squareCollars :
    Disjoint (squareCollar '' (Ico 0 1 ×ˢ univ)) (coSquareCollar '' (Ioc (-1) 0 ×ˢ univ)) := by
  rw [disjoint_left]
  rintro _ ⟨⟨r, y⟩, ⟨hr, -⟩, rfl⟩ ⟨⟨r', y'⟩, ⟨hr', -⟩, h⟩
  have h1 : 1 / (1 + r' ^ 2) = r ^ 2 / (1 + r ^ 2) :=
    ((level_collarMap mapsTo_coSquareLevel (mem_univ r') y').symm.trans
      (congrArg level h)).trans (level_collarMap mapsTo_squareLevel (mem_univ r) y)
  rw [div_eq_div_iff (by positivity) (by positivity)] at h1
  have h2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have h3 : r' ^ 2 < 1 := by nlinarith [hr'.1, hr'.2]
  nlinarith

/-- A quarter of the cylinder metric is cylindrical in the collar `s = r² / (1 + r²)`. -/
theorem quarter_squareCollar {r : ℝ} (h0 : r ≠ 0) (y : FlatTorus 3) (v w : ℝ × E3) :
    (1 / 4 : ℝ) * cylinderMetric coneMetric (squareCollar (r, y))
        (mfderiv (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) squareCollar (r, y) v)
        (mfderiv (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) squareCollar (r, y) w) =
      v.1 * w.1 / r ^ 2 + (1 / 4 : ℝ) * (coneMetric y : E3 →L[ℝ] E3 →L[ℝ] ℝ) v.2 w.2 := by
  have h1 : (1 : ℝ) + r ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < 1 + r ^ 2).ne'
  refine (congrArg ((1 / 4 : ℝ) * ·) (cylinderMetric_collarMap (k := 4) coneMetric
    contDiff_squareLevel.contDiffOn (D := univ) mapsTo_squareLevel univ_mem ?_ y v w)).trans
      (by ring)
  have hd : HasDerivAt (fun r : ℝ => r ^ 2 / (1 + r ^ 2)) (2 * r / (1 + r ^ 2) ^ 2) r := by
    refine ((hasDerivAt_pow 2 r).div ((hasDerivAt_pow 2 r).const_add 1) h1).congr_deriv ?_
    push_cast
    ring
  rw [hd.deriv, show r ^ 2 / (1 + r ^ 2) * (1 - r ^ 2 / (1 + r ^ 2)) = r ^ 2 / (1 + r ^ 2) ^ 2 by
    field_simp; ring]
  field_simp
  ring

/-- A quarter of the cylinder metric is cylindrical in the collar `s = 1 / (1 + r²)`. -/
theorem quarter_coSquareCollar {r : ℝ} (h0 : r ≠ 0) (y : FlatTorus 3) (v w : ℝ × E3) :
    (1 / 4 : ℝ) * cylinderMetric coneMetric (coSquareCollar (r, y))
        (mfderiv (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) coSquareCollar (r, y) v)
        (mfderiv (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) coSquareCollar (r, y) w) =
      v.1 * w.1 / r ^ 2 + (1 / 4 : ℝ) * (coneMetric y : E3 →L[ℝ] E3 →L[ℝ] ℝ) v.2 w.2 := by
  have h1 : (1 : ℝ) + r ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < 1 + r ^ 2).ne'
  refine (congrArg ((1 / 4 : ℝ) * ·) (cylinderMetric_collarMap (k := 4) coneMetric
    contDiff_coSquareLevel.contDiffOn (D := univ) mapsTo_coSquareLevel univ_mem ?_ y v w)).trans
      (by ring)
  have hd : HasDerivAt (fun r : ℝ => 1 / (1 + r ^ 2)) (-(2 * r) / (1 + r ^ 2) ^ 2) r := by
    refine ((hasDerivAt_const r (1 : ℝ)).div ((hasDerivAt_pow 2 r).const_add 1) h1).congr_deriv ?_
    push_cast
    ring
  rw [hd.deriv, show 1 / (1 + r ^ 2) * (1 - 1 / (1 + r ^ 2)) = r ^ 2 / (1 + r ^ 2) ^ 2 by
    field_simp; ring]
  field_simp
  ring

/-- The middle metric is the cylinder metric off the middle level. -/
theorem middleMetric_of_ne
    (g : ∀ q : FlatTorus 3, TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q →L[ℝ] ℝ) {p : Cyl}
    (hp : level p ≠ 1 / 2) : middleMetric g p = cylinderMetric g p := if_neg hp

/-- The sheared cone metric has cone angle `π`. -/
theorem isConeAnglePiMetric_shearOne :
    IsConeAnglePiMetric 1 (𝓡 3) axisCircle (shearConeMetric 1) :=
  isConeAnglePiMetric_shearConeMetric (by norm_num)

/-- The cone metric is smooth off the circle, read on `ℝ³`. -/
theorem contDiffAt_coneMetric_proj {x : E3} (hx : FlatTorus.proj x ∉ axisCircle) :
    ContDiffAt ℝ ∞ (fun z : E3 =>
      (show E3 →L[ℝ] E3 →L[ℝ] ℝ from coneMetric (FlatTorus.proj z))) x := by
  have : IsBoundedSMul ℝ (E3 →L[ℝ] E3 →L[ℝ] ℝ) :=
    @NormedSpace.toIsBoundedSMul ℝ _ _ ContinuousLinearMap.toSeminormedAddCommGroup
      ContinuousLinearMap.toNormedSpace
  exact contDiffAt_const.add ((contDiffAt_coneFactor_proj hx).smul contDiffAt_const)

/-- The normal factor is one at `(0, 1/2, 0)`. -/
theorem coneFactor_half :
    coneFactor (FlatTorus.proj (EuclideanSpace.single 1 (1 / 2) : E3)) = 1 := by
  refine coneFactor_eq_one ?_
  rw [axisDist_proj (by simp [abs_of_pos]) (by simp)]
  simp [Real.sqrt_sq]
  norm_num

/-- The cone metric gives `(-1, 1, 0)` squared length two. -/
theorem coneMetric_eq :
    (coneMetric (FlatTorus.proj (EuclideanSpace.single 1 (1 / 2) : E3)) : E3 →L[ℝ] E3 →L[ℝ] ℝ)
      (WithLp.toLp 2 ![-1, 1, 0])
      (WithLp.toLp 2 ![-1, 1, 0]) = 2 := by
  refine (shearConeMetric_apply 0 _ _ _).trans ?_
  rw [coneFactor_half]
  simp
  norm_num

/-- The sheared metric gives `(-1, 1, 0)` squared length one. -/
theorem shearConeMetric_one_eq :
    (shearConeMetric 1 (FlatTorus.proj (EuclideanSpace.single 1 (1 / 2) : E3)) :
        E3 →L[ℝ] E3 →L[ℝ] ℝ)
      (WithLp.toLp 2 ![-1, 1, 0])
      (WithLp.toLp 2 ![-1, 1, 0]) = 1 := by
  refine (shearConeMetric_apply 1 _ _ _).trans ?_
  rw [coneFactor_half]
  simp

/-- The sheared collar has the image of the incoming collar. -/
theorem image_shearCollar :
    shearCollar '' (Ico 0 1 ×ˢ univ) = inCollar '' (Ico 0 1 ×ˢ univ) := by
  refine Subset.antisymm image_shearCollar_subset ?_
  rintro _ ⟨⟨r, y⟩, ⟨hr, -⟩, rfl⟩
  obtain ⟨x, rfl⟩ := FlatTorus.proj_surjective y
  obtain ⟨z, rfl⟩ := bijective_shearLin.2 x
  exact ⟨(r, FlatTorus.proj z), ⟨hr, trivial⟩, congrArg (fun q => inCollar (r, q)) (shear_proj z)⟩

/-- The degenerate incoming collar fills the levels below one half. -/
theorem image_squareCollar :
    squareCollar '' (Ico 0 1 ×ˢ univ) = {p : Cyl | level p < 1 / 2} := by
  ext p
  constructor
  · rintro ⟨⟨r, y⟩, ⟨hr, -⟩, rfl⟩
    change level (collarMap _ (r, y)) < 1 / 2
    rw [level_collarMap mapsTo_squareLevel (mem_univ r), div_lt_iff₀ (by positivity)]
    nlinarith [hr.1, hr.2]
  · intro (hp : level p < 1 / 2)
    have h0 := (level_mem p).1
    have h1 : 0 < 1 - level p := by linarith
    set r := √(level p / (1 - level p))
    have hr2 : r ^ 2 = level p / (1 - level p) := Real.sq_sqrt (div_nonneg h0 h1.le)
    have hr : r ∈ Ico (0 : ℝ) 1 :=
      ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' one_pos).2 (by
        rw [one_pow, div_lt_one h1]; linarith)⟩
    refine ⟨(r, side p), ⟨hr, trivial⟩, ext_level_side
      ((level_collarMap mapsTo_squareLevel (mem_univ r) _).trans ?_) (side_collarMap _)⟩
    rw [hr2]
    field_simp
    ring

/-- The degenerate outgoing collar fills the levels above one half. -/
theorem image_coSquareCollar :
    coSquareCollar '' (Ioc (-1) 0 ×ˢ univ) = {p : Cyl | 1 / 2 < level p} := by
  ext p
  constructor
  · rintro ⟨⟨r, y⟩, ⟨hr, -⟩, rfl⟩
    change 1 / 2 < level (collarMap _ (r, y))
    rw [level_collarMap mapsTo_coSquareLevel (mem_univ r),
      div_lt_div_iff₀ two_pos (by positivity)]
    nlinarith [hr.1, hr.2]
  · intro (hp : 1 / 2 < level p)
    have h1 := (level_mem p).2
    have h0 : 0 < level p := by linarith
    set r := -√((1 - level p) / level p)
    have hr2 : r ^ 2 = (1 - level p) / level p :=
      (neg_sq _).trans (Real.sq_sqrt (div_nonneg (by linarith) h0.le))
    have hr : r ∈ Ioc (-1 : ℝ) 0 :=
      ⟨neg_lt_neg ((Real.sqrt_lt' one_pos).2 (by rw [one_pow, div_lt_one h0]; linarith)),
        neg_nonpos.2 (Real.sqrt_nonneg _)⟩
    refine ⟨(r, side p), ⟨hr, trivial⟩, ext_level_side
      ((level_collarMap mapsTo_coSquareLevel (mem_univ r) _).trans ?_) (side_collarMap _)⟩
    rw [hr2]
    field_simp
    ring

/-- The half collar `s = (1 + r) / 4` of the slice at level `1/4`, on one side only. -/
def sliceCollar : ℝ × FlatTorus 3 → Cyl := collarMap fun r => (1 + r) / 4

/-- The level function of the slice collar has values in the unit interval. -/
theorem mapsTo_sliceLevel : MapsTo (fun r : ℝ => (1 + r) / 4) (Ico 0 1) (Icc 0 1) := fun r hr =>
  ⟨by linarith [hr.1], by linarith [hr.2]⟩

/-- The level function of the slice collar is smooth. -/
theorem contDiff_sliceLevel : ContDiff ℝ ∞ fun r : ℝ => (1 + r) / 4 := by fun_prop

/-- The metric `dr² / r² + g` in the coordinate `r = 4 s - 1`. -/
def sliceMetric
    (g : ∀ q : FlatTorus 3, TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q →L[ℝ] ℝ) (p : Cyl) :
    TangentSpace (𝓡∂ (3 + 1)) p →L[ℝ] TangentSpace (𝓡∂ (3 + 1)) p →L[ℝ] ℝ :=
  (((4 * level p - 1) ^ 2)⁻¹ • (16 : ℝ) • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (dLevel p)
      (dLevel p) +
    (show E3 →L[ℝ] E3 →L[ℝ] ℝ from g (side p)).bilinearComp (dSide p) (dSide p) :
    E4 →L[ℝ] E4 →L[ℝ] ℝ)

/-- The slice metric is `dr² / r² + g` in the slice collar. -/
theorem sliceMetric_sliceCollar
    (g : ∀ q : FlatTorus 3, TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q →L[ℝ] ℝ) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) (h0 : r ≠ 0) (y : FlatTorus 3) (v w : ℝ × E3) :
    sliceMetric g (sliceCollar (r, y))
        (mfderiv (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) sliceCollar (r, y) v)
        (mfderiv (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) sliceCollar (r, y) w) =
      v.1 * w.1 / r ^ 2 + (g y : E3 →L[ℝ] E3 →L[ℝ] ℝ) v.2 w.2 := by
  have hn : Ico (0 : ℝ) 1 ∈ 𝓝 r := Ico_mem_nhds (hr.1.lt_of_ne h0.symm) hr.2
  have e := mfderivWithin_of_mem_nhds (I := 𝓘(ℝ).prod (𝓡 3)) (I' := 𝓡∂ (3 + 1))
    (f := sliceCollar) (prod_mem_nhds hn (univ_mem : (univ : Set (FlatTorus 3)) ∈ 𝓝 y))
  obtain ⟨a₁, b₁⟩ := mfderivWithin_collarMap contDiff_sliceLevel.contDiffOn mapsTo_sliceLevel hr
    (uniqueDiffWithinAt_of_mem_nhds hn) y v
  obtain ⟨a₂, b₂⟩ := mfderivWithin_collarMap contDiff_sliceLevel.contDiffOn mapsTo_sliceLevel hr
    (uniqueDiffWithinAt_of_mem_nhds hn) y w
  change dLevel (sliceCollar (r, y)) _ = _ at a₁ a₂
  change dSide (sliceCollar (r, y)) _ = _ at b₁ b₂
  rw [show mfderivWithin (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) (collarMap fun r => (1 + r) / 4)
    (Ico 0 1 ×ˢ univ) (r, y) = _ from e] at a₁ b₁ a₂ b₂
  have hd : HasDerivAt (fun r : ℝ => (1 + r) / 4) (1 / 4) r :=
    (((hasDerivAt_id r).const_add 1).div_const 4)
  rw [derivWithin_of_mem_nhds hn, hd.deriv] at a₁ a₂
  have hl : level (sliceCollar (r, y)) = (1 + r) / 4 := level_collarMap mapsTo_sliceLevel hr y
  have hs : side (sliceCollar (r, y)) = y := side_collarMap _
  change ((4 * level (sliceCollar (r, y)) - 1) ^ 2)⁻¹ * (16 * (dLevel (sliceCollar (r, y)) _ *
      dLevel (sliceCollar (r, y)) _)) +
    (show E3 →L[ℝ] E3 →L[ℝ] ℝ from g (side (sliceCollar (r, y)))) (dSide (sliceCollar (r, y)) _)
      (dSide (sliceCollar (r, y)) _) = _
  refine (congrArg₂ (· + ·)
    (congrArg (((4 * level (sliceCollar (r, y)) - 1) ^ 2)⁻¹ * ·)
      (congrArg ((16 : ℝ) * ·) (congrArg₂ (fun x z : ℝ => x * z) a₁ a₂)))
    (congrArg₂ (fun x z : E3 =>
      (show E3 →L[ℝ] E3 →L[ℝ] ℝ from g (side (sliceCollar (r, y)))) x z) b₁ b₂)).trans ?_
  rw [hl, hs]
  refine congrArg₂ (· + ·) ?_ rfl
  rw [show (4 * ((1 + r) / 4) - 1) = r by ring]
  field_simp
  ring

/-- The slice collar is injective. -/
theorem injOn_sliceCollar : InjOn sliceCollar (Ico 0 1 ×ˢ univ) :=
  injOn_collarMap mapsTo_sliceLevel fun a _ b _ h => by
    have h' : (1 + a) / 4 = (1 + b) / 4 := h
    linarith

/-- The slice collar has bijective differentials. -/
theorem bijective_mfderivWithin_sliceCollar (p : ℝ × FlatTorus 3)
    (hp : p ∈ Ico (0 : ℝ) 1 ×ˢ univ) :
    Function.Bijective
      (mfderivWithin (𝓘(ℝ).prod (𝓡 3)) (𝓡∂ (3 + 1)) sliceCollar (Ico 0 1 ×ˢ univ) p) := by
  obtain ⟨r, y⟩ := p
  have hr : r ∈ Ico (0 : ℝ) 1 := hp.1
  refine bijective_mfderivWithin_collarMap contDiff_sliceLevel.contDiffOn mapsTo_sliceLevel hr
    (uniqueDiffOn_Ico (0 : ℝ) 1 r hr) ?_ y
  have hd : HasDerivAt (fun r : ℝ => (1 + r) / 4) (1 / 4) r :=
    (((hasDerivAt_id r).const_add 1).div_const 4)
  rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ico (0 : ℝ) 1 r hr)]
  norm_num

/-- The image of the slice collar is not open. -/
theorem not_isOpen_image_sliceCollar : ¬ IsOpen (sliceCollar '' (Ico 0 1 ×ˢ univ)) := fun h => by
  have hc : ContinuousAt (fun t : ℝ => pointAt ((0 : FlatTorus 3), t)) (1 / 4) :=
    (contMDiffOn_pointAt.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t (ht : t ∈ Icc (0 : ℝ) 1) => ⟨trivial, ht⟩).continuousAt
      (Icc_mem_nhds (by norm_num) (by norm_num))
  have hmem : pointAt ((0 : FlatTorus 3), (1 / 4 : ℝ)) ∈ sliceCollar '' (Ico 0 1 ×ˢ univ) := by
    refine ⟨(0, 0), ⟨⟨le_rfl, one_pos⟩, trivial⟩, ?_⟩
    change pointAt ((0 : FlatTorus 3), (1 + 0) / 4) = _
    rw [add_zero]
  obtain ⟨t, ht, ht1, ht0⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    (hc.eventually_mem (h.mem_nhds hmem))).and (Ioo_mem_nhdsLT
      (show (0 : ℝ) < 1 / 4 by norm_num))).exists
  obtain ⟨⟨r, y⟩, ⟨hr, -⟩, e⟩ := ht
  have e' := congrArg level e
  rw [level_pointAt (q := ((0 : FlatTorus 3), t)) ⟨ht1.le, by linarith⟩] at e'
  have e2 : level (sliceCollar (r, y)) = (1 + r) / 4 := level_collarMap mapsTo_sliceLevel hr y
  rw [e2] at e'
  linarith [hr.1]

end InstantonFloer.TorusConeCylinder
