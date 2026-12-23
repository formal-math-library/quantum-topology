/-
Motions of the surface of a bordered diagram that depend on a point of the strip.
-/
import Canon.Lemmas.BorderedFloer.CurveBootstrap.OrientedChart
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ChartFamilies
import Canon.Lemmas.BorderedFloer.Strips.Setup
import Canon.Lemmas.FloerAnalysis.CPT.PlanarCurl

/-!
# Twists

An isotopy of the β-circles of a bordered diagram is carried out by diffeomorphisms `T z` of the
surface that depend on the point `z` of the strip and are the identity over its right half.  A
pair of maps `u`, `v` from a surface to the diagram and to the strip with the boundary conditions
of the diagram then stands for the map `T (v) u`, which has the boundary conditions of the moving
circles.  That this map follows a path of structures is an equation for `u`: the path is pulled
back, and the derivative of `u` is completed by the drift of the twist.

## Main definitions

* `BorderedFloer.Isotopy.Twist`: the twists, with `Twist.refl`, `Twist.symm`, `Twist.shift` and
  `Twist.slice`.
* `BorderedFloer.Isotopy.Twist.pull`, `BorderedFloer.Isotopy.Twist.drift`: the pulled back path and
  the drift; `Twist.pullCoeff` and `Twist.driftCoeff` in a chart.

## Main results

* `BorderedFloer.Isotopy.Twist.twisted_equation_iff`,
  `BorderedFloer.Isotopy.Twist.chart_equation_iff`: the equation of a twisted map.
* `BorderedFloer.Isotopy.Twist.contDiffOn_pullCoeff_family`,
  `BorderedFloer.Isotopy.Twist.continuousOn_pullCoeff_jet`,
  `BorderedFloer.Isotopy.Twist.contDiffOn_driftCoeff`: smoothness and continuity.
* `BorderedFloer.Isotopy.Twist.pull_mem`: pulled back structures are admissible.
-/

open scoped Manifold ContDiff Topology
open Set Filter FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Isotopy

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- A *twist*: diffeomorphisms of the surface, smooth in the point of the plane they depend on. -/
structure Twist (H : AnalyticBorderedDiagram Z) where
  /-- The diffeomorphism at a point of the plane. -/
  toFun : ℂ → H.Surface → H.Surface
  /-- Its inverse. -/
  inv : ℂ → H.Surface → H.Surface
  /-- The inverse on the left. -/
  inv_toFun : ∀ z a, inv z (toFun z a) = a
  /-- The inverse on the right. -/
  toFun_inv : ∀ z a, toFun z (inv z a) = a
  /-- The family is smooth. -/
  contMDiff_toFun : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
    fun q : ℂ × H.Surface => toFun q.1 q.2
  /-- So is that of the inverses. -/
  contMDiff_inv : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
    fun q : ℂ × H.Surface => inv q.1 q.2
  /-- The part of the surface that moves. -/
  support : Set H.Surface
  /-- It is closed. -/
  isClosed_support : IsClosed support
  /-- It is far from the puncture. -/
  disjoint_support : Disjoint support H.endChart.source
  /-- Nothing else moves. -/
  toFun_of_notMem : ∀ z, ∀ a ∉ support, toFun z a = a
  /-- Nothing moves on the right half of the strip. -/
  toFun_right : ∀ z : ℂ, 1 / 2 ≤ z.re → ∀ a, toFun z a = a
  /-- The height beyond which the twist does not change. -/
  height : ℝ
  /-- Far up the twist does not change. -/
  toFun_top : ∀ z : ℂ, height ≤ z.im → toFun z = toFun (z.re + height * Complex.I)
  /-- Nor far down. -/
  toFun_bot : ∀ z : ℂ, z.im ≤ -height → toFun z = toFun (z.re - height * Complex.I)

namespace Twist

variable {H : AnalyticBorderedDiagram Z} (T : Twist H)

instance : CoeFun (Twist H) fun _ => ℂ → H.Surface → H.Surface := ⟨toFun⟩

instance : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _

/-- At a fixed point of the plane the twist is smooth. -/
theorem contMDiff_apply (z : ℂ) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (T z) :=
  T.contMDiff_toFun.comp (contMDiff_const.prodMk contMDiff_id)

/-- So is its inverse. -/
theorem contMDiff_inv_apply (z : ℂ) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (T.inv z) :=
  T.contMDiff_inv.comp (contMDiff_const.prodMk contMDiff_id)

/-- The derivative of the twist at a point of the surface. -/
def deriv (z : ℂ) (a : H.Surface) : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (T z) a

/-- The derivative of the inverse at the image of a point of the surface. -/
def derivInv (z : ℂ) (a : H.Surface) : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (T.inv z) (T z a)

/-- The two derivatives are inverse to each other. -/
theorem derivInv_deriv (z : ℂ) (a : H.Surface) (v : ℂ) :
    T.derivInv z a (T.deriv z a v) = v := by
  have h := mfderiv_comp a ((T.contMDiff_inv_apply z (T z a)).mdifferentiableAt (by simp))
    ((T.contMDiff_apply z a).mdifferentiableAt (by simp))
  rw [show T.inv z ∘ T z = id from funext (T.inv_toFun z), mfderiv_id] at h
  exact (ContinuousLinearMap.ext_iff.1 h v).symm

theorem deriv_derivInv (z : ℂ) (a : H.Surface) (v : ℂ) :
    T.deriv z a (T.derivInv z a v) = v := by
  have h := mfderiv_comp (T z a) (I' := 𝓘(ℝ, ℂ)) (g := T z)
    ((T.contMDiff_apply z (T.inv z (T z a))).mdifferentiableAt (by simp))
    ((T.contMDiff_inv_apply z (T z a)).mdifferentiableAt (by simp))
  rw [show T z ∘ T.inv z = id from funext (T.toFun_inv z), mfderiv_id, T.inv_toFun] at h
  exact (ContinuousLinearMap.ext_iff.1 h v).symm

/-- The path of structures pulled back by the twist at a point of the plane. -/
def pull (z : ℂ) (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface :=
  fun s a => (T.derivInv z a).comp
    ((show ℂ →L[ℝ] ℂ from J s (T z a)).comp (T.deriv z a))

/-- The derivative of the twist in the point of the plane. -/
def velocity (z : ℂ) (a : H.Surface) : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w => T w a) z

/-- The velocity of the twist, carried back to the point that moves. -/
def drift (z : ℂ) (a : H.Surface) : ℂ →L[ℝ] ℂ := (T.derivInv z a).comp (T.velocity z a)

/-- The inverse twist. -/
def symm : Twist H where
  toFun := T.inv
  inv := T.toFun
  inv_toFun := T.toFun_inv
  toFun_inv := T.inv_toFun
  contMDiff_toFun := T.contMDiff_inv
  contMDiff_inv := T.contMDiff_toFun
  support := T.support
  isClosed_support := T.isClosed_support
  disjoint_support := T.disjoint_support
  toFun_of_notMem z a ha := by rw [← T.toFun_of_notMem z a ha, T.inv_toFun, T.toFun_of_notMem z a ha]
  toFun_right z hz a := by rw [← T.toFun_right z hz a, T.inv_toFun, T.toFun_right z hz a]
  height := T.height
  toFun_top z hz := funext fun a => by
    rw [← T.inv_toFun (z.re + T.height * Complex.I) (T.inv z a), ← T.toFun_top z hz, T.toFun_inv]
  toFun_bot z hz := funext fun a => by
    rw [← T.inv_toFun (z.re - T.height * Complex.I) (T.inv z a), ← T.toFun_bot z hz, T.toFun_inv]

section Equation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → H.Surface} {W : E → ℂ}
  {z : E}

variable (u z) in
/-- The derivative of a map to the surface. -/
def surfaceDeriv : E →L[ℝ] ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) u z

/-- The derivative of a map to the surface, together with the drift of the twist along `W`. -/
def twistedDeriv (u : E → H.Surface) (W : E → ℂ) (z : E) : E →L[ℝ] ℂ :=
  surfaceDeriv u z + (T.drift (W z) (u z)).comp (fderiv ℝ W z)

/-- The derivative of a twisted map. -/
theorem surfaceDeriv_twisted (hu : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) u z)
    (hW : DifferentiableAt ℝ W z) :
    surfaceDeriv (fun y => T (W y) (u y)) z =
      (T.deriv (W z) (u z)).comp (T.twistedDeriv u W z) := by
  have hT : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ)
      (fun q : ℂ × H.Surface => T q.1 q.2) (W z, u z) :=
    (T.contMDiff_toFun _).mdifferentiableAt (by simp)
  refine ContinuousLinearMap.ext fun w => ?_
  have h1 : surfaceDeriv (fun y => T (W y) (u y)) z w =
      T.velocity (W z) (u z) (fderiv ℝ W z w) + T.deriv (W z) (u z) (surfaceDeriv u z w) := by
    have h := mfderiv_comp z (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (f := fun y => (W y, u y)) hT
      (hW.mdifferentiableAt.prodMk hu)
    refine (ContinuousLinearMap.ext_iff.1 h w).trans ?_
    refine (mfderiv_prod_eq_add_apply hT).trans ?_
    rw [mfderiv_prodMk hW.mdifferentiableAt hu, mfderiv_eq_fderiv]
    rfl
  rw [h1]
  simp only [twistedDeriv, drift, add_apply, ContinuousLinearMap.comp_apply, map_add,
    T.deriv_derivInv]
  exact add_comm _ _

/-- The twist carries the pulled back structures to the given ones. -/
theorem deriv_pull (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (w : ℂ) (s : ℝ) (a : H.Surface) (v : ℂ) :
    T.deriv w a (T.pull w J s a v : ℂ) = (J s (T w a) (T.deriv w a v) : ℂ) :=
  T.deriv_derivInv w a _

/-- **The equation of a twisted map.** -/
theorem twisted_equation_iff (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (s : ℝ)
    (hu : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) u z) (hW : DifferentiableAt ℝ W z) (v w : E) :
    surfaceDeriv (fun y => T (W y) (u y)) z w =
        (J s (T (W z) (u z)) (surfaceDeriv (fun y => T (W y) (u y)) z v) : ℂ) ↔
      T.twistedDeriv u W z w = (T.pull (W z) J s (u z) (T.twistedDeriv u W z v) : ℂ) := by
  rw [T.surfaceDeriv_twisted hu hW]
  refine Iff.trans ?_ (Function.LeftInverse.injective (T.derivInv_deriv (W z) (u z))).eq_iff
  rw [T.deriv_pull]
  rfl

end Equation

section Chart

variable {φ ψ : OpenPartialHomeomorph H.Surface ℂ}

/-- The drift read in a chart. -/
def driftCoeff (φ : OpenPartialHomeomorph H.Surface ℂ) (q : ℂ × ℂ) : ℂ →L[ℝ] ℂ :=
  (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm q.2)).comp (T.drift q.1 (φ.symm q.2))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → H.Surface} {W : E → ℂ}
  {z : E}

/-- The derivative of a map in a chart, together with the drift along `W`. -/
def chartDeriv (φ : OpenPartialHomeomorph H.Surface ℂ) (u : E → H.Surface) (W : E → ℂ) (z : E) :
    E →L[ℝ] ℂ :=
  fderiv ℝ (φ ∘ u) z + (T.driftCoeff φ (W z, φ (u z))).comp (fderiv ℝ W z)

/-- The derivative of a map in a chart, with the drift, is the derivative of the chart applied to
the derivative of the map. -/
theorem chartDeriv_eq (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface)
    (hu : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) u z) (hz : u z ∈ φ.source) :
    T.chartDeriv φ u W z = (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (u z)).comp
      (T.twistedDeriv u W z) := by
  have h := mfderiv_comp z ((contMDiffAt_of_mem_maximalAtlas hφ hz).mdifferentiableAt (by simp)) hu
  rw [mfderiv_eq_fderiv] at h
  rw [chartDeriv, driftCoeff, φ.left_inv hz, h, twistedDeriv, ContinuousLinearMap.comp_add]
  rfl

/-- **The equation of a twisted map in a chart.** -/
theorem chart_equation_iff (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface)
    (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (s : ℝ)
    (hu : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) u z) (hW : DifferentiableAt ℝ W z)
    (hz : u z ∈ φ.source) (v w : E) :
    surfaceDeriv (fun y => T (W y) (u y)) z w =
        (J s (T (W z) (u z)) (surfaceDeriv (fun y => T (W y) (u y)) z v) : ℂ) ↔
      T.chartDeriv φ u W z w =
        chartCoeff φ (fun _ => T.pull (W z) J s) (0, φ (u z)) (T.chartDeriv φ u W z v) := by
  have hinj : Function.Injective (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (u z)) :=
    Function.LeftInverse.injective (mfderiv_symm_apply_mfderiv hφ hz)
  rw [T.twisted_equation_iff J s hu hW, T.chartDeriv_eq hφ hu hz]
  refine hinj.eq_iff.symm.trans (Eq.congr_right ?_)
  set A : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface := T.pull (W z) J
  set w₀ := T.twistedDeriv u W z v
  have key : ∀ a, a = u z → (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ a (A s a w₀) : ℂ) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (u z) (A s (u z) w₀) : ℂ) := by
    rintro a rfl
    rfl
  refine (key _ (φ.left_inv hz)).symm.trans ?_
  exact congrArg (fun x : ℂ => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm (φ (u z)))
    (A s (φ.symm (φ (u z))) x) : ℂ)) (mfderiv_symm_apply_mfderiv hφ hz w₀).symm

/-- The twist read in two charts. -/
def reading (φ ψ : OpenPartialHomeomorph H.Surface ℂ) (q : ℂ × ℂ) : ℂ := ψ (T q.1 (φ.symm q.2))

/-- The coordinates where it is defined. -/
def readingDomain (φ ψ : OpenPartialHomeomorph H.Surface ℂ) : Set (ℂ × ℂ) :=
  {q | q.2 ∈ φ.target ∧ T q.1 (φ.symm q.2) ∈ ψ.source}

/-- They form an open set. -/
theorem isOpen_readingDomain (φ ψ : OpenPartialHomeomorph H.Surface ℂ) :
    IsOpen (T.readingDomain φ ψ) := by
  have h : ContinuousOn (fun q : ℂ × ℂ => T q.1 (φ.symm q.2)) (univ ×ˢ φ.target) :=
    T.contMDiff_toFun.continuous.comp_continuousOn (continuousOn_fst.prodMk
      (φ.continuousOn_symm.comp continuousOn_snd fun _ hq => hq.2))
  have h' := h.isOpen_inter_preimage (isOpen_univ.prod φ.open_target) ψ.open_source
  convert h' using 1
  ext q
  simp [readingDomain]

/-- The twist is smooth in charts. -/
theorem contDiffOn_reading (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) :
    ContDiffOn ℝ ∞ (T.reading φ ψ) (T.readingDomain φ ψ) := by
  refine contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas hψ).comp
    (T.contMDiff_toFun.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ).comp contDiff_snd.contMDiff.contMDiffOn
        fun q hq => hq.1))) fun q hq => hq.2)

/-- The image of a coordinate lies in the domain of the inverse. -/
theorem reading_mem {q : ℂ × ℂ} (hq : q ∈ T.readingDomain φ ψ) :
    (q.1, T.reading φ ψ q) ∈ T.symm.readingDomain ψ φ := by
  refine ⟨ψ.map_source hq.2, ?_⟩
  show T.inv q.1 (ψ.symm (ψ _)) ∈ _
  rw [ψ.left_inv hq.2, T.inv_toFun]
  exact φ.map_target hq.1

/-- The derivative of the reading in the point of the surface. -/
def readingFibre (φ ψ : OpenPartialHomeomorph H.Surface ℂ) (q : ℂ × ℂ) : ℂ →L[ℝ] ℂ :=
  (fderiv ℝ (T.reading φ ψ) q).comp (ContinuousLinearMap.inr ℝ ℂ ℂ)

/-- The derivative of the reading in the point of the plane. -/
def readingBase (φ ψ : OpenPartialHomeomorph H.Surface ℂ) (q : ℂ × ℂ) : ℂ →L[ℝ] ℂ :=
  (fderiv ℝ (T.reading φ ψ) q).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)

/-- Both are smooth. -/
theorem contDiffOn_readingDeriv (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) :
    ContDiffOn ℝ ∞ (T.readingFibre φ ψ) (T.readingDomain φ ψ) ∧
      ContDiffOn ℝ ∞ (T.readingBase φ ψ) (T.readingDomain φ ψ) := by
  have h := (T.contDiffOn_reading hφ hψ).fderiv_of_isOpen (T.isOpen_readingDomain φ ψ)
    (m := ∞) (by simp)
  exact ⟨h.clm_comp contDiffOn_const, h.clm_comp contDiffOn_const⟩

/-- The derivatives of the reading are those of the twist, carried by the charts. -/
theorem readingFibre_apply (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) {q : ℂ × ℂ}
    (hq : q ∈ T.readingDomain φ ψ) (v : ℂ) :
    T.readingFibre φ ψ q v = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (T q.1 (φ.symm q.2))
      (T.deriv q.1 (φ.symm q.2) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm q.2 v)) : ℂ) := by
  have hd := ((T.contDiffOn_reading hφ hψ).contDiffAt
    ((T.isOpen_readingDomain φ ψ).mem_nhds hq)).differentiableAt (by simp)
  have h1 : T.readingFibre φ ψ q = fderiv ℝ (fun y => T.reading φ ψ (q.1, y)) q.2 :=
    (HasFDerivAt.comp (f := fun y : ℂ => (q.1, y)) q.2 hd.hasFDerivAt
      (hasFDerivAt_prodMk_right q.1 q.2)).fderiv.symm
  have m1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm q.2 :=
    (mdifferentiable_of_mem_maximalAtlas hφ).mdifferentiableAt_symm hq.1
  have m2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (T q.1) (φ.symm q.2) :=
    (T.contMDiff_apply q.1 _).mdifferentiableAt (by simp)
  have m3 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (T q.1 (φ.symm q.2)) :=
    (mdifferentiable_of_mem_maximalAtlas hψ).mdifferentiableAt hq.2
  have h2 := mfderiv_comp q.2 (I' := 𝓘(ℝ, ℂ)) (f := T q.1 ∘ φ.symm) m3 (m2.comp q.2 m1)
  rw [mfderiv_comp q.2 m2 m1, mfderiv_eq_fderiv] at h2
  rw [h1]
  exact ContinuousLinearMap.ext_iff.1 h2 v

/-- The derivative in the point of the plane. -/
theorem readingBase_apply (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) {q : ℂ × ℂ}
    (hq : q ∈ T.readingDomain φ ψ) (v : ℂ) :
    T.readingBase φ ψ q v = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (T q.1 (φ.symm q.2))
      (T.velocity q.1 (φ.symm q.2) v) : ℂ) := by
  have hd := ((T.contDiffOn_reading hφ hψ).contDiffAt
    ((T.isOpen_readingDomain φ ψ).mem_nhds hq)).differentiableAt (by simp)
  have h1 : T.readingBase φ ψ q = fderiv ℝ (fun z => T.reading φ ψ (z, q.2)) q.1 :=
    (HasFDerivAt.comp (f := fun z : ℂ => (z, q.2)) q.1 hd.hasFDerivAt
      (hasFDerivAt_prodMk_left q.1 q.2)).fderiv.symm
  have m2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => T z (φ.symm q.2)) q.1 :=
    ((T.contMDiff_toFun.comp (contMDiff_id.prodMk contMDiff_const)) _).mdifferentiableAt (by simp)
  have m3 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (T q.1 (φ.symm q.2)) :=
    (mdifferentiable_of_mem_maximalAtlas hψ).mdifferentiableAt hq.2
  have h2 := mfderiv_comp q.1 (I' := 𝓘(ℝ, ℂ)) (f := fun z => T z (φ.symm q.2)) m3 m2
  rw [mfderiv_eq_fderiv] at h2
  rw [h1]
  exact ContinuousLinearMap.ext_iff.1 h2 v

/-- The coefficients in a chart of the pulled back structures, as a function of the point of the
plane, the parameter of the path and the point of the surface. -/
def pullCoeff (φ : OpenPartialHomeomorph H.Surface ℂ) (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface)
    (q : ℂ × (ℝ × ℂ)) : ℂ →L[ℝ] ℂ :=
  chartCoeff φ (fun _ => T.pull q.1 J q.2.1) (0, q.2.2)

/-- The inverse derivative in charts. -/
theorem symm_readingFibre_apply (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) {q : ℂ × ℂ}
    (hq : q ∈ T.readingDomain φ ψ) (v : ℂ) :
    T.symm.readingFibre ψ φ (q.1, T.reading φ ψ q)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (T q.1 (φ.symm q.2)) v : ℂ) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm q.2) (T.derivInv q.1 (φ.symm q.2) v) : ℂ) := by
  refine (T.symm.readingFibre_apply hψ hφ (T.reading_mem hq) _).trans ?_
  have key : ∀ b, b = T q.1 (φ.symm q.2) → ∀ w : ℂ,
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (T.symm q.1 b) (T.symm.deriv q.1 b w) : ℂ) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm q.2) (T.derivInv q.1 (φ.symm q.2) w) : ℂ) := by
    rintro b rfl w
    have key' : ∀ a, a = φ.symm q.2 → ∀ w : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ a w : ℂ) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm q.2) w : ℂ) := by
      rintro a rfl w
      rfl
    exact key' _ (T.inv_toFun _ _) _
  refine (key _ (ψ.left_inv hq.2) _).trans ?_
  exact congrArg (fun w : ℂ => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm q.2)
    (T.derivInv q.1 (φ.symm q.2) w) : ℂ)) (mfderiv_symm_apply_mfderiv hψ hq.2 v)

/-- The drift in two charts. -/
theorem driftCoeff_eq (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) {q : ℂ × ℂ}
    (hq : q ∈ T.readingDomain φ ψ) :
    T.driftCoeff φ q = (T.symm.readingFibre ψ φ (q.1, T.reading φ ψ q)).comp
      (T.readingBase φ ψ q) := by
  refine ContinuousLinearMap.ext fun v => ?_
  refine (T.symm_readingFibre_apply hφ hψ hq _).symm.trans ?_
  exact congrArg _ (T.readingBase_apply hφ hψ hq v).symm

/-- The conjugation by the derivatives of the twist in two charts. -/
def conjugation (φ ψ : OpenPartialHomeomorph H.Surface ℂ) (q : ℂ × ℂ) :
    (ℂ →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ (T.symm.readingFibre ψ φ (q.1, T.reading φ ψ q))).comp
    ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip (T.readingFibre φ ψ q))

/-- The pulled back coefficients in two charts. -/
theorem pullCoeff_eq (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface)
    (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) {q : ℂ × (ℝ × ℂ)}
    (hq : (q.1, q.2.2) ∈ T.readingDomain φ ψ) :
    T.pullCoeff φ J q = T.conjugation φ ψ (q.1, q.2.2)
      (chartCoeff ψ (fun _ => J q.2.1) (0, T.reading φ ψ (q.1, q.2.2))) := by
  refine ContinuousLinearMap.ext fun v => ?_
  set a := φ.symm q.2.2
  set w₀ := T.readingFibre φ ψ (q.1, q.2.2) v
  have h1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm (ψ (T q.1 a)) w₀ : ℂ) =
      T.deriv q.1 a (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm q.2.2 v) := by
    rw [show w₀ = _ from T.readingFibre_apply hφ hψ hq v]
    exact mfderiv_symm_apply_mfderiv hψ hq.2 _
  have key : ∀ b, b = T q.1 a → ∀ w : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ b (J q.2.1 b w) : ℂ) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (T q.1 a) (J q.2.1 (T q.1 a) w) : ℂ) := by
    rintro b rfl w
    rfl
  have h2 : chartCoeff ψ (fun _ => J q.2.1) (0, T.reading φ ψ (q.1, q.2.2)) w₀ =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (T q.1 a) (J q.2.1 (T q.1 a)
        (T.deriv q.1 a (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm q.2.2 v))) : ℂ) := by
    rw [← h1]
    exact key _ (ψ.left_inv hq.2) _
  show _ = T.symm.readingFibre ψ φ (q.1, T.reading φ ψ (q.1, q.2.2))
    (chartCoeff ψ (fun _ => J q.2.1) (0, T.reading φ ψ (q.1, q.2.2)) w₀)
  rw [h2]
  exact (T.symm_readingFibre_apply hφ hψ hq _).symm

/-- The conjugation is smooth. -/
theorem contDiffOn_conjugation (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) :
    ContDiffOn ℝ ∞ (T.conjugation φ ψ) (T.readingDomain φ ψ) := by
  have h1 := (T.symm.contDiffOn_readingDeriv hψ hφ).1.comp
    (contDiff_fst.contDiffOn.prodMk (T.contDiffOn_reading hφ hψ)) fun q hq => T.reading_mem hq
  exact ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).contDiff.comp_contDiffOn h1).clm_comp
    ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip.contDiff.comp_contDiffOn
      (T.contDiffOn_readingDeriv hφ hψ).1)

/-- **The drift is smooth.** -/
theorem contDiffOn_driftCoeff (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) :
    ContDiffOn ℝ ∞ (T.driftCoeff φ) (univ ×ˢ φ.target) := by
  refine contDiffOn_of_locally_contDiffOn fun q hq => ?_
  set ψ := chartAt ℂ (T q.1 (φ.symm q.2))
  have hψ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) (T q.1 (φ.symm q.2))
  refine ⟨T.readingDomain φ ψ, T.isOpen_readingDomain φ ψ, ⟨hq.2, mem_chart_source ℂ _⟩, ?_⟩
  have h1 := (T.symm.contDiffOn_readingDeriv hψ hφ).1.comp
    (contDiff_fst.contDiffOn.prodMk (T.contDiffOn_reading hφ hψ)) fun q hq => T.reading_mem hq
  exact ((h1.clm_comp (T.contDiffOn_readingDeriv hφ hψ).2).congr fun q hq =>
    T.driftCoeff_eq hφ hψ hq).mono inter_subset_right

/-- **Smooth families.**  A smooth family of paths gives pulled back structures that are smooth in
the parameter, the point of the plane, the parameter of the path and the point of the surface. -/
theorem contDiffOn_pullCoeff_family {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {P : B → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U : Set B}
    (hP : ∀ x₀, ContDiffOn ℝ ∞ (fun b : B × (ℝ × ℂ) => PathCoefficients.coefficients (P b.1) x₀ b.2)
      (U ×ˢ PathSpace.chartDomain ℂ x₀))
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) :
    ContDiffOn ℝ ∞ (fun b : B × (ℂ × (ℝ × ℂ)) => T.pullCoeff φ (P b.1) b.2)
      (U ×ˢ (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ φ.target))) := by
  refine contDiffOn_of_locally_contDiffOn fun b hb => ?_
  set x₀ := T b.2.1 (φ.symm b.2.2.2)
  set ψ := chartAt ℂ x₀
  have hψ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) x₀
  have hL : ContDiff ℝ ∞ fun b : B × (ℂ × (ℝ × ℂ)) => (b.2.1, b.2.2.2) :=
    (contDiff_fst.comp contDiff_snd).prodMk (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  refine ⟨(fun b : B × (ℂ × (ℝ × ℂ)) => (b.2.1, b.2.2.2)) ⁻¹' T.readingDomain φ ψ,
    (T.isOpen_readingDomain φ ψ).preimage hL.continuous,
    ⟨hb.2.2.2, mem_chart_source ℂ x₀⟩, ?_⟩
  refine (((T.contDiffOn_conjugation hφ hψ).comp hL.contDiffOn fun b hb => hb.2).clm_apply
    ((Strips.contDiffOn_chartPath_family hP hψ).comp (contDiff_fst.contDiffOn.prodMk
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn.prodMk
        ((T.contDiffOn_reading hφ hψ).comp hL.contDiffOn fun b hb => hb.2)))
      fun b hb => ⟨hb.1.1, hb.1.2.2.1, ψ.map_source hb.2.2⟩)).congr fun b hb =>
    T.pullCoeff_eq hφ hψ (P b.1) hb.2

/-- Coefficients that are conjugate, by smooth changes, to a family with continuous first
derivatives have continuous first derivatives. -/
private theorem continuousOn_jet_conjugate {ι : Type*} {Q : Type} [TopologicalSpace ι]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {C : ι → ℝ × ℂ → (ℂ →L[ℝ] ℂ)} {D : Set (ℝ × ℂ)}
    (hC0 : ContinuousOn (fun a : ι × (ℝ × ℂ) => C a.1 a.2) (univ ×ˢ D))
    (hC1 : ContinuousOn (fun a : ι × (ℝ × ℂ) => fderivWithin ℝ (C a.1) D a.2) (univ ×ˢ D))
    (hCd : ∀ i, DifferentiableOn ℝ (C i) D) {O S : Set Q} (hO : IsOpen O) (hS : UniqueDiffOn ℝ S)
    {h : Q → ℝ × ℂ} (hh : ContDiffOn ℝ ∞ h O) {K : Q → (ℂ →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ)}
    (hK : ContDiffOn ℝ ∞ K O) (hmaps : MapsTo h (S ∩ O) D) {f : ι → Q → (ℂ →L[ℝ] ℂ)}
    (hf : ∀ i, EqOn (f i) (fun q => K q (C i (h q))) (S ∩ O)) :
    ContinuousOn (fun a : ι × Q => f a.1 a.2) (univ ×ˢ (S ∩ O)) ∧
      ContinuousOn (fun a : ι × Q => fderivWithin ℝ (f a.1) S a.2) (univ ×ˢ (S ∩ O)) := by
  have hcont : ∀ {G : Type} [TopologicalSpace G] {g : Q → G}, ContinuousOn g O →
      ContinuousOn (fun a : ι × Q => g a.2) (univ ×ˢ (S ∩ O)) := fun hg =>
    (hg.mono inter_subset_right).comp continuous_snd.continuousOn fun a ha => ha.2
  have hpair : ContinuousOn (fun a : ι × Q => (a.1, h a.2)) (univ ×ˢ (S ∩ O)) :=
    continuousOn_fst.prodMk (hcont hh.continuousOn)
  have hC0' := hC0.comp hpair fun a ha => ⟨mem_univ _, hmaps ha.2⟩
  have hC1' := hC1.comp hpair fun a ha => ⟨mem_univ _, hmaps ha.2⟩
  refine ⟨((hcont hK.continuousOn).clm_apply hC0').congr fun a ha => hf a.1 ha.2, ?_⟩
  have hdh := hcont (hh.continuousOn_fderiv_of_isOpen hO (by simp))
  have hdK := hcont (hK.continuousOn_fderiv_of_isOpen hO (by simp))
  refine (((hcont hK.continuousOn).clm_comp (hC1'.clm_comp hdh)).add
    (((ContinuousLinearMap.flipₗᵢ ℝ Q (ℂ →L[ℝ] ℂ) (ℂ →L[ℝ] ℂ)).continuous.comp_continuousOn
      hdK).clm_apply hC0')).congr fun a ha => ?_
  obtain ⟨-, haS, haO⟩ := ha
  have hd : HasFDerivWithinAt (fun q => K q (C a.1 (h q)))
      ((K a.2).comp ((fderivWithin ℝ (C a.1) D (h a.2)).comp (fderiv ℝ h a.2)) +
        (fderiv ℝ K a.2).flip (C a.1 (h a.2))) (S ∩ O) a.2 := by
    have hKd := ((hK.contDiffAt (hO.mem_nhds haO)).differentiableAt (by simp)).hasFDerivAt
    have hhd := ((hh.contDiffAt (hO.mem_nhds haO)).differentiableAt (by simp)).hasFDerivAt
    exact hKd.hasFDerivWithinAt.clm_apply
      (((hCd a.1 _ (hmaps ⟨haS, haO⟩))).hasFDerivWithinAt.comp a.2 hhd.hasFDerivWithinAt hmaps)
  exact ((hasFDerivWithinAt_inter (hO.mem_nhds haO)).1
    (hd.congr (hf a.1) (hf a.1 ⟨haS, haO⟩))).fderivWithin (hS _ haS)

/-- **Continuous families.**  For a continuous family of smooth paths the pulled back structures
and their first derivative are continuous in the index and the point. -/
theorem continuousOn_pullCoeff_jet {ι : Type*} [TopologicalSpace ι]
    {P : ι → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} (hP : Continuous P)
    (hsm : ∀ i x₀, ContDiffOn ℝ ∞ (PathCoefficients.coefficients (P i) x₀)
      (PathSpace.chartDomain ℂ x₀))
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) :
    ContinuousOn (fun a : ι × (ℂ × (ℝ × ℂ)) => T.pullCoeff φ (P a.1) a.2)
        (univ ×ˢ (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ φ.target))) ∧
      ContinuousOn (fun a : ι × (ℂ × (ℝ × ℂ)) => fderivWithin ℝ (T.pullCoeff φ (P a.1))
          (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ φ.target)) a.2)
        (univ ×ˢ (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ φ.target))) := by
  set S : Set (ℂ × (ℝ × ℂ)) := univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ φ.target)
  have hS : UniqueDiffOn ℝ S :=
    uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc zero_lt_one).prod φ.open_target.uniqueDiffOn)
  suffices h : ∀ a ∈ univ ×ˢ S, ∃ N ∈ 𝓝[univ ×ˢ S] (a : ι × (ℂ × (ℝ × ℂ))),
      ContinuousOn (fun a : ι × (ℂ × (ℝ × ℂ)) => T.pullCoeff φ (P a.1) a.2) N ∧
      ContinuousOn (fun a : ι × (ℂ × (ℝ × ℂ)) => fderivWithin ℝ (T.pullCoeff φ (P a.1)) S a.2)
        N by
    constructor <;> intro a ha <;> obtain ⟨N, hN, h1, h2⟩ := h a ha
    · exact (h1 a (mem_of_mem_nhdsWithin ha hN)).mono_of_mem_nhdsWithin hN
    · exact (h2 a (mem_of_mem_nhdsWithin ha hN)).mono_of_mem_nhdsWithin hN
  rintro ⟨i₀, q₀⟩ ⟨-, hq₀⟩
  set x₀ := T q₀.1 (φ.symm q₀.2.2)
  set ψ := chartAt ℂ x₀
  have hψ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) x₀
  have hL : ContDiff ℝ ∞ fun q : ℂ × (ℝ × ℂ) => (q.1, q.2.2) :=
    contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  set O : Set (ℂ × (ℝ × ℂ)) := (fun q => (q.1, q.2.2)) ⁻¹' T.readingDomain φ ψ
  have hO : IsOpen O := (T.isOpen_readingDomain φ ψ).preimage hL.continuous
  refine ⟨univ ×ˢ (S ∩ O), ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((hO.preimage continuous_snd).mem_nhds (show ((i₀, q₀) : ι × (ℂ × (ℝ × ℂ))).2 ∈ O from
        ⟨hq₀.2.2, mem_chart_source ℂ x₀⟩))] with a ha haO using ⟨mem_univ _, ha.2, haO⟩
  obtain ⟨hv, hdv⟩ := Strips.continuousOn_chartPath_jet hP hsm hψ
  refine continuousOn_jet_conjugate
    (C := fun i (q : ℝ × ℂ) => chartCoeff ψ (fun _ => P i q.1) (0, q.2)) hv hdv
    (fun i y hy => ?_) hO hS
    (h := fun q => (q.2.1, T.reading φ ψ (q.1, q.2.2)))
    (K := fun q => T.conjugation φ ψ (q.1, q.2.2)) (f := fun i => T.pullCoeff φ (P i)) ?_ ?_ (fun q hq => ?_) fun i q hq => ?_
  · exact ((((Strips.contDiffOn_chartPath_family (P := fun _ : ℝ => P i) (U := univ) (fun x₀ =>
      (hsm i x₀).comp contDiffOn_snd fun _ h => h.2) hψ).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn fun q hq => ⟨mem_univ (0 : ℝ), hq⟩)
          y hy).differentiableWithinAt (by simp))
  · exact (contDiff_fst.comp contDiff_snd).contDiffOn.prodMk
      ((T.contDiffOn_reading hφ hψ).comp hL.contDiffOn fun q hq => hq)
  · exact (T.contDiffOn_conjugation hφ hψ).comp hL.contDiffOn fun q hq => hq
  · exact ⟨hq.1.2.1, ψ.map_source hq.2.2⟩
  · exact T.pullCoeff_eq hφ hψ (P i) hq.2

end Chart

section Still

variable {T} {z : ℂ} {a : H.Surface}

/-- Near a point off the support the twist is the identity. -/
theorem eventually_eq_of_notMem (ha : a ∉ T.support) : ∀ᶠ b in 𝓝 a, T z b = b := by
  filter_upwards [T.isClosed_support.isOpen_compl.mem_nhds ha] with b hb
  exact T.toFun_of_notMem z b hb

/-- Where the twist is the identity so are its derivative and the inverse derivative. -/
theorem deriv_of_eventually_eq (h : ∀ᶠ b in 𝓝 a, T z b = b) :
    T.deriv z a = ContinuousLinearMap.id ℝ ℂ ∧ T.derivInv z a = ContinuousLinearMap.id ℝ ℂ := by
  have h1 : T.deriv z a = ContinuousLinearMap.id ℝ ℂ := by
    have h' : T z =ᶠ[𝓝 a] id := h
    rw [deriv, h'.mfderiv_eq, mfderiv_id]
    rfl
  refine ⟨h1, ContinuousLinearMap.ext fun v => ?_⟩
  have h2 := T.derivInv_deriv z a v
  rwa [h1] at h2

/-- There the structures are the given ones. -/
theorem pull_of_eventually_eq (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (s : ℝ)
    (h : ∀ᶠ b in 𝓝 a, T z b = b) : T.pull z J s a = J s a := by
  have key : ∀ b, b = a → ((show ℂ →L[ℝ] ℂ from J s b) : ℂ →L[ℝ] ℂ) = J s a := by
    rintro b rfl
    rfl
  refine ContinuousLinearMap.ext fun v => ?_
  show T.derivInv z a ((show ℂ →L[ℝ] ℂ from J s (T z a)) (T.deriv z a v)) = _
  rw [(deriv_of_eventually_eq h).1, (deriv_of_eventually_eq h).2, key _ h.self_of_nhds]
  rfl

/-- Off the support there is no drift. -/
theorem drift_of_notMem (ha : a ∉ T.support) : T.drift z a = 0 := by
  have h : T.velocity z a = 0 := by
    rw [velocity, show (fun w => T w a) = fun _ => a from funext fun w => T.toFun_of_notMem w a ha]
    exact mfderiv_const
  rw [drift, h, ContinuousLinearMap.comp_zero]

/-- Over the right half of the strip the structures are the given ones. -/
theorem pull_right (hz : 1 / 2 ≤ z.re) (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) :
    T.pull z J = J :=
  funext fun s => funext fun _ =>
    pull_of_eventually_eq J s (.of_forall fun b => T.toFun_right z hz b)

/-- There is no drift over the interior of the right half of the strip. -/
theorem drift_right (hz : 1 / 2 < z.re) : T.drift z a = 0 := by
  have h : (fun w => T w a) =ᶠ[𝓝 z] fun _ => a := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
    exact T.toFun_right w (le_of_lt hw) a
  have h' : T.velocity z a = 0 := by
    rw [velocity, h.mfderiv_eq]
    exact mfderiv_const
  rw [drift, h', ContinuousLinearMap.comp_zero]

/-- Far up and down the twist only depends on the abscissa. -/
theorem apply_eq_of_re_eq {w : ℂ} (h : z.re = w.re)
    (h' : T.height ≤ z.im ∧ T.height ≤ w.im ∨ z.im ≤ -T.height ∧ w.im ≤ -T.height) : T z = T w := by
  rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [T.toFun_top z h1, T.toFun_top w h2, h]
  · rw [T.toFun_bot z h1, T.toFun_bot w h2, h]

end Still

/-- A linear map of the plane with a left inverse has non-zero determinant. -/
private theorem planeDet_mul_eq_one {L M : ℂ →L[ℝ] ℂ} (h : ∀ v, M (L v) = v) :
    CPT.planeDet M * CPT.planeDet L = 1 := by
  rw [← CPT.planeDet_comp, show M.comp L = ContinuousLinearMap.id ℝ ℂ from
    ContinuousLinearMap.ext h, CPT.planeDet_id]

/-- **The twist keeps the orientation.**  The sign of the determinant does not change with the point
of the plane, and over the right half of the strip nothing moves. -/
theorem planeDet_pos (z : ℂ) (a : H.Surface) : 0 < CPT.planeDet (T.deriv z a) := by
  have hchart : ∀ {c b : H.Surface}, b ∈ (chartAt ℂ c).source →
      0 < CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ c) b) ∧
        0 < CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ c).symm (chartAt ℂ c b)) := by
    intro c b hb
    have h1 : CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ c).symm (chartAt ℂ c b)) *
        CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ c) b) = 1 := planeDet_mul_eq_one
      (mfderiv_symm_apply_mfderiv (IsManifold.chart_mem_maximalAtlas c) hb)
    have h0 := CurveBootstrap.planeDet_mfderiv_chartAt_nonneg hb
    have h2 := h0.lt_of_ne' (right_ne_zero_of_mul (h1 ▸ one_ne_zero))
    exact ⟨h2, pos_of_mul_pos_left (h1 ▸ one_pos) h0⟩
  have hne : ∀ z, CPT.planeDet (T.deriv z a) ≠ 0 := fun z =>
    right_ne_zero_of_mul ((planeDet_mul_eq_one (T.derivInv_deriv z a)).symm ▸ one_ne_zero)
  set φ := chartAt ℂ a
  have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) a
  have hφa : φ.symm (φ a) = a := φ.left_inv (mem_chart_source ℂ a)
  have key : ∀ z₀, ∀ᶠ z in 𝓝 z₀,
      0 < CPT.planeDet (T.deriv z a) * CPT.planeDet (T.deriv z₀ a) := by
    intro z₀
    set ψ := chartAt ℂ (T z₀ a)
    have hψ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) (T z₀ a)
    set g : ℂ → ℝ := fun z => CPT.planeDet (T.readingFibre φ ψ (z, φ a))
    have hmem : (z₀, φ a) ∈ T.readingDomain φ ψ :=
      ⟨φ.map_source (mem_chart_source ℂ a), by rw [hφa]; exact mem_chart_source ℂ _⟩
    have hg : ∀ z, (z, φ a) ∈ T.readingDomain φ ψ →
        ∃ c > 0, g z = c * CPT.planeDet (T.deriv z a) := by
      intro z hz
      have hza : T z a ∈ ψ.source := by simpa [hφa] using hz.2
      have key : ∀ b, b = a → ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (T z b) (T.deriv z b v) : ℂ) =
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (T z a) (T.deriv z a v) : ℂ) := by
        rintro b rfl v
        rfl
      have h : T.readingFibre φ ψ (z, φ a) =
          (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (T z a)).comp ((T.deriv z a).comp
            (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ a))) :=
        ContinuousLinearMap.ext fun v => (T.readingFibre_apply hφ hψ hz v).trans (key _ hφa _)
      refine ⟨_, mul_pos (hchart hza).1 (hchart (mem_chart_source ℂ a)).2, ?_⟩
      show CPT.planeDet (T.readingFibre φ ψ (z, φ a)) = _
      rw [h, CPT.planeDet_comp, CPT.planeDet_comp]
      exact mul_left_comm _ _ _ |>.trans (by ring)
    have hpair : Continuous fun z : ℂ => (z, φ a) := continuous_id.prodMk continuous_const
    have hdom := hpair.continuousAt.preimage_mem_nhds ((T.isOpen_readingDomain φ ψ).mem_nhds hmem)
    have hev : ∀ v : ℂ, Continuous fun L : ℂ →L[ℝ] ℂ => L v :=
      fun v => (ContinuousLinearMap.apply ℝ ℂ v).continuous
    have hdet : Continuous (CPT.planeDet : (ℂ →L[ℝ] ℂ) → ℝ) :=
      ((Complex.continuous_re.comp (hev 1)).mul (Complex.continuous_im.comp (hev _))).sub
        ((Complex.continuous_im.comp (hev 1)).mul (Complex.continuous_re.comp (hev _)))
    have hcont : ContinuousAt g z₀ := hdet.continuousAt.comp
      (ContinuousAt.comp (f := fun z : ℂ => (z, φ a))
        ((T.contDiffOn_readingDeriv hφ hψ).1.continuousOn.continuousAt
          ((T.isOpen_readingDomain φ ψ).mem_nhds hmem)) hpair.continuousAt)
    obtain ⟨c₀, hc₀, h₀⟩ := hg z₀ hmem
    have hpos : 0 < g z₀ * g z₀ := mul_self_pos.2 (h₀ ▸ mul_ne_zero hc₀.ne' (hne z₀))
    filter_upwards [hdom, (hcont.mul continuousAt_const).eventually (lt_mem_nhds hpos)] with z hz hlt
    obtain ⟨c, hc, h⟩ := hg z hz
    replace hlt : 0 < g z * g z₀ := hlt
    rw [h, h₀, mul_mul_mul_comm] at hlt
    exact pos_of_mul_pos_right hlt (mul_pos hc hc₀).le
  have hclopen : IsClopen {z | 0 < CPT.planeDet (T.deriv z a)} := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun z₀ hz₀ => ?_⟩, isOpen_iff_mem_nhds.2 fun z₀ hz₀ => ?_⟩
    · filter_upwards [key z₀] with z hz hz'
      exact hz₀ (pos_of_mul_pos_right hz hz'.le)
    · filter_upwards [key z₀] with z hz
      exact pos_of_mul_pos_left hz (le_of_lt hz₀)
  have hone : (1 : ℂ) ∈ {z | 0 < CPT.planeDet (T.deriv z a)} := by
    have h := (deriv_of_eventually_eq (T := T) (z := 1) (a := a)
      (.of_forall fun b => T.toFun_right 1 (by norm_num) b)).1
    show 0 < CPT.planeDet (T.deriv 1 a)
    rw [h, CPT.planeDet_id]
    exact one_pos
  exact eq_univ_iff_forall.1 (hclopen.eq_univ ⟨1, hone⟩) z

/-- The pulled back structures square to minus one where the given ones do. -/
theorem pull_sq {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {s : ℝ} {z : ℂ} {a : H.Surface}
    (h : ∀ v : TangentSpace 𝓘(ℝ, ℂ) (T z a), J s (T z a) (J s (T z a) v) = -v)
    (v : TangentSpace 𝓘(ℝ, ℂ) a) : T.pull z J s a (T.pull z J s a v) = -v := by
  let A : ℂ →L[ℝ] ℂ := J s (T z a)
  have key : ∀ v : ℂ, T.derivInv z a (A (T.deriv z a (T.derivInv z a (A (T.deriv z a v))))) = -v :=
    fun v => by
      rw [T.deriv_derivInv, show A (A (T.deriv z a v)) = -T.deriv z a v from h _, map_neg,
        T.derivInv_deriv]
  exact key v

/-- They induce the orientation where the given ones do. -/
theorem pull_pos {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {s : ℝ} {z : ℂ} {a : H.Surface}
    (h : ∀ v : ℂ, let w : ℂ := J s (T z a) v
      v ≠ 0 → 0 < ((starRingEnd ℂ) v * w).im) (v : ℂ) :
    let w : ℂ := T.pull z J s a v
    v ≠ 0 → 0 < ((starRingEnd ℂ) v * w).im := by
  intro w hv
  have hv' : T.deriv z a v ≠ 0 := fun h0 => hv (by rw [← T.derivInv_deriv z a v, h0, map_zero])
  have hw : T.deriv z a w = (J s (T z a) (T.deriv z a v) : ℂ) := T.deriv_pull J z s a v
  have h1 := CurveBootstrap.area_planeDet (T.deriv z a) v w
  have h2 : 0 < CPT.planeDet (T.deriv z a) := T.planeDet_pos z a
  have h3 : ∀ x y : ℂ, CurveBootstrap.area x y = ((starRingEnd ℂ) x * y).im := fun x y => by
    simp [CurveBootstrap.area, sub_eq_add_neg]
  rw [← h3]
  refine pos_of_mul_pos_right (h1 ▸ ?_) h2.le
  rw [h3, hw]
  exact h _ hv'

/-- Pulled back structures are admissible, and split where nothing moves. -/
theorem pull_mem (z : ℂ) {V : Set H.Surface} (hV : Disjoint T.support V)
    {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} (hJ : J ∈ H.structuresSplitOver V) :
    T.pull z J ∈ H.structuresSplitOver V := by
  obtain ⟨hac, hJ⟩ := hJ
  refine ⟨isAlmostComplexPath_of_contDiffOn_coefficients
    (fun s hs a v => T.pull_sq (fun v => hac.1 s hs _ v) v) fun x₀ => ?_,
    fun s hs => ⟨fun a => T.pull_pos ((hJ s hs).1 _), fun a ha v => ?_⟩⟩
  · have h := T.contDiffOn_pullCoeff_family (B := ℝ) (P := fun _ => J) (U := univ)
      (fun x₀ => ((isAlmostComplexPath_iff_contDiffOn_coefficients.1 hac).2 x₀).comp
        contDiffOn_snd fun _ h => h.2) (IsManifold.chart_mem_maximalAtlas x₀)
    refine (h.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
      (s := Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, ℂ) x₀).target) (f := fun q => (0, (z, q)))
      fun q hq => ⟨mem_univ _, mem_univ _, hq.1, by simpa using hq.2⟩).congr fun q hq => ?_
    exact ((chartCoeff_chartAt (fun _ : Unit => T.pull z J) () x₀ (q.1, 0) _).trans
      (congrFun (pathInChart_eq_coefficients _ x₀) _)).symm
  · show (T.pull z J s a v : ℂ) = _
    rw [pull_of_eventually_eq J s (eventually_eq_of_notMem (disjoint_right.1 hV ha))]
    exact (hJ s hs).2 a ha v

/-- Moving the argument keeps the smoothness. -/
private theorem contMDiff_reparametrise {f : ℂ → H.Surface → H.Surface}
    (hf : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun q : ℂ × H.Surface => f q.1 q.2)
    {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun q : ℂ × H.Surface => f (g q.1) q.2 :=
  hf.comp ((hg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

variable (H) in
/-- The twist that moves nothing. -/
def refl : Twist H where
  toFun _ a := a
  inv _ a := a
  inv_toFun _ _ := rfl
  toFun_inv _ _ := rfl
  contMDiff_toFun := contMDiff_snd
  contMDiff_inv := contMDiff_snd
  support := ∅
  isClosed_support := isClosed_empty
  disjoint_support := empty_disjoint _
  toFun_of_notMem _ _ _ := rfl
  toFun_right _ _ _ := rfl
  height := 0
  toFun_top _ _ := rfl
  toFun_bot _ _ := rfl

/-- The twist moved up by `r`. -/
def shift (r : ℝ) : Twist H where
  toFun z := T (z - r * Complex.I)
  inv z := T.inv (z - r * Complex.I)
  inv_toFun _ := T.inv_toFun _
  toFun_inv _ := T.toFun_inv _
  contMDiff_toFun := contMDiff_reparametrise T.contMDiff_toFun (contDiff_id.sub contDiff_const)
  contMDiff_inv := contMDiff_reparametrise T.contMDiff_inv (contDiff_id.sub contDiff_const)
  support := T.support
  isClosed_support := T.isClosed_support
  disjoint_support := T.disjoint_support
  toFun_of_notMem _ := T.toFun_of_notMem _
  toFun_right z hz := T.toFun_right _ (by simpa using hz)
  height := T.height + |r|
  toFun_top z hz := T.apply_eq_of_re_eq (by simp) (.inl
    ⟨by simpa using (by linarith [le_abs_self r] : T.height ≤ z.im - r),
      by simpa using (by linarith [le_abs_self r] : T.height ≤ T.height + |r| - r)⟩)
  toFun_bot z hz := T.apply_eq_of_re_eq (by simp) (.inr
    ⟨by simpa using (by linarith [neg_abs_le r] : z.im - r ≤ -T.height),
      by simpa using (by linarith [neg_abs_le r] : -(T.height + |r|) - r ≤ -T.height)⟩)

/-- The twist that is at all heights what the given one is at the height `h`. -/
def slice (h : ℝ) : Twist H where
  toFun z := T (z.re + h * Complex.I)
  inv z := T.inv (z.re + h * Complex.I)
  inv_toFun _ := T.inv_toFun _
  toFun_inv _ := T.toFun_inv _
  contMDiff_toFun := contMDiff_reparametrise T.contMDiff_toFun
    ((Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).add contDiff_const)
  contMDiff_inv := contMDiff_reparametrise T.contMDiff_inv
    ((Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).add contDiff_const)
  support := T.support
  isClosed_support := T.isClosed_support
  disjoint_support := T.disjoint_support
  toFun_of_notMem _ := T.toFun_of_notMem _
  toFun_right z hz := T.toFun_right _ (by simpa using hz)
  height := 0
  toFun_top z hz := by simp
  toFun_bot z hz := by simp

/-- What the twist is far up. -/
def top : Twist H := T.slice T.height

/-- What it is far down. -/
def bot : Twist H := T.slice (-T.height)

/-- Far up it is this. -/
theorem apply_eq_top {z : ℂ} (hz : T.height ≤ z.im) : T z = T.top z := T.toFun_top z hz

/-- Far down it is that. -/
theorem apply_eq_bot {z : ℂ} (hz : z.im ≤ -T.height) : T z = T.bot z :=
  (T.toFun_bot z hz).trans (by simp [bot, slice, sub_eq_add_neg])

end Twist

end BorderedFloer.Isotopy
