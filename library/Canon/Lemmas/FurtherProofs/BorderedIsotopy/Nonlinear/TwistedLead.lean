/-
The equation of twisted curves on a source with deformed projection.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.DeformedLead
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Twist

/-!
# The equation of a twisted map

A map `u` of a source over the strip for which `T u` follows a path of structures solves in a
chart an equation `∂u/∂s + L ∂u/∂t + b = 0`: the coefficient `L` is that of the path pulled back by
the twist at the point of the strip, and `b` is the same expression in the drift of the twist along
the projection.  Both are smooth where the structure of the source is.

## Main definitions

* `BorderedFloer.Isotopy.twistedCoeff`, `BorderedFloer.Isotopy.twistedTerm`: the coefficients.

## Main results

* `BorderedFloer.Isotopy.contDiffOn_twistedCoeff`, `BorderedFloer.Isotopy.contDiffOn_twistedTerm`:
  smoothness.
-/

open scoped Manifold ContDiff Topology
open Set Filter FloerAnalysis HeegaardFloer BorderedRiemannSurface BorderedFloer.Strips

noncomputable section

namespace BorderedFloer.Isotopy

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} (T : Twist H)
  {c : OpenPartialHomeomorph H.Surface ℂ} {B : Type*}

namespace Twist

variable {T}

/-- Where the twist is the same so are its inverse, its derivative and the pulled back
structures. -/
theorem congr_facts {z w : ℂ} (h : T z = T w) :
    (∀ a, T.derivInv z a = T.derivInv w a) ∧ ∀ J, T.pull z J = T.pull w J := by
  have h1 : T.inv z = T.inv w := funext fun a => by
    rw [← T.inv_toFun w (T.inv z a), ← h, T.toFun_inv]
  have h2 : ∀ {f g : H.Surface → H.Surface} {f' g' : H.Surface → H.Surface}, f = g → f' = g' →
      ∀ a, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f' (f a) : ℂ →L[ℝ] ℂ) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g' (g a) : ℂ →L[ℝ] ℂ) := by
    rintro f _ f' _ rfl rfl a
    rfl
  have h3 : ∀ {f g : H.Surface → H.Surface} {f' g' : H.Surface → H.Surface}, f = g → f' = g' →
      ∀ (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) s a,
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f' (f a) : ℂ →L[ℝ] ℂ).comp
          ((show ℂ →L[ℝ] ℂ from J s (f a)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f a : ℂ →L[ℝ] ℂ)) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g' (g a) : ℂ →L[ℝ] ℂ).comp
          ((show ℂ →L[ℝ] ℂ from J s (g a)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g a : ℂ →L[ℝ] ℂ)) := by
    rintro f _ f' _ rfl rfl J s a
    rfl
  exact ⟨h2 h h1, fun J => funext fun s => funext fun a => h3 h h1 J s a⟩

/-- Far up and down the drift only depends on the abscissa. -/
theorem drift_eq_of_re_eq {z w : ℂ} (h : z.re = w.re)
    (h' : T.height < z.im ∧ T.height < w.im ∨ z.im < -T.height ∧ w.im < -T.height)
    (a : H.Surface) : T.drift z a = T.drift w a := by
  have hT : T z = T w := T.apply_eq_of_re_eq h (h'.imp (fun h => ⟨h.1.le, h.2.le⟩)
    fun h => ⟨h.1.le, h.2.le⟩)
  have hev : (fun y => T y a) =ᶠ[𝓝 z] (fun y => T y a) ∘ fun y => y + (w - z) := by
    have hre : ∀ y : ℂ, y.re = (y + (w - z)).re := fun y => by simp [h]
    have hc : Tendsto (fun y : ℂ => (y + (w - z)).im) (𝓝 z) (𝓝 w.im) :=
      (by fun_prop : Continuous fun y : ℂ => (y + (w - z)).im).tendsto' z _ (by simp)
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds h1),
        hc.eventually (lt_mem_nhds h2)] with y hy hy'
      exact congrFun (T.apply_eq_of_re_eq (hre y) (.inl ⟨hy.le, hy'.le⟩)) a
    · filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds h1),
        hc.eventually (gt_mem_nhds h2)] with y hy hy'
      exact congrFun (T.apply_eq_of_re_eq (hre y) (.inr ⟨hy.le, hy'.le⟩)) a
  have hs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => T y a) (z + (w - z)) :=
    (T.contMDiff_toFun.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) _
  have hadd : HasFDerivAt (fun y : ℂ => y + (w - z)) (ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).add_const _
  have key : ∀ y, y = w → ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => T y a) y v : ℂ) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => T y a) w v : ℂ) := by
    rintro y rfl v
    rfl
  have hvel : T.velocity z a = T.velocity w a := by
    refine ContinuousLinearMap.ext fun v => ?_
    show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => T y a) z v : ℂ) = _
    rw [hev.mfderiv_eq, mfderiv_comp z hs hadd.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, hadd.fderiv]
    exact key _ (by ring) v
  rw [drift, drift, hvel, (congr_facts hT).1 a]

/-- Where the twist far up is the identity there is no drift far up. -/
theorem drift_eq_zero_of_top {z : ℂ} (hz : T.height < z.im) {a : H.Surface}
    (h : ∀ w, T.top w a = a) : T.drift z a = 0 := by
  have hev : (fun y => T y a) =ᶠ[𝓝 z] fun _ => a := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with y hy
    rw [T.apply_eq_top hy.le, h]
  rw [drift, velocity, hev.mfderiv_eq, mfderiv_const]
  exact ContinuousLinearMap.comp_zero _

/-- Where the twist far down is the identity there is no drift far down. -/
theorem drift_eq_zero_of_bot {z : ℂ} (hz : z.im < -T.height) {a : H.Surface}
    (h : ∀ w, T.bot w a = a) : T.drift z a = 0 := by
  have hev : (fun y => T y a) =ᶠ[𝓝 z] fun _ => a := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds hz)] with y hy
    rw [T.apply_eq_bot hy.le, h]
  rw [drift, velocity, hev.mfderiv_eq, mfderiv_const]
  exact ContinuousLinearMap.comp_zero _

end Twist

/-- The coefficient, in a chart of the surface, of the equation of maps that the twist makes follow
the path `J`, on a source whose projection is `F b` in the coordinate. -/
def twistedCoeff (c : OpenPartialHomeomorph H.Surface ℂ)
    (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (F : B → ℂ → ℂ) : TR.LeadCoeff 1 B := fun x z =>
  deformedCoeff c (T.pull (F z.1 (toC x)) J) F x z

/-- The drift of the twist along the projection `F b`, in a chart of the surface. -/
def driftAlong (c : OpenPartialHomeomorph H.Surface ℂ) (F : B → ℂ → ℂ) (x : ℝ × ℝ)
    (z : B × (Fin 1 → ℂ)) : ℂ →L[ℝ] (Fin 1 → ℂ) :=
  scalarEquiv.symm.toContinuousLinearMap.comp
    ((T.driftCoeff c (F z.1 (toC x), scalarEquiv z.2)).comp (fderiv ℝ (F z.1) (toC x)))

/-- The term of order zero of this equation. -/
def twistedTerm (c : OpenPartialHomeomorph H.Surface ℂ)
    (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (F : B → ℂ → ℂ) : TR.ZeroCoeff 1 B := fun x z =>
  driftAlong T c F x z 1 + twistedCoeff T c J F x z (driftAlong T c F x z Complex.I)

variable [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The coefficient is smooth for a smooth family of paths. -/
theorem contDiffOn_twistedCoeff (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : E → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set E}
    (hJ : ∀ x₀, ContDiffOn ℝ ∞
      (fun b : E × (ℝ × ℂ) => PathCoefficients.coefficients (J b.1) x₀ b.2)
      (U₀ ×ˢ PathSpace.chartDomain ℂ x₀))
    {F : B → ℂ → ℂ} (hF : ContDiff ℝ ∞ fun q : B × ℂ => F q.1 q.2) {W : Set (ℝ × ℝ)} {U : Set B}
    (hS : ∀ b ∈ U, ∀ x ∈ W, ContDiffAt ℝ ∞ (fun q : B × ℂ => pulledStructure (F q.1) q.2)
      (b, toC x))
    (hre : ∀ b ∈ U, ∀ x ∈ W, (F b (toC x)).re ∈ Icc (0 : ℝ) 1) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (E × B) × (Fin 1 → ℂ) =>
        twistedCoeff T c (J q.2.1.1) F q.1 (q.2.1.2, q.2.2))
      (W ×ˢ (U₀ ×ˢ U) ×ˢ (scalarEquiv ⁻¹' c.target)) := by
  set L : (ℝ × ℝ) × (E × B) × (Fin 1 → ℂ) → B × ℂ := fun q => (q.2.1.2, toC q.1)
  have hL : ContDiff ℝ ∞ L := (contDiff_snd.comp (contDiff_fst.comp contDiff_snd)).prodMk
    (toC.contDiff.comp contDiff_fst)
  set τ : (ℝ × ℝ) × (E × B) × (Fin 1 → ℂ) → E × (ℂ × (ℝ × ℂ)) :=
    fun q => (q.2.1.1, (F (L q).1 (L q).2, ((F (L q).1 (L q).2).re, scalarEquiv q.2.2)))
  have hτ : ContDiff ℝ ∞ τ := (contDiff_fst.comp (contDiff_fst.comp contDiff_snd)).prodMk
    ((hF.comp hL).prodMk ((Complex.reCLM.contDiff.comp (hF.comp hL)).prodMk
      (scalarEquiv.contDiff.comp (contDiff_snd.comp contDiff_snd))))
  have hA := (T.contDiffOn_pullCoeff_family hJ hc).comp hτ.contDiffOn
    (s := W ×ˢ (U₀ ×ˢ U) ×ˢ (scalarEquiv ⁻¹' c.target))
    fun q hq => ⟨hq.2.1.1, mem_univ _, hre _ hq.2.1.2 _ hq.1, hq.2.2⟩
  have hB : ContDiffOn ℝ ∞ ((fun q : B × ℂ => pulledStructure (F q.1) q.2) ∘ L)
      (W ×ˢ (U₀ ×ˢ U) ×ˢ (scalarEquiv ⁻¹' c.target)) :=
    fun q hq => (hS _ hq.2.1.2 _ hq.1).comp_contDiffWithinAt q hL.contDiffAt.contDiffWithinAt
  have hD := contDiff_deformedLead.comp_contDiffOn (hA.prodMk hB)
  exact ((contDiffOn_const (c := scalarEquiv.symm.toContinuousLinearMap)).clm_comp
    (hD.clm_comp (contDiffOn_const (c := scalarEquiv.toContinuousLinearMap))))

/-- The drift along the projection is smooth. -/
theorem contDiffOn_driftAlong (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface)
    {F : B → ℂ → ℂ} (hF : ContDiff ℝ ∞ fun q : B × ℂ => F q.1 q.2) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × B × (Fin 1 → ℂ) => driftAlong T c F q.1 q.2)
      (univ ×ˢ univ ×ˢ (scalarEquiv ⁻¹' c.target)) := by
  have hL : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × B × (Fin 1 → ℂ) => (q.2.1, toC q.1) :=
    (contDiff_fst.comp contDiff_snd).prodMk (toC.contDiff.comp contDiff_fst)
  refine contDiffOn_const.clm_comp (((T.contDiffOn_driftCoeff hc).comp
    ((hF.comp hL).prodMk (scalarEquiv.contDiff.comp
      (contDiff_snd.comp contDiff_snd))).contDiffOn fun q hq => ⟨mem_univ _, hq.2.2⟩).clm_comp ?_)
  exact (ContDiff.fderiv (f := fun q : (ℝ × ℝ) × B × (Fin 1 → ℂ) => F q.2.1)
    (hF.comp ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd))
    (toC.contDiff.comp contDiff_fst) (by simp)).contDiffOn

/-- The term of order zero is smooth for a smooth family of paths. -/
theorem contDiffOn_twistedTerm (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : E → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set E}
    (hJ : ∀ x₀, ContDiffOn ℝ ∞
      (fun b : E × (ℝ × ℂ) => PathCoefficients.coefficients (J b.1) x₀ b.2)
      (U₀ ×ˢ PathSpace.chartDomain ℂ x₀))
    {F : B → ℂ → ℂ} (hF : ContDiff ℝ ∞ fun q : B × ℂ => F q.1 q.2) {W : Set (ℝ × ℝ)} {U : Set B}
    (hS : ∀ b ∈ U, ∀ x ∈ W, ContDiffAt ℝ ∞ (fun q : B × ℂ => pulledStructure (F q.1) q.2)
      (b, toC x))
    (hre : ∀ b ∈ U, ∀ x ∈ W, (F b (toC x)).re ∈ Icc (0 : ℝ) 1) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (E × B) × (Fin 1 → ℂ) =>
        twistedTerm T c (J q.2.1.1) F q.1 (q.2.1.2, q.2.2))
      (W ×ˢ (U₀ ×ˢ U) ×ˢ (scalarEquiv ⁻¹' c.target)) := by
  have hD : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (E × B) × (Fin 1 → ℂ) =>
      driftAlong T c F q.1 (q.2.1.2, q.2.2)) (W ×ˢ (U₀ ×ˢ U) ×ˢ (scalarEquiv ⁻¹' c.target)) :=
    (contDiffOn_driftAlong T hc hF).comp (f := fun q : (ℝ × ℝ) × (E × B) × (Fin 1 → ℂ) =>
      (q.1, (q.2.1.2, q.2.2))) (contDiff_fst.prodMk ((contDiff_snd.comp (contDiff_fst.comp
        contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd))).contDiffOn
      fun q hq => ⟨mem_univ _, mem_univ _, hq.2.2⟩
  exact (hD.clm_apply contDiffOn_const).add
    ((contDiffOn_twistedCoeff T hc hJ hF hS hre).clm_apply (hD.clm_apply contDiffOn_const))

end BorderedFloer.Isotopy
