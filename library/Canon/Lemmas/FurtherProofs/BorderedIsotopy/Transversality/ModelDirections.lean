/-
The equation of a model near a twisted curve in the directions of perturbation of the structures.
-/
import Canon.Lemmas.BorderedFloer.Strips.Transversality.ModelDirections
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Transversality.ModelFamily

/-!
# The directions of perturbation in a model

Through a structure `J` the family in a direction `Y` moves with the speed `Y J - J Y`.  As the
coefficients of a model near a twisted curve are affine in the path, the derivative of the glued
equation in the direction is the difference of the glued equations of `J + Y J - J Y` and of `J`.
So it is continuous in the structure and the point, and the glued equations of the families of
directions are smooth with these derivatives.

## Main definitions

* `BorderedFloer.Isotopy.CurveModel.directionValue`: the derivative in a direction.

## Main results

* `BorderedFloer.Isotopy.CurveModel.continuousAt_directionValue`: its continuity.
* `BorderedFloer.Isotopy.CurveModel.exists_smooth_directions`: the derivative of the families.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
open BorderedRiemannSurface StableMappingClass.Moduli

noncomputable section

namespace BorderedFloer.Isotopy

open Strips Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {V : Set H.Surface}

/-- The derivative of a composite with a linear map at a pair. -/
private theorem fderiv_comp_pair {E W V' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [NormedAddCommGroup F] [NormedSpace ℝ F] (σ : E × W →L[ℝ] V') {f : V' → F} {z : W}
    (hf : DifferentiableAt ℝ f (σ (0, z))) (e : E) (w : W) :
    fderiv ℝ (fun q => f (σ q)) (0, z) (e, w) =
      fderiv ℝ (fun z' => f (σ (0, z'))) z w + fderiv ℝ f (σ (0, z)) (σ (e, 0)) := by
  have h₁ : HasFDerivAt (fun q => f (σ q)) ((fderiv ℝ f (σ (0, z))).comp σ) (0, z) :=
    hf.hasFDerivAt.comp (f := fun q => σ q) ((0 : E), z) σ.hasFDerivAt
  have h₂ : HasFDerivAt (fun z' => f (σ (0, z')))
      ((fderiv ℝ f (σ (0, z))).comp (σ.comp (ContinuousLinearMap.inr ℝ E W))) z :=
    hf.hasFDerivAt.comp (f := fun z' : W => σ (0, z')) z
      (σ.comp (ContinuousLinearMap.inr ℝ E W)).hasFDerivAt
  rw [h₁.fderiv, h₂.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← map_add, ← map_add,
    Prod.mk_add_mk, zero_add, add_zero]

/-- A linear map at a combination of differences. -/
private theorem map_eq_sum_smul_sub {ι V' W : Type*} [Fintype ι] [AddCommGroup V'] [Module ℝ V']
    [TopologicalSpace V'] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] (T : V' →L[ℝ] W)
    {c : ι → ℝ} {A : ι → V'} {B X : V'} (h : X = ∑ i, c i • (A i - B)) :
    T X = ∑ i, c i • (T (A i) - T B) := by
  simp only [h, map_sum, map_smul, map_sub]

/-- Zero times a map and zero times a vector. -/
private theorem zero_smul_apply_add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (w : E) (y : F) :
    ((0 : ℝ) • T) w + (0 : ℝ) • y = 0 := by
  simp

/-- Conjugation is linear in the middle map. -/
private theorem clm_sub_apply_apply (m₂ m₁ A' A : ℂ →L[ℝ] ℂ) (w : ℂ) :
    m₂ (A' (m₁ w)) - m₂ (A (m₁ w)) = m₂ ((A' - A) (m₁ w)) := by
  simp

/-- The pulled back equation is affine in the leading coefficient. -/
private theorem pulled_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (χ : ℝ)
    (R D A A' : E →L[ℝ] E) (v w w' d d' : E) :
    (χ • (R.comp (A'.comp D) - R.comp (A.comp D))) v +
        χ • ((R (w + A' w') + R (d + A' d')) - (R (w + A w') + R (d + A d'))) =
      χ • R (A' (D v + w' + d') - A (D v + w' + d')) := by
  simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply, map_add, map_sub]
  module

/-- A function affine in a differentiable family of maps is differentiable. -/
private theorem hasDerivAt_of_affine {m : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ℓ : (ℂ →L[ℝ] ℂ) →L[ℝ] W) {D : ℝ → (ℂ →L[ℝ] ℂ)} {C : Fin m → (ℂ →L[ℝ] ℂ)}
    {A : ℂ →L[ℝ] ℂ}
    {e : EuclideanSpace ℝ (Fin m)} (h : HasDerivAt D (∑ n, e n • (C n - A)) 0) {f : ℝ → W}
    {c : W}
    (hf : ∀ t, f t - c = ℓ (D t - A)) : HasDerivAt f (∑ n, e n • ℓ (C n - A)) 0 :=
  ((((ℓ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h.sub_const A)).const_add c).congr_of_eventuallyEq
    (Eventually.of_forall fun t => eq_add_of_sub_eq' (hf t))).congr_deriv
      ((map_sum ℓ _ _).trans (Finset.sum_congr rfl fun _ _ => map_smul ℓ _ _)))

/-- A function uniformly continuous in a parameter on a ball and continuous there is continuous
in both. -/
private theorem continuousAt_of_uniform {𝒥 W L : Type*} [TopologicalSpace 𝒥] [NormedAddCommGroup W]
    [NormedAddCommGroup L] {f : 𝒥 → W → L} {J : 𝒥} {z : W} {r : ℝ} (hr : 0 < r)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ J' in 𝓝 J, ∀ w ∈ ball z r, ‖f J' w - f J w‖ ≤ ε)
    (hc : ContinuousAt (f J) z) : ContinuousAt (fun q : 𝒥 × W => f q.1 q.2) (J, z) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  rw [nhds_prod_eq]
  filter_upwards [(h _ (half_pos hε)).prod_mk
    ((isOpen_ball.eventually_mem (mem_ball_self hr)).and (Metric.tendsto_nhds.1 hc (ε / 2)
      (half_pos hε)))] with q hq
  refine (dist_triangle _ (f J q.2) _).trans_lt ?_
  rw [dist_eq_norm]
  exact (add_lt_add_of_le_of_lt (hq.1 q.2 hq.2.1) hq.2.2).trans_eq (add_halves ε)

namespace CurveModel

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J₀ : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J₀ U₀ p₀ u v Pm Pp E ι κ)

/-- **The equation is affine in the path.**  At a point and a jet it moves with the value of the
path at one point of the surface and one parameter, by a linear map. -/
theorem exists_jetExpr_affine (i : Fin M.cover.size) {x : ℝ × ℝ} (hx : x ∈ strip)
    {q : M.data.Parameter × TR.Jet 1} (hq : q.1 ∈ M.params) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ (a : H.Surface) (ℓ : (ℂ →L[ℝ] ℂ) →L[ℝ] (Fin 1 → ℂ)),
      ∀ K K' : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface,
        TR.jetExpr (M.pathLead K' i) (M.pathZero K' i) x q -
          TR.jetExpr (M.pathLead K i) (M.pathZero K i) x q = ℓ (K' s a - K s a) := by
  by_cases hi : Disjoint (M.cover.nbhd i) E
  swap
  · exact ⟨0, left_mem_Icc.2 zero_le_one, H.puncture, 0, fun K K' => by
      simp only [TR.jetExpr, pathLead, pathZero, if_neg hi, sub_self]
      rfl⟩
  have hsub : ∀ K K' : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface,
      TR.jetExpr (M.pathLead K' i) (M.pathZero K' i) x q -
          TR.jetExpr (M.pathLead K i) (M.pathZero K i) x q =
        (M.pathLead K' i x (q.1, q.2.1) - M.pathLead K i x (q.1, q.2.1)) q.2.2.2 +
          (M.pathZero K' i x (q.1, q.2.1) - M.pathZero K i x (q.1, q.2.1)) := fun K K' => by
    simp only [TR.jetExpr, sub_apply]
    abel
  rcases eq_or_ne (M.cutoff i x) 0 with h0 | h0
  · refine ⟨0, left_mem_Icc.2 zero_le_one, H.puncture, 0, fun K K' => ?_⟩
    obtain ⟨h1, h2⟩ := M.pathLead_sub hi K K' x (q.1, q.2.1)
    rw [hsub, h1, h2, h0]
    exact zero_smul_apply_add _ _ _
  have hd := M.flatData hi
  have hxW : x ∈ strip ∩ chartPart (M.cover.chart i) :=
    ⟨hx, hd.cutoff.2.2 ⟨subset_tsupport _ h0, hx⟩⟩
  set F := chartModel M.data M.disc M.scale i
  set c := M.cover.readingChart i
  set f := fibreChart (M.expMap i) (M.map i)
  set z := F q.1 (toC x)
  set y := scalarEquiv (f x q.2.1)
  set a := c.symm y
  set S := pulledStructure (F q.1) (toC x)
  set D := fderiv ℝ (f x) q.2.1
  set m₁ : ℂ →L[ℝ] ℂ := (H.twist.deriv z a).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm y)
  set m₂ : ℂ →L[ℝ] ℂ := (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c a).comp
    (H.twist.derivInv z a)
  set w := D q.2.2.2 +
    fderivWithin ℝ (fun w => f w q.2.1) (strip ∩ chartPart (M.cover.chart i)) x (0, 1) +
      driftAlong H.twist c F x (q.1, f x q.2.1) Complex.I
  refine ⟨z.re, hd.re_mem _ hq x hxW, H.twist z a,
    (M.cutoff i x * ((S 1).im / (1 + (S 1).re ^ 2))) •
      ((D.inverse.comp (scalarEquiv.symm.toContinuousLinearMap.comp m₂)).comp
        (ContinuousLinearMap.apply ℝ ℂ (m₁ (scalarEquiv w)))), fun K K' => ?_⟩
  obtain ⟨h1, h2⟩ := M.pathLead_sub hi K K' x (q.1, q.2.1)
  rw [hsub, h1, h2]
  refine (pulled_sub _ D.inverse D (twistedCoeff H.twist c K F x (q.1, f x q.2.1))
    (twistedCoeff H.twist c K' F x (q.1, f x q.2.1)) _ _ _ _ _).trans ?_
  have hj : twistedCoeff H.twist c K' F x (q.1, f x q.2.1) w -
      twistedCoeff H.twist c K F x (q.1, f x q.2.1) w = scalarEquiv.symm
        (((S 1).im / (1 + (S 1).re ^ 2)) •
          m₂ ((K' z.re (H.twist z a) - K z.re (H.twist z a)) (m₁ (scalarEquiv w)))) := by
    simp only [twistedCoeff, deformedCoeff, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ← map_sub]
    refine congrArg scalarEquiv.symm ?_
    rw [← sub_apply, deformedLead_sub, smul_apply, sub_apply]
    refine congrArg _ ?_
    exact clm_sub_apply_apply m₂ m₁ (K' z.re (H.twist z a)) (K z.re (H.twist z a)) _
  rw [hj]
  simp only [map_smul, smul_smul]
  rfl

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (r G : Fin M.cover.size → Fin M.cover.size → Transfer 1)

/-- The derivative of the glued equation in a direction of perturbation. -/
def directionValue (Y : DirectionOf H.1 V) (J : H.structuresSplitOver V)
    (z : M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p)) :
    Fin M.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip) :=
  gluedMap r G (M.pathLead (commutatorPath J.1 Y.1)) (M.pathZero (commutatorPath J.1 Y.1)) z -
    gluedMap r G (M.pathLead J.1) (M.pathZero J.1) z

variable {r G} {z : M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p)}

/-- The glued equations of a continuous family of paths are continuous in both variables. -/
theorem continuousAt_gluedMap_path (hp : 2 < p) (hp' : p ≠ ⊤) {𝒥 : Type*} [TopologicalSpace 𝒥]
    {K : 𝒥 → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} (hKc : Continuous K)
    (hKs : ∀ J x₀, ContDiffOn ℝ ∞ (coefficients (K J) x₀) (PathSpace.chartDomain ℂ x₀))
    (hz : z ∈ gluedDomain r M.params fun _ => M.radius) (J : 𝒥) :
    ContinuousAt (fun a : 𝒥 × (M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p)) =>
      gluedMap r G (M.pathLead (K a.1)) (M.pathZero (K a.1)) a.2) (J, z) := by
  have hU := M.isOpen_params.2.2.1
  let iG : NormedAddCommGroup (TR.StripSections 1 p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections 1 p) := inferInstance
  obtain ⟨r₀, hr₀, -, hF, -⟩ := exists_ball_gluedMap_continuous (G := G) hp hp' isOpen_univ
    (M.isContinuousStripFamily_path hKc hKs) hU hz
  exact continuousAt_of_uniform (f := fun J w =>
      gluedMap r G (M.pathLead (K J)) (M.pathZero (K J)) w)
    hr₀ (hF J (mem_univ J))
    ((contDiffOn_gluedMap hp hp' fun i =>
      M.isSmoothStripCoeff_path (hKs J) i).continuousOn.continuousAt
      ((isOpen_gluedDomain hp hp' r hU _).mem_nhds hz))

/-- **The derivative in a direction is continuous.** -/
theorem continuousAt_directionValue (hp : 2 < p) (hp' : p ≠ ⊤) (Y : DirectionOf H.1 V)
    (hz : z ∈ gluedDomain r M.params fun _ => M.radius) (J : H.structuresSplitOver V) :
    ContinuousAt (fun a : H.structuresSplitOver V ×
        (M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p)) =>
      M.directionValue r G Y a.1 a.2) (J, z) :=
  (M.continuousAt_gluedMap_path hp hp' (continuous_commutatorPath Y)
    (fun J x₀ => contDiffOn_commutatorPath x₀ (contDiffOn_coefficients_structure J x₀) (Y.2.1 x₀))
    hz J).sub
  (M.continuousAt_gluedMap_path hp hp' continuous_subtype_val
    contDiffOn_coefficients_structure hz J)

/-- The velocity of the equation at a point and a jet in given directions. -/
theorem hasDerivAt_jetExpr_direction (J : H.structuresSplitOver V) {m : ℕ}
    (Y : Fin m → DirectionOf H.1 V) (e : EuclideanSpace ℝ (Fin m)) (i : Fin M.cover.size)
    {x : ℝ × ℝ} (hx : x ∈ strip) {q : M.data.Parameter × TR.Jet 1} (hq : q.1 ∈ M.params) :
    HasDerivAt (fun t : ℝ => TR.jetExpr (M.pathLead (directionFamily J Y (t • e)).1 i)
        (M.pathZero (directionFamily J Y (t • e)).1 i) x q)
      (∑ n, e n • (TR.jetExpr (M.pathLead (commutatorPath J.1 (Y n).1) i)
          (M.pathZero (commutatorPath J.1 (Y n).1) i) x q -
        TR.jetExpr (M.pathLead J.1 i) (M.pathZero J.1 i) x q)) 0 := by
  obtain ⟨s, hs, a, ℓ, hℓ⟩ := M.exists_jetExpr_affine i hx hq
  refine (hasDerivAt_of_affine ℓ (Strips.CurveModel.hasDerivAt_directionFamily J Y e hs a)
    fun t => hℓ J.1 (directionFamily J Y (t • e)).1).congr_deriv
      (Finset.sum_congr rfl fun n _ => congrArg (e n • ·) (hℓ J.1 _).symm)

/-- The derivative on one strip in the directions of a family. -/
theorem fderiv_stripMap_direction (hp : 2 < p) (hp' : p ≠ ⊤) (J : H.structuresSplitOver V) {m : ℕ}
    (Y : Fin m → DirectionOf H.1 V) (j : Fin M.cover.size)
    {z₁ : M.data.Parameter × TR.StripSections 1 p}
    (hz₁ : z₁ ∈ TR.stripDomain M.params M.radius) (e : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (TR.stripMap (fun x q => M.pathLead (directionFamily J Y q.1.1).1 j x (q.1.2, q.2))
        (fun x q => M.pathZero (directionFamily J Y q.1.1).1 j x (q.1.2, q.2)))
        (((0 : EuclideanSpace ℝ (Fin m)), z₁.1), z₁.2)
        ((e, (0 : M.data.Parameter)), (0 : TR.StripSections 1 p)) =
      ∑ n, e n • (TR.stripMap (M.pathLead (commutatorPath J.1 (Y n).1) j)
          (M.pathZero (commutatorPath J.1 (Y n).1) j) z₁ -
        TR.stripMap (M.pathLead J.1 j) (M.pathZero J.1 j) z₁) := by
  obtain ⟨hUo, h0U, -, -, hsm, -, -⟩ := directionFamily_spec J Y
  set aF : Fin M.cover.size → TR.LeadCoeff 1
      (EuclideanSpace ℝ (Fin m) × M.data.Parameter) := fun i x q =>
    M.pathLead (directionFamily J Y q.1.1).1 i x (q.1.2, q.2)
  set bF : Fin M.cover.size → TR.ZeroCoeff 1
      (EuclideanSpace ℝ (Fin m) × M.data.Parameter) := fun i x q =>
    M.pathZero (directionFamily J Y q.1.1).1 i x (q.1.2, q.2)
  have hab : TR.IsSmoothStripCoeff (directionDomain J Y ×ˢ M.params) M.radius (M.height + 1)
      (aF j) (bF j) := M.isSmoothStripCoeff_family
    (Jt := fun e => (directionFamily J Y e).1) hUo h0U hsm j
  have hC : ∀ n, TR.IsSmoothStripCoeff M.params M.radius (M.height + 1)
      (M.pathLead (commutatorPath J.1 (Y n).1) j) (M.pathZero (commutatorPath J.1 (Y n).1) j) :=
    fun n => M.isSmoothStripCoeff_path (fun x₀ => contDiffOn_commutatorPath x₀
      (contDiffOn_coefficients_structure J x₀) ((Y n).2.1 x₀)) j
  have hJs := M.isSmoothStripCoeff_path (contDiffOn_coefficients_structure J) j
  have hzj : ((((0 : EuclideanSpace ℝ (Fin m)), z₁.1), z₁.2) :
      (EuclideanSpace ℝ (Fin m) × M.data.Parameter) × TR.StripSections 1 p) ∈
      TR.stripDomain (directionDomain J Y ×ˢ M.params) M.radius :=
    ⟨⟨h0U, hz₁.1⟩, hz₁.2⟩
  show fderiv ℝ (TR.stripMap (aF j) (bF j)) _ _ = _
  refine Lp.ext ?_
  filter_upwards [hab.fderiv_stripMap_ae hp hp' hzj
      ((e, (0 : M.data.Parameter)), (0 : TR.StripSections 1 p)),
    Lp.coeFn_finsetSum Finset.univ fun n : Fin m => e n •
      (TR.stripMap (M.pathLead (commutatorPath J.1 (Y n).1) j)
          (M.pathZero (commutatorPath J.1 (Y n).1) j) z₁ -
        TR.stripMap (M.pathLead J.1 j) (M.pathZero J.1 j) z₁),
    ae_all_iff.2 fun n : Fin m => (hC n).stripMap_ae hp hp' hz₁,
    hJs.stripMap_ae hp hp' hz₁,
    ae_all_iff.2 fun n : Fin m => Lp.coeFn_smul (e n)
      (TR.stripMap (M.pathLead (commutatorPath J.1 (Y n).1) j)
          (M.pathZero (commutatorPath J.1 (Y n).1) j) z₁ -
        TR.stripMap (M.pathLead J.1 j) (M.pathZero J.1 j) z₁),
    ae_all_iff.2 fun n : Fin m => Lp.coeFn_sub
      (TR.stripMap (M.pathLead (commutatorPath J.1 (Y n).1) j)
        (M.pathZero (commutatorPath J.1 (Y n).1) j) z₁)
      (TR.stripMap (M.pathLead J.1 j) (M.pathZero J.1 j) z₁),
    Lp.coeFn_zero ((Fin 1 → ℂ) × (Fin 1 → ℂ) × (Fin 1 → ℂ)) p
      ((volume : Measure (ℝ × ℝ)).restrict strip),
    CR.rep_ae_eq z₁.2,
    CR.ae_mem_strip] with x h1 h2 h3 h4 h5 h6 h7 hb hx
  rw [h1, h2, Finset.sum_apply, show CR.jet (0 : TR.StripSections 1 p) x = 0 from h7]
  simp only [h5, h6, h3, h4, Pi.smul_apply, Pi.sub_apply]
  set q₁ : M.data.Parameter × TR.Jet 1 := (z₁.1, CR.jet z₁.2 x)
  have hline : HasDerivAt
      (fun t : ℝ => TR.jetExpr (aF j) (bF j) x ((t • e, q₁.1), q₁.2)) _ 0 :=
    M.hasDerivAt_jetExpr_direction J Y e j hx (q := q₁) hz₁.1
  obtain ⟨c, hc, hcb⟩ := hz₁.2
  have hval : (((0 : EuclideanSpace ℝ (Fin m)), q₁.1), q₁.2.1) ∈
      (directionDomain J Y ×ˢ M.params) ×ˢ ball (0 : Fin 1 → ℂ) M.radius :=
    ⟨⟨h0U, hz₁.1⟩, mem_ball_zero_iff.2
      (lt_of_le_of_lt ((congrArg norm hb).trans_le (hcb x)) hc)⟩
  have hdiff : DifferentiableAt ℝ (TR.jetExpr (aF j) (bF j) x) ((0, q₁.1), q₁.2) :=
    differentiableAt_jetExpr hab hx hval
  have hcurve : HasDerivAt (fun t : ℝ => (((t • e, q₁.1), q₁.2) :
      (EuclideanSpace ℝ (Fin m) × M.data.Parameter) × TR.Jet 1))
      ((e, (0 : M.data.Parameter)), (0 : TR.Jet 1)) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).smul_const e).congr_deriv (one_smul ℝ e)).prodMk
      (hasDerivAt_const 0 q₁.1)).prodMk (hasDerivAt_const 0 q₁.2)
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hcurve (by simp)
  rw [show fderiv ℝ (TR.jetExpr (aF j) (bF j) x)
    (((0 : EuclideanSpace ℝ (Fin m)), z₁.1), CR.jet z₁.2 x)
    ((e, (0 : M.data.Parameter)), (0 : TR.Jet 1)) = _ from hcomp.unique hline]

/-- The derivative of the glued equation in the directions of a family. -/
private theorem fderiv_gluedMap_direction (hp : 2 < p) (hp' : p ≠ ⊤) (J : H.structuresSplitOver V)
    {m : ℕ} (Y : Fin m → DirectionOf H.1 V) (hz : z ∈ gluedDomain r M.params fun _ => M.radius)
    (e : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (gluedMap r G
        (fun i x q => M.pathLead (directionFamily J Y q.1.1).1 i x (q.1.2, q.2))
        fun i x q => M.pathZero (directionFamily J Y q.1.1).1 i x (q.1.2, q.2))
        (((0 : EuclideanSpace ℝ (Fin m)), z.1), z.2) ((e, 0), 0) =
      ∑ n, e n • M.directionValue r G (Y n) J z := by
  obtain ⟨hUo, h0U, -, -, hsm, -, -⟩ := directionFamily_spec J Y
  have hz' : (((0 : EuclideanSpace ℝ (Fin m)), z.1), z.2) ∈
      gluedDomain r (directionDomain J Y ×ˢ M.params) fun _ => M.radius :=
    ⟨⟨h0U, hz.1⟩, fun j => ⟨⟨h0U, hz.1⟩, (hz.2 j).2⟩⟩
  refine (fderiv_gluedMap hp hp' (fun i => M.isSmoothStripCoeff_family
    (Jt := fun e => (directionFamily J Y e).1) hUo h0U hsm i)
      (hUo.prod M.isOpen_params.2.2.1) hz' ((e, 0), 0)).trans ?_
  refine map_eq_sum_smul_sub (combineValue G p) (c := fun n => e n)
    (A := fun n j => TR.stripMap (M.pathLead (commutatorPath J.1 (Y n).1) j)
      (M.pathZero (commutatorPath J.1 (Y n).1) j) (readAt r j z))
    (B := fun j => TR.stripMap (M.pathLead J.1 j) (M.pathZero J.1 j) (readAt r j z))
    (funext fun j => ?_)
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply]
  have hr : readAt r j (((e, 0), 0) : (EuclideanSpace ℝ (Fin m) × M.data.Parameter) ×
      (Fin M.cover.size → TR.StripSections 1 p)) =
        ((e, (0 : M.data.Parameter)), (0 : TR.StripSections 1 p)) :=
    Prod.ext rfl (by simp [readAt_apply])
  exact (congrArg _ hr).trans (M.fderiv_stripMap_direction hp hp' J Y j (hz.2 j) e)

/-- **The derivative in directions.**  The glued equations of the family through `J` in given
directions are smooth near `(0, z)`, with the derivatives in the directions added to that of the
equation of `J`. -/
theorem exists_smooth_directions (hp : 2 < p) (hp' : p ≠ ⊤) (J : H.structuresSplitOver V) {m : ℕ}
    (Y : Fin m → DirectionOf H.1 V) (hz : z ∈ gluedDomain r M.params fun _ => M.radius) :
    ∃ U : Set (EuclideanSpace ℝ (Fin m) ×
        (M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p))),
      IsOpen U ∧ ((0 : EuclideanSpace ℝ (Fin m)), z) ∈ U ∧
      ContDiffOn ℝ ∞ (fun q => gluedMap r G (M.pathLead (directionFamily J Y q.1).1)
        (M.pathZero (directionFamily J Y q.1).1) q.2) U ∧
      ∀ (e : EuclideanSpace ℝ (Fin m))
        (w : M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p)),
        fderiv ℝ (fun q : EuclideanSpace ℝ (Fin m) ×
            (M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p)) =>
          gluedMap r G (M.pathLead (directionFamily J Y q.1).1)
            (M.pathZero (directionFamily J Y q.1).1) q.2) (0, z) (e, w) =
          fderiv ℝ (gluedMap r G (M.pathLead J.1) (M.pathZero J.1)) z w +
            ∑ n, e n • M.directionValue r G (Y n) J z := by
  obtain ⟨hUo, h0U, hJ0, -, hsm, -, -⟩ := directionFamily_spec J Y
  let iG : NormedAddCommGroup (TR.StripSections 1 p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections 1 p) := inferInstance
  let aF : Fin M.cover.size → TR.LeadCoeff 1 (EuclideanSpace ℝ (Fin m) × M.data.Parameter) :=
    fun i x q => M.pathLead (directionFamily J Y q.1.1).1 i x (q.1.2, q.2)
  let bF : Fin M.cover.size → TR.ZeroCoeff 1 (EuclideanSpace ℝ (Fin m) × M.data.Parameter) :=
    fun i x q => M.pathZero (directionFamily J Y q.1.1).1 i x (q.1.2, q.2)
  have hab : ∀ i, TR.IsSmoothStripCoeff (directionDomain J Y ×ˢ M.params) M.radius (M.height + 1)
      (aF i) (bF i) := fun i => M.isSmoothStripCoeff_family
    (Jt := fun e => (directionFamily J Y e).1) hUo h0U hsm i
  set σ : EuclideanSpace ℝ (Fin m) ×
      (M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p)) →L[ℝ]
      (EuclideanSpace ℝ (Fin m) × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p) :=
    (((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m))
        (M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p))).prod
      ((ContinuousLinearMap.fst ℝ M.data.Parameter _).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m))
          (M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p))))).prod
      ((ContinuousLinearMap.snd ℝ M.data.Parameter _).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m))
          (M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p)))))
  have hU' : IsOpen (directionDomain J Y ×ˢ M.params) := hUo.prod M.isOpen_params.2.2.1
  have heq : (fun q : EuclideanSpace ℝ (Fin m) ×
      (M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p)) =>
        gluedMap r G (M.pathLead (directionFamily J Y q.1).1)
          (M.pathZero (directionFamily J Y q.1).1) q.2) = fun q => gluedMap r G aF bF (σ q) := rfl
  have hz' : σ (0, z) ∈ gluedDomain r (directionDomain J Y ×ˢ M.params) fun _ => M.radius :=
    ⟨⟨h0U, hz.1⟩, fun j => ⟨⟨h0U, hz.1⟩, (hz.2 j).2⟩⟩
  have hG := contDiffOn_gluedMap (r := r) (G := G) hp hp' hab
  have hDom := isOpen_gluedDomain (p := p) hp hp' r hU' fun _ : Fin M.cover.size => M.radius
  refine ⟨σ ⁻¹' gluedDomain r (directionDomain J Y ×ˢ M.params) fun _ => M.radius,
    hDom.preimage σ.continuous, hz', ?_, fun e w => ?_⟩
  · exact (hG.comp σ.contDiff.contDiffOn fun q hq => hq).congr fun q _ => congrFun heq q
  have hdiff : DifferentiableAt ℝ (gluedMap r G aF bF) (σ (0, z)) :=
    (hG.contDiffAt (hDom.mem_nhds hz')).differentiableAt (by simp)
  refine ((DFunLike.congr_fun (congrArg (fun f =>
    fderiv ℝ f ((0 : EuclideanSpace ℝ (Fin m)), z)) heq)
    (e, w)).trans (fderiv_comp_pair σ hdiff e w)).trans ?_
  refine congrArg₂ (· + ·) ?_ ?_
  · have hfun : (fun z' : M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p) =>
        gluedMap r G aF bF (σ (0, z'))) =
        gluedMap r G (M.pathLead J.1) (M.pathZero J.1) := funext fun z' =>
      (congrFun heq (0, z')).symm.trans (congrArg (fun K : H.structuresSplitOver V =>
        gluedMap r G (M.pathLead K.1) (M.pathZero K.1) z') hJ0)
    exact DFunLike.congr_fun (congrArg (fun f => fderiv ℝ f z) hfun) w
  · exact M.fderiv_gluedMap_direction hp hp' J Y hz e

end CurveModel

end BorderedFloer.Isotopy
