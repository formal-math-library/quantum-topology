/-
Changes of the almost complex structure near a point of a holomorphic curve.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.NormalQuotients
import Canon.Lemmas.FloerApplications.Taubes.Regularity.SinglePoints
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Translation
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Manifold.VectorFieldThrough

/-!
# Changes of the structure

A holomorphic curve in the symplectisation of a contact three-manifold that is no cylinder over a
closed orbit has a point over which it has no other points.  Near this point the changes of the
almost complex structure give all right hand sides of the linearised equation.

## Main definitions

* `FarFloer.Taubes.antilinearMap η L w a`: the endomorphism that takes the complex multiples of `w`
  to the conjugate multiples of `a`.

## Main results

* `FarFloer.Taubes.isStructureField_antilinearMap`: fields of such endomorphisms change the
  compatible structures.
* `FarFloer.Taubes.structureVariation_antilinearMap`: the change of the equation.
* `FarFloer.Taubes.IsTransverseFrame.exists_forall_structureVariation_eq`: all changes supported in
  an open part of the curve.
-/

universe u

open Complex EmbeddedContact Filter Function HeegaardFloer Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- Endomorphisms that take smooth fields along maps to such fields are smooth. -/
theorem isSmoothEndomorphism_of_forall
    {B : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    (h : ∀ (f : Space → M) (w : Space → Space) (z : Space), ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun z => (⟨f z, w z⟩ : TangentBundle (𝓡 3) M)) z → ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
        (fun z => (⟨f z, B (f z) (w z)⟩ : TangentBundle (𝓡 3) M)) z) :
    IsSmoothEndomorphism B := fun x₀ => by
  refine contDiffOn_clm_apply.2 fun a z hz => ?_
  have hz' := (extChartAt (𝓡 3) x₀).map_target hz
  let e := trivializationAt Space (TangentSpace (𝓡 3) : M → Type _) x₀
  have h1 : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞ (fun z => (⟨(extChartAt (𝓡 3) x₀).symm z,
      tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z) ((extChartAt (𝓡 3) x₀).symm z) a⟩ :
        TangentBundle (𝓡 3) M)) z := by
    have h2 : ((extChartAt (𝓡 3) x₀).symm z, a) ∈ e.target := e.mem_target.2 (by
      rwa [extChartAt_source] at hz')
    exact ((e.contMDiffOn_symm (n := ∞) (IB := 𝓡 3)).contMDiffAt (e.open_target.mem_nhds h2)).comp z
      (((contMDiffOn_extChartAt_symm x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hz)).prodMk contMDiffAt_const)
  have h2 := ((e.contMDiffAt_iff (IB := 𝓡 3) (by
    rw [extChartAt_source] at hz'
    exact e.mem_source.2 hz')).1 (h _ _ z h1)).2
  exact h2.contDiffAt.contDiffWithinAt

/-- The endomorphism that takes the complex multiples `c w` of `w` to the multiples of `a` by the
conjugates of `c`, times the square of the length of `w`. -/
def antilinearMap (η : Space [⋀^Fin 2]→L[ℝ] ℝ) (L : Space →L[ℝ] Space) (w a : Space) :
    Space →L[ℝ] Space :=
  ((η.toContinuousLinearMap ![w, 0] 1).comp L).smulRight a -
    (η.toContinuousLinearMap ![w, 0] 1).smulRight (L a)

theorem antilinearMap_apply (η : Space [⋀^Fin 2]→L[ℝ] ℝ) (L : Space →L[ℝ] Space) (w a u : Space) :
    antilinearMap η L w a u = η ![w, L u] • a - η ![w, u] • L a := by
  have h (v : Space) : η.toContinuousLinearMap ![w, 0] 1 v = η ![w, v] :=
    congrArg η (funext fun i => by fin_cases i <;> rfl)
  rw [← h, ← h]
  rfl

theorem antilinearMap_apply_eq_zero {η : Space [⋀^Fin 2]→L[ℝ] ℝ} {L : Space →L[ℝ] Space}
    {w a u : Space} (hL : L u = 0) (hη : η ![u, w] = 0) : antilinearMap η L w a u = 0 := by
  have h : η ![w, 0] = 0 := η.map_coord_zero 1 rfl
  rw [antilinearMap_apply, hL, h, form_swap η u w, hη, neg_zero, zero_smul, zero_smul, sub_zero]

theorem form_antilinearMap {η : Space [⋀^Fin 2]→L[ℝ] ℝ} {L : Space →L[ℝ] Space} {w a : Space}
    {l : Space →L[ℝ] ℝ} (ha : l a = 0) (hL : l (L a) = 0) (u : Space) :
    l (antilinearMap η L w a u) = 0 := by
  rw [antilinearMap_apply, map_sub, map_smul, map_smul, ha, hL, smul_zero, smul_zero, sub_zero]

theorem trace_antilinearMap (η : Space [⋀^Fin 2]→L[ℝ] ℝ) (L : Space →L[ℝ] Space) (w a : Space) :
    LinearMap.trace ℝ Space (antilinearMap η L w a) = 0 := by
  have h (f : Space →L[ℝ] ℝ) (x : Space) :
      LinearMap.trace ℝ Space (f.smulRight x : Space →L[ℝ] Space) = f x :=
    LinearMap.trace_smulRight (f : Space →ₗ[ℝ] ℝ) x
  rw [antilinearMap, ContinuousLinearMap.toLinearMap_sub, map_sub, h, h]
  exact sub_self _

theorem antilinearMap_commutator {l : Space →L[ℝ] ℝ} {η : Space [⋀^Fin 2]→L[ℝ] ℝ}
    {L : Space →L[ℝ] Space} {R : Space} (h : IsComplexPlane l η L R) (hR : L R = 0) {a : Space}
    (ha : l a = 0) (w u : Space) : antilinearMap η L w a (L u) - L (antilinearMap η L w a u) =
      (-2 * η ![w, u]) • a + (-2 * η ![w, L u]) • L a := by
  have h1 : η ![w, L (L u)] = -η ![w, u] := by
    rw [h.form_structure_comm hR, h.form_structure_structure hR, form_swap η w u]
  rw [antilinearMap_apply, antilinearMap_apply, h1, map_sub, map_smul, map_smul,
    h.structure_structure a ha]
  module

variable {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M}

/-- **Antilinear fields** change the compatible structures. -/
theorem isStructureField_antilinearMap (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {W A : (x : M) → TangentSpace (𝓡 3) x}
    (hW : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, W x⟩ : TangentBundle (𝓡 3) M))
    (hA : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, A x⟩ : TangentBundle (𝓡 3) M))
    (hAα : ∀ x, α x (fun _ => A x) = 0) :
    IsStructureField α fun x => antilinearMap (Manifold.extDeriv (𝓡 3) α x) (J x) (W x) (A x) := by
  have hs : IsSmoothEndomorphism fun x =>
      antilinearMap (Manifold.extDeriv (𝓡 3) α x) (J x) (W x) (A x) := by
    refine isSmoothEndomorphism_of_forall fun f w z hw => ?_
    have hf := (Bundle.contMDiffAt_totalSpace.1 hw).1
    have hWf := hW.contMDiffAt.comp z hf
    have hAf := hA.contMDiffAt.comp z hf
    have h1 {v : Space → Space} (hv : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
        (fun z => (⟨f z, v z⟩ : TangentBundle (𝓡 3) M)) z) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞
          (fun z => Manifold.extDeriv (𝓡 3) α (f z) ![W (f z), v z]) z :=
      hα.1.extDeriv.contMDiffAt_along hf fun i => by
        fin_cases i
        exacts [hWf, hv]
    refine (Manifold.contMDiffAt_add_along (Manifold.contMDiffAt_smul_along
      (h1 (IsSmoothEndomorphism.contMDiffAt_along hJ.1 hw)) hAf)
        (Manifold.contMDiffAt_smul_along (h1 hw).neg
          (IsSmoothEndomorphism.contMDiffAt_along hJ.1 hAf))).congr_of_eventuallyEq
            (.of_forall fun z => ?_)
    exact congrArg (fun q : Space => (⟨f z, q⟩ : TangentBundle (𝓡 3) M))
      ((antilinearMap_apply _ _ _ _ _).trans (by rw [sub_eq_add_neg, ← neg_smul]; rfl))
  exact ⟨hs, fun x w hw => antilinearMap_apply_eq_zero (hJ.2.1 x w hw) (hw.2 _), fun x w =>
    (contactCovector_apply x _).symm.trans (form_antilinearMap ((contactCovector_apply x _).trans
      (hAα x)) ((contactCovector_apply x _).trans (hJ.2.2.1 x _)) w),
        fun x => trace_antilinearMap _ _ _ _⟩

variable {v : Parametrisation M} {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ}

theorem complexStructure_zero_prod {x : M} {w : Space} (hw : contactCovector α x w = 0) :
    complexStructure α J x (0, w) = (0, (show Space →L[ℝ] Space from J x) w) :=
  Prod.ext (neg_eq_zero.2 hw) ((congrArg (· + _) (zero_smul ℝ _)).trans (zero_add _))

/-- Complex multiples of a smooth field in the contact planes. -/
theorem exists_contactMultiple (hJ : IsCompatibleStructure α J) {W : (x : M) → TangentSpace (𝓡 3) x}
    (hW : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, W x⟩ : TangentBundle (𝓡 3) M))
    (hWα : ∀ x, contactCovector α x (W x) = 0) {c : M → ℂ} (hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ c) :
    ∃ A : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, A x⟩ : TangentBundle (𝓡 3) M)) ∧
        (∀ x, contactCovector α x (A x) = 0) ∧
          ∀ x, ((0, A x) : ℝ × Space) = complexLine α J x (0, W x) (c x) := by
  refine ⟨fun x => (c x).re • W x + (c x).im • J x (W x), fun x =>
    Manifold.contMDiffAt_add_along (Manifold.contMDiffAt_smul_along
      (reCLM.contMDiff.contMDiffAt.comp x (hc x)) (hW x)) (Manifold.contMDiffAt_smul_along
        (imCLM.contMDiff.contMDiffAt.comp x (hc x))
          (IsSmoothEndomorphism.contMDiffAt_along hJ.1 (f := id) (hW x))), fun x => ?_, fun x => ?_⟩
  · let L : Space →L[ℝ] Space := J x
    have h (w : Space) : contactCovector α x (L w) = 0 :=
      (contactCovector_apply x _).trans (hJ.2.2.1 x w)
    have h1 (w : Space) (hw : contactCovector α x w = 0) :
        contactCovector α x ((c x).re • w + (c x).im • L w) = 0 := by
      rw [map_add, map_smul, map_smul, hw, h, smul_zero, smul_zero, add_zero]
    exact h1 _ (hWα x)
  · rw [complexLine_apply, complexStructure_zero_prod (hWα x)]
    exact Prod.ext (by simp) rfl

/-- Normal quotients are complex linear. -/
theorem normalQuotient_complexLine (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {z : v.Domain} (hz : v.IsHolomorphicAt α J z) (w : ℝ × Space) (c : ℂ) : normalQuotient α J v e z
      (complexLine α J (v.map z).2 w c) = c * normalQuotient α J v e z w := by
  rw [normalQuotient, normalPart_complexLine hα hJ hz, ← quotientMap_apply,
    quotientMap_complexLine hα hJ, quotientMap_apply, normalQuotient]

/-- **The equation for an antilinear field.** -/
theorem structureVariation_antilinearMap (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {z : v.Domain} (hz : v.IsHolomorphicAt α J z) {W A : (x : M) → TangentSpace (𝓡 3) x}
    {c : M → ℂ} (hA : ∀ x, contactCovector α x (A x) = 0)
    (hc : ∀ x, ((0, A x) : ℝ × Space) = complexLine α J x (0, W x) (c x)) :
    structureVariation α J v e X
      (fun x => antilinearMap (Manifold.extDeriv (𝓡 3) α x) (J x) (W x) (A x)) z =
        c (v.map z).2 * (-2 * (⟨Manifold.extDeriv (𝓡 3) α (v.map z).2
          ![W (v.map z).2, v.projDeriv z (I * X z)], Manifold.extDeriv (𝓡 3) α (v.map z).2
            ![W (v.map z).2, J (v.map z).2 (v.projDeriv z (I * X z))]⟩ : ℂ) *
              normalQuotient α J v e z (0, W (v.map z).2)) := by
  set x := (v.map z).2
  let η : Space [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α x
  let L : Space →L[ℝ] Space := J x
  let u : Space := v.projDeriv z (I * X z)
  have h1 : antilinearMap η L (W x) (A x) (L u) - L (antilinearMap η L (W x) (A x) u) =
      (-2 * η ![W x, u]) • (show Space from A x) + (-2 * η ![W x, L u]) • L (A x) :=
    antilinearMap_commutator (isComplexPlane hα hJ x)
      ((isStableStructure_of_isContactForm hα hJ).complex_field x) (hA x) _ _
  have h2 : ((0, antilinearMap η L (W x) (A x) (L u) - L (antilinearMap η L (W x) (A x) u)) :
      ℝ × Space) = complexLine α J x (0, A x) (-2 * ⟨η ![W x, u], η ![W x, L u]⟩) := by
    rw [complexLine_apply, complexStructure_zero_prod (hA x), h1]
    refine Prod.ext (by simp) ?_
    refine congrArg₂ (· + ·) (congrArg (· • (show Space from A x)) ?_)
      (congrArg (· • (L (A x))) ?_) <;> simp
  have h3 : structureVariation α J v e X
      (fun x => antilinearMap (Manifold.extDeriv (𝓡 3) α x) (J x) (W x) (A x)) z =
        normalQuotient α J v e z
          (0, antilinearMap η L (W x) (A x) (L u) - L (antilinearMap η L (W x) (A x) u)) := rfl
  rw [h3, h2, normalQuotient_complexLine hα hJ hz, hc, normalQuotient_complexLine hα hJ hz]
  exact mul_left_comm _ _ _

/-- Where the projection of a curve to the three-manifold is an immersion, the coordinate of the
surface is a smooth function of the points of the three-manifold. -/
theorem exists_eq_chartAt (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hv : v.IsCurve α J) {z₀ : v.Domain} (hz₀ : z₀ ∈ v.interior) (hi : Injective (v.projDeriv z₀)) :
    ∃ (r : M → ℂ) (V : Set M), IsOpen V ∧ (v.map z₀).2 ∈ V ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ r V ∧
      ∀ᶠ z in 𝓝 z₀, r (v.map z).2 = chartAt ℂ z₀ z := by
  have := hv.2.1
  have := hv.2.2.2.1
  set x₀ := (v.map z₀).2
  set ζ₀ := chartAt ℂ z₀ z₀
  have hΩ := hv.isOpen_chartDomain z₀ x₀
  have ha : ζ₀ ∈ v.chartDomain z₀ x₀ := Parametrisation.mem_chartDomain hz₀
  have hs : (chartAt ℂ z₀).symm ζ₀ = z₀ := (chartAt ℂ z₀).left_inv (mem_chart_source ℂ z₀)
  have hG := (hv.isHolomorphicOn hα hJ z₀ x₀).1
  have hGa := ((hG.contDiffAt (hΩ.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt.snd
  set D := (ContinuousLinearMap.snd ℝ ℝ Space).comp (fderiv ℝ (v.inCharts z₀ x₀) ζ₀)
  have hD : Injective D := by
    have hvz := (hv.2.2.2.2.1.contMDiffAt (hv.isOpen_interior.mem_nhds hz₀)).mdifferentiableAt
      (by simp)
    rw [← hs] at hvz
    obtain ⟨d, hd, h⟩ := Parametrisation.exists_fderiv_inCharts ha.1 ha.2.2 hvz
    rw [hs] at h
    refine (injective_iff_map_eq_zero D).2 fun a ha => ?_
    have h1 : v.projDeriv z₀ (d * a) = D a := (tangentCoordChange_self (I := 𝓡 3)
      (mem_extChartAt_source x₀)).symm.trans (congrArg Prod.snd (h a)).symm
    exact (mul_eq_zero.1 (hi ((h1.trans ha).trans (map_zero _).symm))).resolve_left hd
  obtain ⟨B, hB⟩ := (D : ℂ →ₗ[ℝ] Space).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hD)
  set B' : Space →L[ℝ] ℂ := LinearMap.toContinuousLinearMap B
  have hid : B'.comp D = ContinuousLinearEquiv.refl ℝ ℂ :=
    ContinuousLinearMap.ext fun v => LinearMap.congr_fun hB v
  obtain ⟨Γ, h1, -, h2, -, h3⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn hΩ ha
    (B'.contDiff.comp_contDiffOn hG.snd) (A := .refl ℝ ℂ) (hid ▸ B'.hasFDerivAt.comp ζ₀ hGa)
  have h4 : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x => B' (extChartAt (𝓡 3) x₀ x))
      (extChartAt (𝓡 3) x₀).source :=
    B'.contMDiff.comp_contMDiffOn (extChartAt_source (I := 𝓡 3) x₀ ▸ contMDiffOn_extChartAt)
  refine ⟨fun x => Γ.symm (B' (extChartAt (𝓡 3) x₀ x)), _,
    h4.continuousOn.isOpen_inter_preimage (isOpen_extChartAt_source x₀) Γ.open_target,
    ⟨mem_extChartAt_source x₀, ?_⟩, h3.contMDiffOn.comp (h4.mono inter_subset_left)
      fun x hx => hx.2, ?_⟩
  · have h5 := Γ.map_source h1
    rw [h2] at h5
    simpa [Parametrisation.inCharts, hs] using h5
  · filter_upwards [(chartAt ℂ z₀).open_source.mem_nhds (mem_chart_source ℂ z₀),
      ((chartAt ℂ z₀).continuousAt (mem_chart_source ℂ z₀)).eventually_mem
        (Γ.open_source.mem_nhds h1)] with z hz hzΓ
    have h5 := Γ.left_inv hzΓ
    rw [h2] at h5
    simpa [Parametrisation.inCharts, (chartAt ℂ z₀).left_inv hz] using h5

/-- A curve with a derivative in the direction of the Reeb field is vertical. -/
theorem isVerticalAt_of_projDeriv_eq (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {z : v.Domain} (hz : v.IsHolomorphicAt α J z) {a : ℂ} (ha : a ≠ 0)
    (h : v.projDeriv z a = contactCovector α (v.map z).2 (v.projDeriv z a) •
      reebVector α (v.map z).2) : IsVerticalAt α v z := fun k w => by
  set x := (v.map z).2
  let η : Space [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α x
  let L : Space →L[ℝ] Space := J x
  have hS := isStableStructure_of_isContactForm hα hJ
  have hR : L (reebVector α x) = 0 := hS.complex_field x
  have h1 : v.projDeriv z (I * a) = v.heightDeriv z a • reebVector α x := by
    refine (congrArg Prod.snd (complexStructure_curveDeriv hS hz a)).symm.trans ?_
    change v.heightDeriv z a • reebVector α x + L (v.projDeriv z a) = _
    rw [h, map_smul, hR, smul_zero, add_zero]
  have h2 : k = (k / a).re • a + (k / a).im • (I * a) := by
    rw [real_smul, real_smul, ← mul_assoc, ← add_mul, re_add_im, div_mul_cancel₀ _ ha]
  have h3 : ∃ r : ℝ, v.projDeriv z k = r • reebVector α x := by
    rw [h2, map_add, map_smul, map_smul, h1, h, smul_smul, smul_smul, ← add_smul]
    exact ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := h3
  rw [hr]
  exact (η.vecCons_smul ![w] _ _).trans ((congrArg _ ((isComplexPlane hα hJ x).form_reeb w)).trans
    (smul_zero _))

variable {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}

/-- **A change of the structure that changes the equation** at a given point. -/
theorem IsTransverseFrame.exists_contactField [T2Space M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hv : IsTransverseFrame α J v σ l e X T A) {z₀ : v.Domain}
    (hz₀ : z₀ ∈ v.interior) (hh : v.heightDeriv z₀ ≠ 0) (h0 : ¬ IsVerticalAt α v z₀) :
    ∃ (W : (x : M) → TangentSpace (𝓡 3) x) (G : v.Domain → ℂ) (O : Set v.Domain),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x, contactCovector α x (W x) = 0) ∧ IsOpen O ∧ z₀ ∈ O ∧ O ⊆ immersedPart v ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G O ∧ ∀ z ∈ O, G z ≠ 0 ∧
        G z = -2 * (⟨Manifold.extDeriv (𝓡 3) α (v.map z).2
          ![W (v.map z).2, v.projDeriv z (I * X z)], Manifold.extDeriv (𝓡 3) α (v.map z).2
            ![W (v.map z).2, J (v.map z).2 (v.projDeriv z (I * X z))]⟩ : ℂ) *
              normalQuotient α J v e z (0, W (v.map z).2) := by
  have := hv.isCurve.2.1
  have := hv.isCurve.2.2.2.1
  have : IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain := HeegaardFloer.SmoothEmbedding.isManifold_real v.Domain
  have hhol := hv.isCurve.2.2.2.2.2.1
  have hS := isStableStructure_of_isContactForm hα hJ
  obtain ⟨V, hV, hVz⟩ := Manifold.exists_contMDiff_vectorField_apply_eq (I := 𝓡 3) (v.map z₀).2
    (v.projDeriv z₀ (I * X z₀))
  have hW : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, J x (V x)⟩ : TangentBundle (𝓡 3) M)) :=
    fun x => IsSmoothEndomorphism.contMDiffAt_along hJ.1 (f := id) (hV x)
  have hWα (x : M) : contactCovector α x (J x (V x)) = 0 :=
    (contactCovector_apply x _).trans (hJ.2.2.1 x _)
  have hvs := hv.isCurve.2.2.2.2.1
  have hWs : IsSmoothAlong v (fun z => (0, J (v.map z).2 (V (v.map z).2))) v.interior :=
    ⟨contMDiffOn_const, hW.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hvs)⟩
  obtain ⟨U, hU, hzU, hUi, hUe, hq⟩ := hv.exists_quotient hα hJ hz₀
  obtain ⟨q, hqs, hqe, -⟩ := hq _ U hU subset_rfl (hWs.mono hUi)
  have hus : IsSmoothAlong v (fun z => curveDeriv v z (I * X z)) v.interior :=
    ((isSmoothAlong_curveDeriv isOpen_punctured hvs hv.isSurfaceField.contMDiffOn).complexStructure
      hα hJ isOpen_punctured).congr fun z hz => (complexStructure_curveDeriv hS (hhol z hz) _).symm
  have hJus := fun z (hz : z ∈ v.interior) => IsSmoothEndomorphism.contMDiffAt_along hJ.1
    (hus.2.contMDiffAt (isOpen_punctured.mem_nhds hz))
  let η (u : v.Domain → Space) (z : v.Domain) : ℝ :=
    Manifold.extDeriv (𝓡 3) α (v.map z).2 ![J (v.map z).2 (V (v.map z).2), u z]
  have hη {u : v.Domain → Space} (hu : ∀ z ∈ v.interior, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨(v.map z).2, u z⟩ : TangentBundle (𝓡 3) M)) z) :
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (η u) v.interior := fun z hz =>
    (hα.1.extDeriv.contMDiffAt_along (Bundle.contMDiffAt_totalSpace.1 (hu z hz)).1 fun i => by
      fin_cases i
      exacts [hWs.2.contMDiffAt (isOpen_punctured.mem_nhds hz), hu z hz]).contMDiffWithinAt
  have h1 := hη fun z hz => hus.2.contMDiffAt (isOpen_punctured.mem_nhds hz)
  have h2 := hη hJus
  let G (z : v.Domain) : ℂ := -2 * ((η (fun z => v.projDeriv z (I * X z)) z : ℂ) +
    (η (fun z => J (v.map z).2 (v.projDeriv z (I * X z))) z : ℂ) * I) * q z
  have hG : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G U :=
    contMDiffOn_complex_mul (contMDiffOn_complex_mul contMDiffOn_const
      ((ofRealCLM.contMDiff.comp_contMDiffOn (h1.mono hUi)).add (contMDiffOn_complex_mul
        (ofRealCLM.contMDiff.comp_contMDiffOn (h2.mono hUi)) contMDiffOn_const))) hqs
  have hz₀i : z₀ ∈ immersedPart v := ⟨hz₀, fun a b h =>
    hv.isCurve.injective_projDeriv hz₀ h0 (congrArg Prod.snd h)⟩
  have hG0 : G z₀ ≠ 0 := by
    let η₀ : Space [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α (v.map z₀).2
    let L : Space →L[ℝ] Space := J (v.map z₀).2
    have h3 : 0 < η₀ ![v.projDeriv z₀ (I * X z₀), L (v.projDeriv z₀ (I * X z₀))] :=
      (isComplexPlane hα hJ _).form_structure_pos (hS.complex_field _) fun h => h0
        (isVerticalAt_of_projDeriv_eq hα hJ (hhol z₀ hz₀)
          (mul_ne_zero I_ne_zero (hv.isSurfaceField.ne_zero z₀ hz₀)) h)
    have h4 : η (fun z => v.projDeriv z (I * X z)) z₀ ≠ 0 := by
      have h5 : η (fun z => v.projDeriv z (I * X z)) z₀ =
          η₀ ![L (v.projDeriv z₀ (I * X z₀)), v.projDeriv z₀ (I * X z₀)] := by
        simp only [η, hVz]
        rfl
      rw [h5, form_swap]
      exact (neg_neg_of_pos h3).ne
    refine mul_ne_zero (mul_ne_zero (by norm_num) fun h => h4 ?_) fun h => hh ?_
    · simpa using congrArg re h
    · rw [hqe z₀ ⟨hzU, hz₀i⟩, normalQuotient_eq_zero_iff hα hJ (hhol z₀ hz₀)
        (fun h => one_ne_zero (α := ℂ) (hz₀i.2 (h.trans (map_zero _).symm)))
          (hv.normalPart_ne_zero z₀ hz₀i)] at h
      obtain ⟨k, hk⟩ := exists_add_curveDeriv (α := α) (J := J) (v := v) (z := z₀)
        (0, J (v.map z₀).2 (V (v.map z₀).2))
      rw [h, zero_add] at hk
      refine heightDeriv_eq_zero_of_curveDeriv_eq hα hJ (hhol z₀ hz₀) ?_ (hWα _) hk.symm
      rintro rfl
      have h6 : L (v.projDeriv z₀ (I * X z₀)) = 0 := by
        rw [← hVz]
        exact congrArg Prod.snd (hk.trans (map_zero _))
      rw [h6] at h3
      exact h3.ne' (η₀.map_coord_zero 1 rfl)
  refine ⟨fun x => J x (V x), G, _, hW, hWα, (hG.continuousOn.mono
    inter_subset_left).isOpen_inter_preimage (hU.inter (isOpen_immersedPart (J := ⟨J, hJ⟩) hα
      hv.isCurve)) isOpen_ne, ⟨⟨hzU, hz₀i⟩, hG0⟩, fun z hz => hz.1.2,
        hG.mono fun z hz => hz.1.1, fun z hz => ⟨hz.2, ?_⟩⟩
  rw [← hqe z hz.1, mk_eq_add_mul_I]

/-- **Changes of the structure.**  Over some open part of the curve each function is the right hand
side of the equation for a change of the structure. -/
theorem IsTransverseFrame.exists_forall_structureVariation_eq [CompactSpace M] [T2Space M]
    {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}} (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hv : IsTransverseFrame α J.1 v σ l e X T A)
    (h0 : ¬ IsOrbitCylinder α v) :
    ∃ U ⊆ immersedPart v, IsOpen U ∧ U.Nonempty ∧ ∀ Y : v.Domain → ℂ,
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Y → tsupport Y ⊆ U →
        ∃ B, IsStructureField α B ∧ ∀ z ∈ v.interior, structureVariation α J.1 v e X B z = Y z := by
  have := hv.isCurve.2.2.2.1
  have : IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain := HeegaardFloer.SmoothEmbedding.isManifold_real v.Domain
  obtain ⟨z₀, hz₀, hh, hvz, hN⟩ := hv.isCurve.exists_forall_mem_nhds hα J.2 h0 hn
  obtain ⟨W, G, O, hW, hWα, hO, hzO, hOi, hG, hGe⟩ := hv.exists_contactField hα J.2 hz₀ hh hvz
  obtain ⟨r, V, hV, hzV, hr, hre⟩ := exists_eq_chartAt hα J.2 hv.isCurve hz₀
    (hv.isCurve.injective_projDeriv hz₀ hvz)
  set κ := chartAt ℂ z₀
  obtain ⟨O', hO', hO'o, hzO'⟩ := eventually_nhds_iff.1 (hre.and ((hO.eventually_mem hzO).and
    (κ.open_source.eventually_mem (mem_chart_source ℂ z₀))))
  have hV' : IsOpen (V ∩ r ⁻¹' (κ.target ∩ κ.symm ⁻¹' O')) :=
    hr.continuousOn.isOpen_inter_preimage hV (κ.isOpen_inter_preimage_symm hO'o)
  have hzV' : (v.map z₀).2 ∈ V ∩ r ⁻¹' (κ.target ∩ κ.symm ⁻¹' O') := by
    refine ⟨hzV, ?_⟩
    rw [mem_preimage, hre.self_of_nhds]
    exact ⟨mem_chart_target ℂ z₀, by rwa [mem_preimage, κ.left_inv (mem_chart_source ℂ z₀)]⟩
  obtain ⟨N, hNz, hNO⟩ := hN O' (hO'o.mem_nhds hzO')
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) (v.map z₀).2).mem_iff.1
    (inter_mem (hV'.mem_nhds hzV') hNz)
  obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1 ((hO'o.eventually_mem hzO').and
    ((hv.isCurve.continuousOn_snd.continuousAt
      (hv.isCurve.isOpen_interior.mem_nhds hz₀)).eventually χ.eventuallyEq_one))
  refine ⟨U, fun z hz => hOi (hO' z (hU z hz).1).2.1, hUo, ⟨z₀, hzU⟩, fun Y hY hYU => ?_⟩
  let c (x : M) : ℂ := χ x • ((G (κ.symm (r x)))⁻¹ * Y (κ.symm (r x)))
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ c := contMDiff_of_tsupport fun x hx => by
    obtain ⟨⟨hxV, hxr, hxO⟩, -⟩ := hχ (tsupport_smul_subset_left χ _ hx)
    have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x => κ.symm (r x)) x :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := z₀)).contMDiffAt
        (κ.open_target.mem_nhds hxr)).comp x (hr.contMDiffAt (hV.mem_nhds hxV))
    have h2 := (hO' _ hxO).2.1
    have h3 := (contDiffAt_inv ℝ (hGe _ h2).1 (n := ∞)).contMDiffAt.comp x
      ((hG.contMDiffAt (hO.mem_nhds h2)).comp x h1)
    exact χ.contMDiff.contMDiffAt.smul ((contDiff_mul (𝕜 := ℝ)).contMDiff.contMDiffAt.comp x
      (h3.prodMk_space (hY.contMDiffAt.comp x h1)))
  obtain ⟨A', hA', hAα, hAc⟩ := exists_contactMultiple J.2 hW hWα hc
  refine ⟨_, isStructureField_antilinearMap hα J.2 hW hA' fun x =>
    (contactCovector_apply x _).symm.trans (hAα x), fun z hz => ?_⟩
  refine (structureVariation_antilinearMap hα J.2 (hv.isCurve.2.2.2.2.2.1 z hz) hAα hAc).trans ?_
  have hY0 (h : z ∉ U) : Y z = 0 := image_eq_zero_of_notMem_tsupport fun h' => h (hYU h')
  by_cases hzN : (v.map z).2 ∈ N
  · have h1 := hO' z (hNO z hz hzN)
    obtain ⟨h2, h3⟩ := hGe z h1.2.1
    rw [← h3]
    have h4 : c (v.map z).2 = χ (v.map z).2 • ((G z)⁻¹ * Y z) := by
      simp only [c, h1.1, κ.left_inv h1.2.2]
    rw [h4, smul_mul_assoc, mul_right_comm, inv_mul_cancel₀ h2, one_mul]
    by_cases hzU : z ∈ U
    · exact (congrArg (· • Y z) (hU z hzU).2).trans (one_smul ℝ _)
    · rw [hY0 hzU, smul_zero]
  · have h1 : χ (v.map z).2 = 0 := image_eq_zero_of_notMem_tsupport fun h => hzN (hχ h).2
    have h2 : z ∉ U := fun h => zero_ne_one (h1.symm.trans (hU z h).2)
    rw [hY0 h2]
    simp [c, h1]

end FarFloer.Taubes
