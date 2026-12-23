/-
Local parametrisations of the representations of a surface group.
-/
import Canon.Lemmas.Goldman.Representation.SmoothCurve
import Canon.Lemmas.Goldman.Symplectic.HomChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.RCLike.Basic

/-!
# Local parametrisations of representations

A smooth family of representations through a point of a local parametrisation factors smoothly
through it, so at a point whose infinitesimal centraliser is a subspace of the centre the tangent
space of any parametrisation is the space of cocycles.

## Main results

* `Goldman.IsLocalParametrization.exists_contDiffAt_factor`: families factor smoothly.
* `Goldman.isOpen_centralizerLocus`, `Goldman.conjugate_mem_centralizerLocus`: openness and
  invariance.
* `Goldman.IsLocalParametrization.exists_paramVariation_eq_of_fixed`: all cocycles are tangent.
* `Goldman.exists_curveAt_velocity_eq_of_fixed`, `Goldman.exists_smoothCurve_velocity_eq_of_fixed`:
  every cocycle is the velocity of a curve, over `ℝ` of a globally smooth one.

The versions without suffix are the case of the whole centre.
-/

open Set Filter Function LieGroup.ChartCalculus TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
  {π : Type*} [Group π] {n : ℕ} {V : Opens (EuclideanSpace 𝕜 (Fin n))}

/-- A parametrisation as a map on the whole Euclidean space. -/
def extendParam (ψ : V → (π →* G)) : EuclideanSpace 𝕜 (Fin n) → (π →* G) :=
  Function.extend Subtype.val ψ fun _ => 1

omit [TopologicalSpace G] in
/-- The extension agrees with the parametrisation. -/
@[simp] theorem extendParam_coe (ψ : V → (π →* G)) (x : V) : extendParam ψ x = ψ x :=
  Subtype.val_injective.extend_apply ψ _ x

/-- The variation cocycle of a parametrisation at a point along a vector. -/
def paramVariation (ψ : V → (π →* G)) (y v : EuclideanSpace 𝕜 (Fin n)) (γ : π) : E :=
  rightLogDeriv 𝓘(𝕜, E) (fun z => extendParam ψ z γ) y v

variable [LieGroup 𝓘(𝕜, E) ∞ G]

namespace IsLocalParametrization

variable {ψ : V → (π →* G)} (hψ : IsLocalParametrization 𝓘(𝕜, E) ψ)

include hψ in
omit [LieGroup 𝓘(𝕜, E) ∞ G] in
/-- The values of the extension are smooth on the domain. -/
theorem contMDiffAt_extendParam (γ : π) (x : V) :
    ContMDiffAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, E) ∞ (fun z => extendParam ψ z γ) x := by
  refine contMDiffAt_subtype_iff.1 ?_
  simp only [extendParam_coe]
  exact hψ.contMDiff γ x

include hψ in
/-- The variation along a vector is a cocycle. -/
theorem paramVariation_mul (x : V) (v : EuclideanSpace 𝕜 (Fin n)) (a b : π) :
    paramVariation (E := E) ψ x v (a * b) =
      paramVariation (E := E) ψ x v a +
        chartAd 𝓘(𝕜, E) (ψ x a) (paramVariation (E := E) ψ x v b) := by
  rw [paramVariation, rightLogDeriv_map_mul 𝓘(𝕜, E) (fun γ => hψ.contMDiffAt_extendParam γ x),
    extendParam_coe]
  rfl

include hψ in
/-- A parametrisation is an immersion: the variation determines the vector. -/
theorem eq_zero_of_paramVariation (x : V) (v : EuclideanSpace 𝕜 (Fin n))
    (h : ∀ γ, paramVariation (E := E) ψ x v γ = 0) : v = 0 := by
  refine hψ.immersion x v fun γ => ?_
  have hf : (fun y : V => ψ y γ) = (fun z => extendParam ψ z γ) ∘ Subtype.val := by
    funext y
    simp
  rw [hf]
  have hc := mfderiv_comp_apply (I' := 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n))) (I'' := 𝓘(𝕜, E)) x
    ((hψ.contMDiffAt_extendParam γ x).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) v
  rw [mfderiv_opens_val] at hc
  exact hc.trans ((rightLogDeriv_eq_zero_iff 𝓘(𝕜, E) (hψ.contMDiffAt_extendParam γ x) v).1 (h γ))

end IsLocalParametrization

variable {g : ℕ} (e : π ≃* SurfaceGroup g)

omit [LieGroup 𝓘(𝕜, E) ∞ G] in
/-- The coordinates of a representation around given values on the generators. -/
def genCoord (x₀ : Fin g ⊕ Fin g → G) (φ : π →* G) : Fin g ⊕ Fin g → E :=
  fun i => chart 𝓘(𝕜, E) G ((x₀ i)⁻¹ * genValues e φ i)

/-- The coordinates of a smooth family are smooth at a point with the values of the centre. -/
theorem contDiffAt_genCoord {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {ρ : P → (π →* G)} {p : P} (hρ : ∀ γ, ContMDiffAt 𝓘(𝕜, P) 𝓘(𝕜, E) ∞ (fun q => ρ q γ) p) :
    ContDiffAt 𝕜 ∞ (fun q => genCoord (𝕜 := 𝕜) (E := E) e (genValues e (ρ p)) (ρ q)) p :=
  contDiffAt_pi.2 fun _ => contDiffAt_chart_comp_of_eq_one 𝓘(𝕜, E)
    (contMDiffAt_const.mul (hρ _)) (inv_mul_cancel _)

/-- The derivative of the coordinates is the variation, translated from the left. -/
theorem fderiv_genCoord {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {ρ : P → (π →* G)} {p : P} (hρ : ∀ γ, ContMDiffAt 𝓘(𝕜, P) 𝓘(𝕜, E) ∞ (fun q => ρ q γ) p)
    (v : P) (i : Fin g ⊕ Fin g) :
    rightLogDeriv 𝓘(𝕜, E) (fun q => ρ q (e.symm (PresentedGroup.of i))) p v =
      chartAd 𝓘(𝕜, E) (genValues e (ρ p) i)
        (fderiv 𝕜 (fun q => genCoord (𝕜 := 𝕜) (E := E) e (genValues e (ρ p)) (ρ q)) p v i) := by
  refine congrArg (chartAd 𝓘(𝕜, E) (genValues e (ρ p) i)) ?_
  exact DFunLike.congr_fun
    (fderiv_apply (i := i) ((contDiffAt_genCoord (𝕜 := 𝕜) (E := E) e hρ).differentiableAt
        (by simp))) v

variable [FiniteDimensional 𝕜 E]

include e in
/-- **Families factor through parametrisations**: a smooth family of representations through a
point of a parametrisation is, near that parameter, the parametrisation of a smooth map. -/
theorem IsLocalParametrization.exists_contDiffAt_factor {ψ : V → (π →* G)}
    (hψ : IsLocalParametrization 𝓘(𝕜, E) ψ) {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {ρ : P → (π →* G)} {p : P} (hρ : ∀ γ, ContMDiffAt 𝓘(𝕜, P) 𝓘(𝕜, E) ∞ (fun q => ρ q γ) p) (x : V)
    (hx : ρ p = ψ x) :
    ∃ τ : P → EuclideanSpace 𝕜 (Fin n), ContDiffAt 𝕜 ∞ τ p ∧ τ p = x ∧
      ∀ᶠ q in 𝓝 p, τ q ∈ V ∧ extendParam ψ (τ q) = ρ q := by
  have : Nonempty V := ⟨x⟩
  let _ := homTopology π G
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(𝕜, E) ∞
  have hρc : ContinuousAt ρ p := (isInducing_genValues (G := G) e).continuousAt_iff.2
    (continuousAt_pi.2 fun i => (hρ _).continuousAt)
  have hin : ∀ᶠ q in 𝓝 p, ψ (invFun ψ (ρ q)) = ρ q :=
    mem_of_superset (hρc.preimage_mem_nhds (hψ.isOpen_range.mem_nhds ⟨x, hx.symm⟩)) fun q hq =>
      invFun_eq hq
  have hτx : invFun ψ (ρ p) = x := hψ.isEmbedding.injective (hin.self_of_nhds.trans hx)
  have hτc : ContinuousAt (fun q => invFun ψ (ρ q)) p := by
    rw [hψ.isEmbedding.isInducing.continuousAt_iff]
    exact hρc.congr (hin.mono fun q hq => hq.symm)
  let τ : P → EuclideanSpace 𝕜 (Fin n) := fun q => ((invFun ψ (ρ q) : V) : EuclideanSpace 𝕜 (Fin n))
  have hτ0 : τ p = x := congrArg Subtype.val hτx
  have hτev : ∀ᶠ q in 𝓝 p, τ q ∈ V ∧ extendParam ψ (τ q) = ρ q :=
    hin.mono fun q hq => ⟨(invFun ψ (ρ q)).2, (extendParam_coe ψ _).trans hq⟩
  -- a smooth left inverse of the parametrisation
  let F : EuclideanSpace 𝕜 (Fin n) → Fin g ⊕ Fin g → E :=
    fun y => genCoord (𝕜 := 𝕜) e (genValues e (extendParam ψ x)) (extendParam ψ y)
  have hF := contDiffAt_genCoord (𝕜 := 𝕜) (E := E) e fun γ => hψ.contMDiffAt_extendParam γ x
  have hinj : Injective (fderiv 𝕜 F x) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => hψ.eq_zero_of_paramVariation x v fun γ => ?_
    obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective _ (e γ)
    rw [← e.symm_apply_apply γ, ← hw]
    clear hw
    induction w using FreeGroup.induction_on with
    | C1 => simp [paramVariation]
    | of i =>
      refine (fderiv_genCoord (𝕜 := 𝕜) e (fun γ => hψ.contMDiffAt_extendParam γ x) v i).trans ?_
      show chartAd 𝓘(𝕜, E) _ (fderiv 𝕜 F x v i) = 0
      rw [hv, Pi.zero_apply, map_zero]
    | inv_of i hi =>
      have h1 := hψ.paramVariation_mul x v (e.symm (PresentedGroup.mk _ (FreeGroup.of i)))⁻¹
        (e.symm (PresentedGroup.mk _ (FreeGroup.of i)))
      rw [inv_mul_cancel, hi, map_zero, add_zero] at h1
      rw [map_inv (PresentedGroup.mk _), map_inv e.symm, ← h1]
      simp [paramVariation]
    | mul a b ha hb =>
      rw [map_mul (PresentedGroup.mk _), map_mul e.symm, hψ.paramVariation_mul, ha, hb, map_zero,
        add_zero]
  obtain ⟨Λ₀, hΛ₀⟩ :=
    LinearMap.exists_leftInverse_of_injective (fderiv 𝕜 F x).toLinearMap
      (LinearMap.ker_eq_bot.2 hinj)
  let Λ : (Fin g ⊕ Fin g → E) →L[𝕜] EuclideanSpace 𝕜 (Fin n) := Λ₀.toContinuousLinearMap
  have hΛF : ContDiffAt 𝕜 ∞ (fun y => Λ (F y)) x :=
    Λ.contDiff.contDiffAt.comp (x : EuclideanSpace 𝕜 (Fin n)) hF
  have hderiv : HasFDerivAt (fun y => Λ (F y))
      ((ContinuousLinearEquiv.refl 𝕜 (EuclideanSpace 𝕜 (Fin n))) :
        EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) x := by
    refine (Λ.hasFDerivAt.comp (x : EuclideanSpace 𝕜 (Fin n))
      (hF.differentiableAt (by simp)).hasFDerivAt).congr_fderiv ?_
    ext1 v
    exact DFunLike.congr_fun hΛ₀ v
  let h := hΛF.localInverse hderiv (by simp)
  have hleft : ∀ᶠ q in 𝓝 p, h (Λ (genCoord (𝕜 := 𝕜) e (genValues e (ρ p)) (ρ q))) = τ q := by
    have ht : Tendsto τ (𝓝 p) (𝓝 (x : EuclideanSpace 𝕜 (Fin n))) := by
      have := continuous_subtype_val.continuousAt.comp hτc (x := p)
      rw [← hτ0]
      exact this.tendsto
    filter_upwards [ht.eventually ((hΛF.toOpenPartialHomeomorph _ hderiv
        (by simp)).eventually_left_inverse
          (hΛF.mem_toOpenPartialHomeomorph_source hderiv (by simp))), hτev] with q hq hq'
    refine Eq.trans ?_ hq
    show h _ = h (Λ (genCoord (𝕜 := 𝕜) e (genValues e (extendParam ψ x)) (extendParam ψ (τ q))))
    rw [hq'.2, extendParam_coe, ← hx]
  refine ⟨τ, ContDiffAt.congr_of_eventuallyEq ?_ (hleft.mono fun q hq => hq.symm), hτ0, hτev⟩
  have hco : Λ (genCoord (𝕜 := 𝕜) e (genValues e (ρ p)) (ρ p)) = Λ (F x) := by
    simp only [F, extendParam_coe, ← hx]
  exact ContDiffAt.comp p (g := h) (hco ▸ hΛF.to_localInverse hderiv (by simp))
    (Λ.contDiff.contDiffAt.comp p (contDiffAt_genCoord e hρ))

variable (B : E →L[𝕜] E →L[𝕜] 𝕜)
  (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(𝕜, E) k a) (chartAd 𝓘(𝕜, E) k b) = B a b)
  (hsym : ∀ a b : E, B a b = B b a) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0)

omit [FiniteDimensional 𝕜 E] in
/-- Conjugation preserves the infinitesimal centraliser when this is stable under the adjoint
action. -/
theorem conjugate_mem_centralizerLocus {Z : Submodule 𝕜 E}
    (hZs : ∀ (k : G), ∀ z ∈ Z, chartAd 𝓘(𝕜, E) k z ∈ Z) (k : G) {φ : π →* G}
    (hφ : φ ∈ centralizerLocus G π Z) :
    (MulAut.conj k).toMonoidHom.comp φ ∈ centralizerLocus G π Z := by
  intro X
  have hback : chartAd 𝓘(𝕜, E) k (chartAd 𝓘(𝕜, E) k⁻¹ X) = X := chartAd_apply_inv 𝓘(𝕜, E) k X
  have hback' : ∀ Y : E, chartAd 𝓘(𝕜, E) k⁻¹ (chartAd 𝓘(𝕜, E) k Y) = Y := fun Y => by
    rw [← ContinuousLinearMap.comp_apply, ← chartAd_mul, inv_mul_cancel, chartAd_one]
    rfl
  have hfix : (∀ γ, chartAd 𝓘(𝕜, E) ((MulAut.conj k).toMonoidHom.comp φ γ) X = X) ↔
      ∀ γ, chartAd 𝓘(𝕜, E) (φ γ) (chartAd 𝓘(𝕜, E) k⁻¹ X) = chartAd 𝓘(𝕜, E) k⁻¹ X := by
    refine forall_congr' fun γ => ?_
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, chartAd_mul,
      ContinuousLinearMap.comp_apply]
    constructor <;> intro h
    · simpa [hback'] using congrArg (chartAd 𝓘(𝕜, E) k⁻¹) h
    · rw [h, hback]
  rw [hfix, hφ]
  exact ⟨fun h => hback ▸ hZs k _ h, hZs k⁻¹ X⟩

omit [FiniteDimensional 𝕜 E] in
/-- Conjugation preserves minimality of the infinitesimal centraliser. -/
theorem conj_mem_minimal (k : G) {φ : π →* G}
    (hφ : φ ∈ minimalInfinitesimalCentralizer 𝓘(𝕜, E) G π) :
    (MulAut.conj k).toMonoidHom.comp φ ∈ minimalInfinitesimalCentralizer 𝓘(𝕜, E) G π := by
  rw [minimalInfinitesimalCentralizer_eq] at hφ ⊢
  exact conjugate_mem_centralizerLocus
      (fun k z hz => by rwa [show chartAd 𝓘(𝕜, E) k z = z from hz k])
    k hφ

include e hB hsym hnd in
/-- Having infinitesimal centraliser a given subspace of the centre is an open condition. -/
theorem isOpen_centralizerLocus {Z : Submodule 𝕜 E} (hZ : Z ≤ centerSubmodule 𝓘(𝕜, E) G) :
    IsOpen[homTopology π G] (centralizerLocus G π Z) := by
  let _ := homTopology π G
  refine isOpen_iff_mem_nhds.2 fun φ hφ => ?_
  obtain ⟨n, V, ρ, x, hp, hx, hW, -, -⟩ :=
    exists_localParametrization_of_fixed e B hB hsym hnd hZ φ hφ
  exact mem_of_superset (hp.isOpen_range.mem_nhds ⟨x, hx⟩)
    (range_subset_iff.2 fun y => hW y)

include e hB hsym hnd in
/-- A point with central infinitesimal centraliser is a smooth point. -/
theorem isSmoothPoint_of_mem_centralizerLocus {Z : Submodule 𝕜 E}
    (hZ : Z ≤ centerSubmodule 𝓘(𝕜, E) G) {φ : π →* G} (hφ : φ ∈ centralizerLocus G π Z) :
    IsSmoothPoint 𝓘(𝕜, E) φ := by
  obtain ⟨n, V, ρ, x, hp, hx, -, hρ, htan⟩ :=
    exists_localParametrization_of_fixed e B hB hsym hnd hZ φ hφ
  refine ⟨n, V, fun y => ρ y, hp, x, hx, fun u hu => ?_⟩
  obtain ⟨v, hv⟩ := htan u fun a b => by
    rw [← adRepresentation_apply]
    exact hu a b
  refine ⟨v, fun γ => (hv γ).symm.trans ?_⟩
  have hg : ContMDiffAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, E) ∞
      (fun z => ρ z γ * (φ γ)⁻¹) (x : EuclideanSpace 𝕜 (Fin n)) :=
    (hρ γ x x.2).mul contMDiffAt_const
  rw [← mfderiv_mul_inv_eq_rightLogDeriv 𝓘(𝕜, E) (hρ γ x x.2), hx]
  have hc := mfderiv_comp_apply (I' := 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n))) (I'' := 𝓘(𝕜, E)) x
    (hg.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) v
  rw [mfderiv_opens_val] at hc
  exact hc.symm

include e hB hsym hnd in
/-- Minimality of the infinitesimal centraliser is an open condition. -/
theorem isOpen_minimalInfinitesimalCentralizer :
    IsOpen[homTopology π G] (minimalInfinitesimalCentralizer 𝓘(𝕜, E) G π) := by
  rw [minimalInfinitesimalCentralizer_eq]
  exact isOpen_centralizerLocus e B hB hsym hnd (invariants_chartAdRep_le_center _)

include e hB hsym hnd in
/-- A point with minimal infinitesimal centraliser is a smooth point. -/
theorem isSmoothPoint_of_mem_minimal {φ : π →* G}
    (hφ : φ ∈ minimalInfinitesimalCentralizer 𝓘(𝕜, E) G π) : IsSmoothPoint 𝓘(𝕜, E) φ := by
  rw [minimalInfinitesimalCentralizer_eq] at hφ
  exact isSmoothPoint_of_mem_centralizerLocus e B hB hsym hnd (invariants_chartAdRep_le_center _) hφ

include e hB hsym hnd in
/-- At a point with central infinitesimal centraliser every cocycle is the variation of any
parametrisation along some vector. -/
theorem IsLocalParametrization.exists_paramVariation_eq_of_fixed {Z : Submodule 𝕜 E}
    (hZ : Z ≤ centerSubmodule 𝓘(𝕜, E) G) {ψ : V → (π →* G)}
    (hψ : IsLocalParametrization 𝓘(𝕜, E) ψ) (x : V)
    (hx : ψ x ∈ centralizerLocus G π Z) {u : π → E}
    (hu : ∀ a b, u (a * b) = u a + chartAd 𝓘(𝕜, E) (ψ x a) (u b)) :
    ∃ v, ∀ γ, paramVariation (E := E) ψ x v γ = u γ := by
  obtain ⟨m, V', ρ, y, -, hy, -, hρ, htan⟩ :=
    exists_localParametrization_of_fixed e B hB hsym hnd hZ (ψ x) hx
  obtain ⟨w, hw⟩ := htan u hu
  obtain ⟨τ, hτ, hτy, hev⟩ := hψ.exists_contDiffAt_factor e (fun γ => hρ γ y y.2) x hy
  refine ⟨fderiv 𝕜 τ y w, fun γ => ?_⟩
  rw [← hw γ, rightLogDeriv_congr 𝓘(𝕜, E) (x := fun z => ρ z γ)
      (y := fun z => extendParam ψ (τ z) γ) (hev.mono fun z hz => by simp [hz.2]),
    rightLogDeriv_comp 𝓘(𝕜, E) (y := fun z => extendParam ψ z γ)
      (hτy.symm ▸ hψ.contMDiffAt_extendParam γ x) (hτ.differentiableAt (by simp)), hτy]
  rfl

include e hB hsym hnd in
/-- At a point with minimal infinitesimal centraliser every cocycle is the variation of any
parametrisation along some vector. -/
theorem IsLocalParametrization.exists_paramVariation_eq {ψ : V → (π →* G)}
    (hψ : IsLocalParametrization 𝓘(𝕜, E) ψ) (x : V)
    (hx : ψ x ∈ minimalInfinitesimalCentralizer 𝓘(𝕜, E) G π) {u : π → E}
    (hu : ∀ a b, u (a * b) = u a + chartAd 𝓘(𝕜, E) (ψ x a) (u b)) :
    ∃ v, ∀ γ, paramVariation (E := E) ψ x v γ = u γ := by
  rw [minimalInfinitesimalCentralizer_eq] at hx
  exact hψ.exists_paramVariation_eq_of_fixed e B hB hsym hnd (invariants_chartAdRep_le_center _) x
      hx hu

include e hB hsym hnd in
/-- Every cocycle at a point with central infinitesimal centraliser is the velocity at `0` of a
curve in a given open set, smooth near `0`. -/
theorem exists_curveAt_velocity_eq_of_fixed {Z : Submodule 𝕜 E}
    (hZ : Z ≤ centerSubmodule 𝓘(𝕜, E) G) {U : Set (π →* G)} (hU : IsOpen[homTopology π G] U)
    (φ : U) (hφ : φ.1 ∈ centralizerLocus G π Z) {u : π → E}
    (hu : ∀ a b, u (a * b) = u a + chartAd 𝓘(𝕜, E) (φ.1 a) (u b)) :
    ∃ c : 𝕜 → U, (∀ γ, ContMDiffAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, E) ∞ (fun t => (c t).1 γ) 0) ∧ c 0 = φ ∧
      ∀ γ, rightLogDeriv 𝓘(𝕜, E) (fun t => (c t).1 γ) 0 1 = u γ := by
  obtain ⟨n, V, ρ, x, hp, hx, -, hρ, htan⟩ :=
    exists_localParametrization_of_fixed e B hB hsym hnd hZ φ.1 hφ
  obtain ⟨v, hv⟩ := htan u hu
  let _ := homTopology π G
  have hO : IsOpen {y : V | ρ y ∈ U} := hU.preimage hp.isEmbedding.continuous
  have hO' := V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hO
  let τ : 𝕜 → EuclideanSpace 𝕜 (Fin n) := fun t => x + t • v
  have hτ0 : τ 0 = x := by simp [τ]
  have hτd : ContDiff 𝕜 ∞ τ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hev : ∀ᶠ t in 𝓝 (0 : 𝕜), τ t ∈ V ∧ ρ (τ t) ∈ U := by
    filter_upwards [hτd.continuous.continuousAt.preimage_mem_nhds (hO'.mem_nhds
      ⟨x, show ρ x ∈ U from hx.symm ▸ φ.2, hτ0.symm⟩)] with t ht
    obtain ⟨y, hy, hy'⟩ := ht
    rw [← hy']
    exact ⟨y.2, hy⟩
  classical
  let c : 𝕜 → U := fun t => if h : ρ (τ t) ∈ U then ⟨ρ (τ t), h⟩ else φ
  have hc : ∀ᶠ t in 𝓝 (0 : 𝕜), (c t).1 = ρ (τ t) := hev.mono fun t ht => by simp [c, dif_pos ht.2]
  have hρτ := fun γ => hρ γ (τ 0) hev.self_of_nhds.1
  refine ⟨c, fun γ => ?_, Subtype.ext ?_, fun γ => ?_⟩
  · exact ((hρτ γ).comp 0 hτd.contMDiff.contMDiffAt).congr_of_eventuallyEq
      (hc.mono fun t ht => congrArg (fun ψ : π →* G => ψ γ) ht)
  · rw [hc.self_of_nhds, hτ0, hx]
  · rw [rightLogDeriv_congr 𝓘(𝕜, E) (y := fun t => ρ (τ t) γ)
        (hc.mono fun t ht => congrArg (fun ψ : π →* G => ψ γ) ht),
      rightLogDeriv_comp 𝓘(𝕜, E) (y := fun z => ρ z γ) (hρτ γ)
        (hτd.differentiable (by simp) 0), hτ0, ContinuousLinearMap.comp_apply]
    have hd : HasDerivAt τ v 0 := by
      simpa [τ] using
        ((hasDerivAt_id (0 : 𝕜)).smul_const v).const_add (x : EuclideanSpace 𝕜 (Fin n))
    rw [show fderiv 𝕜 τ 0 1 = v from hd.hasFDerivAt.fderiv.symm ▸ one_smul 𝕜 v]
    exact hv γ

include e hB hsym hnd in
/-- Every cocycle is the velocity at `0` of a curve in a given open set, smooth near `0`. -/
theorem exists_curveAt_velocity_eq {U : Set (π →* G)} (hU : IsOpen[homTopology π G] U)
    (φ : U) (hφ : φ.1 ∈ minimalInfinitesimalCentralizer 𝓘(𝕜, E) G π) {u : π → E}
    (hu : ∀ a b, u (a * b) = u a + chartAd 𝓘(𝕜, E) (φ.1 a) (u b)) :
    ∃ c : 𝕜 → U, (∀ γ, ContMDiffAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, E) ∞ (fun t => (c t).1 γ) 0) ∧ c 0 = φ ∧
      ∀ γ, rightLogDeriv 𝓘(𝕜, E) (fun t => (c t).1 γ) 0 1 = u γ := by
  rw [minimalInfinitesimalCentralizer_eq] at hφ
  exact exists_curveAt_velocity_eq_of_fixed e B hB hsym hnd (invariants_chartAdRep_le_center _) hU φ
      hφ hu

end Goldman

/-! ### Curves of representations in a real Lie group -/

namespace Goldman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type*} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g) (B : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b)
  (hsym : ∀ a b : E, B a b = B b a) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0)

include e hB hsym hnd in
/-- Every cocycle at a point with central infinitesimal centraliser is the velocity of a smooth
curve in a given open set. -/
theorem exists_smoothCurve_velocity_eq_of_fixed {Z : Submodule ℝ E}
    (hZ : Z ≤ centerSubmodule 𝓘(ℝ, E) G) {U : Set (π →* G)} (hU : IsOpen[homTopology π G] U)
    (φ : U) (hφ : φ.1 ∈ centralizerLocus G π Z) {u : π → E}
    (hu : ∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (φ.1 a) (u b)) :
    ∃ c : ℝ → U, IsSmoothCurve 𝓘(ℝ, E) (fun t => (c t).1) ∧ c 0 = φ ∧
      ∀ γ, rightLogDeriv 𝓘(ℝ, E) (fun t => (c t).1 γ) 0 1 = u γ := by
  obtain ⟨n, V, ρ, x, hp, hx, -, hρ, htan⟩ :=
    exists_localParametrization_of_fixed e B hB hsym hnd hZ φ.1 hφ
  obtain ⟨v, hv⟩ := htan u hu
  let _ := homTopology π G
  have hO : IsOpen {y : V | ρ y ∈ U} := hU.preimage hp.isEmbedding.continuous
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hO) x
    ⟨x, show ρ x ∈ U from hx.symm ▸ φ.2, rfl⟩
  set r : ℝ := ε / (2 * (‖v‖ + 1)) with hr
  have hr0 : 0 < r := by positivity
  let τ : ℝ → EuclideanSpace ℝ (Fin n) := fun t => x + (r * Real.sin (t / r)) • v
  have hτball : ∀ t, τ t ∈ Metric.ball (x : EuclideanSpace ℝ (Fin n)) ε := fun t => by
    rw [mem_ball_iff_norm]
    simp only [τ, add_sub_cancel_left, norm_smul, norm_mul, Real.norm_eq_abs, abs_of_pos hr0]
    calc r * |Real.sin (t / r)| * ‖v‖ ≤ r * 1 * (‖v‖ + 1) := by
          gcongr
          · exact Real.abs_sin_le_one _
          · linarith
      _ = ε / 2 := by rw [hr]; field_simp
      _ < ε := by linarith
  have hτmem : ∀ t, τ t ∈ V ∧ ρ (τ t) ∈ U := fun t => by
    obtain ⟨y, hy, hy'⟩ := hball (hτball t)
    rw [← hy']
    exact ⟨y.2, hy⟩
  have hτd : ∀ t, ContDiffAt ℝ ∞ τ t := fun t => by
    have : ContDiff ℝ ∞ τ := contDiff_const.add
      ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const r))).smul contDiff_const)
    exact this.contDiffAt
  refine ⟨fun t => ⟨ρ (τ t), (hτmem t).2⟩,
    IsSmoothCurve.of_contMDiff fun γ t => ?_, Subtype.ext ?_, fun γ => ?_⟩
  · exact (hρ γ (τ t) (hτmem t).1).comp t (hτd t).contMDiffAt
  · simp [τ, hx]
  · have hτ0 : τ 0 = x := by simp [τ]
    show rightLogDeriv 𝓘(ℝ, E) (fun t => ρ (τ t) γ) 0 1 = u γ
    rw [rightLogDeriv_comp 𝓘(ℝ, E) (y := fun z => ρ z γ) (hρ γ (τ 0) (hτmem 0).1)
      ((hτd 0).differentiableAt (by simp)), hτ0, ContinuousLinearMap.comp_apply]
    have hd : HasDerivAt τ v 0 := by
      have h1 : HasDerivAt (fun t : ℝ => r * Real.sin (t / r)) 1 0 := by
        have h := (((hasDerivAt_id (0 : ℝ)).div_const r).sin).const_mul r
        simpa [hr0.ne'] using h
      have h2 := (h1.smul_const v).const_add (x : EuclideanSpace ℝ (Fin n))
      rwa [one_smul] at h2
    rw [show fderiv ℝ τ 0 1 = v from hd.hasFDerivAt.fderiv.symm ▸ one_smul ℝ v]
    exact hv γ

include e hB hsym hnd in
/-- Every cocycle is the velocity of a smooth curve in a given open set. -/
theorem exists_smoothCurve_velocity_eq {U : Set (π →* G)} (hU : IsOpen[homTopology π G] U)
    (φ : U) (hφ : φ.1 ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π) {u : π → E}
    (hu : ∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (φ.1 a) (u b)) :
    ∃ c : ℝ → U, IsSmoothCurve 𝓘(ℝ, E) (fun t => (c t).1) ∧ c 0 = φ ∧
      ∀ γ, rightLogDeriv 𝓘(ℝ, E) (fun t => (c t).1 γ) 0 1 = u γ := by
  rw [minimalInfinitesimalCentralizer_eq] at hφ
  exact exists_smoothCurve_velocity_eq_of_fixed e B hB hsym hnd (invariants_chartAdRep_le_center _)
      hU φ hφ hu

end Goldman
