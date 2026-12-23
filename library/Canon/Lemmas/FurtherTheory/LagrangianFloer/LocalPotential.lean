/-
Two Lagrangian germs as the zero section and the graph of a differential.
-/
import Canon.FurtherTheory.LagrangianFloer.LagrangianChart
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Charts.GeneratingFunction
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Charts.LocalCoordinates
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Family.PolarisedFrame
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.DarbouxFamily
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.TransversalPolarisation

/-!
# Two Lagrangian germs in symplectic coordinates

Near a common point of two Lagrangians in a complex symplectic vector space with variable form there
are symplectic coordinates in which the first is the zero section of `T*ℂⁿ` and the second the graph
of the differential of a holomorphic function.

## Main definitions

* `FurtherTheory.LagrangianFloer.IsLagrangianGerm`: parametrised Lagrangian germs.

## Main results

* `FurtherTheory.LagrangianFloer.exists_localPotential`: the coordinates and the function.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology Function Matrix
open FarTopology.SkeinFloer hiding Coord
open scoped ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The bilinear map of a two-form, linear in the form. -/
def twoFormPairing : (V [⋀^Fin 2]→L[ℂ] ℂ) →L[ℂ] V →L[ℂ] V →L[ℂ] ℂ :=
  ((ContinuousLinearMap.compL ℂ V (ContinuousMultilinearMap ℂ (fun _ : Fin 1 => V) ℂ) (V →L[ℂ] ℂ))
      (continuousMultilinearCurryFin1 ℂ V ℂ).toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin 2 => V) ℂ
      ).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℂ))

theorem twoFormPairing_apply (α : V [⋀^Fin 2]→L[ℂ] ℂ) (u v : V) :
    twoFormPairing α u v = α ![u, v] := by
  simp only [twoFormPairing, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    continuousMultilinearCurryFin1_apply, continuousMultilinearCurryLeftEquiv_apply]
  exact congrArg α (funext fun i => by fin_cases i <;> rfl)

theorem twoFormPairing_skew (α : V [⋀^Fin 2]→L[ℂ] ℂ) (u v : V) :
    twoFormPairing α u v = -twoFormPairing α v u := by
  rw [twoFormPairing_apply, twoFormPairing_apply]
  refine Eq.trans ?_ (α.toAlternatingMap.map_swap ![v, u] (i := 0) (j := 1) (by simp))
  exact congrArg α (funext fun i => by fin_cases i <;> rfl)

/-- **A polarisation transversal to a second Lagrangian subspace**, as a symplectic frame. -/
theorem exists_transversalFrame {B : (Coord n × Coord n) →L[ℂ] (Coord n × Coord n) →L[ℂ] ℂ}
    (hB : B.IsInvertible) (hskew : ∀ u v, B u v = -B v u)
    {D₀ D₁ : Coord n →L[ℂ] Coord n × Coord n} (h₀ : Injective D₀) (h₁ : Injective D₁)
    (hD₀ : ∀ a b, B (D₀ a) (D₀ b) = 0) (hD₁ : ∀ a b, B (D₁ a) (D₁ b) = 0) :
    ∃ N : Coord n →L[ℂ] Coord n × Coord n,
      (∀ u v, B (D₀ u.1 + N u.2) (D₀ v.1 + N v.2) = stdForm n u v) ∧
        ∀ a b, N a = D₁ b → b = 0 := by
  have := FiniteDimensional.complete ℂ (Coord n × Coord n)
  obtain ⟨W, hW⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional h₀
  have hW' : ∀ a, W (D₀ a) = a := hW
  have hS₀ : ∀ a b : Coord n, (0 : Coord n →L[ℂ] Coord n) a ⬝ᵥ b =
      a ⬝ᵥ (0 : Coord n →L[ℂ] Coord n) b := fun a b => by simp
  set N₀ := polarisationFrame B D₀ W 0
  let T : (Coord n × Coord n) →ₗ[ℂ] Coord n × Coord n :=
    D₀.toLinearMap.coprod N₀.toLinearMap
  have hT : Injective T := injective_polarisedFrame hB hskew hD₀ hW' hS₀
  let e := LinearEquiv.ofInjectiveEndo T hT
  have he : ∀ v, D₀ (e.symm v).1 + N₀ (e.symm v).2 = v := e.apply_symm_apply
  let Q : Coord n →ₗ[ℂ] Coord n :=
    LinearMap.fst ℂ (Coord n) (Coord n) ∘ₗ e.symm.toLinearMap ∘ₗ D₁.toLinearMap
  let P : Coord n →ₗ[ℂ] Coord n :=
    LinearMap.snd ℂ (Coord n) (Coord n) ∘ₗ e.symm.toLinearMap ∘ₗ D₁.toLinearMap
  have hQP : ∀ b, D₀ (Q b) + N₀ (P b) = D₁ b := fun b => he (D₁ b)
  have hsymm : ∀ a b, P a ⬝ᵥ Q b = P b ⬝ᵥ Q a := fun a b => by
    have h := form_polarisedFrame hB hskew hD₀ hW' hS₀ (Q a, P a) (Q b, P b)
    rw [hQP, hQP, hD₁, stdForm_apply] at h
    exact (sub_eq_zero.1 h.symm)
  obtain ⟨S, hS, hdet⟩ := exists_isSymm_det_add_mul_ne_zero (Q := LinearMap.toMatrix' Q)
    (P := LinearMap.toMatrix' P) (by
      ext i j
      have h := hsymm (Pi.single j 1) (Pi.single i 1)
      simpa only [Matrix.transpose_apply, Matrix.mul_apply, LinearMap.toMatrix'_apply,
        dotProduct] using h) (fun v h1 h2 => by
      rw [LinearMap.toMatrix'_mulVec] at h1 h2
      refine h₁ ?_
      rw [← hQP, h1, h2, map_zero, map_zero, map_zero, add_zero])
  let S' : Coord n →L[ℂ] Coord n := LinearMap.toContinuousLinearMap (Matrix.toLin' S)
  have hS' : ∀ a b, (-S') a ⬝ᵥ b = a ⬝ᵥ (-S') b := fun a b => by
    show -(S *ᵥ a) ⬝ᵥ b = a ⬝ᵥ -(S *ᵥ b)
    rw [neg_dotProduct, dotProduct_neg, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS.eq]
  refine ⟨polarisationFrame B D₀ W (-S'), form_polarisedFrame hB hskew hD₀ hW' hS', fun a b h => ?_⟩
  have h2 : polarisationFrame B D₀ W (-S') a = D₀ (-(S' a)) + N₀ a := by
    simp [N₀, polarisationFrame]
    abel
  rw [h2, ← hQP] at h
  have h3 : ((-(S' a), a) : Coord n × Coord n) = (Q b, P b) := hT h
  have h4 : a = P b := congrArg Prod.snd h3
  have h5 : -(S' a) = Q b := congrArg Prod.fst h3
  by_contra hb
  refine hdet (Matrix.exists_mulVec_eq_zero_iff.1 ⟨b, hb, ?_⟩)
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec,
    LinearMap.toMatrix'_mulVec, ← h4, ← h5]
  exact neg_add_cancel _

theorem hasFDerivAt_twoFormPairing {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {θ : W → V [⋀^Fin 2]→L[ℂ] ℂ} {y : W} (hθ : DifferentiableAt ℂ θ y) :
    HasFDerivAt (fun z => twoFormPairing (θ z)) (twoFormPairing.comp (fderiv ℂ θ y)) y :=
  HasFDerivAt.comp (g := fun α : V [⋀^Fin 2]→L[ℂ] ℂ => twoFormPairing α) y
    (ContinuousLinearMap.hasFDerivAt (𝕜 := ℂ) _) hθ.hasFDerivAt

/-- The derivatives of the coefficients of a closed two-form have cyclic sum zero. -/
theorem fderiv_twoFormPairing_cyclic {θ : V → V [⋀^Fin 2]→L[ℂ] ℂ} {y : V}
    (hθ : DifferentiableAt ℂ θ y) (h : extDeriv θ y = 0) (u v w : V) :
    fderiv ℂ (fun z => twoFormPairing (θ z)) y u v w +
      fderiv ℂ (fun z => twoFormPairing (θ z)) y v w u +
        fderiv ℂ (fun z => twoFormPairing (θ z)) y w u v = 0 := by
  have h2 := congrArg (fun α : V [⋀^Fin 3]→L[ℂ] ℂ => α ![u, v, w]) h
  rw [(hasFDerivAt_twoFormPairing hθ).fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  rw [twoFormPairing_skew _ w u]
  simp only [twoFormPairing_apply]
  rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three,
    show Fin.removeNth 0 ![u, v, w] = ![v, w] from funext fun i => by fin_cases i <;> rfl,
    show Fin.removeNth 1 ![u, v, w] = ![u, w] from funext fun i => by fin_cases i <;> rfl,
    show Fin.removeNth 2 ![u, v, w] = ![u, v] from funext fun i => by fin_cases i <;> rfl] at h2
  simpa using h2

/-- The map `σ` **parametrises the set `A` near `x`** by an open set of `ℂⁿ`, and the form `η`
vanishes on it. -/
structure IsLagrangianGerm (η : V → V [⋀^Fin 2]→L[ℂ] ℂ) (A : Set V) (x : V)
    (σ : Coord n → V) : Prop where
  /-- The parametrisation is holomorphic. -/
  analyticAt : AnalyticAt ℂ σ 0
  /-- It starts at `x`. -/
  apply_zero : σ 0 = x
  /-- It is immersive. -/
  injective : Injective (fderiv ℂ σ 0)
  /-- It lies in the set. -/
  mem : ∀ᶠ b in 𝓝 0, σ b ∈ A
  /-- It covers the set near `x`. -/
  nhds_le : 𝓝[A] x ≤ map σ (𝓝 0)
  /-- The form vanishes on it. -/
  isotropic : ∀ᶠ b in 𝓝 0, ∀ v w, η (σ b) ![fderiv ℂ σ b v, fderiv ℂ σ b w] = 0

theorem stdForm_eq_canonicalForm (u v : Coord n × Coord n) : stdForm n u v = canonicalForm u v := by
  rw [stdForm_apply, canonicalForm, Finset.sum_sub_distrib]
  rfl

theorem eq_zero_of_canonicalForm {u : Coord n × Coord n} (h : ∀ w, canonicalForm u w = 0) :
    u = 0 :=
  (stdForm n).injective (ContinuousLinearMap.ext fun w => by
    rw [stdForm_eq_canonicalForm, h, map_zero]
    rfl)

variable {η : Coord n × Coord n → (Coord n × Coord n) [⋀^Fin 2]→L[ℂ] ℂ} {x₀ : Coord n × Coord n}
  {A : Set (Coord n × Coord n)} {σ : Coord n → Coord n × Coord n}

/-- **Darboux coordinates along a Lagrangian germ** with a given polarisation at the point. -/
theorem exists_darbouxCoordinates (hη : AnalyticAt ℂ η x₀) (hcl : ∀ᶠ z in 𝓝 x₀, extDeriv η z = 0)
    (h : IsLagrangianGerm η A x₀ σ) {N : Coord n →L[ℂ] Coord n × Coord n}
    (hN : ∀ u v : Coord n × Coord n, η x₀ ![fderiv ℂ σ 0 u.1 + N u.2, fderiv ℂ σ 0 v.1 + N v.2] =
      canonicalForm u v) :
    ∃ κ : Coord n × Coord n → Coord n × Coord n, AnalyticAt ℂ κ 0 ∧
      (∀ u, fderiv ℂ κ 0 u = fderiv ℂ σ 0 u.1 + N u.2) ∧
      (∀ᶠ a in 𝓝 0, ∀ u w, η (κ a) ![fderiv ℂ κ a u, fderiv ℂ κ a w] = canonicalForm u w) ∧
      ∀ᶠ q in 𝓝 0, κ (q, 0) = σ q := by
  have := FiniteDimensional.complete ℂ (Coord n × Coord n)
  let κ₀ : Coord n × Coord n → Coord n × Coord n := fun y => σ y.1 + N y.2
  have hκ₀0 : κ₀ 0 = x₀ := by simp [κ₀, h.apply_zero]
  have hσ : AnalyticAt ℂ σ (0 : Coord n × Coord n).1 := h.analyticAt
  have hκ₀ : AnalyticAt ℂ κ₀ 0 :=
    (hσ.comp analyticAt_fst).add ((N.analyticAt _).comp analyticAt_snd)
  have hd₀ : ∀ y : Coord n × Coord n, AnalyticAt ℂ σ y.1 → ∀ u,
      fderiv ℂ κ₀ y u = fderiv ℂ σ y.1 u.1 + N u.2 := fun y hy u => by
    have h := (hy.differentiableAt.hasFDerivAt.comp y hasFDerivAt_fst).add
      (N.hasFDerivAt.comp y hasFDerivAt_snd)
    rw [show fderiv ℂ κ₀ y = _ from h.fderiv]
    rfl
  let θ : Coord n × Coord n → (Coord n × Coord n) [⋀^Fin 2]→L[ℂ] ℂ :=
    fun y => (η (κ₀ y)).compContinuousLinearMap (fderiv ℂ κ₀ y)
  have hθ : ∀ y u w, twoFormPairing (θ y) u w = η (κ₀ y) ![fderiv ℂ κ₀ y u, fderiv ℂ κ₀ y w] :=
    fun y u w => (twoFormPairing_apply _ _ _).trans
      (congrArg (η (κ₀ y)) (funext fun i => by fin_cases i <;> rfl))
  have hev : ∀ᶠ y in 𝓝 (0 : Coord n × Coord n), AnalyticAt ℂ κ₀ y ∧ AnalyticAt ℂ η (κ₀ y) ∧
      extDeriv η (κ₀ y) = 0 ∧ AnalyticAt ℂ σ y.1 ∧
      ∀ v w, η (σ y.1) ![fderiv ℂ σ y.1 v, fderiv ℂ σ y.1 w] = 0 := by
    have hfst : Tendsto (Prod.fst : Coord n × Coord n → Coord n) (𝓝 0) (𝓝 0) :=
      continuous_fst.tendsto' _ _ rfl
    have hκ₀t : Tendsto κ₀ (𝓝 0) (𝓝 x₀) := hκ₀0 ▸ hκ₀.continuousAt.tendsto
    filter_upwards [hκ₀.eventually_analyticAt, hκ₀t.eventually hη.eventually_analyticAt,
      hκ₀t.eventually hcl, hfst.eventually h.analyticAt.eventually_analyticAt,
      hfst.eventually h.isotropic] with y h1 h2 h3 h4 h5 using ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨U₀, hU₀, hU₀o, h0U₀⟩ := eventually_nhds_iff.1 hev
  have hθd : ∀ y ∈ U₀, DifferentiableAt ℂ θ y := fun y hy =>
    ((hU₀ y hy).2.1.differentiableAt.comp y (hU₀ y hy).1.differentiableAt
      ).continuousAlternatingMapCompContinuousLinearMap (hU₀ y hy).1.fderiv.differentiableAt
  have hθcl : ∀ y ∈ U₀, extDeriv θ y = 0 := fun y hy => by
    have h := extDeriv_pullback (r := ω) (hU₀ y hy).2.1.differentiableAt (hU₀ y hy).1.contDiffAt
      (by simp)
    rw [(hU₀ y hy).2.2.1] at h
    exact h
  let a : Coord n × Coord n →L[ℂ] Coord n × Coord n :=
    (ContinuousLinearMap.inr ℂ (Coord n) (Coord n)).comp
      (ContinuousLinearMap.snd ℂ (Coord n) (Coord n))
  have ha : ∀ z : Coord n × Coord n, a z = 0 ↔ z.2 = 0 := fun z => by
    simp [a, Prod.ext_iff]
  have hfd : ∀ y : Coord 0 × Coord n × Coord n, y.2 ∈ U₀ →
      HasFDerivAt (fun y : Coord 0 × Coord n × Coord n => twoFormPairing (θ y.2))
        ((twoFormPairing.comp (fderiv ℂ θ y.2)).comp (ContinuousLinearMap.snd ℂ _ _)) y :=
    fun y hy => by
      have h1 : HasFDerivAt (fun y : Coord 0 × Coord n × Coord n => y.2)
        (ContinuousLinearMap.snd ℂ (Coord 0) (Coord n × Coord n)) y := hasFDerivAt_snd
      exact HasFDerivAt.comp (g := fun z => twoFormPairing (θ z)) y
        (hasFDerivAt_twoFormPairing (hθd y.2 hy)) h1
  have hdata : IsDarbouxData (P := Coord 0) (stdForm n) a {y | y.2 ∈ U₀}
      (fun y => twoFormPairing (θ y.2)) :=
    { isOpen := hU₀o.preimage continuous_snd
      analyticOn := StableMappingClass.Moduli.analyticOnNhd_of_differentiableOn
        (hU₀o.preimage continuous_snd) fun y hy =>
          (hfd y hy).differentiableAt.differentiableWithinAt
      idem := fun z => rfl
      skew_const := stdForm_skew
      ker_const := fun u w hu hw => by
        rw [stdForm_apply, (ha u).1 hu, (ha w).1 hw, zero_dotProduct, zero_dotProduct, sub_zero]
      skew := fun x _ u w => twoFormPairing_skew _ _ _
      closed := fun x hx u v w => by
        have h1 := fderiv_twoFormPairing_cyclic (hθd _ hx) (hθcl _ hx) u v w
        rw [(hasFDerivAt_twoFormPairing (hθd _ hx)).fderiv] at h1
        rw [(hfd x hx).fderiv]
        exact h1
      ker := fun x hx h0 u w hu hw => by
        have h1 : κ₀ x.2 = σ x.2.1 := by simp [κ₀, (ha _).1 h0]
        rw [hθ, hd₀ _ (hU₀ _ hx).2.2.2.1, hd₀ _ (hU₀ _ hx).2.2.2.1, (ha u).1 hu, (ha w).1 hw,
          map_zero, add_zero, add_zero, h1]
        exact (hU₀ _ hx).2.2.2.2 _ _ }
  obtain ⟨S, Φ, hS, -, hΦ, hbase, hpt, -, -⟩ := exists_darboux hdata (D := univ)
    (fun _ _ => h0U₀) fun b _ => by
      refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun w => ?_
      refine (hθ 0 u w).trans ?_
      rw [hκ₀0, hd₀ _ hσ, hd₀ _ hσ]
      exact (hN u w).trans (stdForm_eq_canonicalForm u w).symm
  obtain ⟨h0S, hΦ0, hΦd⟩ := hbase 0 (mem_univ _)
  have hS0 : {y : Coord n × Coord n | ((0 : Coord 0), y) ∈ S} ∈ 𝓝 0 :=
    (hS.preimage (by fun_prop)).mem_nhds h0S
  have hφ : ∀ y : Coord n × Coord n, ((0 : Coord 0), y) ∈ S →
      AnalyticAt ℂ (fun z : Coord n × Coord n => Φ (0, z)) y := fun y hy =>
    (hΦ _ hy).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hφd : ∀ y : Coord n × Coord n, ((0 : Coord 0), y) ∈ S → ∀ u,
      fderiv ℂ (fun z : Coord n × Coord n => Φ (0, z)) y u = fderiv ℂ Φ (0, y) (0, u) :=
    fun y hy u => by
      have h1 := (hΦ _ hy).differentiableAt.hasFDerivAt.comp y (hasFDerivAt_prodMk_right 0 y)
      rw [show fderiv ℂ (fun z : Coord n × Coord n => Φ (0, z)) y = _ from h1.fderiv]
      rfl
  have hκd : ∀ y : Coord n × Coord n, ((0 : Coord 0), y) ∈ S → Φ (0, y) ∈ U₀ → ∀ u,
      fderiv ℂ (fun z : Coord n × Coord n => κ₀ (Φ (0, z))) y u =
        fderiv ℂ κ₀ (Φ (0, y)) (fderiv ℂ Φ (0, y) (0, u)) := fun y hy hy' u => by
    have h1 := HasFDerivAt.comp (g := κ₀) (f := fun z : Coord n × Coord n => Φ (0, z)) y
      (hU₀ _ hy').1.differentiableAt.hasFDerivAt (hφ y hy).differentiableAt.hasFDerivAt
    rw [show fderiv ℂ (fun z : Coord n × Coord n => κ₀ (Φ (0, z))) y = _ from h1.fderiv,
      ContinuousLinearMap.comp_apply, hφd y hy]
  refine ⟨fun z => κ₀ (Φ (0, z)), hκ₀.comp_of_eq (hφ 0 h0S) hΦ0, fun u => ?_, ?_, ?_⟩
  · have h1 := hκd 0 h0S (by rw [hΦ0]; exact h0U₀) u
    rw [hΦ0, hΦd] at h1
    rw [h1, hd₀ _ hσ]
    rfl
  · filter_upwards [hS0] with y hy u w
    obtain ⟨hyU, -, -, hy4, -⟩ := hpt _ hy
    rw [hκd y hy hyU, hκd y hy hyU, ← hθ, ← stdForm_eq_canonicalForm]
    exact hy4 u w
  · have h1 : Tendsto (fun q : Coord n => (q, (0 : Coord n))) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    filter_upwards [h1.eventually hS0] with q hq
    obtain ⟨-, -, hq3, -⟩ := hpt _ hq
    rw [hq3 ((ha _).2 rfl)]
    simp [κ₀]

/-- **A Lagrangian germ transversal to the fibres is the graph of a differential** in symplectic
coordinates. -/
theorem exists_potential {κ : Coord n × Coord n → Coord n × Coord n} (hκ : AnalyticAt ℂ κ 0)
    (hform : ∀ᶠ a in 𝓝 0, ∀ u w, η (κ a) ![fderiv ℂ κ a u, fderiv ℂ κ a w] = canonicalForm u w)
    (h : IsLagrangianGerm η A (κ 0) σ)
    (htr : ∀ a b, fderiv ℂ κ 0 (0, a) = fderiv ℂ σ 0 b → b = 0) :
    ∃ f : Coord n → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = 0 ∧ differential f 0 = 0 ∧
      ∀ᶠ a in 𝓝 0, κ a ∈ A ↔ a.2 = differential f a.1 := by
  have hκ' : AnalyticAt ℂ κ ((0 : Coord 0), (0 : Coord n), (0 : Coord n)).2 := hκ
  have hd : ∀ y : Coord 0 × Coord n × Coord n, AnalyticAt ℂ κ y.2 → ∀ u,
      fderiv ℂ (fun y : Coord 0 × Coord n × Coord n => κ y.2) y u = fderiv ℂ κ y.2 u.2 :=
    fun y hy u => by
      have h1 : HasFDerivAt (fun y : Coord 0 × Coord n × Coord n => y.2)
        (ContinuousLinearMap.snd ℂ (Coord 0) (Coord n × Coord n)) y := hasFDerivAt_snd
      rw [show fderiv ℂ (fun y : Coord 0 × Coord n × Coord n => κ y.2) y = _ from
        (HasFDerivAt.comp (g := κ) y hy.differentiableAt.hasFDerivAt h1).fderiv]
      rfl
  have hinj : ∀ a, fderiv ℂ κ 0 a = 0 → a = 0 := fun a ha =>
    eq_zero_of_canonicalForm fun w => by
      rw [← hform.self_of_nhds a w, ha, ← twoFormPairing_apply, map_zero]
      rfl
  obtain ⟨G, b, hG, hb, hG0, hb0, hmem, hgr⟩ := exists_graph (P := Coord 0) (M := univ) (S := A)
    (x := κ 0) (χ := fun z => κ 0 + z) (analyticAt_const.add analyticAt_id) (add_zero _)
    (by
      rw [show fderiv ℂ (fun z => κ 0 + z) 0 = _ from
        ((hasFDerivAt_id (𝕜 := ℂ) (0 : Coord n × Coord n)).const_add (κ 0)).fderiv]
      exact injective_id)
    (by rw [nhdsWithin_univ, map_add_left_nhds_zero]) (subset_univ _)
    (κ := fun y : Coord 0 × Coord n × Coord n => κ y.2) (t₀ := 0) (q₀ := 0) (p₀ := 0)
    (hκ'.comp analyticAt_snd) rfl (Eventually.of_forall fun _ => mem_univ _)
    (fun a ha => hinj a (by rwa [hd _ hκ'] at ha)) h.analyticAt h.apply_zero h.mem h.nhds_le
    (fun a b hab => htr a b (by rwa [hd _ hκ'] at hab))
  have hgt : Tendsto (fun z : Coord 0 × Coord n => (z.2, G z)) (𝓝 (0, 0)) (𝓝 0) := by
    have h1 := continuousAt_snd.prodMk hG.continuousAt
    rwa [ContinuousAt, hG0] at h1
  have hbt : Tendsto b (𝓝 (0, 0)) (𝓝 0) := by
    have h1 := hb.continuousAt.tendsto
    rwa [hb0] at h1
  have hsymm : ∀ᶠ z in 𝓝 ((0 : Coord 0), (0 : Coord n)), ∀ v w,
      dotPairing n (fderiv ℂ G z (0, v)) w = dotPairing n (fderiv ℂ G z (0, w)) v := by
    filter_upwards [hgr, hgt.eventually hform, hgt.eventually hκ.eventually_analyticAt,
      hbt.eventually h.isotropic] with z h1 h2 h3 h4 v w
    have h5 : ∀ v, fderiv ℂ κ (z.2, G z) (v, fderiv ℂ G z (0, v)) =
        fderiv ℂ σ (b z) (fderiv ℂ b z (0, v)) := fun v => by
      rw [h1.2 v, hd _ h3]
    have h6 := h2 (v, fderiv ℂ G z (0, v)) (w, fderiv ℂ G z (0, w))
    rw [h5, h5, h1.1, h4, canonicalForm, Finset.sum_sub_distrib] at h6
    rw [dotPairing_apply, dotPairing_apply]
    exact sub_eq_zero.1 h6.symm
  obtain ⟨g, hg, hgd⟩ := exists_radial_primitive hG hsymm
  have hline : Tendsto (fun q : Coord n => ((0 : Coord 0), q)) (𝓝 0) (𝓝 (0, 0)) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have hdf : ∀ᶠ q in 𝓝 (0 : Coord n), differential (fun q => g (0, q) - g (0, 0)) q = G (0, q) := by
    filter_upwards [hline.eventually hgd] with q hq
    funext i
    have h1 := (hq.1.differentiableAt.hasFDerivAt.comp q (hasFDerivAt_prodMk_right 0 q)).sub_const
      (g (0, 0))
    rw [differential, show fderiv ℂ (fun q => g (0, q) - g (0, 0)) q = _ from h1.fderiv, hq.2,
      dotPairing_single]
  refine ⟨fun q => g (0, q) - g (0, 0),
    (hg.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).sub analyticAt_const, sub_self _,
    hdf.self_of_nhds.trans hG0, ?_⟩
  have h1 : Tendsto (fun a : Coord n × Coord n => ((0 : Coord 0), a.1, a.2)) (𝓝 0)
      (𝓝 (0, 0, 0)) := Continuous.tendsto' (by fun_prop) _ _ rfl
  filter_upwards [h1.eventually hmem,
    (continuous_fst.tendsto' (0 : Coord n × Coord n) 0 rfl).eventually hdf] with a ha ha'
  rw [ha']
  exact ha

/-- **Two Lagrangian germs in symplectic coordinates**: the first is the zero section, the second
the graph of the differential of a function. -/
theorem exists_localPotential (hη : AnalyticAt ℂ η x₀) (hcl : ∀ᶠ z in 𝓝 x₀, extDeriv η z = 0)
    (hnd : ∀ v, (∀ w, η x₀ ![v, w] = 0) → v = 0) {A₀ A₁ : Set (Coord n × Coord n)}
    {σ₀ σ₁ : Coord n → Coord n × Coord n} (h₀ : IsLagrangianGerm η A₀ x₀ σ₀)
    (h₁ : IsLagrangianGerm η A₁ x₀ σ₁) :
    ∃ (κ : Coord n × Coord n → Coord n × Coord n) (f : Coord n → ℂ), AnalyticAt ℂ κ 0 ∧
      κ 0 = x₀ ∧ AnalyticAt ℂ f 0 ∧ f 0 = 0 ∧ differential f 0 = 0 ∧
      (∀ᶠ a in 𝓝 0, ∀ u w, η (κ a) ![fderiv ℂ κ a u, fderiv ℂ κ a w] = canonicalForm u w) ∧
      (∀ᶠ a in 𝓝 0, κ a ∈ A₀ ↔ a.2 = 0) ∧
      ∀ᶠ a in 𝓝 0, κ a ∈ A₁ ↔ a.2 = differential f a.1 := by
  set B := twoFormPairing (η x₀) with hBdef
  have hB : B.IsInvertible := by
    have hinj : Injective B := (injective_iff_map_eq_zero _).2 fun v hv => hnd v fun w => by
      rw [← twoFormPairing_apply]
      exact congrArg (fun φ : Coord n × Coord n →L[ℂ] ℂ => φ w) hv
    have hfin : Module.finrank ℂ (Coord n × Coord n) =
        Module.finrank ℂ (Coord n × Coord n →L[ℂ] ℂ) := by
      rw [← LinearEquiv.finrank_eq (LinearMap.toContinuousLinearMap
        (𝕜 := ℂ) (E := Coord n × Coord n) (F' := ℂ))]
      exact Subspace.dual_finrank_eq.symm
    exact ⟨(LinearEquiv.ofBijective B.toLinearMap ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj⟩
        ).toContinuousLinearEquiv, rfl⟩
  have hiso : ∀ {A : Set (Coord n × Coord n)} {σ : Coord n → Coord n × Coord n},
      IsLagrangianGerm η A x₀ σ → ∀ a b, B (fderiv ℂ σ 0 a) (fderiv ℂ σ 0 b) = 0 :=
    fun h a b => by
      have h1 := h.isotropic.self_of_nhds a b
      rwa [h.apply_zero, ← twoFormPairing_apply] at h1
  obtain ⟨N, hN, htr⟩ := exists_transversalFrame hB (twoFormPairing_skew _) h₀.injective
    h₁.injective (hiso h₀) (hiso h₁)
  obtain ⟨κ, hκ, hκd, hform, hzero⟩ := exists_darbouxCoordinates hη hcl h₀ (N := N) fun u v => by
    rw [← twoFormPairing_apply, ← stdForm_eq_canonicalForm]
    exact hN u v
  obtain rfl : κ 0 = x₀ := hzero.self_of_nhds.trans h₀.apply_zero
  have hκd' : ∀ a, fderiv ℂ κ 0 (0, a) = N a := fun a => by rw [hκd, map_zero, zero_add]
  obtain ⟨f, hf, hf0, hdf0, hmem₁⟩ := exists_potential hκ hform h₁ fun a b hab =>
    htr a b (by rwa [hκd'] at hab)
  obtain ⟨f₀, -, -, -, hmem₀⟩ := exists_potential hκ hform h₀ fun a b hab => by
    have h1 : ((-b, a) : Coord n × Coord n) = 0 := (stdForm n).injective
      (ContinuousLinearMap.ext fun w => by
        rw [← hN, map_neg, ← hκd', hab, neg_add_cancel, map_zero, map_zero]
        rfl)
    exact neg_eq_zero.1 (congrArg Prod.fst h1)
  refine ⟨κ, f, hκ, rfl, hf, hf0, hdf0, hform, ?_, hmem₁⟩
  have h1 : Tendsto (fun q : Coord n => (q, (0 : Coord n))) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have h2 : ∀ᶠ q in 𝓝 (0 : Coord n), differential f₀ q = 0 := by
    filter_upwards [h1.eventually hmem₀, hzero, h₀.mem] with q hq hq' hq''
    exact (hq.1 (hq' ▸ hq'')).symm
  filter_upwards [hmem₀, (continuous_fst.tendsto' (0 : Coord n × Coord n) 0 rfl).eventually h2]
    with a ha ha'
  rw [ha, ha']

end FurtherTheory.LagrangianFloer

end
