/-
Symplectic maps which keep the zero section, and the functions whose graphs they exchange.
-/
import Canon.FurtherTheory.LagrangianFloer.LagrangianChart
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Charts.GeneratingFunction
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.PoincarePrimitive
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LocalPotential
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Symplectic maps which keep the zero section

Families of symplectic maps of `T*ℂⁿ` which keep the zero section take the graph of the
differential of a function to graphs of the differentials of a family of functions.  The linear ones
among these maps are joined to the identity.
-/

noncomputable section

namespace FurtherNotions.ChartChains

/-!
### The action function of a family of symplectic maps

A holomorphic family of closed one-forms has a holomorphic family of primitives near each point. A
family `Φ` of symplectic maps of `T*ℂⁿ` changes the one-form `p dq` by a closed one-form. If the
maps keep the zero section, this form has a primitive which vanishes on the zero section.

#### Main results

* `FurtherNotions.ChartChains.exists_primitive`: closed one-forms with parameters.
* `FurtherNotions.ChartChains.exists_action`: the primitive of `Φ^*(p dq) - p dq`.
-/

section Action

open Set Filter Topology Metric MeasureTheory
open FarTopology.SkeinFloer (dotPairing dotPairing_apply analyticOnNhd_intervalIntegral
  hasFDerivAt_intervalIntegral)
open FurtherTheory.LagrangianFloer

/-- **Closed one-forms with parameters** have primitives near each point. -/
theorem exists_primitive {P E : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {β : P × E → E →L[ℂ] ℂ} {z₀ : P × E} (hβ : AnalyticAt ℂ β z₀)
    (hsymm : ∀ᶠ z in 𝓝 z₀, ∀ u v, fderiv ℂ β z (0, u) v = fderiv ℂ β z (0, v) u) :
    ∃ g : P × E → ℂ, AnalyticAt ℂ g z₀ ∧ ∀ᶠ z in 𝓝 z₀, ∀ u, fderiv ℂ g z (0, u) = β z u := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hβ.eventually_analyticAt.and hsymm)
  rw [← ball_prod_same] at hball
  set U := ball z₀.1 r ×ˢ ball z₀.2 r with hUdef
  have hU : IsOpen U := isOpen_ball.prod isOpen_ball
  have hz₀ : z₀ ∈ U := ⟨mem_ball_self hr, mem_ball_self hr⟩
  let γ : (P × E) × ℂ → P × E := fun w => (w.1.1, z₀.2 + w.2 • (w.1.2 - z₀.2))
  let ψ : (P × E) × ℂ → ℂ := fun w => β (γ w) (w.1.2 - z₀.2)
  have hseg : ∀ z ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, γ (z, (s : ℂ)) ∈ U := fun z hz s hs => by
    refine ⟨hz.1, ?_⟩
    have h2 := hz.2
    rw [mem_ball, dist_eq_norm] at h2 ⊢
    simp only [γ, add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    calc s * ‖z.2 - z₀.2‖ ≤ 1 * ‖z.2 - z₀.2‖ := by gcongr; exact hs.2
      _ < r := by rwa [one_mul]
  have hd : ∀ w : (P × E) × ℂ, AnalyticAt ℂ (fun w : (P × E) × ℂ => w.1.2 - z₀.2) w := fun w =>
    (analyticAt_snd.comp analyticAt_fst).sub analyticAt_const
  have hγ : ∀ w, AnalyticAt ℂ γ w := fun w =>
    (analyticAt_fst.comp analyticAt_fst).prod (analyticAt_const.add (analyticAt_snd.smul (hd w)))
  have hψ : ∀ z ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ ψ (z, (s : ℂ)) := fun z hz s hs =>
    ((ContinuousLinearMap.id ℂ (E →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂
      ((hball _ (hseg z hz s hs)).1.comp_of_eq (hγ _) rfl) (hd _)
  refine ⟨fun z => ∫ s in (0 : ℝ)..1, ψ (z, (s : ℂ)), analyticOnNhd_intervalIntegral hU hψ _ hz₀,
    eventually_of_mem (hU.mem_nhds hz₀) fun z hz u => ?_⟩
  rw [(hasFDerivAt_intervalIntegral hU hψ hz).fderiv]
  have hF : ContinuousOn (fun s : ℝ =>
      (fderiv ℂ ψ (z, (s : ℂ))).comp (ContinuousLinearMap.inl ℂ (P × E) ℂ)) (Icc 0 1) :=
    continuousOn_of_forall_continuousAt fun s hs =>
      ((hψ z hz s hs).fderiv.continuousAt.comp_of_eq (f := fun s : ℝ => (z, (s : ℂ)))
        (by fun_prop) rfl).clm_comp continuousAt_const
  rw [ContinuousLinearMap.intervalIntegral_apply (hF.intervalIntegrable_of_Icc zero_le_one)]
  -- the integrand is a derivative
  have hder : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => (s : ℂ) * β (γ (z, (s : ℂ))) u)
      ((fderiv ℂ ψ (z, (s : ℂ))).comp (ContinuousLinearMap.inl ℂ (P × E) ℂ) (0, u)) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hb := (hball _ (hseg z hz s hs)).1.differentiableAt.hasFDerivAt
    have h1 : HasFDerivAt (fun y : P × E => γ (y, (s : ℂ)))
        ((ContinuousLinearMap.fst ℂ P E).prod ((s : ℂ) • ContinuousLinearMap.snd ℂ P E)) z :=
      hasFDerivAt_fst.prodMk (((hasFDerivAt_snd.sub_const z₀.2).const_smul (s : ℂ)).const_add z₀.2)
    have h2 : HasFDerivAt (fun y : P × E => ψ (y, (s : ℂ)))
        ((fderiv ℂ ψ (z, (s : ℂ))).comp (ContinuousLinearMap.inl ℂ (P × E) ℂ)) z :=
      HasFDerivAt.comp (g := ψ) z (hψ z hz s hs).differentiableAt.hasFDerivAt
        (hasFDerivAt_prodMk_left (𝕜 := ℂ) z (s : ℂ))
    have h3 := h2.unique ((hb.comp z h1).clm_apply (hasFDerivAt_snd.sub_const z₀.2))
    have h4 : HasDerivAt (fun s : ℂ => γ (z, s)) (0, z.2 - z₀.2) (s : ℂ) := by
      simpa using (hasDerivAt_const (s : ℂ) z.1).prodMk
        (((hasDerivAt_id (s : ℂ)).smul_const (z.2 - z₀.2)).const_add z₀.2)
    have h4' : HasDerivAt (fun s : ℂ => β (γ (z, s)))
        (fderiv ℂ β (γ (z, (s : ℂ))) (0, z.2 - z₀.2)) (s : ℂ) :=
      HasFDerivAt.comp_hasDerivAt (f := fun s : ℂ => γ (z, s)) (s : ℂ) hb h4
    have h5 := ((hasDerivAt_id (s : ℂ)).mul
      (h4'.clm_apply (hasDerivAt_const (s : ℂ) u))).comp_ofReal
    refine h5.congr_deriv ?_
    have h6 := (hball _ (hseg z hz s hs)).2 (z.2 - z₀.2) u
    have h7 : fderiv ℂ β (γ (z, (s : ℂ))) (0, (s : ℂ) • u) =
        (s : ℂ) • fderiv ℂ β (γ (z, (s : ℂ))) (0, u) := by
      rw [← map_smul, Prod.smul_mk, smul_zero]
    have h8 : ((fderiv ℂ ψ (z, (s : ℂ))).comp (ContinuousLinearMap.inl ℂ (P × E) ℂ)) (0, u) =
        β (γ (z, (s : ℂ))) u + fderiv ℂ β (γ (z, (s : ℂ))) (0, (s : ℂ) • u) (z.2 - z₀.2) := by
      rw [h3]
      rfl
    rw [h8, h7]
    simp [h6]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((hF.clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one)]
  simp [γ]

variable {d n : ℕ}

/-- The canonical symplectic form of `T*ℂⁿ` in terms of the pairing of covectors with vectors. -/
theorem canonicalForm_eq_dotPairing (a b : Coord n × Coord n) :
    canonicalForm a b = dotPairing n a.2 b.1 - dotPairing n b.2 a.1 := by
  simp [canonicalForm, dotPairing_apply]

/-- **The action function** of a holomorphic family of symplectic maps which keep the zero
section. -/
theorem exists_action {Φ : Coord d × Coord n × Coord n → Coord n × Coord n}
    {z₀ : Coord d × Coord n × Coord n} (hz₀ : z₀.2.2 = 0) (hΦ : AnalyticAt ℂ Φ z₀)
    (hform : ∀ᶠ z in 𝓝 z₀, ∀ u v,
      canonicalForm (fderiv ℂ Φ z (0, u)) (fderiv ℂ Φ z (0, v)) = canonicalForm u v)
    (hzero : ∀ᶠ z in 𝓝 z₀, z.2.2 = 0 → (Φ z).2 = 0) :
    ∃ S : Coord d × Coord n × Coord n → ℂ, AnalyticAt ℂ S z₀ ∧ (∀ z, z.2.2 = 0 → S z = 0) ∧
      ∀ᶠ z in 𝓝 z₀, ∀ u, fderiv ℂ S z (0, u) =
        dotPairing n (Φ z).2 (fderiv ℂ Φ z (0, u)).1 - dotPairing n z.2.2 u.1 := by
  let V := Coord n × Coord n
  let B : (Coord n →L[ℂ] ℂ) →L[ℂ] (V →L[ℂ] Coord n) →L[ℂ] V →L[ℂ] ℂ :=
    ContinuousLinearMap.compL ℂ V (Coord n) ℂ
  let C : (Coord d × V →L[ℂ] V) →L[ℂ] V →L[ℂ] Coord n :=
    (ContinuousLinearMap.compL ℂ V V (Coord n) (ContinuousLinearMap.fst ℂ _ _)).comp
      ((ContinuousLinearMap.compL ℂ V (Coord d × V) V).flip (ContinuousLinearMap.inr ℂ _ _))
  let D : Coord d × V →L[ℂ] V →L[ℂ] ℂ := (B.flip (ContinuousLinearMap.fst ℂ _ _)).comp
    ((dotPairing n).comp ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)))
  let β : Coord d × V → V →L[ℂ] ℂ := fun z => B (dotPairing n (Φ z).2) (C (fderiv ℂ Φ z)) - D z
  have hβv : ∀ z v, β z v = dotPairing n (Φ z).2 (fderiv ℂ Φ z (0, v)).1 -
      dotPairing n z.2.2 v.1 := fun _ _ => rfl
  have hβ : ∀ {z}, AnalyticAt ℂ Φ z → AnalyticAt ℂ β z := fun {z} hz =>
    ((B.analyticAt_bilinear _).comp₂ (((dotPairing n).analyticAt _).comp (analyticAt_snd.comp hz))
      ((C.analyticAt _).comp hz.fderiv)).sub (D.analyticAt z)
  have hβd : ∀ {z}, AnalyticAt ℂ Φ z → ∀ u v, fderiv ℂ β z (0, u) v =
      dotPairing n (fderiv ℂ Φ z (0, u)).2 (fderiv ℂ Φ z (0, v)).1 +
        dotPairing n (Φ z).2 (fderiv ℂ (fderiv ℂ Φ) z (0, u) (0, v)).1 -
          dotPairing n u.2 v.1 := by
    intro z hz u v
    have h1 := (hβ hz).differentiableAt.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
    have h2 := hz.differentiableAt.hasFDerivAt
    have h3 := hz.fderiv.differentiableAt.hasFDerivAt.clm_apply
      (hasFDerivAt_const ((0 : Coord d), v) z)
    have h4 := (((dotPairing n).hasFDerivAt.comp z h2.snd).clm_apply h3.fst).sub
      (((dotPairing n).hasFDerivAt.comp z hasFDerivAt_snd.snd).clm_apply (hasFDerivAt_const v.1 z))
    have h5 := DFunLike.congr_fun (h1.unique h4) (0, u)
    simpa [add_comm] using h5
  obtain ⟨g, hg, hgβ⟩ := exists_primitive (hβ hΦ) (by
    filter_upwards [hform, hΦ.eventually_analyticAt] with z h1 h2 u v
    have h3 := h1 u v
    rw [canonicalForm_eq_dotPairing, canonicalForm_eq_dotPairing] at h3
    rw [hβd h2, hβd h2, h2.contDiffAt.isSymmSndFDerivAt_of_omega.eq (0, u) (0, v)]
    linear_combination h3)
  let π : Coord d × Coord n × Coord n →L[ℂ] Coord d × Coord n × Coord n :=
    (ContinuousLinearMap.fst ℂ _ _).prod (((ContinuousLinearMap.fst ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ _ _)).prod 0)
  have hπ : π z₀ = z₀ := Prod.ext rfl (Prod.ext rfl hz₀.symm)
  have hπt : Tendsto π (𝓝 z₀) (𝓝 z₀) := by
    have h := π.continuous.tendsto z₀
    rwa [hπ] at h
  refine ⟨fun z => g z - g (π z), hg.sub ((hπ.symm ▸ hg).comp (π.analyticAt z₀)), fun z hz => ?_,
    ?_⟩
  · exact sub_eq_zero.2 (congrArg g (show π z = z from Prod.ext rfl (Prod.ext rfl hz.symm))).symm
  · filter_upwards [hgβ, hπt.eventually hgβ, hπt.eventually hzero, hg.eventually_analyticAt,
      hπt.eventually hg.eventually_analyticAt] with z h1 h2 h3 h4 h5 u
    have h6 := h4.differentiableAt.hasFDerivAt.sub
      (h5.differentiableAt.hasFDerivAt.comp z π.hasFDerivAt)
    rw [show fderiv ℂ (fun z => g z - g (π z)) z = _ from h6.fderiv]
    have h7 : fderiv ℂ g (π z) (π (0, u)) = 0 := by
      refine ((h2 (u.1, 0)).trans (hβv _ _)).trans ?_
      rw [h3 rfl, show (π z).2.2 = 0 from rfl, map_zero]
      simp
    rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, h7, sub_zero, h1, hβv]

end Action

/-!
### Images of graphs under symplectic maps

A family `Φ` of symplectic maps of `T*ℂⁿ` which keeps the zero section takes the graph of the
differential of a function `f` to graphs of the differentials of a family of functions, as long as
the images are transversal to the fibres. If `f` vanishes at its critical points, so do these
functions, on one neighbourhood for all parameters near a given one.

#### Main result

* `FurtherNotions.ChartChains.exists_potential`
-/

section Potential

open Set Filter Topology
open FarTopology.SkeinFloer (dotPairing dotPairing_apply dotPairing_single injective_dotPairing
  exists_biholomorphism)
open FurtherTheory.LagrangianFloer

variable {d n : ℕ}

/-- The differential of an analytic function is analytic. -/
theorem analyticAt_differential {f : Coord n → ℂ} {q : Coord n} (hf : AnalyticAt ℂ f q) :
    AnalyticAt ℂ (differential f) q :=
  analyticAt_pi_iff.2 fun i => ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : Coord n)).analyticAt
    _).comp hf.fderiv

/-- The derivative of a function in terms of its partial derivatives. -/
theorem fderiv_apply_eq_dotPairing (f : Coord n → ℂ) (q v : Coord n) :
    fderiv ℂ f q v = dotPairing n (differential f q) v := by
  have h : (fderiv ℂ f q).toLinearMap = (dotPairing n (differential f q)).toLinearMap :=
    (Pi.basisFun ℂ (Fin n)).ext fun i => by simp [dotPairing_single, differential]
  exact LinearMap.congr_fun h v

/-- A linear endomorphism which keeps the canonical form is injective. -/
theorem eq_zero_of_canonicalForm_eq {B : Coord n × Coord n →L[ℂ] Coord n × Coord n}
    (hB : ∀ u v, canonicalForm (B u) (B v) = canonicalForm u v) {u : Coord n × Coord n}
    (hu : B u = 0) : u = 0 :=
  eq_zero_of_canonicalForm fun v => by
    rw [← hB, hu]
    simp [canonicalForm]

/-- A map over the space of parameters with injective derivatives in the fibres is a local
biholomorphism. -/
theorem exists_biholomorphism_over {P E : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {κ : P × E → E} {z₀ : P × E} (hκ : AnalyticAt ℂ κ z₀)
    (hinj : ∀ u, fderiv ℂ κ z₀ (0, u) = 0 → u = 0) {s : Set (P × E)} (hs : s ∈ 𝓝 z₀) :
    ∃ e : OpenPartialHomeomorph (P × E) (P × E), z₀ ∈ e.source ∧ e.source ⊆ s ∧
      (∀ z, e z = (z.1, κ z)) ∧ AnalyticOnNhd ℂ e.symm e.target := by
  have := FiniteDimensional.complete ℂ P
  have := FiniteDimensional.complete ℂ E
  set D := (ContinuousLinearMap.fst ℂ P E).prod (fderiv ℂ κ z₀) with hD
  have hDinj : Function.Injective D := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h1 : v.1 = 0 := congrArg Prod.fst hv
    have h2 : fderiv ℂ κ z₀ v = 0 := congrArg Prod.snd hv
    exact Prod.ext h1 (hinj _ (by rwa [← h1]))
  let i : (P × E) ≃L[ℂ] (P × E) :=
    (LinearEquiv.ofInjectiveEndo (D : _ →ₗ[ℂ] _) hDinj).toContinuousLinearEquiv
  obtain ⟨e, h0, hes, he, -, hsymm, -⟩ := exists_biholomorphism (i := i) (analyticAt_fst.prod hκ)
    ((hasFDerivAt_fst.prodMk hκ.differentiableAt.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v => rfl)) hs
  exact ⟨e, h0, hes, fun z => congrFun he z, hsymm⟩

/-- **Images of a graph** under a holomorphic family of symplectic maps which keep the zero
section. -/
theorem exists_potential {Φ : Coord d × Coord n × Coord n → Coord n × Coord n} {t₀ : Coord d}
    {q₀ : Coord n} {f : Coord n → ℂ} (hf : AnalyticAt ℂ f q₀) (hdf : differential f q₀ = 0)
    (hcrit : ∀ᶠ q in 𝓝 q₀, differential f q = 0 → f q = 0)
    (hΦ : AnalyticAt ℂ Φ (t₀, q₀, 0))
    (hform : ∀ᶠ z in 𝓝 (t₀, q₀, 0), ∀ u v,
      canonicalForm (fderiv ℂ Φ z (0, u)) (fderiv ℂ Φ z (0, v)) = canonicalForm u v)
    (hzero : ∀ᶠ z in 𝓝 (t₀, q₀, 0), (Φ z).2 = 0 ↔ z.2.2 = 0)
    (htrans : ∀ q, (fderiv ℂ Φ (t₀, q₀, 0) (0, q, fderiv ℂ (differential f) q₀ q)).1 = 0 →
      q = 0) :
    ∃ F : Coord d × Coord n → ℂ, AnalyticAt ℂ F (t₀, (Φ (t₀, q₀, 0)).1) ∧
      (∀ᶠ z in 𝓝 (t₀, q₀, 0), z.2.2 = differential f z.2.1 ↔
        (Φ z).2 = differential (fun q => F (z.1, q)) (Φ z).1) ∧
      ∀ᶠ w in 𝓝 (t₀, (Φ (t₀, q₀, 0)).1),
        differential (fun q => F (w.1, q)) w.2 = 0 → F w = 0 := by
  set z₀ : Coord d × Coord n × Coord n := (t₀, q₀, 0) with hz₀
  obtain ⟨S, hS, hS0, hSd⟩ := exists_action (by rfl) hΦ hform (hzero.mono fun z hz => hz.2)
  obtain ⟨e, h0e, hes, he, -⟩ := exists_biholomorphism_over hΦ
    (fun u hu => eq_zero_of_canonicalForm_eq
      (B := (fderiv ℂ Φ z₀).comp (ContinuousLinearMap.inr ℂ _ _)) hform.self_of_nhds hu)
    (hΦ.eventually_analyticAt.and (hS.eventually_analyticAt.and (hSd.and hzero)))
  -- the graph, over the space of parameters
  let s : Coord d × Coord n → Coord d × Coord n × Coord n := fun w => (w.1, w.2, differential f w.2)
  have hs : ∀ {w : Coord d × Coord n}, AnalyticAt ℂ f w.2 → AnalyticAt ℂ s w := fun {w} hw =>
    analyticAt_fst.prod (analyticAt_snd.prod
      ((analyticAt_differential hw).comp_of_eq analyticAt_snd rfl))
  have hs0 : s (t₀, q₀) = z₀ := by simp only [s, hdf, hz₀]
  have hsd : ∀ {w : Coord d × Coord n}, AnalyticAt ℂ f w.2 → ∀ v,
      fderiv ℂ s w (0, v) = (0, v, fderiv ℂ (differential f) w.2 v) := fun {w} hw v => by
    have h := hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk
      ((analyticAt_differential hw).differentiableAt.hasFDerivAt.comp w hasFDerivAt_snd))
    rw [show fderiv ℂ s w = _ from h.fderiv]
    rfl
  have hΦs : AnalyticAt ℂ (fun w => Φ (s w)) (t₀, q₀) := hΦ.comp_of_eq (hs hf) hs0
  obtain ⟨e₁, h0e₁, hes₁, he₁, hsymm₁⟩ := exists_biholomorphism_over (κ := fun w => (Φ (s w)).1)
    (analyticAt_fst.comp hΦs) (fun u hu => htrans u (by
      have h := ((hs0 ▸ hΦ.differentiableAt.hasFDerivAt :
        HasFDerivAt Φ (fderiv ℂ Φ z₀) (s (t₀, q₀))).comp (t₀, q₀)
          (hs hf).differentiableAt.hasFDerivAt).fst
      rw [show fderiv ℂ (fun w => (Φ (s w)).1) (t₀, q₀) = _ from h.fderiv] at hu
      rw [← hsd (w := (t₀, q₀)) hf u]
      exact hu))
    ((continuousAt_snd.eventually hf.eventually_analyticAt).and
      ((continuousAt_snd.eventually hcrit).and
        ((hs hf).continuousAt.eventually (hs0 ▸ e.open_source.mem_nhds h0e))))
  have hback : ∀ w ∈ e₁.target, ((e₁.symm w).1, (Φ (s (e₁.symm w))).1) = w := fun w hw => by
    rw [← he₁, e₁.right_inv hw]
  let F : Coord d × Coord n → ℂ := fun w => f (e₁.symm w).2 + S (s (e₁.symm w))
  have hF : ∀ w ∈ e₁.target, AnalyticAt ℂ F w := fun w hw => by
    obtain ⟨h1, -, h3⟩ := hes₁ (e₁.map_target hw)
    exact (h1.comp_of_eq (analyticAt_snd.comp (hsymm₁ w hw)) rfl).add
      ((hes h3).2.1.comp_of_eq ((hs h1).comp_of_eq (hsymm₁ w hw) rfl) rfl)
  -- the differentials of the new functions
  have hFd : ∀ w ∈ e₁.target,
      differential (fun q => F (w.1, q)) w.2 = (Φ (s (e₁.symm w))).2 := fun w hw => by
    obtain ⟨h1, -, h3⟩ := hes₁ (e₁.map_target hw)
    obtain ⟨h4, h5, h6, -⟩ := hes h3
    set w' := e₁.symm w with hw'
    have hb := (hsymm₁ w hw).differentiableAt.hasFDerivAt
    have hsw := (hs h1).differentiableAt.hasFDerivAt
    have hkd := hasFDerivAt_fst.prodMk (h4.differentiableAt.hasFDerivAt.comp w' hsw).fst
    have hid := DFunLike.congr_fun ((hkd.comp w hb).unique ((hasFDerivAt_id w).congr_of_eventuallyEq
      (eventually_of_mem (e₁.open_target.mem_nhds hw) hback)))
    have hFw : HasFDerivAt F _ w := ((h1.differentiableAt.hasFDerivAt.comp w' hasFDerivAt_snd).add
      (h5.differentiableAt.hasFDerivAt.comp w' hsw)).comp w hb
    have hFq := hFw.comp (f := fun q => (w.1, q)) w.2 (hasFDerivAt_prodMk_right w.1 w.2)
    refine injective_dotPairing (ContinuousLinearMap.ext fun u => ?_)
    rw [← fderiv_apply_eq_dotPairing, show fderiv ℂ (fun q => F (w.1, q)) w.2 = _ from hFq.fderiv]
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℂ e₁.symm w (0, u) = (0, v) :=
      ⟨(fderiv ℂ e₁.symm w (0, u)).2, Prod.ext (congrArg Prod.fst (hid (0, u)) :) rfl⟩
    have hu : (fderiv ℂ Φ (s w') (fderiv ℂ s w' (0, v))).1 = u := by
      rw [← hv]
      exact (congrArg Prod.snd (hid (0, u)) :)
    change fderiv ℂ f w'.2 (fderiv ℂ e₁.symm w (0, u)).2 +
      fderiv ℂ S (s w') (fderiv ℂ s w' (fderiv ℂ e₁.symm w (0, u))) = _
    rw [hsd h1] at hu
    rw [hv, hsd h1, h6, hu, fderiv_apply_eq_dotPairing]
    exact add_sub_cancel _ _
  have hc : e₁ (t₀, q₀) = (t₀, (Φ z₀).1) := by rw [he₁, hs0]
  have ht : (t₀, (Φ z₀).1) ∈ e₁.target := hc ▸ e₁.map_source h0e₁
  refine ⟨F, hF _ ht, ?_, eventually_of_mem (e₁.open_target.mem_nhds ht) fun w hw hdw => ?_⟩
  · filter_upwards [e.open_source.mem_nhds h0e,
      (continuousAt_fst.prodMk (continuousAt_fst.comp continuousAt_snd)).preimage_mem_nhds
        (e₁.open_source.mem_nhds h0e₁),
      (continuousAt_fst.prodMk (continuousAt_fst.comp hΦ.continuousAt)).preimage_mem_nhds
        (e₁.open_target.mem_nhds ht)] with z h1 h2 h3
    rw [hFd (z.1, (Φ z).1) h3]
    constructor
    · intro h4
      have h5 : s (z.1, z.2.1) = z := by simp only [s, ← h4]
      have h6 : e₁ (z.1, z.2.1) = (z.1, (Φ z).1) := by rw [he₁, h5]
      have h7 : e₁.symm (e₁ (z.1, z.2.1)) = (z.1, z.2.1) := e₁.left_inv h2
      rw [← h6, h7, h5]
    · intro h4
      obtain ⟨-, -, h5⟩ := hes₁ (e₁.map_target h3)
      have h6 := hback _ h3
      have h7 : s (e₁.symm (z.1, (Φ z).1)) = z := e.injOn h5 h1 (by
        rw [he, he]
        exact Prod.ext (congrArg Prod.fst h6 :) (Prod.ext (congrArg Prod.snd h6 :) h4.symm))
      rw [← h7]
  · obtain ⟨-, h2, h3⟩ := hes₁ (e₁.map_target hw)
    rw [hFd w hw, (hes h3).2.2.2] at hdw
    have h4 : f (e₁.symm w).2 = 0 := h2 hdw
    simp only [F, h4, hS0 _ hdw, add_zero]

end Potential

/-!
### Linear symplectic maps which keep the zero section

A linear symplectic map of `T*ℂⁿ` which keeps the zero section is `(q, p) ↦ (A (q + S p), A⁻ᵀ p)`,
with a symmetric `S`.  Where `A_t = 1 + t (A - 1)` is invertible, the maps with `A_t` and `t S` in
place of `A` and `S` form a holomorphic family, which joins the identity to the given map.  A graph
which this map takes to a graph is taken to graphs by all maps of the family, except for finitely
many values of `t`.

#### Main results

* `FurtherNotions.ChartChains.exists_linear_family`
-/

section Linear

open Set Filter Topology FurtherTheory.LagrangianFloer

variable {n : ℕ}

/-- Only finitely many of the maps `1 + t f` have a kernel. -/
theorem finite_setOf_exists_add_smul_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (f : Module.End ℂ V) : {t : ℂ | ∃ v ≠ 0, v + t • f v = 0}.Finite := by
  refine (f.finite_hasEigenvalue.preimage (f := fun t : ℂ => -t⁻¹)
    (by intro a _ b _ h; simpa using h)).subset ?_
  rintro t ⟨v, hv, h⟩
  have ht : t ≠ 0 := by
    rintro rfl
    exact hv (by simpa using h)
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    ⟨Module.End.mem_eigenspace_iff.2 ?_, hv⟩
  rw [neg_smul, eq_neg_iff_add_eq_zero, ← smul_right_injective V ht |>.eq_iff, smul_add,
    smul_inv_smul₀ ht, smul_zero, add_comm, h]

/-- The canonical form, by products of coordinate vectors. -/
theorem canonicalForm_eq (a b : Coord n × Coord n) :
    canonicalForm a b = a.2 ⬝ᵥ b.1 - b.2 ⬝ᵥ a.1 := by
  simp [canonicalForm, dotProduct, Finset.sum_sub_distrib]

/-- A product with the image of a vector, by the images of the basis vectors. -/
theorem dotProduct_pi_single (p v : Coord n) (f : Coord n →L[ℂ] Coord n) :
    (fun i => p ⬝ᵥ f (Pi.single i 1)) ⬝ᵥ v = p ⬝ᵥ f v := by
  have h : f v = ∑ i, v i • f (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]
  rw [h, dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_smul, smul_eq_mul, mul_comm]

/-- **A linear family of charts.** A linear symplectic map `B` of `T*ℂⁿ` which keeps the zero
section is joined to the identity by a holomorphic family of such maps.  If `B` takes the graph of
`H` to a graph, so do all maps of the family. -/
theorem exists_linear_family {B : Coord n × Coord n →L[ℂ] Coord n × Coord n}
    (hB : ∀ a b, canonicalForm (B a) (B b) = canonicalForm a b) (hB0 : ∀ q, (B (q, 0)).2 = 0)
    {H : Coord n →L[ℂ] Coord n} (hH : ∀ q, (B (q, H q)).1 = 0 → q = 0) :
    ∃ (T : Set ℂ) (Ψ : ℂ → Coord n × Coord n →L[ℂ] Coord n × Coord n), IsOpen T ∧ JoinedIn T 0 1 ∧
      AnalyticOnNhd ℂ Ψ T ∧ Ψ 0 = ContinuousLinearMap.id ℂ _ ∧ Ψ 1 = B ∧
      ∀ t ∈ T, (∀ a b, canonicalForm (Ψ t a) (Ψ t b) = canonicalForm a b) ∧
        (∀ q, (Ψ t (q, 0)).2 = 0) ∧ ∀ q, (Ψ t (q, H q)).1 = 0 → q = 0 := by
  let A : Coord n →L[ℂ] Coord n :=
    ContinuousLinearMap.fst ℂ _ _ ∘L B ∘L ContinuousLinearMap.inl ℂ _ _
  let C : Coord n →L[ℂ] Coord n :=
    ContinuousLinearMap.fst ℂ _ _ ∘L B ∘L ContinuousLinearMap.inr ℂ _ _
  let D : Coord n →L[ℂ] Coord n :=
    ContinuousLinearMap.snd ℂ _ _ ∘L B ∘L ContinuousLinearMap.inr ℂ _ _
  have hBA : ∀ q, B (q, 0) = (A q, 0) := fun q => Prod.ext rfl (hB0 q)
  have hBC : ∀ p, B (0, p) = (C p, D p) := fun p => rfl
  have hBq : ∀ a, B a = (A a.1 + C a.2, D a.2) := fun a => by
    conv_lhs => rw [← Prod.fst_add_snd a, map_add, hBA, hBC, Prod.mk_add_mk, zero_add]
  have hDA : ∀ p q, D p ⬝ᵥ A q = p ⬝ᵥ q := fun p q => by
    have h := hB (0, p) (q, 0)
    simpa [hBA, hBC, canonicalForm_eq] using h
  have hDC : ∀ p p', D p ⬝ᵥ C p' = D p' ⬝ᵥ C p := fun p p' => by
    have h := hB (0, p) (0, p')
    simpa [hBC, canonicalForm_eq, sub_eq_zero] using h
  have hA : ∀ q, A q = 0 → q = 0 := fun q hq => dotProduct_eq_zero q fun p => by
    rw [dotProduct_comm, ← hDA, hq, dotProduct_zero]
  let M : ℂ → Coord n →L[ℂ] Coord n := fun t => 1 + t • (A - 1)
  have hM0 : M 0 = 1 := (congrArg (1 + ·) (zero_smul ℂ (A - 1))).trans (add_zero 1)
  have hM1 : M 1 = A := by simp [M]
  have hunit : ∀ t, (∀ q, M t q = 0 → q = 0) → IsUnit (M t) := fun t ht => by
    have hinj : Function.Injective (M t) := (injective_iff_map_eq_zero _).2 ht
    exact ContinuousLinearMap.isUnit_iff_bijective.2
      ⟨hinj, (LinearMap.injective_iff_surjective (f := (M t : Coord n →ₗ[ℂ] Coord n))).1 hinj⟩
  have hMR : ∀ t, IsUnit (M t) → ∀ q, M t (Ring.inverse (M t) q) = q := fun t ht q =>
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ ht) q
  have hRM : ∀ t, IsUnit (M t) → ∀ q, Ring.inverse (M t) (M t q) = q := fun t ht q =>
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ ht) q
  have hA1 : IsUnit (M 1) := hunit 1 (by rwa [hM1])
  let S : Coord n →L[ℂ] Coord n := Ring.inverse (M 1) ∘L C
  have hAS : ∀ p, A (S p) = C p := fun p =>
    (congrArg (fun f : Coord n →L[ℂ] Coord n => f (S p)) hM1.symm).trans (hMR 1 hA1 (C p))
  have hS : ∀ p p', p ⬝ᵥ S p' = p' ⬝ᵥ S p := fun p p' => by
    rw [← hDA, hAS, hDC, ← hAS, hDA]
  let Ψ : ℂ → Coord n × Coord n →L[ℂ] Coord n × Coord n := fun t => LinearMap.toContinuousLinearMap
    { toFun := fun a => (M t (a.1 + t • S a.2),
        fun i => a.2 ⬝ᵥ Ring.inverse (M t) (Pi.single i 1))
      map_add' := fun a b => by
        refine Prod.ext ?_ (funext fun i => by simp [add_dotProduct])
        simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add]
        abel
      map_smul' := fun c a => by
        refine Prod.ext ?_ (funext fun i => by simp [smul_dotProduct])
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, map_add, smul_add, smul_comm t c,
          RingHom.id_apply] }
  let Z : Set ℂ := {t | ∃ v ≠ 0, v + t • (A - 1) v = 0} ∪ {t | ∃ v ≠ 0, v + t • S (H v) = 0}
  have hZ : Z.Finite :=
    (finite_setOf_exists_add_smul_eq_zero (A - 1 : Coord n →L[ℂ] Coord n).toLinearMap).union
      (finite_setOf_exists_add_smul_eq_zero (S ∘L H).toLinearMap)
  have hZM : ∀ t ∉ Z, IsUnit (M t) := fun t ht => hunit t fun q hq => by
    by_contra h
    exact ht (Or.inl ⟨q, h, hq⟩)
  have hT0 : (0 : ℂ) ∉ Z := by
    rintro (⟨v, hv, h⟩ | ⟨v, hv, h⟩) <;> exact hv (by simpa using h)
  have hT1 : (1 : ℂ) ∉ Z := by
    rintro (⟨v, hv, h⟩ | ⟨v, hv, h⟩)
    · exact hv (hA v (by simpa using h))
    · refine hv (hH v ?_)
      have h2 : A (v + S (H v)) = 0 := by rw [← map_zero A, ← h, one_smul]
      rw [hBq, ← hAS, ← map_add, h2]
  have hΨ2 : ∀ t a v, (Ψ t a).2 ⬝ᵥ v = a.2 ⬝ᵥ Ring.inverse (M t) v := fun t a v =>
    dotProduct_pi_single a.2 v _
  refine ⟨Zᶜ, Ψ, hZ.isClosed.isOpen_compl, ?_, ?_, ?_, ?_, fun t ht =>
    ⟨fun a b => ?_, fun q => ?_, fun q hq => ?_⟩⟩
  · exact (hZ.countable.isPathConnected_compl_of_one_lt_rank
      (by simp [Complex.rank_real_complex])).joinedIn 0 hT0 1 hT1
  · have hM : ContDiff ℂ 1 M := by fun_prop
    have hR : ContDiffOn ℂ 1 (fun t => Ring.inverse (M t)) Zᶜ := fun t ht =>
      (ContDiffAt.comp t (show ContDiffAt ℂ 1 Ring.inverse (M t) from
        contDiffAt_ringInverse ℂ (hZM t ht).unit) hM.contDiffAt).contDiffWithinAt
    refine DifferentiableOn.analyticOnNhd (ContDiffOn.differentiableOn (n := 1)
      (contDiffOn_clm_apply.2 fun a => ContDiffOn.prodMk ?_ (contDiffOn_pi.2 fun i => ?_))
      one_ne_zero) hZ.isClosed.isOpen_compl
    · exact (hM.clm_apply (by fun_prop)).contDiffOn
    · exact ContDiffOn.sum fun j _ => contDiffOn_const.mul
        (contDiffOn_pi.1 (hR.clm_apply (contDiffOn_const (c := Pi.single i 1))) j)
  · refine ContinuousLinearMap.ext fun a => Prod.ext ?_ (dotProduct_eq _ _ fun v => ?_)
    · show M 0 (a.1 + (0 : ℂ) • S a.2) = a.1
      rw [hM0, zero_smul, add_zero]
      rfl
    · rw [hΨ2, hM0, Ring.inverse_one]
      rfl
  · refine ContinuousLinearMap.ext fun a => Prod.ext ?_ (dotProduct_eq _ _ fun v => ?_)
    · show M 1 (a.1 + (1 : ℂ) • S a.2) = _
      rw [hM1, one_smul, map_add, hAS, hBq]
    · have h := hDA a.2 (Ring.inverse (M 1) v)
      rw [hΨ2, hBq, ← h, ← hM1, hMR 1 hA1]
  · have h : ∀ a b, (Ψ t a).2 ⬝ᵥ (Ψ t b).1 = a.2 ⬝ᵥ b.1 + t * a.2 ⬝ᵥ S b.2 := fun a b => by
      rw [hΨ2, ← smul_eq_mul, ← dotProduct_smul, ← dotProduct_add]
      exact congrArg _ (hRM t (hZM t ht) _)
    rw [canonicalForm_eq, canonicalForm_eq, h, h, hS]
    ring
  · exact dotProduct_eq_zero _ fun v => by rw [hΨ2, zero_dotProduct]
  · by_contra hq0
    refine ht (Or.inr ⟨q, hq0, ?_⟩)
    have h := hRM t (hZM t ht) (q + t • S (H q))
    rw [← h]
    exact (congrArg _ hq).trans (map_zero _)

end Linear

end FurtherNotions.ChartChains

end
