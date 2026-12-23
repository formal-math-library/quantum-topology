/-
The based loop group as a gauge group on connections, with its infinitesimal data.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.Dictionary
import Canon.Lemmas.Geometry.Manifold.LoopGroup.HolonomyForms
import Canon.Lemmas.Geometry.Manifold.LoopGroup.LoopAction
import Canon.Lemmas.Geometry.Manifold.Slice.GaugeQuotient

/-!
# The gauge cover of the holonomy

The loops that are one at zero act on connections with the fibres of the holonomy as orbits, with
smooth sections and smooth gauges.  The differential at the constant loop one identifies the
tangent space of the loop group with the functions of class `H^s` with values in the Lie algebra,
the differential of the evaluation at zero with the evaluation, the generating vectors with the
gauge directions, and every based direction is the velocity of a curve of based loops.

## Main results

* `LoopGauge.exists_loopLift`: maps into the loop group through a representation.
* `LoopGauge.exists_isGaugeCover`: the gauge cover.
* `LoopGauge.exists_loopDifferential`: the tangent space at one.
* `LoopGauge.exists_basedCurve`: curves of based loops.
-/

open Filter Function Topology NormedSpace SobolevCircle Set LieGroup LieGroup.ChartCalculus
open scoped ContDiff Manifold

noncomputable section

namespace LoopGauge

section Action

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A] {s : ℝ} {𝔤 : Submodule ℝ A}

/-- The action on a connection is differentiable in the loop. -/
theorem differentiableAt_actLie (hs : 1 / 2 < s) (a : Vec 𝔤 (s - 1)) (w : Vec A s) :
    DifferentiableAt ℝ (fun v : Vec A s => actLie 1 hs v a) w :=
  ((contDiff_actLie (T := 1) hs).comp (contDiff_id.prodMk contDiff_const)).differentiable
    (by simp) w

/-- The derivative of the action at the constant loop one. -/
theorem fderiv_actLie_one (hs : 1 / 2 < s) (a : Vec 𝔤 (s - 1)) (v : Vec A s) :
    fderiv ℝ (fun w : Vec A s => actLie 1 hs w a) (Vec.const (1 : ℝ) 1) v =
      Vec.map (WittenVolume.proj 𝔤) (infAct 1 hs (Vec.map 𝔤.subtypeL a) v) := by
  have hcv : HasDerivAt (fun t : ℝ => expVec 1 hs (t • v)) v 0 :=
    ((hasFDerivAt_expVec (T := 1) hs).comp_hasDerivAt_of_eq (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).smul_const v) (zero_smul ℝ _).symm).congr_deriv (one_smul ℝ _)
  have h0 : expVec 1 hs ((0 : ℝ) • v) = Vec.const (1 : ℝ) 1 := by rw [zero_smul, expVec_zero]
  exact ((differentiableAt_actLie hs a _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hcv
    h0.symm).unique (hasDerivAt_actLie_expVec (T := 1) hs a v)

end Action

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A] {s : ℝ} {𝔤 : Submodule ℝ A}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] (c : LieGroup.AmbientCoordinates 𝓘(ℝ, E) G) {ι : G →* A}
  (hι : Continuous ι) (hinj : Injective ι) (hu : ∀ g, ι g ∈ unitary A)
  (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι)) {hs : 1 / 2 < s}
  {Φ : c.sobolevLoops 1 hs → Vec A s} (hΦ : ∀ u x, Vec.vals hs (Φ u) x = ι (c.toLoop 1 hs u x))

include hι hinj hΦ

/-- **Maps into the loop group.** The representation of loops is smooth, has a smooth left inverse
on the ambient spaces and has every function with values in the image as a value. -/
theorem exists_loopLift :
    ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) 𝓘(ℝ, Vec A s) ∞ Φ ∧
      Φ 1 = Vec.const (1 : ℝ) 1 ∧
      ∃ Ψ : Vec A s → Fin c.n → Space s, ContDiff ℝ ∞ Ψ ∧ (∀ u, Ψ (Φ u) = u.1) ∧
        ∀ w, (∀ x : AddCircle (1 : ℝ), Vec.vals hs w x ∈ range ι) → ∃ u, Φ u = w := by
  obtain ⟨Φ₀, Ψ, hΦ₀, hΨ, h₁, h₂⟩ := c.exists_toVec 1 hs (contMDiff_rep hι) hinj
    (injective_mfderiv_rep hι hinj)
  have he : ∀ u, Φ u = Φ₀ u.1 := fun u => Vec.ext_vals (T := 1) hs fun x => by
    rw [hΦ, (h₁ u).2]
  refine ⟨(hΦ₀.contMDiff.comp (Manifold.contMDiff_slice_val (c.sliceData 1 hs))).congr he,
    Vec.ext_vals (T := 1) hs fun x => ?_, Ψ, hΨ, fun u => by rw [he, (h₁ u).1],
    fun w hw => ⟨⟨Ψ w, (h₂ w hw).1⟩, by rw [he, (h₂ w hw).2]⟩⟩
  rw [hΦ, Vec.vals_const, show c.toLoop 1 hs 1 x = 1 from c.toLoop_constLoop 1 hs 1 x, map_one]

include h𝔤

/-- **Curves of loops** with a given velocity at one. -/
theorem exists_expCurve (v : Vec 𝔤 s) :
    ∃ γ : ℝ → c.sobolevLoops 1 hs,
      MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) γ 0 ∧ γ 0 = 1 ∧
      (∀ t, Φ (γ t) = expVec 1 hs (t • Vec.map 𝔤.subtypeL v)) ∧
      mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) 𝓘(ℝ, Vec A s) Φ 1
          (mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) γ 0 (1 : ℝ)) =
        Vec.map 𝔤.subtypeL v := by
  obtain ⟨hΦs, hΦ1, Ψ, hΨ, hl, hsurj⟩ := exists_loopLift c hι hinj hΦ
  choose γ hγ using fun t : ℝ => hsurj (expVec 1 hs (t • Vec.map 𝔤.subtypeL v)) fun x => by
    rw [← map_smul]
    exact expVec_subtype_mem_range h𝔤 hs (t • v) x
  have h0 : γ 0 = 1 := Subtype.ext (by
    rw [← hl (γ 0), hγ, zero_smul, expVec_zero, ← hΦ1, hl])
  have hf : ContDiff ℝ ∞ fun t : ℝ => expVec 1 hs (t • Vec.map 𝔤.subtypeL v) :=
    (contDiff_expVec hs).comp (contDiff_id.smul contDiff_const)
  have hγs : ContMDiff 𝓘(ℝ) 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) ∞ γ :=
      Manifold.contMDiff_slice_of_comp_val (c.sliceData 1 hs)
    ((hΨ.comp hf).contMDiff.congr fun t => by rw [comp_apply, ← hγ, hl])
  have hγd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) γ 0 :=
      hγs.mdifferentiableAt (by simp)
  refine ⟨γ, hγd, h0, hγ, ?_⟩
  have hd : HasDerivAt (fun t : ℝ => expVec 1 hs (t • Vec.map 𝔤.subtypeL v))
      (Vec.map 𝔤.subtypeL v) 0 :=
    ((hasFDerivAt_expVec (T := 1) hs).comp_hasDerivAt_of_eq (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).smul_const (Vec.map 𝔤.subtypeL v)) (zero_smul ℝ _).symm).congr_deriv
      (one_smul ℝ _)
  have h := mfderiv_comp_apply_of_eq (g := Φ) (f := γ) 0 ((hΦs.mdifferentiable (by simp)) 1) hγd
    h0 (1 : ℝ)
  rw [show Φ ∘ γ = fun t => expVec 1 hs (t • Vec.map 𝔤.subtypeL v) from funext hγ,
    mfderiv_eq_fderiv] at h
  exact h.symm.trans (hd.hasFDerivAt.fderiv.symm ▸ one_smul ℝ (Vec.map 𝔤.subtypeL v))

omit h𝔤 in
/-- The values of the differential at one are the derivatives of the evaluations. -/
theorem vals_mfderiv_apply (x : AddCircle (1 : ℝ))
    (ξ : TangentSpace 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) (1 : c.sobolevLoops 1 hs)) :
    Vec.vals hs (mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) 𝓘(ℝ, Vec A s) Φ 1 ξ : Vec A s) x =
      repDeriv (E := E) ι (mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) 𝓘(ℝ, E)
          (c.evalHom 1 hs x) 1 ξ) := by
  obtain ⟨hΦs, -, -⟩ := exists_loopLift c hι hinj hΦ
  let ev : Vec A s →L[ℝ] A := (ContinuousMap.evalCLM ℝ x).comp (Vec.vals hs)
  have hev : MDifferentiableAt 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) 𝓘(ℝ, E)
      (c.evalHom 1 hs x) 1 :=
    ((c.contMDiff_evalHom 1 hs x).mdifferentiable (by simp)) 1
  have hrep : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, A) ι (c.evalHom 1 hs x 1) (repDeriv (E := E) ι) := by
    rw [map_one]
    exact ⟨hι.continuousAt, (hasFDerivAt_rep_param hι).hasFDerivWithinAt⟩
  have h1 := hrep.comp 1 hev.hasMFDerivAt
  have h2 := (ev.hasMFDerivAt (x := Φ 1)).comp 1
    ((hΦs.mdifferentiable (by simp)) 1).hasMFDerivAt
  rw [show ev ∘ Φ = ι ∘ c.evalHom 1 hs x from funext fun u => hΦ u x] at h2
  exact DFunLike.congr_fun (hasMFDerivAt_unique h2 h1) ξ

/-- **The tangent space at one.** -/
theorem exists_loopDifferential {e : E ≃L[ℝ] 𝔤} (he : ∀ v, (e v : A) = repDeriv ι v) :
    ∃ D : (Fin (Module.finrank ℝ E) → Space s) ≃L[ℝ] Vec 𝔤 s,
      (∀ ξ : Fin (Module.finrank ℝ E) → Space s,
        Vec.map 𝔤.subtypeL (D ξ) =
          mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) 𝓘(ℝ, Vec A s) Φ 1 ξ) ∧
      (∀ ξ : Fin (Module.finrank ℝ E) → Space s,
        (mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) 𝓘(ℝ, E) (c.evalHom 1 hs 0) 1 ξ : E) =
            e.symm (evalZero hs (D ξ))) ∧
      ∀ (a : Vec 𝔤 (s - 1)) (ξ : Fin (Module.finrank ℝ E) → Space s),
        (mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) 𝓘(ℝ, Vec 𝔤 (s - 1))
            (fun u => actLie 1 hs (Φ u) a) 1 ξ : Vec 𝔤 (s - 1)) =
          gaugeDirection hs a (D ξ) := by
  obtain ⟨hΦs, hΦ1, Ψ, hΨ, hl, -⟩ := exists_loopLift c hι hinj hΦ
  let D₀ : (Fin (Module.finrank ℝ E) → Space s) →L[ℝ] Vec A s := mfderiv
      𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) 𝓘(ℝ, Vec A s) Φ 1
  let D₁ : (Fin (Module.finrank ℝ E) → Space s) →L[ℝ] Vec 𝔤 s :=
    (Vec.map (WittenVolume.proj 𝔤)).comp D₀
  have hval : ∀ ξ (x : AddCircle (1 : ℝ)), Vec.vals hs (D₀ ξ) x =
      repDeriv (E := E) ι (mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) 𝓘(ℝ, E)
          (c.evalHom 1 hs x) 1 ξ) := fun ξ x =>
    vals_mfderiv_apply c hι hinj hΦ x ξ
  have hsub : ∀ ξ, Vec.map 𝔤.subtypeL (D₁ ξ) = D₀ ξ := fun ξ =>
    Vec.ext_vals (T := 1) hs fun x => by
      obtain ⟨y, hy⟩ : ∃ y : E, Vec.vals hs (D₀ ξ) x = repDeriv ι y := ⟨_, hval ξ x⟩
      have hm : Vec.vals hs (D₀ ξ) x ∈ 𝔤 := by
        rw [hy, ← he]
        exact (e y).2
      simp only [D₁, ContinuousLinearMap.comp_apply, Vec.vals_map]
      exact congrArg Subtype.val (WittenVolume.proj_apply 𝔤 ⟨_, hm⟩)
  have hd : MDifferentiableAt 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) 𝓘(ℝ, Vec A s) Φ 1 :=
      (hΦs.mdifferentiable (by simp)) 1
  have hinjD : Injective D₁ := fun ξ η h => by
    refine Manifold.injective_mfderiv_slice_val (c.sliceData 1 hs) 1 ?_
    have hΨd : MDifferentiableAt 𝓘(ℝ, Vec A s) 𝓘(ℝ, Fin c.n → Space s) Ψ (Φ 1) :=
      (hΨ.contMDiff.mdifferentiable (by simp)) _
    have hc := mfderiv_comp 1 hΨd hd
    rw [show Ψ ∘ Φ = Subtype.val from funext hl] at hc
    rw [hc]
    exact congrArg (mfderiv 𝓘(ℝ, Vec A s) 𝓘(ℝ, Fin c.n → Space s) Ψ (Φ 1))
      ((hsub ξ).symm.trans ((congrArg (Vec.map 𝔤.subtypeL) h).trans (hsub η)))
  have hsurD : Surjective D₁ := fun v => by
    obtain ⟨γ, -, -, -, hγ⟩ := exists_expCurve c hι hinj h𝔤 hΦ v
    exact ⟨mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) γ 0 (1 : ℝ),
        (congrArg (Vec.map (WittenVolume.proj 𝔤)) hγ).trans
      ((Vec.map_map (L' := WittenVolume.proj 𝔤) (L := 𝔤.subtypeL) v).trans
        (Vec.map_eq_self (fun Y => WittenVolume.proj_apply 𝔤 Y) v))⟩
  refine ⟨ContinuousLinearEquiv.ofBijective D₁ (LinearMap.ker_eq_bot.2 hinjD)
    (LinearMap.range_eq_top.2 hsurD), hsub, fun ξ => e.injective (Subtype.ext ?_), fun a ξ => ?_⟩
  · have h0 : Vec.vals hs (D₀ ξ) (0 : AddCircle (1 : ℝ)) = (evalZero hs (D₁ ξ) : A) := by
      rw [← hsub]
      simp [evalZero]
    exact (he _).trans (((hval ξ 0).symm.trans h0).trans
      (congrArg Subtype.val (e.apply_symm_apply _).symm))
  · have hF : ∀ x, MDifferentiableAt 𝓘(ℝ, Vec A s) 𝓘(ℝ, Vec 𝔤 (s - 1))
        (fun w : Vec A s => actLie 1 hs w a) x :=
      fun x => (differentiableAt_actLie hs a x).mdifferentiableAt
    have h3 := mfderiv_comp_apply 1 (hF (Φ 1)) hd ξ
    rw [mfderiv_eq_fderiv, hΦ1] at h3
    exact h3.trans ((fderiv_actLie_one hs a (D₀ ξ)).trans (by rw [← hsub]; rfl))

/-- **Based curves**: every direction in the kernel of the differential of the evaluation at zero
is the velocity of a curve of based loops. -/
theorem exists_basedCurve (ξ : TangentSpace 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s)
    (1 : c.sobolevLoops 1 hs))
    (hξ : mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) 𝓘(ℝ, E) (c.evalHom 1 hs 0) 1 ξ = 0) :
    ∃ γ : ℝ → c.sobolevLoops 1 hs,
      MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) γ 0 ∧ γ 0 = 1 ∧
      (∀ᶠ t in 𝓝 0, γ t ∈ (c.evalHom 1 hs 0).ker) ∧
        mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) γ 0 (1 : ℝ) = ξ := by
  obtain ⟨𝔨, e, h𝔨, he, -⟩ := exists_equiv_lieAlgebra (E := E) hι hinj
  obtain rfl : 𝔨 = 𝔤 := Submodule.ext fun X => (h𝔨 X).trans (h𝔤 X).symm
  obtain ⟨D, hD, hev, -⟩ := exists_loopDifferential c hι hinj h𝔤 hΦ he
  obtain ⟨γ, hγd, hγ0, hγ, hvel⟩ := exists_expCurve c hι hinj h𝔤 hΦ (D ξ)
  have h0 : Vec.vals hs (D ξ) (0 : AddCircle (1 : ℝ)) = 0 :=
    e.symm.injective ((hev ξ).symm.trans (hξ.trans (map_zero _).symm))
  refine ⟨γ, hγd, hγ0, Eventually.of_forall fun t => hinj ?_, D.injective ?_⟩
  · let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
    rw [map_one, LieGroup.AmbientCoordinates.evalHom_apply, ← hΦ, hγ, vals_expVec]
    simp [h0]
  · exact Vec.ext_vals (T := 1) hs fun x => Subtype.ext (by
      simpa using congrArg (fun w : Vec A s => Vec.vals (T := 1) hs w x)
        ((hD _).trans hvel))

variable [ConnectedSpace G] {Hol : Vec 𝔤 (s - 1) → G}
  (hHol : ∀ a, ι (Hol a) = transportPath hs a 1)
  [MulAction (c.sobolevLoops 1 hs) (Vec 𝔤 (s - 1))]
  (hsmul : ∀ (u : c.sobolevLoops 1 hs) (a : Vec 𝔤 (s - 1)), u • a = actLie 1 hs (Φ u) a)
include hu hHol hsmul

/-- **The gauge cover.** -/
theorem exists_isGaugeCover :
    ∃ (U : Vec 𝔤 (s - 1) → Set G) (σ : Vec 𝔤 (s - 1) → G → Vec 𝔤 (s - 1))
      (g : Vec 𝔤 (s - 1) → Vec 𝔤 (s - 1) → c.sobolevLoops 1 hs),
      Manifold.IsGaugeCover 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) 𝓘(ℝ, E) (c.evalHom 1 hs 0).ker
          Hol U σ g := by
  obtain ⟨hΦs, hΦ1, Ψ, hΨ, hl, hsurj⟩ := exists_loopLift c hι hinj hΦ
  obtain ⟨Φ', ρ, hv', hρ, -, -, -, -, -, hfree⟩ :=
    exists_loopAction (T := 1) c hι hinj hu h𝔤 hs
  obtain rfl : Φ' = Φ := funext fun u => Vec.ext_vals (T := 1) hs fun x => by rw [hv', hΦ]
  have hT : ∀ a, transportPath hs a 1 = transport 1 hs (Vec.map 𝔤.subtypeL a) 1 := fun a => rfl
  choose O σ h hO h0 hσ hh hsec hprop using exists_gauge_section (T := 1) hι hinj hu h𝔤 hs
  have hU : ∀ i a, Hol a ∈ ι ⁻¹' O i → transport 1 hs (Vec.map 𝔤.subtypeL a) 1 ∈ O i :=
    fun i a ha => by rwa [mem_preimage, hHol, hT] at ha
  classical
  choose lift hlift using hsurj
  let γ : Vec 𝔤 (s - 1) → Vec 𝔤 (s - 1) → c.sobolevLoops 1 hs := fun i a =>
    if ha : Hol a ∈ ι ⁻¹' O i then lift (h i a) (hprop i a (hU i a ha)).1 else 1
  have hγ : ∀ i a, Hol a ∈ ι ⁻¹' O i → Φ' (γ i a) = h i a := fun i a ha => by
    simp only [γ, dif_pos ha]
    exact hlift _ _
  have hHs : ContMDiff 𝓘(ℝ, Vec 𝔤 (s - 1)) 𝓘(ℝ, E) ∞ Hol := fun a =>
    WittenVolume.contMDiffAt_of_contDiffAt_repComp (E := E) hι hinj
      (((contDiff_transport (T := 1) hι hinj hu h𝔤 hs
        ⟨zero_le_one, le_rfl⟩).contDiffAt).congr_of_eventuallyEq
          (Eventually.of_forall fun b => (hHol b).trans (hT b)))
  refine ⟨fun i => ι ⁻¹' O i, fun i => σ i ∘ ι, γ,
    { isOpen := fun i => (hO i).preimage hι
      exists_mem := fun k => ?_
      contMDiff_hol := hHs
      hol_smul := fun u hu' a => hinj ?_
      eq_one_of_smul := fun u hu' a ha => hfree u a hu' ?_
      contMDiffOn_section := fun i =>
        (hσ i).contMDiffOn.comp (contMDiff_rep hι).contMDiffOn fun g hg => hg
      hol_section := fun i k hk => hinj ?_
      contMDiffOn_gauge := fun i a ha => ?_
      gauge_mem := fun i a ha => hinj ?_
      gauge_smul := fun i a ha => ?_ }⟩
  · obtain ⟨a, ha⟩ := exists_transport_eq (T := 1) hι hinj hu h𝔤 hs k
    exact ⟨a, by rw [mem_preimage, ← ha]; exact h0 a⟩
  · have h0' : c.toLoop 1 hs u 0 = 1 := hu'
    rw [hHol, hHol, hT, hT, hsmul, transport_actLie_period hι hinj hu h𝔤 fun x =>
      ⟨_, (hv' u x).symm⟩, hv', h0', map_one, one_mul, star_one, mul_one]
  · rw [hρ, ← hsmul, ha]
  · rw [hHol, hT]
    exact hsec i k hk
  · refine (Manifold.contMDiffAt_slice_of_comp_val (c.sliceData 1 hs) ?_).contMDiffWithinAt
    have hn : Hol ⁻¹' (ι ⁻¹' O i) ∈ 𝓝 a :=
      (((hO i).preimage hι).preimage hHs.continuous).mem_nhds ha
    have hs' : ContDiffAt ℝ ∞ (h i) a := (hh i).contDiffAt (mem_of_superset hn (hU i))
    exact (hΨ.contDiffAt.comp a hs').contMDiffAt.congr_of_eventuallyEq
      (eventually_of_mem hn fun b hb => by rw [comp_apply, ← hγ i b hb, hl])
  · show ι (c.toLoop 1 hs (γ i a) 0) = ι 1
    rw [← hv', hγ i a ha, (hprop i a (hU i a ha)).2.1, map_one]
  · rw [hsmul, hγ i a ha]
    show actLie 1 hs (h i a) (σ i (ι (Hol a))) = a
    rw [hHol, hT]
    exact (hprop i a (hU i a ha)).2.2

end LoopGauge
