/-
The twisted de Rham complex of the half twisted bundle of the three-torus.
-/
import Canon.Gauge.AdjointForm
import Canon.Lemmas.Analysis.TranslationPrimitive
import Canon.Lemmas.Gauge.HalfTwistTorus.Bundle

/-!
# The half twisted bundle is acyclic

Forms with values in the adjoint bundle of the half twisted bundle of the torus are the forms on
three-space that are periodic in the last two coordinates and change sign under the translation
by the first coordinate vector.  The homotopy formula of that translation then shows that a
closed one is exact.

* `Gauge.HalfTwistTorus.isAdjointForm_descended`, `Gauge.HalfTwistTorus.descended_pulled`: the
  correspondence, which commutes with the derivatives.
* `Gauge.HalfTwistTorus.isAcyclic_connection`: the connection is acyclic.
* `Gauge.HalfTwistTorus.adInnerForm`: an invariant inner product on the Lie algebra.
-/

open Set Filter MulOpposite
open scoped Manifold ContDiff Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace Gauge.HalfTwistTorus

open Manifold (FlatTorus)

/-! ### Twisted periodic functions -/

/-- The function changes sign under the translation by the first coordinate vector and is
unchanged by those by the others. -/
def IsTwistedPeriodic {W : Type} [AddCommGroup W] (β : R3 → W) : Prop :=
  ∀ y, β (y + axis₀) = -β y ∧ ∀ i : Fin 3, i ≠ 0 → β (y + EuclideanSpace.single i 1) = β y

theorem IsTwistedPeriodic.eq_of_proj_halve_eq {W : Type} [AddCommGroup W] {β : R3 → W}
    (hβ : IsTwistedPeriodic β) {y z : R3}
    (h : FlatTorus.proj (halve y) = FlatTorus.proj (halve z)) : β y = β z := by
  rw [FlatTorus.proj_eq_proj_iff] at h
  choose n hn using h
  have h0 : Function.Periodic β (axis₀ + axis₀) := fun x => by
    rw [← add_assoc, (hβ _).1, (hβ x).1, neg_neg]
  have hi : ∀ i : Fin 3, i ≠ 0 → Function.Periodic β (EuclideanSpace.single i 1) :=
    fun i hi x => (hβ x).2 i hi
  have hp := ((h0.zsmul (n 0)).add_period ((hi 1 (by decide)).zsmul (n 1))).add_period
    ((hi 2 (by decide)).zsmul (n 2))
  have e : z = y + (n 0 • (axis₀ + axis₀) + n 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      n 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
    ext i
    have := hn i
    rw [halve_apply, halve_apply] at this
    fin_cases i <;> simp [axis₀] at this ⊢ <;> linarith
  rw [e]
  exact (hp y).symm

theorem IsTwistedPeriodic.extDeriv {k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {β : R3 → R3 [⋀^Fin k]→L[ℝ] F} (hβ : IsTwistedPeriodic β) :
    IsTwistedPeriodic (_root_.extDeriv β) := by
  have hshift : ∀ c y, _root_.extDeriv (fun z => β (z + c)) y = _root_.extDeriv β (y + c) :=
    fun c y => by rw [_root_.extDeriv, _root_.extDeriv, fderiv_comp_add_right]
  refine fun y => ⟨?_, fun i hi => ?_⟩
  · rw [← hshift, show (fun z => β (z + axis₀)) = (-1 : ℝ) • β from
      funext fun z => by rw [(hβ z).1, Pi.smul_apply, neg_smul, one_smul],
      extDeriv_smul, neg_smul, one_smul]
  · rw [← hshift, show (fun z => β (z + EuclideanSpace.single i 1)) = β from
      funext fun z => (hβ z).2 i hi]

variable {k : ℕ}

/-! ### Descent -/

/-- The form with values in the adjoint bundle that comes from a form on three-space. -/
def descended (β : R3 → R3 [⋀^Fin k]→L[ℝ] (R1 × E₀)) (p : bundle.E) :
    R3 [⋀^Fin k]→L[ℝ] (R1 × E₀) :=
  β (dilate (FlatTorus.lift (Total.point p)))

theorem descended_eq {β : R3 → R3 [⋀^Fin k]→L[ℝ] (R1 × E₀)} (hβ : IsTwistedPeriodic β)
    {p : bundle.E} {z : R3} (h : Total.point p = FlatTorus.proj (halve z)) :
    descended β p = β z :=
  hβ.eq_of_proj_halve_eq (by rw [halve_dilate, FlatTorus.proj_lift, h])

theorem descended_equivariant {β : R3 → R3 [⋀^Fin k]→L[ℝ] (R1 × E₀)} (hβ : IsTwistedPeriodic β)
    (g : CircleFlip) (p : bundle.E) (v : Fin k → R3) :
    descended β (op g • p) v =
      LieGroup.adjoint groupModel CircleFlip g⁻¹ (descended β p v) := by
  refine Eq.trans ?_ (adjoint_eq g⁻¹ (descended β p v)).symm
  rw [sign_inv]
  set z := dilate (FlatTorus.lift (Total.point p))
  have hz : Total.point p = FlatTorus.proj (halve z) := by
    rw [halve_dilate, FlatTorus.proj_lift]
  have hpt : Total.point (op g • p : bundle.E) = Total.point p + shift g.sign := rfl
  show descended β (op g • p) v = signOf g.sign • descended β p v
  rcases Int.units_eq_one_or g.sign with he | he <;> rw [he] at hpt ⊢
  · rw [descended_eq hβ (p := op g • p) (z := z) (by rw [hpt, shift_one, add_zero, hz])]
    simp [signOf, descended, z]
  · rw [descended_eq hβ (p := op g • p) (z := z + axis₀) (by
      rw [hpt, shift_neg_one, hz, map_add, FlatTorus.proj_add, halfPoint]
      congr 2
      ext i
      rw [halve_apply]
      fin_cases i <;> norm_num [axis₀]), (hβ z).1]
    simp [signOf, descended, z]

/-- Near a point a parallel section is a translate of the halving map. -/
theorem exists_eventually_point_eq {W : Set T3} {s : T3 → bundle.E}
    (hs : IsParallelSection connection W s) {z₀ : R3} (hz₀ : FlatTorus.proj z₀ ∈ W) :
    ∃ c : R3, ∀ᶠ z in 𝓝 z₀, Total.point (s (FlatTorus.proj z)) =
      FlatTorus.proj (halve (z + c)) := by
  set c : R3 := dilate (FlatTorus.lift (Total.point (s (FlatTorus.proj z₀)))) - z₀
  refine ⟨c, ?_⟩
  have hfib : double (Total.point (s (FlatTorus.proj z₀))) = FlatTorus.proj z₀ :=
    (hs.2.2 _ hz₀).1
  have hc : FlatTorus.proj c = 0 := by
    have h := FlatTorus.proj_add c z₀
    rw [sub_add_cancel, ← double_proj, FlatTorus.proj_lift, hfib] at h
    exact add_eq_right.1 h.symm
  set d : R3 → T3 := fun z =>
    Total.point (s (FlatTorus.proj z)) - FlatTorus.proj (halve (z + c))
  have hW : FlatTorus.proj ⁻¹' W ∈ 𝓝 z₀ :=
    FlatTorus.continuous_proj.continuousAt.preimage_mem_nhds (hs.1.mem_nhds hz₀)
  have hd : ContinuousAt d z₀ :=
    ((contMDiff_point.continuous.continuousAt.comp
      ((hs.2.1.continuousOn.continuousAt (hs.1.mem_nhds hz₀)).comp
        FlatTorus.continuous_proj.continuousAt))).sub
      (FlatTorus.continuous_proj.comp (halve.continuous.comp
        (continuous_id.add continuous_const))).continuousAt
  have hd0 : d z₀ = 0 := by
    show _ - FlatTorus.proj (halve (z₀ + c)) = 0
    rw [add_sub_cancel, halve_dilate, FlatTorus.proj_lift, sub_self]
  filter_upwards [hd.preimage_mem_nhds (isOpen_ne.mem_nhds (hd0 ▸ halfPoint_ne_zero.symm)), hW]
    with z hz hzW
  have he : double (Total.point (s (FlatTorus.proj z))) =
      double (FlatTorus.proj (halve (z + c))) := by
    rw [double_proj, dilate_halve, FlatTorus.proj_add, hc, add_zero]
    exact (hs.2.2 _ hzW).1
  exact (eq_or_eq_add_halfPoint he).resolve_right fun h' =>
    hz (show d z = halfPoint from sub_eq_iff_eq_add'.2 h')

theorem exists_eventually_sectionForm_descended {β : R3 → R3 [⋀^Fin k]→L[ℝ] (R1 × E₀)}
    (hβ : IsTwistedPeriodic β) {W : Set T3} {s : T3 → bundle.E}
    (hs : IsParallelSection connection W s) {z₀ : R3} (hz₀ : FlatTorus.proj z₀ ∈ W) :
    ∃ c : R3, Total.point (s (FlatTorus.proj z₀)) = FlatTorus.proj (halve (z₀ + c)) ∧
      FlatTorus.pullback (sectionForm (descended β) s) =ᶠ[𝓝 z₀] fun z => β (z + c) := by
  obtain ⟨c, hc⟩ := exists_eventually_point_eq hs hz₀
  exact ⟨c, hc.self_of_nhds, hc.mono fun z hz => descended_eq hβ hz⟩

theorem isAdjointForm_descended {β : R3 → R3 [⋀^Fin k]→L[ℝ] (R1 × E₀)}
    (hβ : IsTwistedPeriodic β) (hsm : ContDiff ℝ ∞ β) :
    IsAdjointForm connection (descended β) := by
  refine ⟨descended_equivariant hβ, fun W s hs x₀ => ?_⟩
  refine ContDiffOn.congr (fun z hz => ?_) fun z hz =>
    FlatTorus.formInChart_eq_pullback x₀ (sectionForm (descended β) s) hz.1
  have hzW : FlatTorus.proj z ∈ W := by
    rw [← FlatTorus.extChartAt_symm_apply x₀ z]
    exact hz.2
  obtain ⟨c, -, hc⟩ := exists_eventually_sectionForm_descended hβ hs hzW
  exact ((hsm.comp (contDiff_id.add contDiff_const)).contDiffAt.congr_of_eventuallyEq
    hc).contDiffWithinAt

theorem isTwistedDeriv_descended {β : R3 → R3 [⋀^Fin k]→L[ℝ] (R1 × E₀)}
    (hβ : IsTwistedPeriodic β) :
    IsTwistedDeriv connection (descended β) (descended (_root_.extDeriv β)) := by
  intro W s hs x hx
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective x
  obtain ⟨c, hpt, hc⟩ := exists_eventually_sectionForm_descended hβ hs hx
  refine (descended_eq hβ.extDeriv hpt).trans ?_
  refine Eq.trans ?_ (congrFun (FlatTorus.pullback_extDeriv
    (sectionForm (descended β) s)) z).symm
  rw [hc.extDeriv_eq, _root_.extDeriv, _root_.extDeriv, fderiv_comp_add_right]

/-! ### Pulling back -/

/-- The form on three-space that comes from a form with values in the adjoint bundle. -/
def pulled (η : bundle.E → R3 [⋀^Fin k]→L[ℝ] (R1 × E₀)) (y : R3) :
    R3 [⋀^Fin k]→L[ℝ] (R1 × E₀) :=
  η (Total.mk (FlatTorus.proj (halve y)) 0)

/-- The reflection. -/
def reflection : CircleFlip := CircleFlip.mk 0 (-1)

theorem isTwistedPeriodic_pulled {η : bundle.E → R3 [⋀^Fin k]→L[ℝ] (R1 × E₀)}
    (hη : IsAdjointForm connection η) : IsTwistedPeriodic (pulled η) := by
  refine fun y => ⟨?_, fun i hi => ?_⟩
  · have hpt : (op reflection • (Total.mk (FlatTorus.proj (halve y)) 0 : bundle.E) : bundle.E) =
        Total.mk (FlatTorus.proj (halve (y + axis₀))) 0 := by
      refine Total.ext ?_ (show (((-1 : ℤˣ)) : ℤ) • ((0 : T1) + 0) = 0 by simp)
      show FlatTorus.proj (halve y) + shift (-1) = _
      rw [shift_neg_one, halfPoint, ← FlatTorus.proj_add, map_add]
      congr 2
      ext i
      rw [halve_apply]
      fin_cases i <;> norm_num [axis₀]
    ext1 v
    show η (Total.mk (FlatTorus.proj (halve (y + axis₀))) 0) v = -(pulled η y v)
    have h := hη.1 reflection (Total.mk (FlatTorus.proj (halve y)) 0) v
    refine ((congrArg (fun p : bundle.E => η p v) hpt).symm.trans h).trans
      ((adjoint_eq reflection⁻¹ (pulled η y v)).trans ?_)
    show signOf (-1) • pulled η y v = _
    simp [signOf]
  · show η _ = η _
    congr 2
    rw [map_add, FlatTorus.proj_add, show halve (EuclideanSpace.single i 1) =
      0 + EuclideanSpace.single i 1 by
        ext j
        rw [halve_apply]
        by_cases hj : j = 0
        · subst hj; simp [Ne.symm hi]
        · simp [hj],
      FlatTorus.proj_add_single_one, FlatTorus.proj_zero, add_zero]

theorem adjointForm_turn_eq {η : bundle.E → R3 [⋀^Fin k]→L[ℝ] (R1 × E₀)}
    (hη : IsAdjointForm connection η) (q : T3) (w : T1) :
    η (Total.mk q w) = η (Total.mk q 0) := by
  ext1 v
  have hpt : (op (CircleFlip.mk w 1) • (Total.mk q 0 : bundle.E) : bundle.E) = Total.mk q w :=
    Total.ext (show q + shift 1 = q by rw [shift_one, add_zero])
      (show ((1 : ℤˣ) : ℤ) • ((0 : T1) + w) = w by simp)
  have h := hη.1 (CircleFlip.mk w 1) (Total.mk q 0) v
  refine ((congrArg (fun p : bundle.E => η p v) hpt).symm.trans h).trans
    ((adjoint_eq (CircleFlip.mk w 1)⁻¹ (η (Total.mk q 0) v)).trans ?_)
  show signOf 1 • η (Total.mk q 0) v = _
  simp [signOf]

theorem descended_pulled {η : bundle.E → R3 [⋀^Fin k]→L[ℝ] (R1 × E₀)}
    (hη : IsAdjointForm connection η) : descended (pulled η) = η := by
  funext p
  show η (Total.mk (FlatTorus.proj (halve (dilate (FlatTorus.lift (Total.point p))))) 0) = η p
  rw [halve_dilate, FlatTorus.proj_lift, ← adjointForm_turn_eq hη _ (Total.turn p)]
  rfl

/-- Near each point a form with values in the adjoint bundle is pulled back from its expression
along a parallel section. -/
theorem exists_local_section (η : bundle.E → R3 [⋀^Fin k]→L[ℝ] (R1 × E₀)) (y₀ : R3) :
    ∃ (W : Set T3) (s : T3 → bundle.E), IsParallelSection connection W s ∧
      FlatTorus.proj y₀ ∈ W ∧ s (FlatTorus.proj y₀) = Total.mk (FlatTorus.proj (halve y₀)) 0 ∧
      pulled η =ᶠ[𝓝 y₀] FlatTorus.pullback (sectionForm η s) := by
  set b := FlatTorus.proj y₀
  have hfib : ∀ z, double (FlatTorus.proj (halve z)) = FlatTorus.proj z := fun z => by
    rw [double_proj, dilate_halve]
  have hb : double (FlatTorus.proj (halve y₀)) ∈ (extChartAt (𝓡 3) b).source := by
    rw [hfib]
    exact mem_extChartAt_source b
  set e := sheet b (FlatTorus.proj (halve y₀))
  set s : T3 → bundle.E := fun x => Total.mk (branch b x + shift e) 0
  have hW : IsOpen (extChartAt (𝓡 3) b).source := isOpen_extChartAt_source b
  have hsm : ContMDiffOn (𝓡 3) totalModel ∞ s (extChartAt (𝓡 3) b).source :=
    ((contMDiff_add_torus 3).comp_contMDiffOn
      ((contMDiffOn_branch b).prodMk contMDiffOn_const)).prodMk contMDiffOn_const
  have hev : ∀ᶠ z in 𝓝 y₀, FlatTorus.proj (halve z) =
      branch b (FlatTorus.proj z) + shift e := by
    have hc : ContinuousAt (fun z => FlatTorus.proj (halve z)) y₀ :=
      (FlatTorus.continuous_proj.comp halve.continuous).continuousAt
    filter_upwards [hc.eventually (eventually_sheet_eq hb),
      FlatTorus.continuous_proj.continuousAt.preimage_mem_nhds
        (hW.mem_nhds (mem_extChartAt_source b))] with z hz hzW
    have h := eq_branch_add_sheet (b := b) (q := FlatTorus.proj (halve z))
      (by rw [hfib]; exact hzW)
    rwa [hfib, hz] at h
  refine ⟨_, s, ⟨hW, hsm, fun x hx => ⟨?_, fun v => ?_⟩⟩, mem_extChartAt_source b, ?_, ?_⟩
  · show double (branch b x + shift e) = x
    rw [double_add_shift, double_branch hx]
  · have h1 := (hasMFDerivAt_totalTurn (s x)).comp x
      ((hsm.contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := congrArg (fun L : R3 →L[ℝ] R1 => L v)
      (h1.mfderiv.symm.trans (hasMFDerivAt_const (0 : T1) x).mfderiv)
    refine Prod.ext ?_ (Subsingleton.elim (α := E₀) _ _)
    exact h3
  · exact Total.ext hev.self_of_nhds.symm rfl
  · exact hev.mono fun z hz => congrArg η (Total.ext hz rfl)

theorem contDiff_pulled {η : bundle.E → R3 [⋀^Fin k]→L[ℝ] (R1 × E₀)}
    (hη : IsAdjointForm connection η) : ContDiff ℝ ∞ (pulled η) := by
  refine contDiff_iff_contDiffAt.2 fun y₀ => ?_
  obtain ⟨W, s, hs, hy₀, -, hev⟩ := exists_local_section η y₀
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  set b := FlatTorus.proj y₀
  set y₁ := extChartAt (𝓡 3) b b
  have hy₁ : FlatTorus.proj y₁ = b := FlatTorus.proj_extChartAt b (mem_extChartAt_source b)
  have hnhds : (extChartAt (𝓡 3) b).target ∩ (extChartAt (𝓡 3) b).symm ⁻¹' W ∈ 𝓝 y₁ := by
    refine Filter.inter_mem (extChartAt_target_mem_nhds b) ?_
    rw [show ((extChartAt (𝓡 3) b).symm : R3 → T3) = FlatTorus.proj from
      funext (FlatTorus.extChartAt_symm_apply b)]
    exact FlatTorus.continuous_proj.continuousAt.preimage_mem_nhds (hs.1.mem_nhds (by rwa [hy₁]))
  have h1 : ContDiffAt ℝ ∞ (FlatTorus.pullback (sectionForm η s)) y₁ := by
    refine ((hη.2 W s hs b).contDiffAt hnhds).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with w hw
    exact (FlatTorus.formInChart_eq_pullback b (sectionForm η s) hw.1).symm
  have h2 : FlatTorus.pullback (sectionForm η s) =
      fun w => FlatTorus.pullback (sectionForm η s) (w + (y₁ - y₀)) :=
    funext fun w => (FlatTorus.pullback_add_of_proj_eq _ hy₁.symm w).symm
  have h4 : ContDiffAt ℝ ∞ (FlatTorus.pullback (sectionForm η s)) (y₀ + (y₁ - y₀)) := by
    simpa using h1
  rw [h2]
  exact ContDiffAt.comp (g := FlatTorus.pullback (sectionForm η s))
    (f := fun w : R3 => w + (y₁ - y₀)) y₀ h4 (contDiff_id.add contDiff_const).contDiffAt

theorem extDeriv_pulled {η : bundle.E → R3 [⋀^Fin k]→L[ℝ] (R1 × E₀)}
    {ζ : bundle.E → R3 [⋀^Fin (k + 1)]→L[ℝ] (R1 × E₀)}
    (hd : IsTwistedDeriv connection η ζ) : _root_.extDeriv (pulled η) = pulled ζ := by
  funext y₀
  obtain ⟨W, s, hs, hy₀, hsy, hev⟩ := exists_local_section η y₀
  have h := hd W s hs _ hy₀
  rw [hsy] at h
  rw [hev.extDeriv_eq]
  exact (congrFun (FlatTorus.pullback_extDeriv (sectionForm η s)) y₀).symm.trans h.symm

/-! ### Acyclicity -/

theorem eq_zero_of_closed {η : bundle.E → R3 [⋀^Fin 0]→L[ℝ] (R1 × E₀)}
    (hη : IsAdjointForm connection η) (hc : IsTwistedDeriv connection η 0) : η = 0 := by
  have hd := (contDiff_pulled hη).differentiable (by simp)
  have hf : ∀ y, fderiv ℝ (pulled η) y = 0 := fun y => by
    ext1 u
    ext1 w
    have h0 : _root_.extDeriv (pulled η) y = 0 := congrFun (extDeriv_pulled hc) y
    have h := congrArg (fun L : R3 [⋀^Fin 1]→L[ℝ] (R1 × E₀) => L ![u]) h0
    simp only [_root_.extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply] at h
    rw [Subsingleton.elim w (Fin.removeNth (0 : Fin 1) ![u])]
    simpa using h
  have hzero : ∀ y, pulled η y = 0 := fun y => by
    have h1 := is_const_of_fderiv_eq_zero hd hf (y + axis₀) y
    rw [((isTwistedPeriodic_pulled hη) y).1] at h1
    linear_combination (norm := module) (-(1 / 2) : ℝ) • h1
  rw [← descended_pulled hη]
  exact funext fun p => hzero _

theorem exists_primitive_of_closed {η : bundle.E → R3 [⋀^Fin (k + 1)]→L[ℝ] (R1 × E₀)}
    (hη : IsAdjointForm connection η) (hc : IsTwistedDeriv connection η 0) :
    ∃ ζ : bundle.E → R3 [⋀^Fin k]→L[ℝ] (R1 × E₀),
      IsAdjointForm connection ζ ∧ IsTwistedDeriv connection ζ η := by
  set α := pulled η
  have hα : IsTwistedPeriodic α := isTwistedPeriodic_pulled hη
  have hsm : ContDiff ℝ ∞ α := contDiff_pulled hη
  set γ : R3 → R3 [⋀^Fin k]→L[ℝ] (R1 × E₀) :=
    (-2 : ℝ)⁻¹ • ConvexPrimitive.translationPrimitive axis₀ α
  have hγ : IsTwistedPeriodic γ := fun y => ⟨by
      simp only [γ, Pi.smul_apply, ConvexPrimitive.translationPrimitive]
      rw [← smul_neg, ← intervalIntegral.integral_neg]
      refine congrArg _ (intervalIntegral.integral_congr fun t _ => ?_)
      show (α (y + axis₀ + t • axis₀)).curryLeft axis₀ = -(α (y + t • axis₀)).curryLeft axis₀
      rw [add_right_comm, (hα _).1]
      ext1 v
      rfl,
    fun i hi => by
      simp only [γ, Pi.smul_apply, ConvexPrimitive.translationPrimitive]
      refine congrArg _ (intervalIntegral.integral_congr fun t _ => ?_)
      show (α (y + EuclideanSpace.single i 1 + t • axis₀)).curryLeft axis₀ = _
      rw [add_right_comm, (hα _).2 i hi]⟩
  have hγs : ContDiff ℝ ∞ γ := by
    rw [← contDiffOn_univ]
    exact ((ConvexPrimitive.contDiffOn_translationPrimitive (w := axis₀) convex_univ
      uniqueDiffOn_univ (fun _ _ => mem_univ _) hsm.contDiffOn).const_smul (-2 : ℝ)⁻¹).congr
        fun _ _ => rfl
  refine ⟨descended γ, isAdjointForm_descended hγ hγs, ?_⟩
  have hd := isTwistedDeriv_descended hγ
  have he : _root_.extDeriv γ = α := funext fun y => by
    have h := ConvexPrimitive.extDerivWithin_translationPrimitive (S := univ) (w := axis₀)
      convex_univ uniqueDiffOn_univ (fun _ _ => mem_univ _) hsm.contDiffOn
      (fun x _ => by rw [extDerivWithin_univ, extDeriv_pulled hc]; rfl) (mem_univ y)
    rw [extDerivWithin_univ, (hα y).1] at h
    rw [show γ = (-2 : ℝ)⁻¹ • ConvexPrimitive.translationPrimitive axis₀ α from rfl,
      extDeriv_smul, h]
    module
  rwa [he, descended_pulled hη] at hd

/-- The connection of the half twisted bundle is acyclic. -/
theorem isAcyclic_connection : IsAcyclic connection :=
  ⟨fun _ hη hc => eq_zero_of_closed hη hc, fun _ _ hη hc => exists_primitive_of_closed hη hc⟩

/-- The inner product of the rotation parts, a bilinear form on the Lie algebra. -/
def adInnerForm : LinearMap.BilinForm ℝ (R1 × E₀) :=
  (innerₗ R1).compl₁₂ (LinearMap.fst ℝ R1 E₀) (LinearMap.fst ℝ R1 E₀)

theorem adInnerForm_apply (x y : R1 × E₀) : adInnerForm x y = inner ℝ x.1 y.1 := rfl

theorem adInnerForm_innerProduct : adInnerForm.IsSymm ∧ (∀ x, x ≠ 0 → 0 < adInnerForm x x) ∧
    IsInvariantUnderAdjointAction groupModel CircleFlip adInnerForm := by
  refine ⟨⟨fun x y => ?_⟩, fun x hx => ?_, fun g x y => ?_⟩
  · exact (adInnerForm_apply x y).trans ((real_inner_comm _ _).trans (adInnerForm_apply y x).symm)
  · rw [adInnerForm_apply, real_inner_self_pos]
    exact fun h => hx (Prod.ext h (Subsingleton.elim (α := E₀) _ _))
  · show adInnerForm (@id (R1 × E₀) (LieGroup.adjoint groupModel CircleFlip g x))
      (@id (R1 × E₀) (LieGroup.adjoint groupModel CircleFlip g y)) = _
    rw [adjoint_eq, adjoint_eq]
    show inner ℝ (signOf g.sign • (@id (R1 × E₀) x).1) (signOf g.sign • (@id (R1 × E₀) y).1) = _
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← signOf_mul,
      Int.units_mul_self]
    simp [signOf]
    rfl

/-- The odd function `cos (π y₀)` times a vector is a section of the adjoint bundle that is not
zero. -/
theorem exists_nonzero_section :
    ∃ η : bundle.E → R3 [⋀^Fin 0]→L[ℝ] (R1 × E₀), IsAdjointForm connection η ∧ η ≠ 0 := by
  set b : R1 × E₀ := (EuclideanSpace.single (0 : Fin 1) (1 : ℝ), 0)
  set β : R3 → R3 [⋀^Fin 0]→L[ℝ] (R1 × E₀) := fun y =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ R3 (Fin 0) (Real.cos (Real.pi * y 0) • b)
  have hβ : IsTwistedPeriodic β := fun y => ⟨by
      ext1 v
      show Real.cos (Real.pi * (y + axis₀) 0) • b = -(Real.cos (Real.pi * y 0) • b)
      rw [show (y + axis₀) 0 = y 0 + 1 by simp [axis₀], mul_add, mul_one, Real.cos_add_pi,
        neg_smul],
    fun i hi => by
      ext1 v
      show Real.cos (Real.pi * (y + EuclideanSpace.single i (1 : ℝ) : R3) 0) • b =
        Real.cos (Real.pi * y 0) • b
      rw [show (y + EuclideanSpace.single i (1 : ℝ) : R3) 0 = y 0 by simp [Ne.symm hi]]⟩
  have hs : ContDiff ℝ ∞ β := by
    have h : ContDiff ℝ ∞ fun y : R3 =>
        Real.cos (Real.pi * y 0) • b :=
      ((Real.contDiff_cos.comp (contDiff_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)).smul contDiff_const)
    exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ R3 (R1 × E₀) (Fin 0)
      ).toLinearIsometry.toContinuousLinearMap.contDiff.comp h
  refine ⟨descended β, isAdjointForm_descended hβ hs, fun h => ?_⟩
  have h0 := congrFun h (Total.mk (FlatTorus.proj (halve (0 : R3))) 0)
  replace h0 : β 0 = 0 := ((descended_eq hβ (z := 0) rfl).symm.trans h0).trans rfl
  have h1 := congrArg (fun L : R3 [⋀^Fin 0]→L[ℝ] (R1 × E₀) => (L ![]).1 0) h0
  simp [β, b] at h1

end Gauge.HalfTwistTorus

end
