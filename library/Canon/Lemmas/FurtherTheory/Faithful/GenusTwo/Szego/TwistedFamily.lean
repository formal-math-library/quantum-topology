/-
The constant term of the Szegő kernels with a second pole at all points and in families.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.TwoPolesNear
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.TwistedDiagonal

/-!
# A field of twisted holomorphic forms near the theta divisor

The trace-free part of the constant term of the kernel with a second pole is holomorphic also at the
points of the separating pair, and smooth in families of flat bundles, whether they have spinors or
not.

## Main results

* `FurtherTheory.Faithful.IsSeparatingPair.analyticAt_twistedDiagonal`,
  `FurtherTheory.Faithful.IsSeparatingPair.trace_twistedDiagonal`,
  `FurtherTheory.Faithful.IsSeparatingPair.twistedDiagonal_moebius`: its properties.
* `FurtherTheory.Faithful.IsSpinorFamily.isSmoothWithin_twistedDiagonal`: its smoothness.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ContDiff MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

/-- Removing the singularities of a family of functions. -/
theorem eventually_regularise_eq {E V : Type*} [TopologicalSpace E] [TopologicalSpace V] [T2Space V]
    [Nonempty V] {R : Set E} {x₀ : E} {z₀ : ℂ} {f : E → ℂ → V} {G : E × ℂ → V}
    (hG : ∀ᶠ y in 𝓝 (x₀, z₀), ContinuousAt G y)
    (hfG : ∀ᶠ y in 𝓝[R ×ˢ univ] (x₀, z₀), y.2 ≠ z₀ → f y.1 y.2 = G y) :
    ∀ᶠ y in 𝓝[R ×ˢ univ] (x₀, z₀), regularise (f y.1) y.2 = G y := by
  rw [nhdsWithin_prod_eq, nhdsWithin_univ] at hfG
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 hfG
  have h1 : ∀ᶠ y : E × ℂ in 𝓝[R ×ˢ univ] (x₀, z₀), P y.1 := by
    rw [nhdsWithin_prod_eq]
    exact tendsto_fst.eventually hP
  have h2 : ∀ᶠ y : E × ℂ in 𝓝 (x₀, z₀), ∀ᶠ z in 𝓝 y.2, Q z :=
    Tendsto.eventually (f := Prod.snd) (continuousAt_snd (p := (x₀, z₀))) hQ.eventually_nhds
  filter_upwards [h1, h2.filter_mono nhdsWithin_le_nhds, hG.filter_mono nhdsWithin_le_nhds]
    with y hy1 hy2 hy3
  refine regularise_eq (g := fun z => G (y.1, z)) ?_
    (ContinuousAt.comp (x := y.2) (f := fun z : ℂ => (y.1, z)) hy3 (by fun_prop))
  have h3 : ∀ᶠ z in 𝓝[≠] y.2, z ≠ z₀ := by
    by_cases h4 : y.2 = z₀
    · rw [h4]
      exact self_mem_nhdsWithin
    · exact (isOpen_ne.eventually_mem h4).filter_mono nhdsWithin_le_nhds
  filter_upwards [hy2.filter_mono nhdsWithin_le_nhds, h3] with z hz hz' using hPQ hy1 hz hz'

variable {Γ : Type*} [Group Γ] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : Set E}
  {x₀ : E} {ι : E → Γ →* SL(2, ℝ)} {ρ : E → Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
  {T : E → ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {p q z w : ℂ}

namespace IsSpinorFamily

/-- Near `p` the other points are off the orbits of `p` and `q`. -/
theorem eventually_moebius_ne (h : IsSpinorFamily R x₀ ι ρ)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι x₀ γ) z = z → γ = 1)
    (hp : p ∈ upperHalfPlaneSet) (hq : q ∈ upperHalfPlaneSet)
    (hqp : ∀ γ, moebius (ι x₀ γ) q ≠ p) : ∀ᶠ y in 𝓝[R ×ˢ univ] (x₀, p), y.2 ≠ p →
      y.2 ∈ upperHalfPlaneSet ∧ (∀ γ, moebius (ι y.1 γ) q ≠ y.2) ∧
        ∀ γ, moebius (ι y.1 γ) y.2 ≠ p := by
  obtain ⟨m, j, hf, -⟩ := h.exists_isFactorFamily
  have t : ∀ {f g : ℂ → ℂ}, Continuous f → Continuous g →
      Tendsto (fun y : E × ℂ => ((y.1, f y.2), g y.2)) (𝓝[R ×ˢ univ] (x₀, p))
        (𝓝[(R ×ˢ univ) ×ˢ univ] ((x₀, f p), g p)) := fun hf hg =>
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Continuous.tendsto (by fun_prop) (x₀, p)).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun y hy => ⟨⟨hy.1, mem_univ _⟩, mem_univ _⟩)
  filter_upwards [
    (t (g := fun _ => p) continuous_id continuous_const).eventually (hf.eventually_moebius_ne hp hp
      fun γ hγ e => hγ (hfree γ p hp e)),
    (t (f := fun _ => q) continuous_const continuous_id).eventually
      (hf.eventually_forall_moebius_ne hq hp hqp),
    nhdsWithin_le_nhds ((continuousAt_snd (p := (x₀, p))).eventually
      (isOpen_upperHalfPlaneSet.eventually_mem hp))] with y hyp hyq hyH hne
  refine ⟨hyH, hyq, fun γ => ?_⟩
  by_cases hγ : γ = 1
  · rwa [hγ, map_one, moebius_one hyH]
  · exact hyp γ hγ

/-- Near `p` the trace-free part of the constant term extends smoothly. -/
theorem exists_szegoDiagonal_left (h : IsSpinorFamily R x₀ ι ρ)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι x₀ γ) z = z → γ = 1)
    (hpq : IsSeparatingPair (ι x₀) (ρ x₀) p q)
    (hT : ∀ᶠ x in 𝓝[R] x₀, IsTwistedKernel (ι x) (ρ x) p q (T x)) :
    ∃ G : E × ℂ → Matrix (Fin 2) (Fin 2) ℂ, ContDiffAt ℝ ∞ G (x₀, p) ∧
      ∀ᶠ y in 𝓝[R ×ˢ univ] (x₀, p), y.2 ≠ p → traceFreePart (szegoDiagonal (T y.1) y.2) = G y := by
  obtain ⟨m, j, hj, hjR⟩ := h.exists_isTwistFamily hfree hpq
  have hp := hpq.left_mem
  have hq := hpq.right_mem
  obtain ⟨U, c, F, ⟨G, hG, hFG⟩, hU⟩ := hj.exists_isTwoPoleForm_left
  obtain ⟨N, -, -, hN⟩ := hj.isFactorFamily.exists_isCompact
  have t1 : Tendsto Prod.fst (𝓝[R ×ˢ (univ : Set ℂ)] (x₀, p)) (𝓝[R] x₀) := by
    rw [nhdsWithin_prod_eq]; exact tendsto_fst
  refine ⟨fun y => traceFreePart (G y), (traceFreePart.restrictScalars ℝ).contDiff.contDiffAt.comp
    _ hG, ?_⟩
  filter_upwards [hFG, hU, t1.eventually hN, t1.eventually hT,
    t1.eventually (h.eventually_isSeparatingPair hfree hpq), self_mem_nhdsWithin,
    h.eventually_moebius_ne hfree hp hq hpq.moebius_ne] with y hy hyU hyN hyT hypq hyR hyo hne
  obtain ⟨hyH, hyq, hwp⟩ := hyo hne
  obtain ⟨b, hb⟩ := hyT.exists_isTwoPoleForm y.2 hyH hyq hwp
  have h1 : IsTwoPoleForm (ι y.1) (spinorFactor (ι y.1) (ρ y.1)) q (c y) y.2 (U y) :=
    hjR y.1 hyR.1 ▸ hyU.1.1
  have h2 := (hb.eq h1 differentiableOn_spinorFactor hyN.1 hypq.hasNoTwistedForm hp hq hyH
    hypq.moebius_ne hwp hyq ((hyT.apply_left _ hyH hyq hwp).trans hyU.1.2.symm)).2
  have h3 : Tendsto (fun z => T y.1 z y.2 - (z - y.2)⁻¹ • 1) (𝓝[≠] y.2)
      (𝓝 (F y + (y.2 - p)⁻¹ • 1)) := by
    refine (hyU.2 hne).congr' ?_
    filter_upwards [hypq.eventually_nhdsNE_moebius_ne hyN.1 hyH,
      Faithful.eventually_moebius_ne hyN.1 hyH hyH] with z hz hz'
    rw [h2 z hz.1 hz.2.1 (moebius_ne_of_forall_ne hyH hz'.2)]
  rw [szegoDiagonal, h3.limUnder_eq, map_add, traceFreePart_smul_one, add_zero, hy]

/-- Off the orbits the trace-free part of the constant term is smooth. -/
theorem exists_szegoDiagonal (h : IsSpinorFamily R x₀ ι ρ)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι x₀ γ) z = z → γ = 1)
    (hpq : IsSeparatingPair (ι x₀) (ρ x₀) p q)
    (hT : ∀ᶠ x in 𝓝[R] x₀, IsTwistedKernel (ι x) (ρ x) p q (T x)) (hz : z ∈ upperHalfPlaneSet)
    (hqz : ∀ γ, moebius (ι x₀ γ) q ≠ z) (hzp : ∀ γ, moebius (ι x₀ γ) z ≠ p) :
    ∃ G : E × ℂ → Matrix (Fin 2) (Fin 2) ℂ, ContDiffAt ℝ ∞ G (x₀, z) ∧
      ∀ᶠ y in 𝓝[R ×ˢ univ] (x₀, z), traceFreePart (szegoDiagonal (T y.1) y.2) = G y := by
  obtain ⟨B, hB, hTB⟩ := h.exists_contDiffAt_twistedKernel hfree hpq hT hz hqz hzp
  have hB' := contDiffAt_of_entries hB
  have hc : Continuous fun y : E × ℂ => (y.1, y.2, y.2) := by fun_prop
  refine ⟨fun y => traceFreePart (B (y.1, y.2, y.2)), (traceFreePart.restrictScalars
    ℝ).contDiff.contDiffAt.comp _ (hB'.comp (x₀, z) (f := fun y : E × ℂ => (y.1, y.2, y.2))
      (by fun_prop)), ?_⟩
  rw [nhdsWithin_prod_eq, nhdsWithin_univ] at hTB
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 hTB
  have h1 : ∀ᶠ y : E × ℂ in 𝓝[R ×ˢ univ] (x₀, z), P y.1 := by
    rw [nhdsWithin_prod_eq]
    exact tendsto_fst.eventually hP
  have h2 : ∀ᶠ y : E × ℂ in 𝓝 (x₀, z), ∀ᶠ v in 𝓝 (y.2, y.2), Q v :=
    Tendsto.eventually (f := fun y : E × ℂ => (y.2, y.2)) (l₂ := 𝓝 (z, z))
      (Continuous.tendsto (by fun_prop) (x₀, z)) hQ.eventually_nhds
  have h3 : ∀ᶠ y in 𝓝 (x₀, z, z), ContinuousAt B y :=
    ((hB'.of_le (m := 1) (by simp)).eventually (by simp)).mono fun y hy => hy.continuousAt
  filter_upwards [h1, h2.filter_mono nhdsWithin_le_nhds,
    (hc.continuousAt.eventually h3).filter_mono nhdsWithin_le_nhds] with y hy1 hy2 hy3
  have h4 : ContinuousAt (fun x : ℂ => (y.1, x, y.2)) y.2 := by fun_prop
  have h5 : ContinuousAt (fun x : ℂ => (x, y.2)) y.2 := by fun_prop
  rw [(szegoDiagonal_eq (B := fun x => B (y.1, x, y.2)) (ContinuousAt.comp_of_eq hy3 h4 rfl) ?_).2]
  filter_upwards [self_mem_nhdsWithin, (h5.eventually hy2).filter_mono nhdsWithin_le_nhds]
    with x hx hx' using hPQ hy1 hx' hx

/-- Near `q` the trace-free part of the constant term extends smoothly. -/
theorem exists_szegoDiagonal_right (h : IsSpinorFamily R x₀ ι ρ)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι x₀ γ) z = z → γ = 1)
    (hpq : IsSeparatingPair (ι x₀) (ρ x₀) p q)
    (hT : ∀ᶠ x in 𝓝[R] x₀, IsTwistedKernel (ι x) (ρ x) p q (T x)) :
    ∃ G : E × ℂ → Matrix (Fin 2) (Fin 2) ℂ, ContDiffAt ℝ ∞ G (x₀, q) ∧
      ∀ᶠ y in 𝓝[R ×ˢ univ] (x₀, q), y.2 ≠ q → traceFreePart (szegoDiagonal (T y.1) y.2) = G y := by
  have hp := hpq.left_mem
  have hq := hpq.right_mem
  have hqp := hpq.symm h.isProperCocompact hfree
  obtain ⟨m, j, hf, -⟩ := h.exists_isFactorFamily
  obtain ⟨N, -, -, hN⟩ := hf.exists_isCompact
  have hE := (h.eventually_isSeparatingPair hfree hpq).and
    (hN.and (hf.eventually_forall_eq_one hfree))
  set T' : E → ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun x =>
    Classical.epsilon (IsTwistedKernel (ι x) (ρ x) q p)
  have hT' : ∀ᶠ x in 𝓝[R] x₀, IsTwistedKernel (ι x) (ρ x) q p (T' x) := by
    filter_upwards [hE] with x hx
    exact Classical.epsilon_spec
      ((hx.1.symm hx.2.1.1 hx.2.2).exists_isTwistedKernel hx.2.1.1 hx.2.2)
  obtain ⟨G, hG, hGT⟩ := h.exists_szegoDiagonal_left hfree hqp hT'
  refine ⟨G, hG, ?_⟩
  have t1 : Tendsto Prod.fst (𝓝[R ×ˢ (univ : Set ℂ)] (x₀, q)) (𝓝[R] x₀) := by
    rw [nhdsWithin_prod_eq]; exact tendsto_fst
  filter_upwards [hGT, t1.eventually hE, t1.eventually hT, t1.eventually hT',
    h.eventually_moebius_ne hfree hq hp hqp.moebius_ne] with y hy hyE hyT hyT' hyo hne
  obtain ⟨hyH, hyp, hyq⟩ := hyo hne
  rw [← hy hne, hyT.traceFreePart_szegoDiagonal hyT' hyE.1 hyE.2.1.1 hyE.2.2 hyH
    (moebius_ne_of_forall_ne hq hyq) (moebius_ne_of_forall_ne hyH hyp)]

end IsSpinorFamily

section Static

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
  {T : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {p q x z : ℂ}

/-- The trace-free part of the constant term is a one-form. -/
theorem IsTwistedKernel.traceFreePart_moebius (hT : IsTwistedKernel ι ρ p q T)
    (hpq : IsSeparatingPair ι ρ p q) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) (γ : Γ)
    (hx : x ∈ upperHalfPlaneSet) : ∀ᶠ y in 𝓝[≠] x,
      traceFreePart (szegoDiagonal T (moebius (ι γ) y)) = automorphyFactor (ι γ) y ^ 2 •
        ((ρ γ).1 * traceFreePart (szegoDiagonal T y) * star (ρ γ).1) := by
  filter_upwards [hpq.eventually_nhdsNE_moebius_ne h hx] with y hy
  rw [hT.szegoDiagonal_moebius hpq h hfree γ hy.1 hy.2.1 hy.2.2, map_smul,
    traceFreePart_conj (Matrix.mem_unitaryGroup_iff.1 (ρ γ).2.1)]

/-- **The singularities are removable.** -/
theorem IsTwistedKernel.exists_analyticAt (hT : IsTwistedKernel ι ρ p q T)
    (hpq : IsSeparatingPair ι ρ p q) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hx : x ∈ upperHalfPlaneSet) : ∃ g : ℂ → Matrix (Fin 2) (Fin 2) ℂ, AnalyticAt ℂ g x ∧
      ∀ᶠ y in 𝓝[≠] x, traceFreePart (szegoDiagonal T y) = g y := by
  have hp := hpq.left_mem
  have hq := hpq.right_mem
  have hs := isSpinorFamily_const h ρ
  have hT0 : ∀ᶠ x in 𝓝[univ] (0 : ℝ), IsTwistedKernel ι ρ p q T := Eventually.of_forall fun _ => hT
  have hd : ∀ y ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) q ≠ y) → (∀ γ, moebius (ι γ) y ≠ p) →
      DifferentiableAt ℂ (fun y => traceFreePart (szegoDiagonal T y)) y := fun y hy hqy hyp => by
    obtain ⟨B, hB, -, hBT⟩ := hT.exists_eventually_eq hpq h hfree hy hqy hyp
    exact traceFreePart.differentiableAt.comp y ((DifferentiableAt.comp (g := B)
      (f := fun x => (x, x)) y hB (by fun_prop)).congr_of_eventuallyEq hBT)
  have key : ∀ {y}, y ∈ upperHalfPlaneSet → ∀ {G : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ},
      ContDiffAt ℝ ∞ G (0, y) → (∀ᶠ v in 𝓝[univ ×ˢ univ] ((0 : ℝ), y), v.2 ≠ y →
        traceFreePart (szegoDiagonal T v.2) = G v) → ∃ g : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
          AnalyticAt ℂ g y ∧ ∀ᶠ v in 𝓝[≠] y, traceFreePart (szegoDiagonal T v) = g v :=
    fun {y} hy {G} hG hGT => by
      have hc : ContinuousAt (fun v : ℂ => ((0 : ℝ), v)) y := by fun_prop
      rw [univ_prod_univ, nhdsWithin_univ] at hGT
      have h1 : ∀ᶠ v in 𝓝[≠] y, traceFreePart (szegoDiagonal T v) = G (0, v) :=
        eventually_nhdsWithin_iff.2 (hc.eventually hGT)
      refine ⟨fun v => G (0, v), analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
        (ContinuousAt.comp_of_eq hG.continuousAt hc rfl), h1⟩
      filter_upwards [eventually_nhdsNE_eventually_nhds_iff.2 h1,
        hpq.eventually_nhdsNE_moebius_ne h hy] with v hv hv'
      exact (hd v hv'.1 hv'.2.1 hv'.2.2).congr_of_eventuallyEq (hv.mono fun w hw => hw.symm)
  by_cases hqx : ∀ γ, moebius (ι γ) q ≠ x
  · by_cases hpx : ∀ γ, moebius (ι γ) p ≠ x
    · refine ⟨_, analyticAt_iff_eventually_differentiableAt.2 ?_, Eventually.of_forall fun _ => rfl⟩
      filter_upwards [hpq.eventually_moebius_ne h hx hqx (moebius_ne_of_forall_ne hx hpx)] with y hy
      exact hd y hy.1 hy.2.1 hy.2.2
    · push Not at hpx
      obtain ⟨γ, rfl⟩ := hpx
      obtain ⟨G, hG, hGT⟩ := hs.exists_szegoDiagonal_left hfree hpq hT0
      obtain ⟨g, hg, hgT⟩ := key hp hG hGT
      obtain ⟨g', hg', hgT', -⟩ := exists_analyticAt_moebius γ
        (hT.traceFreePart_moebius hpq h hfree γ hp) hp hg hgT
      exact ⟨g', hg', hgT'⟩
  · push Not at hqx
    obtain ⟨γ, rfl⟩ := hqx
    obtain ⟨G, hG, hGT⟩ := hs.exists_szegoDiagonal_right hfree hpq hT0
    obtain ⟨g, hg, hgT⟩ := key hq hG hGT
    obtain ⟨g', hg', hgT', -⟩ := exists_analyticAt_moebius γ
      (hT.traceFreePart_moebius hpq h hfree γ hq) hq hg hgT
    exact ⟨g', hg', hgT'⟩

/-- The field near a point. -/
theorem IsTwistedKernel.exists_twistedDiagonal_eq (hT : IsTwistedKernel ι ρ p q T)
    (hpq : IsSeparatingPair ι ρ p q) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hx : x ∈ upperHalfPlaneSet) : ∃ g : ℂ → Matrix (Fin 2) (Fin 2) ℂ, AnalyticAt ℂ g x ∧
      (∀ᶠ y in 𝓝[≠] x, traceFreePart (szegoDiagonal T y) = g y) ∧
        ∀ᶠ y in 𝓝 x, twistedDiagonal ι ρ p q y = g y := by
  obtain ⟨g, hg, hgT⟩ := hT.exists_analyticAt hpq h hfree hx
  refine ⟨g, hg, hgT, ?_⟩
  filter_upwards [regularise_eventuallyEq hgT (hg.eventually_analyticAt.mono fun _ h =>
    h.continuousAt), isOpen_upperHalfPlaneSet.eventually_mem hx] with y hy hyU
  rw [hT.twistedDiagonal_eq hpq h hyU, hy]

namespace IsSeparatingPair

variable (hpq : IsSeparatingPair ι ρ p q) (h : IsProperCocompact ι)
  (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) (hx : x ∈ upperHalfPlaneSet)
include hpq h hfree hx

/-- **The field is holomorphic.** -/
theorem analyticAt_twistedDiagonal : AnalyticAt ℂ (twistedDiagonal ι ρ p q) x := by
  obtain ⟨T, hT⟩ := hpq.exists_isTwistedKernel h hfree
  obtain ⟨g, hg, -, hgT⟩ := hT.exists_twistedDiagonal_eq hpq h hfree hx
  exact hg.congr (EventuallyEq.symm hgT)

/-- The field is trace-free. -/
theorem trace_twistedDiagonal : (twistedDiagonal ι ρ p q x).trace = 0 := by
  obtain ⟨T, hT⟩ := hpq.exists_isTwistedKernel h hfree
  obtain ⟨g, hg, hgT, hgd⟩ := hT.exists_twistedDiagonal_eq hpq h hfree hx
  have h1 : ContinuousAt (fun y => (g y).trace) x :=
    continuous_id.matrix_trace.continuousAt.comp hg.continuousAt
  rw [hgd.self_of_nhds]
  refine tendsto_nhds_unique (h1.tendsto.mono_left nhdsWithin_le_nhds) (Tendsto.congr' ?_
    (tendsto_const_nhds (f := 𝓝[≠] x)))
  filter_upwards [hgT] with y hy
  rw [← hy, trace_traceFreePart]

/-- **The field is a one-form** with values in the endomorphisms of the flat bundle. -/
theorem twistedDiagonal_moebius (γ : Γ) : twistedDiagonal ι ρ p q (moebius (ι γ) x) =
    automorphyFactor (ι γ) x ^ 2 • ((ρ γ).1 * twistedDiagonal ι ρ p q x * star (ρ γ).1) := by
  obtain ⟨T, hT⟩ := hpq.exists_isTwistedKernel h hfree
  obtain ⟨g, hg, hgT, hgd⟩ := hT.exists_twistedDiagonal_eq hpq h hfree hx
  obtain ⟨g', hg', hgT', he⟩ := exists_analyticAt_moebius γ
    (hT.traceFreePart_moebius hpq h hfree γ hx) hx hg hgT
  rw [hT.twistedDiagonal_eq hpq h (moebius_mem (ι γ) hx), regularise_eq hgT' hg'.continuousAt, he,
    hgd.self_of_nhds]

end IsSeparatingPair

end Static

namespace IsSpinorFamily

/-- Automorphy factors and representations of a family are smooth. -/
theorem isSmoothWithin_factor (h : IsSpinorFamily R x₀ ι ρ) (γ : Γ) (z : ℂ) :
    IsSmoothWithin (fun y : E × ℂ => automorphyFactor (ι y.1 γ) y.2) (R ×ˢ univ) (x₀, z) ∧
      IsSmoothWithin (fun y : E × ℂ => (ρ y.1 γ).1) (R ×ˢ univ) (x₀, z) := by
  choose M hM hMR using h.exists_matrix γ
  choose P hP hPR using h.exists_rep γ
  have h1 : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : E → V},
      ContDiffAt ℝ ∞ F x₀ → ContDiffAt ℝ ∞ (fun y : E × ℂ => F y.1) (x₀, z) := fun hF =>
    hF.comp (x₀, z) contDiffAt_fst
  refine ⟨⟨fun y => (M 1 0 y.1 : ℂ) * y.2 + M 1 1 y.1, ?_, ?_⟩, ⟨fun y => Matrix.of fun i k =>
    P i k y.1, contDiffAt_of_entries fun i k => h1 (hP i k), ?_⟩⟩
  · exact ((ofRealCLM.contDiff.contDiffAt.comp _ (h1 (hM 1 0))).mul contDiffAt_snd).add
      (ofRealCLM.contDiff.contDiffAt.comp _ (h1 (hM 1 1)))
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rw [automorphyFactor, hMR 1 0 y.1 hy.1, hMR 1 1 y.1 hy.1]
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact Matrix.ext fun i k => hPR i k y.1 hy.1

/-- **The field is smooth in families**, at every point of the half-plane. -/
theorem isSmoothWithin_twistedDiagonal (h : IsSpinorFamily R x₀ ι ρ)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι x₀ γ) z = z → γ = 1)
    (hpq : IsSeparatingPair (ι x₀) (ρ x₀) p q) (hz : z ∈ upperHalfPlaneSet) :
    IsSmoothWithin (fun y : E × ℂ => twistedDiagonal (ι y.1) (ρ y.1) p q y.2) (R ×ˢ univ)
      (x₀, z) := by
  have hp := hpq.left_mem
  have hq := hpq.right_mem
  obtain ⟨m, j, hf, -⟩ := h.exists_isFactorFamily
  obtain ⟨N, -, -, hN⟩ := hf.exists_isCompact
  have hE := (h.eventually_isSeparatingPair hfree hpq).and
    (hN.and (hf.eventually_forall_eq_one hfree))
  set T : E → ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun x =>
    Classical.epsilon (IsTwistedKernel (ι x) (ρ x) p q)
  have hT : ∀ᶠ x in 𝓝[R] x₀, IsTwistedKernel (ι x) (ρ x) p q (T x) := by
    filter_upwards [hE] with x hx
    exact Classical.epsilon_spec (hx.1.exists_isTwistedKernel hx.2.1.1 hx.2.2)
  have key : ∀ {w}, (∃ G : E × ℂ → Matrix (Fin 2) (Fin 2) ℂ, ContDiffAt ℝ ∞ G (x₀, w) ∧
      ∀ᶠ y in 𝓝[R ×ˢ univ] (x₀, w), y.2 ≠ w → traceFreePart (szegoDiagonal (T y.1) y.2) = G y) →
        IsSmoothWithin (fun y : E × ℂ => twistedDiagonal (ι y.1) (ρ y.1) p q y.2) (R ×ˢ univ)
          (x₀, w) := fun {w} ⟨G, hG, hGT⟩ => by
    refine ⟨G, hG, ?_⟩
    filter_upwards [eventually_regularise_eq (f := fun x z => traceFreePart (szegoDiagonal (T x) z))
      (((hG.of_le (m := 1) (by simp)).eventually (by simp)).mono fun y hy => hy.continuousAt) hGT]
      with y hy using hy
  have trans : ∀ {w} γ, w ∈ upperHalfPlaneSet → moebius (ι x₀ γ) w = z →
      IsSmoothWithin (fun y : E × ℂ => twistedDiagonal (ι y.1) (ρ y.1) p q y.2) (R ×ˢ univ)
        (x₀, w) →
      IsSmoothWithin (fun y : E × ℂ => twistedDiagonal (ι y.1) (ρ y.1) p q y.2) (R ×ˢ univ)
        (x₀, z) := fun {w} γ hw hwz hb => by
    set φ : E × ℂ → E × ℂ := fun y => (y.1, m γ⁻¹ y.1 y.2)
    have hφ : ContDiffAt ℝ ∞ φ (x₀, z) := contDiffAt_fst.prodMk (hf.contDiffAt_moebius γ⁻¹ z hz)
    have hφz : φ (x₀, z) = (x₀, w) := Prod.ext rfl (by
      change m γ⁻¹ x₀ z = w
      rw [hf.eq_moebius x₀ h.mem γ⁻¹ z hz, ← hwz, map_inv, moebius_inv_moebius _ hw])
    have hφR : ∀ᶠ y in 𝓝[R ×ˢ univ] (x₀, z), φ y ∈ R ×ˢ (univ : Set ℂ) :=
      eventually_mem_nhdsWithin.mono fun y hy => ⟨hy.1, mem_univ _⟩
    have h1 := (hφz.symm ▸ hb).comp hφ hφR
    have h2 := (hφz.symm ▸ (h.isSmoothWithin_factor γ w).1).comp hφ hφR
    obtain ⟨P, hP, hPρ⟩ := (h.isSmoothWithin_factor γ z).2
    have h3 : IsSmoothWithin (fun y : E × ℂ => star (ρ y.1 γ).1) (R ×ˢ univ) (x₀, z) :=
      ⟨fun y => star (P y), (starL' ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ] _).contDiff.contDiffAt.comp _
        hP, hPρ.mono fun y hy => congrArg star hy⟩
    refine (h2.comp₂ (((h.isSmoothWithin_factor γ z).2.mul h1).mul h3) ⟨h.mem, mem_univ _⟩
      (B := fun a : ℂ × Matrix (Fin 2) (Fin 2) ℂ => a.1 ^ 2 • a.2)
      ((contDiffAt_fst.pow 2).smul contDiffAt_snd)).congr ?_
    have t1 : Tendsto Prod.fst (𝓝[R ×ˢ (univ : Set ℂ)] (x₀, z)) (𝓝[R] x₀) := by
      rw [nhdsWithin_prod_eq]; exact tendsto_fst
    filter_upwards [t1.eventually hE, self_mem_nhdsWithin, nhdsWithin_le_nhds
      (continuousAt_snd.eventually (isOpen_upperHalfPlaneSet.eventually_mem hz))] with y hy hyR hyU
    have h4 : (φ y).2 = moebius (ι y.1 γ)⁻¹ y.2 := by
      rw [← map_inv]
      exact hf.eq_moebius y.1 hyR.1 γ⁻¹ y.2 hyU
    have h5 := hy.1.twistedDiagonal_moebius hy.2.1.1 hy.2.2
      (h4 ▸ moebius_mem _ hyU : (φ y).2 ∈ upperHalfPlaneSet) γ
    rwa [h4, moebius_moebius_inv _ hyU, ← h4] at h5
  by_cases hqz : ∀ γ, moebius (ι x₀ γ) q ≠ z
  · by_cases hpz : ∀ γ, moebius (ι x₀ γ) p ≠ z
    · obtain ⟨G, hG, hGT⟩ := h.exists_szegoDiagonal hfree hpq hT hz hqz
        (moebius_ne_of_forall_ne hz hpz)
      exact key ⟨G, hG, hGT.mono fun y hy _ => hy⟩
    · push Not at hpz
      obtain ⟨γ, hγ⟩ := hpz
      exact trans γ hp hγ (key (h.exists_szegoDiagonal_left hfree hpq hT))
  · push Not at hqz
    obtain ⟨γ, hγ⟩ := hqz
    exact trans γ hq hγ (key (h.exists_szegoDiagonal_right hfree hpq hT))

end IsSpinorFamily

end FurtherTheory.Faithful

end
