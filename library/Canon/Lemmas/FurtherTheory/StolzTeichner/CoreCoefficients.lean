import Canon.Lemmas.FurtherTheory.StolzTeichner.CircleCoefficients
import Canon.Lemmas.FurtherTheory.StolzTeichner.CoreModes

/-!
# Spinors on the core of a collar as continuous functions

## Main results

* `FurtherTheory.Collar.exists_coefficientMap`: the coefficients of spinors with respect to a spinor
  without zeros are continuous functions, which depend continuously on the spinors.
* `FurtherTheory.Collar.exists_continuousMap`: so `∮ a b` is an integral of the product of
  continuous functions.
-/

open TopologicalSpace Set Filter Topology MeasureTheory

noncomputable section

namespace FurtherTheory

open CSManifold

variable {S : CSManifold.{0}} (hS : S.IsPoint) {Y : Collar S}

include hS

/-- The coefficients of spinors on the core of a collar over a point with respect to a spinor
without zeros are continuous functions, which depend continuously on the spinors. -/
theorem Collar.exists_coefficientMap {b : Y.core.oddFunctions ⊤}
    (hb : ∀ y, ∃ c ∈ Y.atlas, Y.incl y ∈ c.domain ∧ ∃ r ≠ 0,
      HasCoefficient b.1 (Y.incl.pullback c.domain c.coords.θ) y r) :
    ∃ ρ : Y.core.oddFunctions ⊤ →ₗ[ℂ] C(Y.core.space, ℂ),
      @Continuous _ _ ((Y.core.functionsTopology ⊤).induced Subtype.val) _ ρ ∧
        ∀ a y, HasCoefficient a.1 b.1 y (ρ a y) := by
  have hn : Y.core.oddDim = 1 := by rw [Y.oddDim_core, hS.2.1]
  have h (a : Y.core.oddFunctions ⊤) (y) : ∃ r, HasCoefficient a.1 b.1 y r := by
    obtain ⟨c, hc, hyc, r, hr, hr'⟩ := hb y
    obtain ⟨f, hf⟩ := exists_hasCoefficient hS a hc hyc
    exact ⟨_, hf.trans (hr'.symm hr)⟩
  have hu {a : Y.core.oddFunctions ⊤} {y} {r s : ℂ} (hr : HasCoefficient a.1 b.1 y r)
      (hs : HasCoefficient a.1 b.1 y s) : r = s := by
    obtain ⟨c, hc, hyc, q, hq, hq'⟩ := hb y
    exact mul_right_cancel₀ hq (hasCoefficient_unique hS hc hyc (hr.trans hq') (hs.trans hq'))
  choose ρ hρ using h
  let := Y.core.functionsTopology ⊤
  have hcont : Continuous fun x : Y.core.oddFunctions ⊤ × Y.core.space => ρ x.1 x.2 := by
    refine continuous_iff_continuousAt.2 fun ⟨a₀, y⟩ => ?_
    obtain ⟨t, ht⟩ := Y.core.locallyTrivial y
    obtain ⟨c, hc, hyc, r, hr, hr'⟩ := hb y
    have hθ : (Y.core.functions (Opens.comap Y.incl.toContinuousMap c.domain)).parity
        (Y.incl.pullback c.domain c.coords.θ) = -Y.incl.pullback c.domain c.coords.θ :=
      ((Y.incl.pullback c.domain).map_parity _).symm.trans
        ((congrArg (Y.incl.pullback c.domain).toAlgHom c.coords.parity_θ).trans (map_neg _ _))
    have hne : t.eval ht (U := ⊤) trivial b.1 ≠ 0 := by
      rw [hr'.eval_eq t hn hθ ht trivial hyc]
      exact smul_ne_zero hr (eval_theta_ne_zero hS t ht hc hyc)
    obtain ⟨s, hs⟩ : ∃ s, (grassmannBasis _).repr (t.eval ht (U := ⊤) trivial b.1) s ≠ 0 := by
      by_contra! h
      exact hne ((grassmannBasis _).repr.map_eq_zero_iff.1 (Finsupp.ext h))
    have : LocallyCompactSpace (t.coords ⊤) :=
      (t.coords ⊤).2.isOpenEmbedding_subtypeVal.locallyCompactSpace
    let p : t.domain → t.coords ⊤ := fun y => t.point (U := ⊤) y.2 trivial
    have hp : Continuous p := (continuous_subtype_val.comp t.chart.continuous).subtype_mk _
    obtain ⟨J, hJ, hJ'⟩ : ∃ J : Y.core.oddFunctions ⊤ → C(t.coords ⊤, ℂ), Continuous J ∧ ∀ a,
        J a = jet (S := Y.core) ⊤ (t, s, []) a.1 :=
      ⟨_, (continuous_jet _).comp continuous_induced_dom, fun _ => rfl⟩
    have hs : J b (p ⟨y, ht⟩) ≠ 0 := by rwa [hJ']
    have h₁ : Continuous fun x : Y.core.oddFunctions ⊤ × t.domain => J x.1 (p x.2) :=
      (hJ.comp continuous_fst).eval (hp.comp continuous_snd)
    have h₂ : Continuous fun x : Y.core.oddFunctions ⊤ × t.domain => J b (p x.2) :=
      (J b).continuous.comp (hp.comp continuous_snd)
    refine ((IsOpenEmbedding.id.prodMap t.domain.2.isOpenEmbedding_subtypeVal).continuousAt_iff
      (x := (a₀, ⟨y, ht⟩))).1 ((h₁.continuousAt.div h₂.continuousAt hs).congr ?_)
    filter_upwards [h₂.continuousAt.eventually_ne hs] with x hx
    refine (div_eq_iff hx).2 ?_
    change J x.1 (p x.2) = ρ x.1 x.2 * J b (p x.2)
    rw [hJ', hJ']
    exact (congrArg (fun v => (grassmannBasis _).repr v s)
      ((hρ x.1 x.2).eval_eq t hn b.2 x.2.2 trivial trivial)).trans (by rw [map_smul]; rfl)
  refine ⟨⟨⟨fun a => ⟨ρ a, hcont.comp (.prodMk_right a)⟩, fun a a' => ContinuousMap.ext fun y =>
    hu (hρ _ y) ((hρ a y).add (hρ a' y))⟩, fun r a => ContinuousMap.ext fun y =>
      hu (hρ _ y) ((hρ a y).smul r)⟩, ContinuousMap.continuous_of_continuous_uncurry _ hcont, hρ⟩

variable (Y) in
/-- The spinors on the core of a collar over a point are mapped to continuous functions in such a
way that `∮ a b` is an integral of the product of the functions. -/
theorem Collar.exists_continuousMap [MeasurableSpace Y.core.space] [BorelSpace Y.core.space] :
    ∃ (ρ : Y.core.oddFunctions ⊤ →ₗ[ℂ] C(Y.core.space, ℂ)) (g : C(Y.core.space, ℂ))
      (μ : Measure Y.core.space), IsFiniteMeasure μ ∧
        @Continuous _ _ ((Y.core.functionsTopology ⊤).induced Subtype.val) _ ρ ∧
          ∀ a b w, Y.IsPairing a b w → w = ∫ y, ρ a y * ρ b y * g y ∂μ := by
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  obtain ⟨k, ℓ, γ, hγ, h₁, h₂, h₃⟩ := Y.exists_closedCurves
  obtain ⟨b₀, -, hb, -, -⟩ := exists_modes hS hγ h₁ h₂ h₃
  obtain ⟨ρ, hρ, hρ'⟩ := exists_coefficientMap hS hb
  obtain ⟨F, μ, hμ, -, hF, hF'⟩ := exists_density hS (Y := Y)
  refine ⟨ρ, F b₀ b₀, μ, hμ, hρ, fun a b w h => (h.unique hS (hF a b)).trans
    (integral_congr_ae (.of_forall fun y => ?_))⟩
  obtain ⟨c, hc, hy, q, hq, hq'⟩ := hb y
  obtain ⟨ε, hε⟩ := Y.exists_hasSign hc hy
  dsimp only
  rw [hF' hc hy hε.self_of_nhds hq' hq', hF' hc hy hε.self_of_nhds ((hρ' a y).trans hq')
    ((hρ' b y).trans hq')]
  ring

end FurtherTheory

end
