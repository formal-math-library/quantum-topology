/-
Smooth maps to the circle that are equivariant for a smooth flow are smooth fibre bundles.
-/
import Canon.Lemmas.ComplementaryLemmas.LoopGroup.CircleLoops
import Canon.Lemmas.Knot.MilnorFibration

/-!
# Smooth trivialisations of an equivariant map to the circle

Let a smooth flow on a manifold `M` turn the values of a smooth map from `M` to the circle.  Flowing
back to one fibre trivialises the map over an arc, smoothly when the fibre is a submanifold.

## Main results

* `Knot.Milnor.contMDiffAt_angleFrom`: the angle from a point of the circle is smooth.
* `Knot.Milnor.exists_contMDiff_trivialization`: the smooth trivialisation.
-/

open Set
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

noncomputable section

namespace Knot.Milnor

/-- The angle from `θ₀` is smooth on the arc around `θ₀`. -/
theorem contMDiffAt_angleFrom (k : ℝ) {θ₀ θ : Circle} (h : θ ∈ arcFrom θ₀) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (angleFrom k θ₀) θ :=
  (contDiff_id.div_const k).contDiffAt.contMDiffAt.comp θ
    ((ComplementaryLemmas.contMDiffAt_circle_arg h).comp θ (contMDiff_mul_right (a := θ₀⁻¹) θ))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]

/-- **Smooth trivialisation.**  A smooth map `p` to the circle, equivariant for a smooth flow that
turns the circle at unit speed, is a smooth product over the arc around `θ₀` with the fibre over
`θ₀`, given as a submanifold: maps into it are smooth when they are so as maps to `M`. -/
theorem exists_contMDiff_trivialization {flow : ℝ → M → M}
    (hflow : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × M => flow q.1 q.2)
    (h0 : ∀ x, flow 0 x = x) (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {p : M → Circle}
    (hp : ContMDiff I (𝓡 1) ∞ p) (hequi : ∀ s x, p (flow s x) = Circle.exp s * p x) (θ₀ : Circle)
    (ι : F ≃ₜ ↥(p ⁻¹' {θ₀})) (hι : ContMDiff I' I ∞ fun y => (ι y : M))
    (hι' : ∀ (g : M → F) (x : M), ContinuousAt g x → ContMDiffAt I I ∞ (fun y => (ι (g y) : M)) x →
      ContMDiffAt I I' ∞ g x) :
    ∃ e : Bundle.Trivialization F p, θ₀ ∈ e.baseSet ∧
      ContMDiffOn I ((𝓡 1).prod I') ∞ e e.source ∧
      ContMDiffOn ((𝓡 1).prod I') I ∞ e.toOpenPartialHomeomorph.symm e.target := by
  have hequi' : ∀ s x, p (flow s x) = Circle.exp (1 * s) * p x := fun s x => by
    rw [one_mul, hequi]
  let e₀ := trivializationOfFlow flow hflow.continuous h0 hadd hp.continuous one_ne_zero hequi' θ₀
  refine ⟨e₀.transFiberHomeomorph ι.symm, mem_arcFrom_self θ₀, fun x hx => ?_, fun q hq => ?_⟩
  · have hx' : p x ∈ arcFrom θ₀ := hx
    have hc : ContinuousAt (e₀.transFiberHomeomorph ι.symm) x :=
      (e₀.transFiberHomeomorph ι.symm).continuousAt hx
    refine ((hp x).prodMk (hι' _ x (continuous_snd.continuousAt.comp hc) ?_)).contMDiffWithinAt
    have h1 : ContMDiffAt I I ∞ (fun y => flow (-angleFrom 1 θ₀ (p y)) y) x :=
      (hflow _).comp x ((((contMDiffAt_angleFrom 1 hx').comp x (hp x)).neg).prodMk contMDiffAt_id)
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    exact congrArg Subtype.val (ι.apply_symm_apply _)
  · have hq' : q.1 ∈ arcFrom θ₀ := hq.1
    exact ((hflow _).comp q (((contMDiffAt_angleFrom 1 hq').comp q contMDiffAt_fst).prodMk
      ((hι _).comp q contMDiffAt_snd))).contMDiffWithinAt

end Knot.Milnor

end
