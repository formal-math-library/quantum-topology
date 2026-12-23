/-
Limits of differentials that are divided by different sections of a line bundle.
-/
import Canon.Lemmas.GromovWitten.Hodge.Limit
import Canon.Lemmas.GromovWitten.VirtualClass.Division

/-!
# Limits and division by `z - z₀`

On converging curves with converging maps to the sphere let differentials with values in the pull
back of `O(1)` be given.  If they converge when divided by `z - z₁`, then also when divided by
`z - z₀`.

## Main results

* `GromovWitten.FixedMaps.tendsToForm_divideForm`
-/

open Filter Set Topology OnePoint StableMappingClass.Moduli RiemannSurface
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {α : Type*} {l : Filter α} {b : Bool} {z₀ z₁ : ℂ} {w₀ w₁ : α → ℂ}

/-- The values of `z - z₀` depend continuously on `z` and `z₀`. -/
theorem tendsto_frameSub_prod (hw : Tendsto w₀ l (𝓝 z₀)) {q : α → OnePoint ℂ} {q₀ : OnePoint ℂ}
    (hq : Tendsto q l (𝓝 q₀)) (hb : q₀ ≠ framePole b) :
    Tendsto (fun a => frameSub (w₀ a) b (q a)) l (𝓝 (frameSub z₀ b q₀)) := by
  have h1 (w : ℂ) : Tendsto (fun a => frameSub w b (q a)) l (𝓝 (frameSub w b q₀)) :=
    (mdifferentiableAt_frameSub (φ := id) mdifferentiable_id hb).continuousAt.tendsto.comp hq
  have h2 (w : ℂ) (p : OnePoint ℂ) :
      frameSub w b p = (1 - w) * frameSub 0 b p + w * frameSub 1 b p := by
    cases b <;> simp only [frameSub, if_true, Bool.false_eq_true, if_false] <;> ring
  rw [h2]
  simp only [h2 (w₀ _)]
  exact ((hw.const_sub 1).mul (h1 0)).add (hw.mul (h1 1))

/-- The coefficients of the quotients by `z - z₀` and `z - z₁`. -/
theorem coefficient_divideForm {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {node : κ → Y × Y} {φ : Y → OnePoint ℂ} {θ : Bool → atlas ℂ Y → ℂ → ℂ}
    (hθ : θ ∈ lineForms node φ 1) {y : Y} (hb : φ y ≠ framePole b) (hy : φ y ≠ z₁)
    (ψ : OpenPartialHomeomorph Y ℂ) :
    coefficient ψ y (divideForm φ z₀ θ) =
      frameSub z₁ b (φ y) / frameSub z₀ b (φ y) * coefficient ψ y (divideForm φ z₁ θ) := by
  have hyc : (chartAt ℂ y).symm (chartAt ℂ y y) = y := (chartAt ℂ y).left_inv (mem_chart_source ℂ y)
  have h := divideForm_eq_mul (e := ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩) (z₀ := z₁) (b := b) z₀ hθ
    (mem_chart_target ℂ y) (by rwa [hyc]) (by rwa [hyc])
  rw [hyc] at h
  rw [coefficient_apply, coefficient_apply, h, mul_assoc]

variable {X κ : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {node : κ → X × X}
  {φ : X → OnePoint ℂ} {Y κ' : α → Type*} [∀ a, TopologicalSpace (Y a)]
  [∀ a, ChartedSpace ℂ (Y a)] {node' : ∀ a, κ' a → Y a × Y a} {φ' : ∀ a, Y a → OnePoint ℂ}
  {h : ∀ a, X → Y a} {B : Set X}

/-- **Differentials that converge when divided by `z - z₁`** converge also when divided by
`z - z₀`, on converging curves with converging maps `φ' a` to the sphere. -/
theorem tendsToForm_divideForm {θ : Bool → atlas ℂ X → ℂ → ℂ} (hθ : θ ∈ lineForms node φ 1)
    {θ' : ∀ a, Bool → atlas ℂ (Y a) → ℂ → ℂ} (hθ' : ∀ a, θ' a ∈ lineForms (node' a) (φ' a) 1)
    (hφ : ∀ x ∉ B, ∀ y : ∀ a, Y a, (∀ V ∈ 𝓝 x, ∀ᶠ a in l, y a ∈ h a '' V) →
      Tendsto (fun a => φ' a (y a)) l (𝓝 (φ x)))
    (hw₀ : Tendsto w₀ l (𝓝 z₀)) (hw₁ : Tendsto w₁ l (𝓝 z₁))
    (H : TendsToForm l h B (fun a => divideForm (φ' a) (w₁ a) (θ' a)) (divideForm φ z₁ θ)) :
    TendsToForm l h (B ∪ φ ⁻¹' {(z₀ : OnePoint ℂ), (z₁ : OnePoint ℂ)})
      (fun a => divideForm (φ' a) (w₀ a) (θ' a)) (divideForm φ z₀ θ) := by
  intro x hx z r ψ hxz hz y hy
  have hxB : x ∉ B := fun h => hx (.inl h)
  have hx₀ : φ x ≠ z₀ := fun h => hx (.inr (.inl h))
  have hx₁ : φ x ≠ z₁ := fun h => hx (.inr (.inr h))
  obtain ⟨b, hb⟩ := exists_ne_framePole (φ x)
  have hq := hφ x hxB y hy
  rw [coefficient_divideForm hθ hb hx₁]
  refine (((tendsto_frameSub_prod hw₁ hq hb).div (tendsto_frameSub_prod hw₀ hq hb)
    (mt (frameSub_eq_zero_iff hb).1 hx₀)).mul (H x hxB z r ψ hxz hz y hy)).congr' ?_
  filter_upwards [hq.eventually (isOpen_ne.mem_nhds hb), (hq.prodMk_nhds
    ((OnePoint.continuous_coe.tendsto z₁).comp hw₁)).eventually
      (isClosed_diagonal.isOpen_compl.mem_nhds hx₁)] with a h1 h2
  exact (coefficient_divideForm (hθ' a) h1 h2 (ψ a)).symm

end GromovWitten.FixedMaps
