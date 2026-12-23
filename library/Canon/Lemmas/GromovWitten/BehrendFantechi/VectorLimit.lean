/-
Converging elements of `H¹(C, f^* O(-1))` over converging stable maps.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ChangeVectors

/-!
# Convergence in the bundle of the spaces `H¹(C, f^* O(-1))`

Let the domains of stable maps converge, marked by the fibres over three points.  Elements of the
spaces `H¹(C, f^* O(-1))` converge, as points of the bundle, if their values at converging
differentials do so.

## Main results

* `GromovWitten.FixedMaps.StableMap.ObstructionBundle.tendsto_mk`
-/

open Filter Function Set Topology RiemannSurface StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace

noncomputable section

namespace GromovWitten.FixedMaps

section

variable {α : Type*} {l : Filter α} {b : Bool} {z₀ : ℂ} {X κ : Type*} [TopologicalSpace X]
  [ChartedSpace ℂ X] {node : κ → X × X} {φ : X → OnePoint ℂ} {θ : Bool → atlas ℂ X → ℂ → ℂ}

/-- The coefficients of a differential in a frame and of its quotient by `z - z₀`. -/
theorem coefficient_eq_frameSub_mul (hθ : θ ∈ lineForms node φ 1) {y : X} (hb : φ y ≠ framePole b)
    (hy : φ y ≠ z₀) (ψ : OpenPartialHomeomorph X ℂ) :
    coefficient ψ y (θ b) = frameSub z₀ b (φ y) * coefficient ψ y (divideForm φ z₀ θ) := by
  have hyc : (chartAt ℂ y).symm (chartAt ℂ y y) = y := (chartAt ℂ y).left_inv (mem_chart_source ℂ y)
  have h := divideForm_apply (z₀ := z₀) (e := ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩) (b := b) hθ
    (mem_chart_target ℂ y) (by rwa [hyc])
  rw [hyc] at h
  rw [coefficient_apply, coefficient_apply, h, ← mul_assoc,
    mul_div_cancel₀ _ (mt (frameSub_eq_zero_iff hb).1 hy)]

variable {Y κ' : α → Type*} [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace ℂ (Y a)]
  {node' : ∀ a, κ' a → Y a × Y a} {φ' : ∀ a, Y a → OnePoint ℂ} {h : ∀ a, X → Y a} {B : Set X}

/-- **Differentials that converge when divided by `z - z₀`** converge in the frames. -/
theorem tendsToForm_frame (hθ : θ ∈ lineForms node φ 1) {θ' : ∀ a, Bool → atlas ℂ (Y a) → ℂ → ℂ}
    (hθ' : ∀ a, θ' a ∈ lineForms (node' a) (φ' a) 1)
    (hφ : ∀ x ∉ B, ∀ y : ∀ a, Y a, (∀ V ∈ 𝓝 x, ∀ᶠ a in l, y a ∈ h a '' V) →
      Tendsto (fun a => φ' a (y a)) l (𝓝 (φ x))) (hB : φ ⁻¹' {(z₀ : OnePoint ℂ)} ⊆ B)
    (H : TendsToForm l h B (fun a => divideForm (φ' a) z₀ (θ' a)) (divideForm φ z₀ θ)) (b : Bool) :
    TendsToForm l h (B ∪ φ ⁻¹' {framePole b}) (fun a => θ' a b) (θ b) := by
  intro x hx z r ψ hxz hz y hy
  have hxB : x ∉ B := fun h => hx (.inl h)
  have hb : φ x ≠ framePole b := fun h => hx (.inr h)
  have hx₀ : φ x ≠ z₀ := fun h => hxB (hB h)
  have hq := hφ x hxB y hy
  rw [coefficient_eq_frameSub_mul hθ hb hx₀]
  refine ((tendsto_frameSub_prod tendsto_const_nhds hq hb).mul
    (H x hxB z r ψ hxz hz y hy)).congr' ?_
  filter_upwards [hq.eventually (isOpen_ne.mem_nhds hb), hq.eventually (isOpen_ne.mem_nhds hx₀)]
    with a h1 h2
  exact (coefficient_eq_frameSub_mul (hθ' a) h1 h2 (ψ a)).symm

end

namespace StableMap

variable {ι : Type} [Finite ι] {g n d : ℕ} {f : StableMap g n d} {F : ℕ → StableMap g n d}
  {q : Fin 3 → OnePoint ℂ} {z₀ : ℂ} {x : Fin (3 * d) → f.curve.carrier}
  {X : ∀ k, Fin (3 * d) → (F k).curve.carrier} {i : ∀ k, f.curve.carrier → (F k).curve.carrier}
  {v : ∀ k, ι → (F k).Obstruction} {v₀ : ι → f.Obstruction}

/-- **Elements converge in the bundle** if their values at converging differentials do so. -/
theorem ObstructionBundle.tendsto_mk (hd : 0 < d) (h : f.NumbersFibres q x)
    (H : ∀ k, (F k).NumbersFibres q (X k)) (h0 : q 0 = z₀)
    (L : IsNearLimit h.curve (fun k => (H k).curve) i)
    (hv : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (θ : ∀ k, lineForms (F (φ k)).curve.node (F (φ k)).toFun 1)
      (θ₀ : lineForms f.curve.node f.toFun 1), (∀ b, TendsToForm atTop (fun k => i (φ k))
        (range (specialPoint h.curve) ∪ f.toFun ⁻¹' {framePole b}) (fun k => (θ k).1 b) (θ₀.1 b)) →
          ∀ j, Tendsto (fun k => v (φ k) j (θ k)) atTop (𝓝 (v₀ j θ₀))) :
    Tendsto (fun k => mk (v k)) atTop (𝓝 (mk v₀)) := by
  have h1 : (fibreBundle ι g n d).TendsToVector (C := h.curve) (D := fun k => (H k).curve) i
      (fun k => (H k).vector h0 (v k)) (h.vector h0 v₀) := by
    refine (CurveBundle.tendsToVector_pi_iff L).2 fun j =>
      (CurveBundle.tendsToVector_dual_iff L).2 fun φ hφ η η₀ hη => ?_
    refine hv φ hφ (fun k => ((H (φ k)).isFibreIso.division h0).symm (η k))
      ((h.isFibreIso.division h0).symm η₀) (tendsToForm_frame (z₀ := z₀) (Subtype.prop _)
        (fun k => Subtype.prop _) (fun x hx y hy => ?_) ?_ ?_) j
    · exact h.isFibreMap.tendsto_apply (fun k => (H (φ k)).isFibreMap) h.injective_value hd
        (L.comp hφ) (range_specialPoint h.curve ▸ hx) hy
    · rw [← h0, h.preimage_eq, range_specialPoint]
      rintro _ ⟨j, rfl⟩
      exact .inr ⟨_, h.mark_natAdd _⟩
    · refine (congrArg₂ (TendsToForm atTop (fun k => i (φ k)) _) (funext fun k => ?_) ?_).mp
        (tendsToForm_of_tendsToVector (L.comp hφ) hη)
      · exact (congrArg Subtype.val (((H (φ k)).isFibreIso.division h0).apply_symm_apply
          (η k))).symm.trans ((H (φ k)).coe_division h0 _)
      · exact (congrArg Subtype.val ((h.isFibreIso.division h0).apply_symm_apply η₀)).symm.trans
          (h.coe_division h0 _)
  have h2 (k) : CurveBundle.Total.mk (V := fibreBundle ι g n d) ((H k).vector h0 (v k)) ∈
      fibreVectors ι g n d q :=
    ⟨F k, _, isFibreCurve_iff.2 ⟨_, (H k).isFibreIso⟩, rfl⟩
  have h3 : CurveBundle.Total.mk (V := fibreBundle ι g n d) (h.vector h0 v₀) ∈
      fibreVectors ι g n d q :=
    ⟨f, _, isFibreCurve_iff.2 ⟨_, h.isFibreIso⟩, rfl⟩
  have h4 := ((continuous_ofFibreVector (ι := ι) (g := g) (n := n) (d := d) h.injective_value hd
    h0).tendsto ⟨_, h3⟩).comp (tendsto_subtype_rng.2 (h1.tendsto_mk L) :
      Tendsto (fun k => (⟨_, h2 k⟩ : fibreVectors ι g n d q)) atTop (𝓝 ⟨_, h3⟩))
  refine (h4.congr fun k => ?_).trans_eq ?_
  · exact ofFibreVector_eq h.injective_value hd ((H k).isFibreVector h0 (v k)) rfl
  · exact congrArg 𝓝 (ofFibreVector_eq h.injective_value hd (h.isFibreVector h0 v₀) rfl)

end StableMap

end GromovWitten.FixedMaps
