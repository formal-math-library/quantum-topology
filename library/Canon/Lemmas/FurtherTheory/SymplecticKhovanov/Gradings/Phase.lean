import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Degree
import Mathlib.Topology.Homotopy.Lifting

/-!
# Continuous squared phases and their lifts

A family of planes with continuous frames has a continuous squared phase.  Over a simply connected
and locally path connected space the squared phase has a real lift, unique up to an integer, and a
lift continues along every homotopy in exactly one way.
-/

open Set Module EmbeddedKahler Filter
open Topology
open scoped InnerProductSpace unitInterval

namespace FurtherTheory.SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}

/-- A plane has only one squared phase. -/
theorem phase_unique {η : E [⋀^Fin d]→ₗ[ℂ] ℂ} {Λ : Submodule ℝ E} {z z' : Circle}
    (h : HasSquaredPhase η Λ z) (h' : HasSquaredPhase η Λ z') : z = z' := by
  obtain ⟨b, -, hz⟩ := id h
  have hs : Submodule.span ℝ (range fun i => (b i : E)) = Λ := by
    have h1 := congrArg (Submodule.map Λ.subtype) b.span_eq
    rw [Submodule.map_span, Submodule.map_subtype_top, ← range_comp] at h1
    simpa [Function.comp_def] using h1
  have hb : LinearIndependent ℝ fun i => (b i : E) :=
    b.linearIndependent.map' Λ.subtype (Submodule.ker_subtype Λ)
  exact Circle.ext (hz.trans (phase_eq_of_basis h' hb hs).2.symm)

/-- The squared phase of the span of a family on which the form does not vanish. -/
theorem exists_phase {η : E [⋀^Fin d]→ₗ[ℂ] ℂ} {v : Fin d → E} (hv : LinearIndependent ℝ v)
    (h : η v ≠ 0) : ∃ z : Circle, HasSquaredPhase η (Submodule.span ℝ (range v)) z ∧
      (z : ℂ) = η v ^ 2 / (‖η v‖ : ℂ) ^ 2 := by
  have h1 : η v ^ 2 / (‖η v‖ : ℂ) ^ 2 ∈ Submonoid.unitSphere ℂ := by
    refine mem_sphere_zero_iff_norm.2 ?_
    simp [norm_ne_zero_iff.2 h]
  have hb : (fun i => (Basis.span hv i : E)) = v := funext fun i =>
    congrArg _ (Basis.span_apply hv i)
  exact ⟨⟨_, h1⟩, ⟨Basis.span hv, by rwa [hb], by rw [hb]⟩, rfl⟩

/-- Planes with local continuous frames, on which the form is continuous and not zero, have a
continuous squared phase. -/
theorem exists_continuousMap_phase {X : Type*} [TopologicalSpace X] {Λ : X → Submodule ℝ E}
    {η : X → E [⋀^Fin d]→ₗ[ℂ] ℂ}
    (h : ∀ x, ∃ v : X → Fin d → E, ContinuousAt (fun y => η y (v y)) x ∧
      ∀ᶠ y in 𝓝 x, η y (v y) ≠ 0 ∧ LinearIndependent ℝ (v y) ∧
        Submodule.span ℝ (range (v y)) = Λ y) :
    ∃ f : C(X, Circle), ∀ x, HasSquaredPhase (η x) (Λ x) (f x) := by
  have h1 : ∀ x, ∃ z, HasSquaredPhase (η x) (Λ x) z := fun x => by
    obtain ⟨v, -, hv⟩ := h x
    obtain ⟨h0, hi, hs⟩ := hv.self_of_nhds
    obtain ⟨z, hz, -⟩ := exists_phase hi h0
    exact ⟨z, hs ▸ hz⟩
  choose f hf using h1
  refine ⟨⟨f, continuous_iff_continuousAt.2 fun x => ?_⟩, hf⟩
  obtain ⟨v, hc, hv⟩ := h x
  have h2 : ContinuousAt (fun y => η y (v y) ^ 2 / (‖η y (v y)‖ : ℂ) ^ 2) x :=
    (hc.pow 2).div ((Complex.continuous_ofReal.continuousAt.comp hc.norm).pow 2) (by
      simpa using hv.self_of_nhds.1)
  refine IsInducing.subtypeVal.continuousAt_iff.2 (h2.congr (hv.mono fun y hy => ?_))
  exact (phase_eq_of_basis (hf y) hy.2.1 hy.2.2).2.symm

/-- A continuous map from a simply connected space to the circle has a real lift with a given value
at one point. -/
theorem exists_lift {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (f : C(X, Circle)) :
    ∃ θ : C(X, ℝ), ∀ x, Circle.exp (2 * Real.pi * θ x) = f x := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨t, ht⟩ := Circle.exp_surjective (f x₀)
  obtain ⟨g, ⟨-, hg⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f x₀ t ht
  refine ⟨⟨fun x => g x / (2 * Real.pi), by fun_prop⟩, fun x => ?_⟩
  exact (congrArg Circle.exp (mul_div_cancel₀ (g x) Real.two_pi_pos.ne')).trans (congrFun hg x)

/-- A lift of the squared phases at the beginning of a homotopy continues along it. -/
theorem exists_lift_homotopy {X : Type*} [TopologicalSpace X] (f : C(I × X, Circle)) (θ : C(X, ℝ))
    (h : ∀ x, Circle.exp (2 * Real.pi * θ x) = f (0, x)) :
    ∃! Θ : C(I × X, ℝ), (∀ p, Circle.exp (2 * Real.pi * Θ p) = f p) ∧ ∀ x, Θ (0, x) = θ x := by
  have hp := Real.two_pi_pos.ne'
  let θ' : C(X, ℝ) := ⟨fun x => 2 * Real.pi * θ x, by fun_prop⟩
  let g := Circle.isCoveringMap_exp.liftHomotopy f θ' fun x => (h x).symm
  have hg := Circle.isCoveringMap_exp.liftHomotopy_lifts f θ' fun x => (h x).symm
  have hg0 := Circle.isCoveringMap_exp.liftHomotopy_zero f θ' fun x => (h x).symm
  refine ⟨⟨fun p => g p / (2 * Real.pi), by fun_prop⟩, ⟨fun p => ?_, fun x => ?_⟩, fun Θ hΘ => ?_⟩
  · exact (congrArg Circle.exp (mul_div_cancel₀ (g p) hp)).trans (congrFun hg p)
  · exact (congrArg (· / (2 * Real.pi)) (hg0 x)).trans (mul_div_cancel_left₀ _ hp)
  · have h1 := (Circle.isCoveringMap_exp.eq_liftHomotopy_iff' (f := θ') (fun x => (h x).symm)
      ⟨fun p => 2 * Real.pi * Θ p, by fun_prop⟩).2 ⟨funext hΘ.1, fun x =>
        congrArg (2 * Real.pi * ·) (hΘ.2 x)⟩
    ext p
    exact (mul_div_cancel_left₀ (Θ p) hp).symm.trans
      (congrArg (· / (2 * Real.pi)) (DFunLike.congr_fun h1 p))

end FurtherTheory.SymplecticKhovanov
