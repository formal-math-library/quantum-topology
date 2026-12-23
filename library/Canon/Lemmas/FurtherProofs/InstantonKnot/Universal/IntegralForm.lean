/-
Integrals of differential forms on spaces of sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.ConnectionForm

/-!
# Integrals of forms on spaces of sections

Forms on a space of sections which depend on a parameter can be integrated over the parameter.  The
integral is extended linearly to the functions that are not integrable, so that it is a form again.

## Main definitions

* `FurtherProofs.InstantonKnot.linearIntegral μ`: a linear function of all functions which extends
  the integral.
* `FurtherProofs.InstantonKnot.SectionForm.integral μ Ω`: the integral of forms.
-/

open MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {X : Type*} [MeasurableSpace X] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem exists_linearIntegral (μ : Measure X) :
    ∃ L : (X → G) →ₗ[ℝ] G, ∀ f, Integrable f μ → L f = ∫ x, f x ∂μ := by
  let S : Submodule ℝ (X → G) :=
    { carrier := {f | Integrable f μ}
      add_mem' := Integrable.add
      zero_mem' := integrable_zero X G μ
      smul_mem' := fun c _ hf => hf.smul c }
  obtain ⟨L, hL⟩ := LinearMap.exists_extend (p := S)
    { toFun := fun f => ∫ x, f.1 x ∂μ
      map_add' := fun f g => integral_add f.2 g.2
      map_smul' := fun c f => integral_smul c f.1 }
  exact ⟨L, fun f hf => LinearMap.congr_fun hL ⟨f, hf⟩⟩

/-- A linear function of all functions which is the integral of those that are integrable. -/
def linearIntegral (μ : Measure X) : (X → G) →ₗ[ℝ] G := (exists_linearIntegral μ).choose

theorem linearIntegral_apply {μ : Measure X} {f : X → G} (hf : Integrable f μ) :
    linearIntegral μ f = ∫ x, f x ∂μ := (exists_linearIntegral μ).choose_spec f hf

theorem linearIntegral_congr {μ : Measure X} {f g : X → G} (h : f =ᵐ[μ] g) :
    linearIntegral μ f = linearIntegral μ g := by
  have h1 : f - g =ᵐ[μ] 0 := h.sub_eq
  rw [← sub_eq_zero, ← map_sub, linearIntegral_apply ((integrable_zero X G μ).congr h1.symm),
    integral_congr_ae h1, integral_zero']

variable {M V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

namespace SectionForm

/-- The integral of forms. -/
def integral (μ : Measure X) (Ω : X → SectionForm M V k) : SectionForm M V k := fun A =>
  (linearIntegral μ).compAlternatingMap (.pi fun x => Ω x A)

theorem integral_apply {μ : Measure X} {Ω : X → SectionForm M V k} {A : M → V} {a : Fin k → M → V}
    (h : Integrable (fun x => Ω x A a) μ) : integral μ Ω A a = ∫ x, Ω x A a ∂μ :=
  linearIntegral_apply h

theorem SeesOnly.integral {Ω : X → SectionForm M V k} {K : Set M} (μ : Measure X)
    (h : ∀ x, (Ω x).SeesOnly K) : (SectionForm.integral μ Ω).SeesOnly K :=
  fun _ _ _ _ hA ha => congrArg (linearIntegral μ) (funext fun x => h x hA ha)

end SectionForm

end FurtherProofs.InstantonKnot
