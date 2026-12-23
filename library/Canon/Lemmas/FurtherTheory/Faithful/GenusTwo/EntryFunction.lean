/-
Functions on the moduli space that are smooth in the matrix entries of the representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.Total
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Atlas

/-!
# Smooth functions of the matrix entries

A function of a parameter and a representation is smooth if it is the restriction of a smooth
function of the parameter and the matrix entries.  If it depends only on the class of the
representation, it is a function on the moduli space, smooth on the irreducible locus.

## Main definitions

* `FurtherTheory.Faithful.IsEntrySmoothAt`

## Main results

* `FurtherTheory.Faithful.IsEntrySmoothAt.comp`: the functions are smooth along smooth families of
  representations.
* `FurtherTheory.Faithful.IsEntrySmoothAt.contMDiffAt`: functions of the class are smooth on the
  irreducible locus.
* `FurtherTheory.Faithful.IsEntrySmoothAt.continuousAt_fderiv`: their derivatives in the parameter
  are continuous everywhere.
-/

open FlatConnection QuantumRep.SUn Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {g n : ℕ} {d : ZMod n} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A representation is determined by its matrix entries. -/
theorem injective_entries : Function.Injective (entries : centralHolonomyVariety g _
    (specialUnitaryCentre n d) → Fin g × Fin 2 → Fin n → Fin n → ℂ) :=
  fun ρ ρ' h => Subtype.ext <| funext fun o => by
    cases o with
    | none => exact ρ.2.2.trans ρ'.2.2.symm
    | some x => exact Subtype.ext (congrFun h x)

/-- The matrix entries embed the space of representations. -/
theorem isInducing_entries : IsInducing (entries : centralHolonomyVariety g _
    (specialUnitaryCentre n d) → Fin g × Fin 2 → Fin n → Fin n → ℂ) :=
  (continuous_entries.isClosedEmbedding injective_entries).isInducing

/-- Near the parameter `z` and the representation `ρ` the function `f` is the restriction of a
smooth function of the parameter and the matrix entries. -/
def IsEntrySmoothAt (f : T → centralHolonomyVariety g _ (specialUnitaryCentre n d) → V) (z : T)
    (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) : Prop :=
  ∃ Φ : T × (Fin g × Fin 2 → Fin n → Fin n → ℂ) → V, ContDiffAt ℝ ∞ Φ (z, entries ρ) ∧
    ∀ᶠ y in 𝓝 (z, ρ), f y.1 y.2 = Φ (y.1, entries y.2)

namespace IsEntrySmoothAt

/-- The function is smooth along smooth families of representations. -/
theorem comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : T → centralHolonomyVariety g _ (specialUnitaryCentre n d) → V} {τ : X → T}
    {F : X → centralHolonomyVariety g _ (specialUnitaryCentre n d)} {x : X}
    (h : IsEntrySmoothAt f (τ x) (F x)) (hτ : ContDiffAt ℝ ∞ τ x)
    (hF : ContDiffAt ℝ ∞ (fun x => entries (F x)) x) :
    ContDiffAt ℝ ∞ (fun x => f (τ x) (F x)) x := by
  obtain ⟨Φ, hΦ, hf⟩ := h
  refine (ContDiffAt.comp (g := Φ) (f := fun x => (τ x, entries (F x))) x hΦ
    (hτ.prodMk hF)).congr_of_eventuallyEq ?_
  exact (hτ.continuousAt.prodMk
    (isInducing_entries.continuousAt_iff.2 hF.continuousAt)).eventually hf

variable {G : T → SpecialUnitaryModuli g n d → V} {z : T}

section

variable {ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)}
  (h : IsEntrySmoothAt (fun z ρ => G z (Quotient.mk'' ρ)) z ρ)
include h

/-- The function is smooth in the parameter. -/
theorem contDiffAt : ContDiffAt ℝ ∞ (fun z => G z (Quotient.mk'' ρ)) z :=
  h.comp (τ := id) (F := fun _ => ρ) contDiffAt_id contDiffAt_const

/-- A function of the class is continuous. -/
theorem continuousAt : ContinuousAt (G z) (Quotient.mk'' ρ) := by
  obtain ⟨Φ, hΦ, hG⟩ := h
  refine isOpenQuotientMap_mk.continuousAt_comp_iff.1 ?_
  refine (ContinuousAt.comp (g := Φ) (f := fun ρ => (z, entries ρ)) hΦ.continuousAt
    (continuous_const.prodMk continuous_entries).continuousAt).congr ?_
  filter_upwards [(Continuous.prodMk_right z).continuousAt.eventually hG] with ρ' h using h.symm

/-- A function of the class is continuous in the parameter and the class together. -/
theorem continuousAt_uncurry :
    ContinuousAt (fun y : T × SpecialUnitaryModuli g n d => G y.1 y.2) (z, Quotient.mk'' ρ) := by
  obtain ⟨Φ, hΦ, hG⟩ := h
  refine (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk).continuousAt_comp_iff
    (x := (z, ρ)).1 ?_
  refine (ContinuousAt.comp (g := Φ) (f := fun y : T × centralHolonomyVariety g _
    (specialUnitaryCentre n d) => (y.1, entries y.2)) hΦ.continuousAt
    (continuous_fst.prodMk (continuous_entries.comp continuous_snd)).continuousAt).congr ?_
  filter_upwards [hG] with y h using h.symm

/-- The derivatives in the parameter of a function of the class are continuous. -/
theorem continuousAt_fderiv (v : T) :
    ContinuousAt (fun x => fderiv ℝ (fun z => G z x) z v) (Quotient.mk'' ρ) := by
  obtain ⟨Φ, hΦ, hG⟩ := h
  refine isOpenQuotientMap_mk.continuousAt_comp_iff.1 ?_
  have hc : ContinuousAt (fun ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d) =>
      (z, entries ρ)) ρ := (continuous_const.prodMk continuous_entries).continuousAt
  have h1 : ContinuousAt (fderiv ℝ Φ) (z, entries ρ) :=
    (hΦ.fderiv_right (m := 0) (by simp)).continuousAt
  refine ((ContinuousAt.comp (g := fderiv ℝ Φ) (f := fun ρ => (z, entries ρ)) h1 hc).clm_apply
    (continuousAt_const (y := ((v, 0) : T × (Fin g × Fin 2 → Fin n → Fin n → ℂ))))).congr ?_
  have h2 : ∀ᶠ ρ' in 𝓝 ρ, ∀ᶠ z' in 𝓝 z, G z' (Quotient.mk'' ρ') = Φ (z', entries ρ') := by
    have h3 : ∀ᶠ y in 𝓝 (ρ, z), G y.2 (Quotient.mk'' y.1) = Φ (y.2, entries y.1) :=
      (continuous_swap.tendsto (ρ, z)).eventually hG
    rw [nhds_prod_eq] at h3
    exact h3.curry
  have h4 : ∀ᶠ y in 𝓝 (z, entries ρ), DifferentiableAt ℝ Φ y :=
    ((hΦ.of_le (m := 1) (by simp)).eventually (by simp)).mono fun y hy =>
      hy.differentiableAt (by simp)
  filter_upwards [h2, hc.eventually h4] with ρ' h5 h6
  have h7 := HasFDerivAt.comp (g := Φ) (f := fun z => (z, entries ρ')) z h6.hasFDerivAt
    ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (entries ρ') z))
  exact (congrArg (fun L : T →L[ℝ] V => L v) (h7.congr_of_eventuallyEq h5).fderiv).symm

end

/-- A function of the class is smooth at the irreducible classes. -/
theorem contMDiffAt
    [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
    (hA : IsModuliAtlas g n d) (hg : 0 < g) {ρ : IrreducibleRep g n d}
    (h : IsEntrySmoothAt (fun z ρ => G z (Quotient.mk'' ρ)) z ρ.1) :
    ContMDiffAt (𝓘(ℝ, T).prod (𝓡 (moduliDim g n))) 𝓘(ℝ, V) ∞
      (fun y : T × irreducibleModuli g n d => G y.1 y.2.1) (z, ρ.toModuli) := by
  obtain ⟨Φ, hΦ, hG⟩ := h
  obtain ⟨U, σ, hU, hρU, hσ, hσU⟩ := hA.exists_section hg ρ
  have h1 : ContMDiffAt (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin g × Fin 2 → Fin n → Fin n → ℂ) ∞
      (fun m => entries (σ m).1) ρ.toModuli :=
    contMDiffAt_pi_space.2 fun x => contMDiffAt_pi_space.2 fun i => contMDiffAt_pi_space.2
      fun j => by simpa only [IrreducibleRep.holonomy, FreeGroup.lift_apply_of, entries] using
        (hσU _ hρU).2 x i j
  have h2 : ContinuousAt (fun y : T × irreducibleModuli g n d => (y.1, (σ y.2).1))
      (z, ρ.toModuli) := continuousAt_fst.prodMk (continuous_subtype_val.continuousAt.comp
        (ContinuousAt.comp (g := σ) (hσU _ hρU).2.continuousAt continuousAt_snd))
  have h3 := ContMDiffAt.comp (g := Φ) (f := fun y : T × irreducibleModuli g n d =>
    (y.1, entries (σ y.2).1)) (z, ρ.toModuli) (by
      rw [hσ]
      exact hΦ.contMDiffAt) (contMDiffAt_fst.prodMk_space (h1.comp (z, ρ.toModuli) contMDiffAt_snd))
  refine h3.congr_of_eventuallyEq ?_
  rw [ContinuousAt, hσ] at h2
  filter_upwards [h2.eventually hG, continuousAt_snd.eventually (hU.mem_nhds hρU)] with y hy hyU
  refine Eq.trans ?_ hy
  exact congrArg (fun m : irreducibleModuli g n d => G y.1 m.1) (hσU _ hyU).1.symm

end IsEntrySmoothAt

end FurtherTheory.Faithful

end
