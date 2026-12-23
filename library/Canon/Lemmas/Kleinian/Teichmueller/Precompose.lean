/-
Deformations composed with a fixed quasiconformal map that conjugates one group into another.
-/
import Canon.Lemmas.Kleinian.Teichmueller.Parameter

/-!
# Precomposition

A normalised quasiconformal map `R` that carries the group and the invariant set of a frame `B`
into those of a frame `A` turns deformations `x` of `A` into deformations `x ∘ R` of `B`.  The
operation respects equivalence, so it gives a map of classes, and a coefficient invariant at `x`
is invariant at `x ∘ R`.

## Main definitions

* `Kleinian.Teichmueller.Frame.Pulls A B R`: `R` carries `B` into `A`.
* `Kleinian.Teichmueller.Deformation.precomp`: the deformation `x ∘ R`.
* `Kleinian.Teichmueller.Space.precomp`: the map of classes.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Metric Set Topology
open scoped MatrixGroups OnePoint ComplexConjugate
open StableMappingClass.Moduli MeasurableRiemann Kleinian.Deformation

namespace Kleinian.Teichmueller

variable {A B : Frame} {R : ℂ ≃ₜ ℂ} {x x' : Deformation A}

/-- `R` is a normalised quasiconformal map that conjugates the group of `B` into that of `A` and
maps the set of `B` into that of `A`. -/
structure Frame.Pulls (A B : Frame) (R : ℂ ≃ₜ ℂ) : Prop where
  exists_bound : ∃ d, 0 ≤ d ∧ IsNormalisedQC (Real.tanh d) R
  exists_conjugates : ∀ b ∈ B.group, ∃ a ∈ A.group, Conjugates R b a
  mapsTo : MapsTo R.onePointCongr B.boundary A.boundary

/-- The deformation `x ∘ R`. -/
def Deformation.precomp (x : Deformation A) (h : A.Pulls B R) : Deformation B where
  map := R.trans x.map
  exists_bound := by
    obtain ⟨d, hd, hR⟩ := h.exists_bound
    obtain ⟨e, he, hx⟩ := x.exists_bound
    exact ⟨d + e, add_nonneg hd he, isNormalisedQC_trans hd he hR hx⟩
  exists_conjugates b hb := by
    obtain ⟨a, ha, hba⟩ := h.exists_conjugates b hb
    exact (x.exists_conjugates a ha).imp fun _ hc => hba.trans hc

/-- Equivalent deformations stay equivalent. -/
theorem Deformation.precomp_congr (h : A.Pulls B R) (hx : x ≈ x') :
    x.precomp h ≈ x'.precomp h := fun u hu => by
  induction u using OnePoint.rec with
  | infty => rfl
  | coe z =>
    have := hx (h.mapsTo hu)
    rw [onePointCongr_coe, onePointCongr_coe, onePointCongr_coe] at this
    exact this

/-- Coefficients invariant at `x` are invariant at `x ∘ R`. -/
theorem IsInvariant.precomp (h : A.Pulls B R) {μ : ℂ → ℂ} (hμ : IsInvariant x μ) :
    IsInvariant (x.precomp h) μ := fun b hb g hg => by
  obtain ⟨a, ha, hba⟩ := h.exists_conjugates b hb
  obtain ⟨c, hc⟩ := x.exists_conjugates a ha
  refine hμ a ha g ?_
  rwa [← (hba.trans hc).unique (show Conjugates (R.trans x.map) b g from hg)]

namespace Space

/-- The map of classes induced by precomposition. -/
def precomp (h : A.Pulls B R) : Space A → Space B :=
  Quotient.lift (fun x => mk (x.precomp h)) fun _ _ hx =>
    mk_eq_mk.2 (Deformation.precomp_congr h hx)

/-- The value on a class. -/
theorem precomp_mk (h : A.Pulls B R) (x : Deformation A) :
    precomp h (mk x) = mk (x.precomp h) := rfl

end Space

end Kleinian.Teichmueller
