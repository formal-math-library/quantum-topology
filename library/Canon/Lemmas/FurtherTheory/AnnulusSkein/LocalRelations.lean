/-
The relations of crossing triples and inserted curls in the skein of the two relations.
-/
import Canon.Homfly.AnnulusSkein.LocalRelations
import Canon.Lemmas.Homfly.CrossingCurlForms

/-!
# The relations hold in the skein of the crossing and curl relations

* `FurtherTheory.mk_crossingTriple`, `FurtherTheory.mk_curlInsertion`: the two relations.
-/

noncomputable section

namespace FurtherTheory

open Homfly

variable {R : Type*} [CommRing R] {x v : Rˣ} {z : R} {F : Set ℂ}

/-- The crossing relation holds on the classes of a crossing triple. -/
theorem mk_crossingTriple {Dp Dm D₀ : ClosedLink F}
    (h : IsCrossingTriple Dp Dm D₀) :
    (↑x⁻¹ : R) • CrossingCurlSkein.mk x v z Dp - (x : R) • CrossingCurlSkein.mk x v z Dm =
      z • CrossingCurlSkein.mk x v z D₀ := by
  obtain ⟨φ, hφ, hp, hm, hz, hpm, hpz⟩ := h
  rw [← sub_eq_zero, ← CrossingCurlSkein.proj_single, ← CrossingCurlSkein.proj_single,
    ← CrossingCurlSkein.proj_single, ← map_sub, ← map_sub]
  exact CrossingCurlSkein.proj_eq_zero_iff.2 (Submodule.subset_span
    (Or.inl ⟨φ, Dp, Dm, D₀, hφ, hp, hm, hz, hpm, hpz, rfl⟩))

/-- The curl relation holds on the classes of a diagram and the diagram with a curl inserted. -/
theorem mk_curlInsertion {D D' : ClosedLink F} (h : IsCurlInsertion D D') :
    CrossingCurlSkein.mk x v z D' = ((x : R) * ↑v⁻¹) • CrossingCurlSkein.mk x v z D := by
  obtain ⟨φ, hφ, h₀, h₁, ha⟩ := h
  rw [← sub_eq_zero, ← one_smul R (CrossingCurlSkein.mk x v z D'),
    ← CrossingCurlSkein.proj_single, ← CrossingCurlSkein.proj_single, ← map_sub]
  exact CrossingCurlSkein.proj_eq_zero_iff.2 (Submodule.subset_span
    (Or.inr ⟨φ, D', D, hφ, h₁, h₀, ha, rfl⟩))

end FurtherTheory

end
