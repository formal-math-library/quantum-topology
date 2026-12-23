/-
Local transversality with other models of the normal planes.
-/
import Canon.Published2.LocalTransversality
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Models of the normal planes

## Main results

* `Published2.isLocallyTransverse_iff_of_homeomorph`: local transversality may be stated with any
  spaces homeomorphic to the Euclidean spaces.
* `Published2.isLocallyTransverse_one_one_iff`: for hypersurfaces, with the real line.
* `Published2.exists_chart_of_product`: a product neighbourhood of a manifold, in which two subsets
  are planes, has charts with this property.
-/

open Topology

namespace Published2

variable {X : Type*} [TopologicalSpace X] {k l : ℕ} {S T : Set X}

/-- Local transversality may be stated with normal planes that are homeomorphic to the Euclidean
spaces by maps that preserve zero. -/
theorem isLocallyTransverse_iff_of_homeomorph {V W : Type*} [TopologicalSpace V] [Zero V]
    [TopologicalSpace W] [Zero W] (α : V ≃ₜ EuclideanSpace ℝ (Fin k)) (hα : α 0 = 0)
    (β : W ≃ₜ EuclideanSpace ℝ (Fin l)) (hβ : β 0 = 0) :
    IsLocallyTransverse k l S T ↔ ∀ p ∈ S ∩ T,
      ∃ (m : ℕ) (φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin m) × V × W)),
        p ∈ φ.source ∧ ∀ q ∈ φ.source, (q ∈ S ↔ (φ q).2.1 = 0) ∧ (q ∈ T ↔ (φ q).2.2 = 0) := by
  refine forall₂_congr fun p _ => exists_congr fun m => ⟨?_, ?_⟩
  · rintro ⟨φ, hφ, h⟩
    refine ⟨φ.transHomeomorph ((Homeomorph.refl _).prodCongr (α.symm.prodCongr β.symm)), hφ,
      fun q hq => ?_⟩
    rw [(h q hq).1, (h q hq).2]
    exact ⟨by simp [α.symm_apply_eq, hα], by simp [β.symm_apply_eq, hβ]⟩
  · rintro ⟨φ, hφ, h⟩
    refine ⟨φ.transHomeomorph ((Homeomorph.refl _).prodCongr (α.prodCongr β)), hφ,
      fun q hq => ?_⟩
    rw [(h q hq).1, (h q hq).2]
    exact ⟨by simp [← hα], by simp [← hβ]⟩

/-- Hypersurfaces are locally transverse when around every common point there is a chart with
values in `ℝᵐ × ℝ × ℝ` in which they are `ℝᵐ × 0 × ℝ` and `ℝᵐ × ℝ × 0`. -/
theorem isLocallyTransverse_one_one_iff :
    IsLocallyTransverse 1 1 S T ↔ ∀ p ∈ S ∩ T,
      ∃ (m : ℕ) (φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin m) × ℝ × ℝ)),
        p ∈ φ.source ∧ ∀ q ∈ φ.source, (q ∈ S ↔ (φ q).2.1 = 0) ∧ (q ∈ T ↔ (φ q).2.2 = 0) :=
  let α : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).symm
  isLocallyTransverse_iff_of_homeomorph α.toHomeomorph α.map_zero α.toHomeomorph α.map_zero

/-- Two subsets that are the planes `N × 0 × W` and `N × V × 0` of an open part `N × V × W` of `X`
are so in a chart of `X`, around each point of `N` with a chart of `N`. -/
theorem exists_chart_of_product {N V W : Type*} [TopologicalSpace N] [TopologicalSpace V] [Zero V]
    [TopologicalSpace W] [Zero W] {m : ℕ} {e : N × V × W → X} (he : IsOpenEmbedding e)
    (h : ∀ w a b, (e (w, a, b) ∈ S ↔ a = 0) ∧ (e (w, a, b) ∈ T ↔ b = 0))
    (ψ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin m))) {w : N} (hw : w ∈ ψ.source) :
    ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin m) × V × W), e (w, 0, 0) ∈ φ.source ∧
      ∀ q ∈ φ.source, (q ∈ S ↔ (φ q).2.1 = 0) ∧ (q ∈ T ↔ (φ q).2.2 = 0) := by
  have : Nonempty (N × V × W) := ⟨(w, 0, 0)⟩
  have hs : ∀ x, (he.toOpenPartialHomeomorph e).symm (e x) = x := fun x =>
    he.toOpenPartialHomeomorph_left_inv
  refine ⟨(he.toOpenPartialHomeomorph e).symm.trans (ψ.prod (OpenPartialHomeomorph.refl (V × W))),
    ?_, fun q hq => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨⟨_, Set.mem_univ _, rfl⟩, ?_⟩
    rw [Set.mem_preimage, hs]
    exact ⟨hw, Set.mem_univ _⟩
  · obtain ⟨⟨w, a, b⟩, -, rfl⟩ := hq.1
    rw [(h w a b).1, (h w a b).2, OpenPartialHomeomorph.coe_trans, Function.comp_apply, hs]
    exact ⟨Iff.rfl, Iff.rfl⟩

end Published2
