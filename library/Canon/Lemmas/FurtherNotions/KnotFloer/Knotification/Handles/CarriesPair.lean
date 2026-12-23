/-
Diffeomorphisms that carry one link in an oriented three-manifold to another.
-/
import Canon.Lemmas.Knot.RunsAlong
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Diffeomorphisms that carry links to links

## Main definitions

* `FurtherNotions.KnotFloer.CarriesPair`: a diffeomorphism carries an oriented three-manifold and an
  oriented link in it to others.

## Main results

* `FurtherNotions.KnotFloer.CarriesPair.trans`, `FurtherNotions.KnotFloer.CarriesPair.symm`.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace FurtherNotions.KnotFloer

variable {M N P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P] {l l' l'' : ℕ}

/-- A diffeomorphism of oriented three-manifolds carries the link `L` to the link `L'`, with its
direction. -/
structure CarriesPair (o : Manifold.Orientation (𝓡 3) M) (L : Knot.Link (𝓡 3) M l)
    (o' : Manifold.Orientation (𝓡 3) N) (L' : Knot.Link (𝓡 3) N l')
    (Ψ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) : Prop where
  preserves : o.Preserves o' Ψ
  mem_carrier_iff : ∀ x, Ψ x ∈ L'.carrier ↔ x ∈ L.carrier
  runsAlong : ∀ c s, L'.RunsAlong (Ψ ∘ L c) s

namespace CarriesPair

variable {o : Manifold.Orientation (𝓡 3) M} {L : Knot.Link (𝓡 3) M l}
  {o' : Manifold.Orientation (𝓡 3) N} {L' : Knot.Link (𝓡 3) N l'}
  {o'' : Manifold.Orientation (𝓡 3) P} {L'' : Knot.Link (𝓡 3) P l''}
  {Ψ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N} {Ψ' : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ P}

protected theorem refl (o : Manifold.Orientation (𝓡 3) M) (L : Knot.Link (𝓡 3) M l) :
    CarriesPair o L o L (Diffeomorph.refl (𝓡 3) M ∞) :=
  ⟨Manifold.Orientation.Preserves.id o, fun _ => Iff.rfl,
    fun c _ => ⟨c, id, by simp, .of_forall fun _ => rfl⟩⟩

theorem trans (h : CarriesPair o L o' L' Ψ) (h' : CarriesPair o' L' o'' L'' Ψ') :
    CarriesPair o L o'' L'' (Ψ.trans Ψ') :=
  ⟨fun x => (h'.preserves _).comp (h.preserves x) (Ψ'.contMDiff.mdifferentiable (by simp) _)
      (Ψ.contMDiff.mdifferentiable (by simp) _),
    fun x => (h'.mem_carrier_iff _).trans (h.mem_carrier_iff x),
    fun c s => (h.runsAlong c s).comp fun c' u _ => h'.runsAlong c' u⟩

theorem symm (h : CarriesPair o L o' L' Ψ) : CarriesPair o' L' o L Ψ.symm := by
  have hΨ : ∀ y, Ψ (Ψ.symm y) = y := Ψ.apply_symm_apply
  have hL : ∀ y, Ψ.symm y ∈ L.carrier ↔ y ∈ L'.carrier := fun y => by
    rw [← h.mem_carrier_iff, hΨ]
  refine ⟨h.preserves.diffeomorph_symm, hL, fun c s => Knot.Link.RunsAlong.of_comp (i := Ψ)
    (L := L') ⟨c, id, by simp, .of_forall fun t => hΨ _⟩
    (Ψ.symm.contMDiff.contMDiffAt.comp s (L'.contMDiff c).contMDiffAt)
    (.of_forall fun t => (hL _).2 (mem_iUnion.2 ⟨c, t, rfl⟩)) fun c' u _ => h.runsAlong c' u⟩

theorem of_neg (h : CarriesPair (-o) L (-o') L' Ψ) : CarriesPair o L o' L' Ψ :=
  ⟨Manifold.Orientation.preserves_neg_neg_iff.1 h.preserves, h.mem_carrier_iff, h.runsAlong⟩

end CarriesPair

end FurtherNotions.KnotFloer
