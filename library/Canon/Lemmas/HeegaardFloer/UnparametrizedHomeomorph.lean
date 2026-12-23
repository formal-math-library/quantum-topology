/-
Homeomorphisms of the spaces of unparametrised holomorphic disks.
-/
import Canon.FloerAnalysis.ModuliTopology
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Homeomorphic spaces of unparametrised disks

A homeomorphism of spaces of continuous maps of the disk that carries the holomorphic disks of one
class to those of another, and translates to translates, descends to a homeomorphism of the spaces
of unparametrised disks with their quotient topologies.

## Main results

* `HeegaardFloer.nonempty_unparametrizedHomeomorph`: the homeomorphism.
-/

open Metric Set Topology FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {X X' : Type*} [TopologicalSpace X]
  [ChartedSpace H X] [TopologicalSpace X'] [ChartedSpace H' X'] [IsManifold I ∞ X]
  [IsManifold I' ∞ X'] {J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
  {J' : ℝ → ∀ p : X', TangentSpace I' p →L[ℝ] TangentSpace I' p} {Tα Tβ : Set X} {Tα' Tβ' : Set X'}
  {x y : X} {x' y' : X'} {φ : WhitneyClass Tα Tβ x y} {φ' : WhitneyClass Tα' Tβ' x' y'}

/-- **The spaces of unparametrised disks are homeomorphic** when a homeomorphism carries the disks
and their translates. -/
theorem nonempty_unparametrizedHomeomorph
    (e : C(closedBall (0 : ℂ) 1, X) ≃ₜ C(closedBall (0 : ℂ) 1, X'))
    (hm : ∀ u, e u ∈ moduliSpace I' J' Tα' Tβ' x' y' φ' ↔ u ∈ moduliSpace I J Tα Tβ x y φ)
    (ht : ∀ u, e '' {v | IsTranslate u v} = {v | IsTranslate (e u) v}) :
    Nonempty (UnparametrizedModuliSpace I J Tα Tβ x y φ ≃ₜ
      UnparametrizedModuliSpace I' J' Tα' Tβ' x' y' φ') := by
  have himg : image e '' unparametrizedModuli I J Tα Tβ x y φ =
      unparametrizedModuli I' J' Tα' Tβ' x' y' φ' := by
    ext O
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨e u, (hm u).2 hu, ht u⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨u, rfl⟩ := e.surjective v
      exact ⟨_, ⟨u, (hm u).1 hv, rfl⟩, ht u⟩
  let E : moduliSpace I J Tα Tβ x y φ ≃ₜ moduliSpace I' J' Tα' Tβ' x' y' φ' :=
    e.subtype fun u => (hm u).symm
  let F : unparametrizedModuli I J Tα Tβ x y φ ≃ unparametrizedModuli I' J' Tα' Tβ' x' y' φ' :=
    (Equiv.Set.image _ _ (image_injective.2 e.injective)).trans (Equiv.setCongr himg)
  have hF : ∀ u, F (UnparametrizedModuliSpace.mk I J Tα Tβ x y φ u) =
      UnparametrizedModuliSpace.mk I' J' Tα' Tβ' x' y' φ' (E u) := fun u => Subtype.ext (ht u.1)
  exact ⟨{
    toEquiv := F
    continuous_toFun := continuous_coinduced_dom.2
      ((continuous_coinduced_rng.comp E.continuous).congr fun u => (hF u).symm)
    continuous_invFun := continuous_coinduced_dom.2
      ((continuous_coinduced_rng.comp E.symm.continuous).congr fun u => by
        refine (F.symm_apply_eq.2 ?_).symm
        exact ((hF (E.symm u)).trans (congrArg _ (E.apply_symm_apply u))).symm) }⟩

end HeegaardFloer

end
