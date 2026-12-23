/-
The surface of a closure has an oriented collar.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.DualCollar
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.Genus
import Canon.Lemmas.Sutured.ClosureSurface
import Canon.Surface.ClosedOriented

/-!
# The surface of a closure

The surface of a closure of a sutured manifold is closed, connected and oriented, and it has an
oriented collar by which it is dual to the map to the circle.

## Main results

* `InstantonKnot.exists_closureCollar`: the collar of the surface of a closure.
* `InstantonKnot.exists_isOfType_dual`: the type of the surface.
-/

open Set Topology
open scoped Manifold ContDiff

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace FurtherProofs.InstantonKnot

open Sutured

variable {M Y : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {oY : Manifold.Orientation (𝓡 3) Y}

omit [T2Space Y] in
/-- The genus of the surface in the middle of a collar is that of the closure. -/
theorem _root_.Sutured.SuturedManifold.Closure.genus_eq_of_isDual {S : Type} [TopologicalSpace S]
    {g : ℕ} (hg : Surface.IsOfType S g 0 0) (C : γ.Closure oY) {u : S × ℝ → Y}
    (hu : IsOpenEmbedding u) (hd : IsDual C.dual u) : (g : ℤ) = C.genus := by
  have hi : IsEmbedding fun p : S => u (p, 0) := hu.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hr : range (fun p : S => u (p, 0)) = C.surface := Set.ext fun y =>
    (hd.eq_one_iff y).symm.trans (C.dual_eq_one y)
  have hχ := hg.eulerCharacteristic_eq_of_compact.2
  rw [AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
    (hi.toHomeomorph.trans (Homeomorph.setCongr hr))] at hχ
  rw [SuturedManifold.Closure.genus, hχ]
  omega

/-- **The collar of a closure.**  The surface of a closure has a smooth oriented collar by a closed
surface of its genus. -/
theorem exists_closureCollar [CompactSpace Y] (hb : ∀ x ∈ (𝓡∂ 3).boundary M,
    (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty) (C : γ.Closure oY) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S)
      (_ : IsManifold (𝓡 2) ∞ S) (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
      (g : ℕ) (s : Surface.ClosedOriented S g) (u : S × ℝ → Y), (g : ℤ) = C.genus ∧
        IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u ∧ IsOpenEmbedding u ∧ IsDual C.dual u ∧
          (s.orientation.prod Manifold.lineOrientation).Preserves oY u := by
  have hc : {y | C.dual y = 1} = C.surface := Set.ext C.dual_eq_one
  obtain ⟨S, _, _, _, _, _, _, o, u, h1, h2, h3, h4⟩ := exists_dualCollar oY C.contMDiff_dual
    C.norm_dual C.dual_regular (hc ▸ C.isConnected_surface hb)
  obtain ⟨g, hg⟩ := PropertyP.exists_isOfType o
  exact ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, g, ⟨o, hg⟩, u, C.genus_eq_of_isDual hg h2 h3, h1, h2, h3, h4⟩

/-- The type of the surface of a closure. -/
theorem exists_isOfType_dual [CompactSpace Y] (hγ : γ.IsBalanced) (C : γ.Closure oY) :
    ∃ g : ℕ, (g : ℤ) = C.genus ∧ Surface.IsOfType {y | C.dual y = 1} g 0 0 := by
  obtain ⟨S, _, _, _, _, _, _, g, s, u, hg, -, hu, hd, -⟩ := exists_closureCollar hγ.2.2 C
  exact ⟨g, hg, s.isOfType.of_homeomorph
    ((hu.isEmbedding.comp (isEmbedding_prodMkLeft 0)).toHomeomorph.trans
      (.setCongr (ext fun y => (hd.eq_one_iff y).symm)))⟩

end FurtherProofs.InstantonKnot
