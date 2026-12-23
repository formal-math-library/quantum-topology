/-
The torus with one circle for each family as a multi-diagram.
-/
import Canon.FloerAnalysis.MultiDiagram
import Canon.Lemmas.FurtherProofs.NeckTriangles.ThinCircle
import Canon.Lemmas.Surface.TorusType

/-!
# The torus as a diagram

A system of circles of the torus, one for each family, is a multi-diagram with one basepoint, at the
puncture.

## Main definitions

* `FurtherProofs.NeckTriangles.torusMultiDiagram`: the torus as a multi-diagram.
-/

open Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis.Stab

/-- The torus with one circle for each family and the puncture as basepoint. -/
abbrev torusMultiDiagram {n : ℕ} (hn : 2 ≤ n) {δ : Fin n → Circle → AngleTorus}
    (hδ : IsTorusSystem δ) : MultiDiagram n where
  two_le := hn
  genus := 1
  k := 1
  d := 1
  d_add_one := rfl
  d_pos := one_pos
  Surface := AngleTorus
  riemannSurface := { toIsManifold := inferInstance, toT2Space := inferInstance }
  nonemptySurface := ⟨torusCoordinates.point 0⟩
  isOfType := Surface.isOfType_torus
  curve i _ := δ i
  w _ := torusCoordinates.point 0
  curve_isSmoothEmbedding i _ :=
    have : IsManifold 𝓘(ℝ, ℂ) ∞ AngleTorus := SmoothEmbedding.isManifold_real _
    SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
      (fun x => by rw [mfderiv_id]; exact fun _ _ h => h) (fun _ => rfl) (hδ.injective i)
      (hδ.contMDiff i) (hδ.velocity_ne_zero i)
  curve_disjoint _ m m' h := absurd (Subsingleton.elim m m') h
  transverse i j hij _ _ := hδ.transverse i j hij
  no_triple_point i j l hij hjl hil _ _ _ := hδ.no_triple_point i j l hij hjl hil
  w_injective m m' _ := Subsingleton.elim m m'
  w_notMem _ i h := by
    obtain ⟨_, t, ht⟩ := mem_iUnion.1 h
    exact hδ.notMem i t (ht ▸ torusCoordinates.point_mem 0)
  component i p hp := by
    rw [iUnion_const] at hp ⊢
    exact ⟨0, (hδ.isPreconnected_compl i).subset_connectedComponentIn hp subset_rfl
      fun ⟨t, ht⟩ => hδ.notMem i t (ht ▸ torusCoordinates.point_mem 0),
      fun _ _ => Subsingleton.elim _ _⟩

end FurtherProofs.NeckTriangles

end
