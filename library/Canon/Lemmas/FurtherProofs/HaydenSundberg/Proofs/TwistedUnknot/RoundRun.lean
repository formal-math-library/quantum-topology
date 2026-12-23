/-
The unknot of the cut knot drawn round the axis of the first ring.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.PackedPolygons
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.FusionRun

/-!
# The unknot round the axis

The unknot of the cut knot passes the disc of the first ring twice.  A checked run of triangle moves
off this ring turns it into a polygon that goes once round the axis of the ring.

## Main definitions and results

* `FurtherProofs.HaydenSundberg.roundPolygon`: the polygon.
* `FurtherProofs.HaydenSundberg.isRoundedWithin_roundPolygon`: the run.
-/

noncomputable section

open Set Knot Knot.PolygonChain PolyLink
open FarFloer.HaydenSundberg (IsRoundedWithin)
open scoped Manifold

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A polygon that goes once round the axis of the first ring and, meanwhile, twice round the
ring. -/
def roundPolygon : List Point :=
  [(20, 0, 0), (16, 16, 8), (0, 40, 8), (-40, 40, 0), (-20, 0, 0), (-16, -16, 8), (0, -40, 8),
    (40, -40, 0)]

/-- The steps from the unknot to the polygon. -/
def roundSteps : List Step :=
  [.insert 0 1 (-20, 0, 0), .insert 0 0 (20, 0, 0), .insert 0 0 (-40, 40, 0), .delete 0 3,
    .insert 0 0 (-16, -16, 8), .delete 0 1, .insert 0 0 (0, -40, 8), .delete 0 1, .delete 0 1,
    .delete 0 1, .insert 0 2 (16, 16, 8), .delete 0 1, .insert 0 0 (0, 40, 8), .delete 0 2,
    .delete 0 0, .delete 0 1, .insert 0 6 (40, -40, 0), .delete 0 1, .delete 0 0, .delete 0 0,
    .delete 0 3, .insert 0 1 (46, 46, 0), .delete 0 1, .insert 0 0 (46, 46, 8), .delete 0 11,
    .delete 0 9, .delete 0 0, .insert 0 0 (0, 40, 8), .delete 0 1, .delete 0 1,
    .insert 0 4 (20, 0, 0), .delete 0 1]

/-- The run ends at the polygon. -/
theorem roundSteps_run : run roundSteps [splitPolygons.getD 1 []] = some [roundPolygon] :=
  PackedPolygons.eq_some_of_runsB 100 (by decide +kernel)

/-- The ring is closed. -/
theorem isOpen_compl_ringSite_zero : IsOpen (ringSite 0 '' twistCircle)ᶜ :=
  (isCompact_image_twistCircle isTwistSites_ringSite 0).isClosed.isOpen_compl

/-- A triangle that passes the test avoids the first ring. -/
theorem triangle_subset_compl_ringSite_zero {A B C : Point} (h : offRing (0, 0, 3) 32 A B C) :
    triangle (point 1 A) (point 1 B) (point 1 C) ⊆ (ringSite 0 '' twistCircle)ᶜ :=
  triangle_subset_compl_of_offRing (by norm_num) h 1

/-- **The unknot round the axis.**  A link near the unknot, up to isotopy off the first ring, is one
near the round polygon. -/
theorem isRoundedWithin_roundPolygon {V : Link 𝓘(ℝ, E3) E3 1}
    (h : IsRoundedWithin (ringSite 0 '' twistCircle)ᶜ (polyLink 1 1 [splitPolygons.getD 1 []]) V) :
    (polyLink 1 1 [roundPolygon]).Embedded ∧
      (polyLink 1 1 [roundPolygon]).carrier ⊆ (ringSite 0 '' twistCircle)ᶜ ∧
      IsRoundedWithin (ringSite 0 '' twistCircle)ᶜ (polyLink 1 1 [roundPolygon]) V := by
  have hv : IsValid [splitPolygons.getD 1 []] :=
    PackedPolygons.isValid_of_validB 100 (by decide +kernel)
  have hc : (polyLink 1 1 [splitPolygons.getD 1 []]).carrier ⊆ (ringSite 0 '' twistCircle)ᶜ := by
    rintro x ⟨e, he, hx⟩
    obtain ⟨e₀, he₀, rfl⟩ := exists_of_mem_edges he
    have : (allEdges [splitPolygons.getD 1 []]).all
      fun e => offRing (0, 0, 3) 32 e.1 e.2 e.2 := by decide +kernel
    exact triangle_subset_compl_ringSite_zero (List.all_eq_true.1 this e₀ he₀)
      (segment_subset_triangle _ _ _ hx)
  obtain ⟨-, h1, h2, h3⟩ := IsRoundedWithin.of_run one_pos isOpen_compl_ringSite_zero
    (fun A B C h => triangle_subset_compl_ringSite_zero h) rfl (hv.embedded one_pos rfl) hc
    roundSteps_run (by decide +kernel)
  exact ⟨h1, h2, h3 V h⟩

end FurtherProofs.HaydenSundberg

end
