/-
The halves of the band of the fused knot are pulled back.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.FusionPolygons
import Canon.Lemmas.FurtherProofs.HaydenSundberg.PackedPolygons
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TwistTubes
import Canon.Lemmas.FurtherProofs.HaydenSundberg.RingObstacle

/-!
# The band pulled back

After the band of the fused knot is cut, its halves are pulled back out of the rings.  No link of
the isotopy meets the rings.

## Main definitions and results

* `FurtherProofs.HaydenSundberg.offRings`: a triangle avoids the rings.
* `FurtherProofs.HaydenSundberg.carrier_subset_compl_ringSite`: a polygonal link avoids the rings.
* `FurtherProofs.HaydenSundberg.isRoundedWithin_splitPolygons`: the run.
-/

noncomputable section

open Set Knot Knot.PolygonChain PolyLink
open FarFloer.HaydenSundberg (IsRoundedWithin runSafe)
open scoped Manifold

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The triangle avoids the rings. -/
def offRings (A B C : Point) : Bool :=
  (List.finRange 4).all fun i => offRing (ringCentre i) (ringRadius i) A B C

/-- The rings are closed. -/
theorem isOpen_compl_ringSite : IsOpen (twistCircles ringSite)ᶜ :=
  (isClosed_iUnion_of_finite fun i =>
    (isCompact_image_twistCircle isTwistSites_ringSite i).isClosed).isOpen_compl

/-- A triangle that passes the test avoids the rings. -/
theorem triangle_subset_compl_ringSite {A B C : Point} (h : offRings A B C) :
    triangle (point 1 A) (point 1 B) (point 1 C) ⊆ (twistCircles ringSite)ᶜ := by
  rw [twistCircles, compl_iUnion]
  refine subset_iInter fun i => ?_
  have hr : ∀ i, 0 < ringRadius i := by decide
  exact triangle_subset_compl_of_offRing (hr i) (List.all_eq_true.1 h i (List.mem_finRange i)) 1

/-- A polygonal link whose edges pass the test avoids the rings. -/
theorem carrier_subset_compl_ringSite (n : ℕ) {S : List (List Point)}
    (h : (allEdges S).all fun e => offRings e.1 e.2 e.2) :
    (polyLink n 1 S).carrier ⊆ (twistCircles ringSite)ᶜ := by
  rintro x ⟨e, he, hx⟩
  obtain ⟨e₀, he₀, rfl⟩ := exists_of_mem_edges he
  exact triangle_subset_compl_ringSite (List.all_eq_true.1 h e₀ he₀)
    (segment_subset_triangle _ _ _ hx)

/-- The steps that pull the halves of the band back. -/
def pullSteps : List Step :=
  [.delete 0 43, .delete 0 0, .delete 0 47, .delete 0 0, .insert 0 1 (-34, 42, 5), .delete 0 1,
    .insert 0 0 (-34, 42, 0), .delete 0 1, .insert 0 42 (-34, -40, 5), .delete 0 46,
    .insert 0 0 (-34, -40, 0), .delete 0 46, .delete 0 2, .delete 0 0, .delete 1 20, .delete 1 20,
    .delete 1 19, .delete 1 0, .delete 1 17, .delete 1 0, .insert 1 14 (46, -38, 0),
    .insert 1 3 (46, -38, 8), .delete 1 17, .delete 1 16]

/-- The cut knot is embedded. -/
theorem isValid_cutPolygons : IsValid cutPolygons :=
  PackedPolygons.isValid_of_validB 100 (by decide +kernel)

/-- The knot and the unknot are embedded. -/
theorem isValid_splitPolygons : IsValid splitPolygons :=
  PackedPolygons.isValid_of_validB 100 (by decide +kernel)

/-- The run ends at the knot and the unknot. -/
theorem pullSteps_eq : run pullSteps cutPolygons =
    some [(splitPolygons.getD 0 []).rotate 41, (splitPolygons.getD 1 []).rotate 14] :=
  PackedPolygons.eq_some_of_runsB 100 (by decide +kernel)

/-- **The band pulled back.**  A link near the two components of the cut knot, up to isotopy off the
rings, is one near the knot and the unknot. -/
theorem isRoundedWithin_splitPolygons {L : Link 𝓘(ℝ, E3) E3 2}
    (h : IsRoundedWithin (twistCircles ringSite)ᶜ (polyLink 2 1 cutPolygons) L) :
    IsRoundedWithin (twistCircles ringSite)ᶜ (polyLink 2 1 splitPolygons) L := by
  refine ((IsRoundedWithin.of_run one_pos isOpen_compl_ringSite
    (fun A B C h => triangle_subset_compl_ringSite h) rfl
    (isValid_cutPolygons.embedded one_pos rfl)
    (carrier_subset_compl_ringSite 2 (by decide +kernel)) pullSteps_eq
    (by decide +kernel)).2.2.2 L h).of_isRotated fun i => ?_
  fin_cases i
  · exact (List.IsRotated.forall (splitPolygons.getD 0 []) 41).map (point 1)
  · exact (List.IsRotated.forall (splitPolygons.getD 1 []) 14).map (point 1)

end FurtherProofs.HaydenSundberg

end
