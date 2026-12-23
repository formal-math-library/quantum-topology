/-
The smooth fused knot among its rings.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.FlatRings
import Canon.Lemmas.FurtherProofs.HaydenSundberg.FusionPolygons
import Canon.Lemmas.FurtherProofs.HaydenSundberg.PackedPolygons
import Canon.Lemmas.FurtherProofs.HaydenSundberg.PolygonCrossings

/-!
# The smooth fused knot

Rounding the corners of the fused knot gives a smooth knot off the rings.  Together with the rings
it is in the class of the polygons, and its crossings with the discs of the rings are known.

## Main definitions

* `FurtherProofs.HaydenSundberg.ringedKnot`: the smooth knot.

## Main results

* `FurtherProofs.HaydenSundberg.disjoint_ringedKnot`: the knot does not meet the rings.
* `FurtherProofs.HaydenSundberg.isRoundedBy_ringedKnot`: the class of the knot with the rings.
* `FurtherProofs.HaydenSundberg.hasCrossings_ringedKnot`: the crossings with the discs.
* `FurtherProofs.HaydenSundberg.exists_mollify_ringedKnot`: the knot is a rounded polygon.
-/

noncomputable section

open Set Knot Knot.PolygonChain Diagram
open scoped Manifold

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The vertices of the fused knot. -/
def fusedVertex (k : Fin 68) : Point := fusedPolygon.get k

/-- The fused knot is embedded. -/
theorem isValid_fusedPolygon : IsValid [fusedPolygon] :=
  PackedPolygons.isValid_of_validB 100 (by decide +kernel)

/-- The edges of the fused knot pass the discs of the rings near their centres. -/
theorem edgePasses_fusedVertex (k : Fin 68) :
    EdgePasses ringCentre ringRadius [3, 0, 2, 1] (fusedVertex k) (fusedVertex (k + 1)) := by
  decide +kernel +revert

/-- The crossings of the fused knot with the discs of the rings. -/
theorem polygonWord_fusedVertex : polygonWord ringCentre ringRadius [3, 0, 2, 1] fusedVertex =
    [(2, true), (0, false), (3, false), (2, true), (0, true), (1, true), (0, true), (1, true),
      (2, false), (3, true), (0, true)] := by
  decide +kernel

theorem ofFn_fusedVertex :
    (List.ofFn fun k => point 1 (fusedVertex k)) = fusedPolygon.map (point 1) :=
  List.map_ofFn.symm.trans (congrArg (List.map (point 1)) (List.ofFn_get fusedPolygon))

theorem injOn_fusedVertex : InjOn
    (polygonPoint fun _ : Fin 1 => fun k => point 1 (fusedVertex k)) (univ ×ˢ Ico (0 : ℝ) 1) := by
  refine injOn_polygonPoint (fun _ => (point_injective one_pos).comp ?_) ?_
  · exact List.Nodup.injective_get (l := fusedPolygon) (by decide +kernel)
  · have h := isValid_fusedPolygon.embedded (n := 1) one_pos rfl
    convert h using 1
    refine funext fun i => ofFn_fusedVertex.trans ?_
    rw [Subsingleton.elim i 0]
    rfl

theorem ringRadius_pos (i : Fin 4) : 0 < ringRadius i := by
  decide +revert

/-- **Rounding the fused knot.** -/
theorem exists_ringedKnot :
    ∃ (K : Link (𝓡 3) E3 1) (hK : Disjoint K.carrier (twistCircles ringSite)),
      IsRoundedBy (Fin.cons (fusedPolygon.map (point 1)) fun i =>
        ringSquare ![(ringCentre i).1, (ringCentre i).2.1, (ringCentre i).2.2]
          ![ringRadius i, ringRadius i, 1]) (ringLink isTwistSites_ringSite hK) ∧
      (∃ s, HasCrossings ringSite (K 0) s (s + 2 * Real.pi) [(2, true), (0, false), (3, false),
        (2, true), (0, true), (1, true), (0, true), (1, true), (2, false), (3, true), (0, true)]) ∧
      ∃ φ : ContDiffBump (0 : ℝ), φ.rOut * 68 / (2 * Real.pi) ≤ 1 / 1000 ∧
        ∀ t, K 0 t = mollify φ (polygonLoop fun k => point 1 (fusedVertex k)) t := by
  obtain ⟨η₁, hη₁, H₁⟩ := exists_hasCrossings_mollify ringRadius_pos edgePasses_fusedVertex
  obtain ⟨η₂, hη₂, H₂⟩ := exists_isRoundedBy_ringLink (fun i => roundSite_pos ringRadius_pos i)
    isTwistSites_ringSite injOn_fusedVertex fun i t w =>
      sq_norm_lt_of_edgePasses ringRadius_pos edgePasses_fusedVertex
  have hπ : 0 < 2 * Real.pi / 68000 := by positivity
  obtain ⟨η, hη, h1, h2, h3⟩ : ∃ η, 0 < η ∧ η ≤ η₁ ∧ η ≤ η₂ ∧ η ≤ 2 * Real.pi / 68000 :=
    ⟨min (min η₁ η₂) (2 * Real.pi / 68000), lt_min (lt_min hη₁ hη₂) hπ,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  let φ : ContDiffBump (0 : ℝ) := ⟨η / 2, η, half_pos hη, half_lt_self hη⟩
  obtain ⟨K, hK, hφ, h⟩ := H₂ φ h2
  refine ⟨K, hK, ofFn_fusedVertex ▸ h, ?_, φ, ?_, hφ⟩
  · obtain ⟨s, hs⟩ := H₁ φ h1
    rw [← funext hφ, polygonWord_fusedVertex] at hs
    exact ⟨s, hs⟩
  · rw [div_le_iff₀ Real.two_pi_pos]
    change η * 68 ≤ _
    linarith

/-- **The smooth fused knot.** -/
def ringedKnot : Link (𝓡 3) E3 1 := exists_ringedKnot.choose

/-- The knot does not meet the rings. -/
theorem disjoint_ringedKnot : Disjoint ringedKnot.carrier (twistCircles ringSite) :=
  exists_ringedKnot.choose_spec.choose

/-- The knot and the rings are in the class of the polygon and the inscribed squares. -/
theorem isRoundedBy_ringedKnot : IsRoundedBy (Fin.cons (fusedPolygon.map (point 1)) fun i =>
    ringSquare ![(ringCentre i).1, (ringCentre i).2.1, (ringCentre i).2.2]
      ![ringRadius i, ringRadius i, 1]) (ringLink isTwistSites_ringSite disjoint_ringedKnot) :=
  exists_ringedKnot.choose_spec.choose_spec.1

/-- The crossings of the knot with the discs of the rings. -/
theorem hasCrossings_ringedKnot : ∃ s, HasCrossings ringSite (ringedKnot 0) s (s + 2 * Real.pi)
    [(2, true), (0, false), (3, false), (2, true), (0, true), (1, true), (0, true), (1, true),
      (2, false), (3, true), (0, true)] :=
  exists_ringedKnot.choose_spec.choose_spec.2.1

/-- The knot is the polygon with the corners rounded. -/
theorem exists_mollify_ringedKnot : ∃ φ : ContDiffBump (0 : ℝ),
    φ.rOut * 68 / (2 * Real.pi) ≤ 1 / 1000 ∧
      ∀ t, ringedKnot 0 t = mollify φ (polygonLoop fun k => point 1 (fusedVertex k)) t :=
  exists_ringedKnot.choose_spec.choose_spec.2.2

end FurtherProofs.HaydenSundberg

end
