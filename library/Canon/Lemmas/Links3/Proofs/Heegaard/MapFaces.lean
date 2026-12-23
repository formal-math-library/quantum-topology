import Canon.Lemmas.Links3.Proofs.Heegaard.SquareMap
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Algorithm.Measure
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.DiagramMap
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.DiscRegion

/-!
# The faces of the map of a curve system

The algorithm that makes a Heegaard diagram nice works with the quadrants at the crossings of the
curves.  Its faces are classes of quadrants, two quadrants being in one class if one can go from the
one to the other along edges of the curves, always on the same side.  The quadrants are the darts of
a combinatorial map, and the classes are the faces of this map.

## Main results

* `Published3.Links.MapFaces.existsUnique_face_equiv`: the faces of a square map.
* `Published3.Links.MapFaces.sameFace_iff`: the quadrants of one face of a system of curves.
-/

namespace Published3.Links.MapFaces

open Canon.Floer.Heegaard
open scoped Manifold ContDiff

/-- Two darts lie in one face of a combinatorial map with the rotation and the edges of a square map
exactly when they lie in one face of the square map. -/
theorem face_eq_iff {M : SquareMap} {V E F : Type*} (N : CombinatorialMapB M.Dart V E F)
    (hr : N.rot = SquareMap.rot M) (hf : N.flip = SquareMap.flip M) {x y : M.Dart} :
    N.face x = N.face y ↔ M.SameFace x y := by
  rw [N.face_eq_iff, hr, hf, ← SquareMap.face_eq_iff, CombinatorialMapB.face_eq_iff]
  rfl

/-- **Faces of a square map.**  Let `N` be a combinatorial map on the darts of the square map `M`,
with the rotation and the edges of `M`.  The faces of `M` are the faces of `N`: exactly one
bijection sends the class of every dart to the face of the dart in `N`.  One such map is
`Published3.Links.SquareMap.toMap M`. -/
theorem existsUnique_face_equiv {M : SquareMap} {V E F : Type*} (N : CombinatorialMapB M.Dart V E F)
    (hr : N.rot = SquareMap.rot M) (hf : N.flip = SquareMap.flip M) :
    ∃! e : M.Face ≃ F, ∀ x : M.Dart, e (Quotient.mk _ x) = N.face x := by
  refine ⟨.ofBijective (Quotient.lift N.face fun x y h => (face_eq_iff N hr hf).2 h) ⟨?_, ?_⟩,
    fun x => rfl, fun e he => Equiv.ext fun f => ?_⟩
  · rintro ⟨x⟩ ⟨y⟩ h
    exact Quotient.sound ((face_eq_iff N hr hf).1 h)
  · exact fun f => (N.face_surjective f).imp' (Quotient.mk _) fun _ h => h
  · obtain ⟨x, rfl⟩ := Quotient.mk_surjective f
    exact he x

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : Canon.ManifoldOrientation (𝓡 2) S}

/-- **Faces of a system of curves.**  Two quadrants at the crossings of a system of curves on a
surface are in the relation `SameFace` exactly when they lie in one face of the combinatorial map
that the curves make. -/
theorem sameFace_iff (F : H.CurveFrame o) {d d' : H.Dart} :
    F.SameFace d d' ↔
      (SquareMap.toMap F.toSquareMap).face d = (SquareMap.toMap F.toSquareMap).face d' := by
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (SquareMap.face_eq_iff (M := F.toSquareMap)).symm
  · induction h with
    | rel x y h =>
      obtain ⟨_ | _, rfl⟩ := h
      exacts [.single (.inr rfl), .single (.inl rfl)]
    | refl => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · induction h with
    | refl => exact .refl _
    | tail _ h ih =>
      rcases h with rfl | rfl
      exacts [ih.trans (CurveSystem.CurveFrame.sameFace_edgeStep true _),
        ih.trans (CurveSystem.CurveFrame.sameFace_edgeStep false _)]

end Published3.Links.MapFaces
