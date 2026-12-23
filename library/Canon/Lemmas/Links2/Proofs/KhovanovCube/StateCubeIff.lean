/-
A marked diagram has a state cube for a link if and only if it has a Khovanov cube.
-/
import Canon.Lemmas.Diagram.FaceExtension.Exists
import Canon.Lemmas.FloerAnalysis.BDC.HomeomorphTransport
import Canon.Lemmas.Links2.Proofs.KhovanovCube.FromCube
import Canon.Lemmas.Links2.Proofs.KhovanovCube.StateCube

/-!
# State cubes from Khovanov cubes

For a marked diagram and a link, the state cubes of the proofs and the official Khovanov cubes of a
double cover branched along the link exist together.  For one direction the generators over a face
of the state cube are taken (`Published2.Links.KhovanovCube.hasKhovanovCube_of_hasStateCube`).  For
the other one a Khovanov cube is replaced by a finite-dimensional one, and the elements of bases of
its vertices get the positions of a face of a larger diagram that has a crossing on the marked
circle.

## Main statement

* `Published2.Links.KhovanovCube.hasStateCube_iff`: a marked diagram has a state cube for a link if
  and only if it has a Khovanov cube for a double cover branched along the link.
-/

open FloerAnalysis FloerAnalysis.CubeComplex HeegaardFloer Diagram KhovanovB Manifold3 Metric
open scoped Manifold

universe u

namespace Published2.Links.KhovanovCube

/-- Every marked diagram is a face of a diagram that has a dart on the marked circle. -/
theorem exists_face_dart (D : PD) (p : D.Edge) : ∃ (E : PD) (f : PD.FaceMap D E) (q : E.Dart),
    ∀ s, E.dartCircle (f.ext s) q = f.circMap s (D.circleOf s p) := by
  obtain ⟨E, f, hE, -⟩ := PD.exists_loops_zero D
  obtain ⟨a, ha⟩ := Rigidity.exists_circleAt_eq_circleOf p
  have h : ∀ s, E.circleAt (f.ext s) (f.pt a) = f.circMap s (D.circleOf s p) := fun s => by
    rw [← ha, f.circMap_circleAt]
  rcases hx : f.pt a with q | l
  · exact ⟨E, f, q, fun s => by rw [← h, hx]; rfl⟩
  · exact (Fin.cast hE l).elim0

/-- **State cubes and Khovanov cubes.**  Let `L` be a link in the three-sphere with at least one
component, and `Y` a double cover branched along `L`.  A marked diagram has a state cube for `L` if
and only if it has a Khovanov cube for `Y`. -/
theorem hasStateCube_iff {D : PD} {p : D.Edge} {k : ℕ} (hk : 1 ≤ k)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k)
    {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hπ : IsDoubleBranchedCover π L.carrier) :
    FloerAnalysis.BDC.HasStateCube.{u} D p L.carrier ↔
      Published2.KhovanovCube.HasKhovanovCube D p Y := by
  refine ⟨fun h => hasKhovanovCube_of_hasStateCube h hπ, fun ⟨C, hC, hY⟩ => ?_⟩
  obtain ⟨E, f, q, hq⟩ := exists_face_dart D p
  obtain ⟨X, hX, pos, d, hd, hmono, ⟨ψ, hψ⟩, ⟨φ⟩⟩ :=
    exists_positions hC (extEmbedding f) (KhovanovPage.ordConnected_range_ext f)
  let Ψ : ∀ s : D.State, differentialHomology (part pos d {f.ext s}) ≃ₗ[ZMod 2]
      ({x : ReducedState E (E.edgeOf q) // x.1.state = f.ext s} → ZMod 2) := fun s =>
    (ψ s).trans (faceVertexEquiv f hq s).symm
  have hΨ : ∀ s z, faceVertexEquiv f hq s (Ψ s z) = ψ s z := fun s z =>
    (faceVertexEquiv f hq s).apply_symm_apply (ψ s z)
  refine ⟨E, f, q, X, hX, pos, d, hd, hmono, hq, ⟨Ψ, (forall_edge_face_iff hmono hd f hq Ψ).2
    fun I J hIJ z => ?_⟩, fun Z _ _ π' hπ' => ?_⟩
  · exact (hΨ J _).trans ((hψ I J hIJ z).trans (congrArg _ (hΨ I z).symm))
  · exact isHatHomology_congr (φ.symm.trans (ofPositionsHomologyEquiv hmono hd (extEmbedding f)
      (KhovanovPage.ordConnected_range_ext f)).symm)
        (FloerAnalysis.BDC.isHatHomology_of_isDoubleBranchedCover hk L hπ hπ' hY)

end Published2.Links.KhovanovCube
