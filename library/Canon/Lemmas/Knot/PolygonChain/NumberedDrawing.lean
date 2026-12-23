/-
States that checked runs move to drawings of one code.
-/
import Canon.Knot.IntFramed
import Canon.Lemmas.Diagram.NumberedUnique.IntegerPolygons
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.PolygonChain.Class
import Canon.Lemmas.Knot.Sphere

/-!
# One code for two states

Two states of integer polygons that checked runs in finer units move to drawings of one code have
isotopic links around them, the polygons being matched through the passages of the code.  The
framed links in the sphere follow.

## Main results

* `Knot.PolygonChain.isotopicB_of_runs_draws`, `Knot.PolygonChain.framed_isotopicB_of_runs_draws`.
-/

open scoped Manifold
open PolyLink Kirby.DualHandles

noncomputable section

namespace Knot.PolygonChain

variable {k : ℕ} {D : Diagram.PD} {m m' : Fin k → ℕ} {c c' : ℕ}
  {u : (j : Fin k) → Fin (m j + 1) → Point} {u' : (j : Fin k) → Fin (m' j + 1) → Point}
  {A B : Fin D.numCrossings → Σ j : Fin k, Fin (m j + 1)}
  {A' B' : Fin D.numCrossings → Σ j : Fin k, Fin (m' j + 1)}
  {ε ε' : Fin D.numCrossings → ℤˣ} {steps steps' : List Step}
  {S S' T T' : List (List IntPoint)}

/-- The links around a state and those near the polygons at the end of its run are one class. -/
theorem isotopicB_of_run_polygons (hc : 0 < c) (hlen : S.length = k)
    (hS : (realLink (stateLists k S)).Embedded) (hrun : run steps (scaleState c S) = some T)
    (hu : ∀ i : Fin k, (T.getD i []).IsRotated (List.ofFn (u i))) :
    ∃ s : ℝ, 0 < s ∧ ∀ (M L : Link 𝓘(ℝ, R3) R3 k),
      NearIso (fun j => Diagram.polygonLoop (Diagram.IntPolygons.vertices s u j)) M →
      IsRoundedBy (realLink (stateLists k S)) L → L.IsotopicB M := by
  obtain ⟨s, hs, he⟩ := exists_realLink_eq_polyLink_scale hc
  refine ⟨s, hs, fun M L hM hL => ?_⟩
  rw [he] at hS hL
  obtain ⟨-, hE, hclass⟩ := spec_of_run hs ((length_scaleState c S).trans hlen) hS hrun
  have hrot : ∀ i, (polyLink k s T i).IsRotated
      (List.ofFn (Diagram.IntPolygons.vertices s u i)) := fun i => by
    have h1 := (hu i).map (point s)
    rw [List.map_ofFn] at h1
    exact h1
  have hv : ∀ i, Function.Injective (Diagram.IntPolygons.vertices s u i) := fun i => by
    have hnd : (List.ofFn (u i)).Nodup :=
      (hu i).nodup_iff.1 (List.Nodup.of_map (point s) (hE.nodup i))
    exact (point_injective hs).comp (List.nodup_ofFn.1 hnd)
  exact ((hclass L hL).of_isRotated hrot).isotopic (isRoundedBy_ofFn hv hM)
    (hE.of_isRotated hrot)

/-- **One code at the ends of two runs.** -/
theorem isotopicB_of_runs_draws (hD : Diagram.IntPolygons.Draws D u A B ε)
    (hD' : Diagram.IntPolygons.Draws D u' A' B' ε') (e : Equiv.Perm (Fin k)) (δ : Fin k → Bool)
    (he : ∀ d, e (Diagram.IntPolygons.passage A B d).1 =
      (Diagram.IntPolygons.passage A' B' d).1)
    (hδ : ∀ d, decide (Diagram.IntPolygons.direction u A B ε d = 1) =
      (decide (Diagram.IntPolygons.direction u' A' B' ε' d = 1) !=
        δ (Diagram.IntPolygons.passage A' B' d).1))
    (hc : 0 < c) (hlen : S.length = k) (hS : (realLink (stateLists k S)).Embedded)
    (hrun : run steps (scaleState c S) = some T)
    (hu : ∀ i : Fin k, (T.getD i []).IsRotated (List.ofFn (u i)))
    (hc' : 0 < c') (hlen' : S'.length = k) (hS' : (realLink (stateLists k S')).Embedded)
    (hrun' : run steps' (scaleState c' S') = some T')
    (hu' : ∀ i : Fin k, (T'.getD i []).IsRotated (List.ofFn (u' i)))
    {L L' : Link 𝓘(ℝ, R3) R3 k} (hL : IsRoundedBy (realLink (stateLists k S)) L)
    (hL' : IsRoundedBy (realLink (stateLists k S')) L') :
    L.IsotopicB ((L'.reorient δ).reindex e) := by
  obtain ⟨s, hs, hcl⟩ := isotopicB_of_run_polygons hc hlen hS hrun hu
  obtain ⟨s', hs', hcl'⟩ := isotopicB_of_run_polygons hc' hlen' hS' hrun' hu'
  obtain ⟨M, M', hM, hM', hiso⟩ := hD.exists_isotopicB hs hD' hs' e δ he hδ
  exact (hcl M L hM hL).trans
    (hiso.trans (((hcl' M' L' hM' hL').symm.reorient δ).reindex e))

/-- **One code at the ends of two runs**, for framed links of the sphere. -/
theorem framed_isotopicB_of_runs_draws (hD : Diagram.IntPolygons.Draws D u A B ε)
    (hD' : Diagram.IntPolygons.Draws D u' A' B' ε') (e : Equiv.Perm (Fin k)) (δ : Fin k → Bool)
    (he : ∀ d, e (Diagram.IntPolygons.passage A B d).1 =
      (Diagram.IntPolygons.passage A' B' d).1)
    (hδ : ∀ d, decide (Diagram.IntPolygons.direction u A B ε d = 1) =
      (decide (Diagram.IntPolygons.direction u' A' B' ε' d = 1) !=
        δ (Diagram.IntPolygons.passage A' B' d).1))
    (hc : 0 < c) (hlen : S.length = k) (hS : (realLink (stateLists k S)).Embedded)
    (hrun : run steps (scaleState c S) = some T)
    (hu : ∀ i : Fin k, (T.getD i []).IsRotated (List.ofFn (u i)))
    (hc' : 0 < c') (hlen' : S'.length = k) (hS' : (realLink (stateLists k S')).Embedded)
    (hrun' : run steps' (scaleState c' S') = some T')
    (hu' : ∀ i : Fin k, (T'.getD i []).IsRotated (List.ofFn (u' i)))
    {L L' : Link 𝓘(ℝ, R3) R3 k} (hL : IsRoundedBy (realLink (stateLists k S)) L)
    (hL' : IsRoundedBy (realLink (stateLists k S')) L') {f f' : Fin k → ℤ}
    (hf : ∀ j, f j = f' (e j)) :
    (⟨L'.toSphere, f'⟩ :
        IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k).IsotopicB
      ⟨L.toSphere, f⟩ := by
  refine ⟨e, fun j => δ (e j), ?_, hf⟩
  have h := (isotopicB_of_runs_draws hD hD' e δ he hδ hc hlen hS hrun hu hc' hlen' hS' hrun' hu'
    hL hL').symm.toSphere
  exact (Link.IsotopicB.of_eq (Link.ext fun j t => rfl)).trans h

end Knot.PolygonChain

end
