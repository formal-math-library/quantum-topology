/-
Codes drawn by components of integer polygonal links.
-/
import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.IntegerPolygon
import Canon.Lemmas.Diagram.PolygonSmooth
import Canon.Lemmas.Knot.PolygonChain.Isotopy
import Canon.Lemmas.Knot.Sphere

/-!
# A component that draws a code

* `Knot.PolygonChain.exists_isDiagramOfSphere_component_of_isDiagramOfPolygons`: if a code is a
  diagram of a component of an integer polygonal link, it is a diagram of that component of the
  nearby smooth links, seen in the 3-sphere.
* `Knot.PolygonChain.exists_isDiagramOfSphere_component`: if a component of an integer polygonal
  link draws a code, the code is a diagram of that component of the nearby smooth links, seen in
  the 3-sphere.
-/

open scoped Manifold

open PolyLink

namespace Knot.PolygonChain

/-- A code that is a diagram of a component gives a diagram of that component in the 3-sphere. -/
theorem exists_isDiagramOfSphere_component_of_isDiagramOfPolygons {n m : ℕ} {s : ℝ} (hs : 0 < s)
    {S : List (List Point)} (hS : (polyLink n s S).Embedded) {i : Fin n} {D : Diagram.PD}
    {u : Fin (m + 1) → Point}
    (hD : D.IsDiagramOfPolygons fun _ : Fin 1 => Diagram.IntPolygon.vertices s u)
    (hu : (S.getD i []).IsRotated (List.ofFn u)) {L : Link 𝓘(ℝ, R3) R3 n}
    (hL : IsRoundedBy (polyLink n s S) L) :
    ∃ o, D.IsDiagramOfSphere o (L.toSphere.component i) := by
  obtain ⟨o, M, hM, hnear⟩ := hD.exists_isDiagramOf_nearIso
  have hv : Function.Injective (Diagram.IntPolygon.vertices s u) := by
    have hnd : (List.ofFn u).Nodup := hu.nodup_iff.1
      (List.Nodup.of_map (point s) (hS.nodup i))
    exact (point_injective hs).comp (List.nodup_ofFn.1 hnd)
  have hM' : IsRoundedBy (fun _ : Fin 1 => List.ofFn (Diagram.IntPolygon.vertices s u)) M :=
    isRoundedBy_ofFn (fun _ => hv) hnear
  have hrot : ∀ _ : Fin 1, (polyLink n s S i).IsRotated
      (List.ofFn (Diagram.IntPolygon.vertices s u)) := fun _ => by
    have h1 := hu.map (point s)
    rw [List.map_ofFn] at h1
    exact h1
  have hc := (hL.sublink hS ⟨fun _ : Fin 1 => i, fun _ _ _ => Subsingleton.elim _ _⟩).of_isRotated
    hrot
  have hE : PolyLink.Embedded fun _ : Fin 1 => List.ofFn (Diagram.IntPolygon.vertices s u) := by
    refine ⟨fun _ => ?_, fun _ => List.nodup_ofFn.2 hv,
      fun j k hjk => absurd (Subsingleton.elim j k) hjk, fun e he e' he' => ?_⟩
    · rw [← (hrot 0).perm.length_eq]
      exact hS.three_le i
    · obtain ⟨j, he⟩ := he
      obtain ⟨j', he'⟩ := he'
      exact hS.inter e ⟨i, (mem_edgeList_of_isRotated (hrot 0)).2 he⟩ e'
        ⟨i, (mem_edgeList_of_isRotated (hrot 0)).2 he'⟩
  refine ⟨o, M, ?_, hM⟩
  rw [← Link.toSphere_component]
  exact (hc.isotopic hM' hE).toSphere

/-- A component that draws a code gives a diagram of that component in the 3-sphere. -/
theorem exists_isDiagramOfSphere_component {n m : ℕ} {s : ℝ} (hs : 0 < s)
    {S : List (List Point)} (hS : (polyLink n s S).Embedded) {i : Fin n} {D : Diagram.PD}
    {u : Fin (m + 1) → Point} {A B : Fin D.numCrossings → Fin (m + 1)}
    {ε : Fin D.numCrossings → ℤˣ} (hD : Diagram.IntPolygon.Draws D u A B ε)
    (hu : (S.getD i []).IsRotated (List.ofFn u)) {L : Link 𝓘(ℝ, R3) R3 n}
    (hL : IsRoundedBy (polyLink n s S) L) :
    ∃ o, D.IsDiagramOfSphere o (L.toSphere.component i) :=
  exists_isDiagramOfSphere_component_of_isDiagramOfPolygons hs hS (hD.isDiagramOfPolygons hs) hu hL

end Knot.PolygonChain
