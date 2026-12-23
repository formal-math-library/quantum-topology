/-
States of the chain of blow-downs: embedded states checked fast, linking numbers after runs.
-/
import Canon.Lemmas.Kirby.DualHandles.SlidPolygon
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Kirby.ExoticTrace.BoundaryMoves.Chain.Validity
import Canon.Lemmas.Knot.PolygonChain.DrawnLinking

/-!
# Checking the states of the chain

That a state is embedded is checked on translated natural numbers, which the kernel evaluates fast.
After a checked run to a drawing of a code the linking numbers of a state are sums of signs of the
crossings.

## Main definitions and results

* `Kirby.DualHandles.embedded_of_validB`: embedded states from the fast check.
* `Kirby.DualHandles.embedded_of_embedded_cons`: a component less.
* `Kirby.DualHandles.isReplaced_of_flatMap_eq`: replaced edges, compared in their order.
* `Kirby.DualHandles.linkingNumber_eq_sum_of_run_draws`: linking numbers after a run.
-/

open Knot Knot.PolygonChain
open scoped Manifold

noncomputable section

namespace Kirby.DualHandles

/-- A state that passes the fast check is embedded. -/
theorem embedded_of_validB {n K : ℕ} {S : List (List IntPoint)} (hlen : S.length = n)
    (h : validB K S = true) : (realLink (stateLists n S)).Embedded := by
  obtain ⟨s, hs, he⟩ := exists_realLink_eq_polyLink
  rw [he]
  exact polyLink_embedded_of_validB hs hlen h

/-- An embedded state stays embedded without its first component. -/
theorem embedded_of_embedded_cons {n : ℕ} {l : List IntPoint} {S : List (List IntPoint)}
    (h : (realLink (stateLists (n + 1) (l :: S))).Embedded) :
    (realLink (stateLists n S)).Embedded := by
  have e : realLink (stateLists n S) =
      fun i => realLink (stateLists (n + 1) (l :: S)) (Fin.succEmb n i) :=
    funext fun i => by simp [realLink, stateLists]
  rw [e]
  exact ⟨fun k => h.three_le _, fun k => h.nodup _,
    fun k k' hk => h.disjoint _ _ ((Fin.succEmb n).injective.ne hk),
    fun a ⟨k, ha⟩ b ⟨k', hb⟩ => h.inter a ⟨_, ha⟩ b ⟨_, hb⟩⟩

/-- The edges are replaced if, in their order, they give way to the edges of the new polygon. -/
theorem isReplaced_of_flatMap_eq {n : ℕ} {V : Strand n → List IntPoint}
    {u u' : Fin (n + 1) → List IntPoint} {strands : List (Strand n)} (h₀ : u' 0 = u 0)
    (h : ∀ i : Fin n,
      (intEdges (u i.succ)).flatMap (replaceEdges V strands i) = intEdges (u' i.succ)) :
    IsReplaced V u u' strands :=
  ⟨h₀, fun i e he _ hf => h i ▸ List.mem_flatMap.2 ⟨e, he, hf⟩,
    fun i _ hf => List.mem_flatMap.1 ((h i).symm ▸ hf)⟩

/-- The vertices of a polygon by their numbers. -/
theorem ofFn_getD {l : List Point} {m : ℕ} (h : l.length = m + 1) (p : Point) :
    (List.ofFn fun i : Fin (m + 1) => l.getD i p) = l :=
  List.ext_getElem (by rw [List.length_ofFn, h]) fun i _ hi => by
    rw [List.getElem_ofFn, List.getD_eq_getElem _ _ hi]

/-- The numbered vertices, in their order. -/
theorem isRotated_ofFn_getD {l : List Point} {m : ℕ} (h : l.length = m + 1) (p : Point) :
    l.IsRotated (List.ofFn fun i : Fin (m + 1) => l.getD i p) := by
  rw [ofFn_getD h]

/-- **Linking numbers of a state after a run.**  If a checked run in a finer unit moves the whole
state to polygons that draw a code, the linking numbers are the sums of the signs of the
crossings. -/
theorem linkingNumber_eq_sum_of_run_draws {n c : ℕ} (hc : 0 < c)
    {S : List (List IntPoint)} (hlen : S.length = n)
    (hS : (realLink (stateLists n S)).Embedded) {steps : List Step} {T : List (List Point)}
    (hrun : run steps (scaleState c S) = some T) {D : Diagram.PD} {m : Fin n → ℕ}
    {u : (j : Fin n) → Fin (m j + 1) → Point}
    {A B : Fin D.numCrossings → Σ j : Fin n, Fin (m j + 1)} {ε : Fin D.numCrossings → ℤˣ}
    (hD : Diagram.IntPolygons.Draws D u A B ε)
    (hu : ∀ i : Fin n, List.ofFn (u i) = T.getD i [])
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : IsRoundedBy (realLink (stateLists n S)) L) {i j : Fin n} (hij : i ≠ j) :
    L.linkingNumber i j = ∑ c, if (B c).1 = i ∧ (A c).1 = j then
      if 0 < Diagram.IntPolygons.turn u (B c) (A c) then 1 else -1 else 0 := by
  obtain ⟨s, hs, he⟩ := exists_realLink_eq_polyLink_scale hc
  rw [he] at hS hL
  obtain ⟨-, hT, hclass⟩ := spec_of_run hs ((length_scaleState c S).trans hlen) hS hrun
  have hP : polyLink n s T = fun i => List.ofFn (vertex s u i) := funext fun i =>
    (congrArg (List.map (point s)) (hu i)).symm.trans List.map_ofFn
  exact hD.linkingNumber_eq_sum hs (hP ▸ hT) (hP ▸ hclass L hL) hij

end Kirby.DualHandles

end
