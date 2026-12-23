/-
Chains of slides and checked triangle moves on states of integer polygons.
-/
import Canon.Lemmas.Kirby.DualHandles.Chain
import Canon.Lemmas.Kirby.DualHandles.NormalSlide
import Canon.Lemmas.Knot.PolygonChain.Isotopy
import Canon.Lemmas.PLMarkov.Bridge

/-!
# Chains of slides and triangle moves

Two states of integer polygons are related when they are embedded and every link rounding the
first is related, by self-maps of the ring and isotopies, to every link rounding the second.  A
slide relates its two positions, checked runs of triangle moves may be composed on both sides, and
the relation is transitive.

## Main definitions

* `Kirby.DualHandles.stateLists`: the vertex lists of the components of a state.
* `Kirby.DualHandles.RelatedStates`: related states.

## Main results

* `Kirby.DualHandles.RelatedStates.of_isSlide`, `Kirby.DualHandles.RelatedStates.left_run`,
  `Kirby.DualHandles.RelatedStates.right_run`, `Kirby.DualHandles.RelatedStates.trans`: chains.
* `Kirby.DualHandles.isotopicB_of_run`: a checked run keeps the isotopy class.
-/

open Knot Knot.PolygonChain
open scoped Manifold

noncomputable section

namespace Kirby.DualHandles

variable {n : ℕ}

/-- The vertex lists of the first `n` components of a state. -/
def stateLists (n : ℕ) (S : List (List IntPoint)) : Fin n → List IntPoint := fun i => S.getD i []

/-- The polygons of a state are its polygonal link in the unit of the normal positions. -/
theorem exists_realLink_eq_polyLink :
    ∃ s : ℝ, 0 < s ∧ ∀ (n : ℕ) (S : List (List IntPoint)),
      realLink (stateLists n S) = polyLink n s S := by
  obtain ⟨s, hs, he⟩ : ∃ s : ℝ, 0 < s ∧ intPoint = PolygonChain.point s :=
    ⟨1 / 1000000, by norm_num, funext fun v => by
      simp only [intPoint, PolygonChain.point]
      ring_nf⟩
  exact ⟨s, hs, fun n S => funext fun i => by rw [realLink, he]; rfl⟩

/-- A valid state is embedded. -/
theorem embedded_of_isValid {S : List (List IntPoint)} (hlen : S.length = n) (h : IsValid S) :
    (realLink (stateLists n S)).Embedded := by
  obtain ⟨s, hs, he⟩ := exists_realLink_eq_polyLink
  rw [he]
  exact h.embedded hs hlen

/-- A checked run leads from an embedded state to an embedded one, with the same smooth links
around it. -/
theorem spec_run {steps : List Step} {S T : List (List IntPoint)} (hlen : S.length = n)
    (hS : (realLink (stateLists n S)).Embedded) (h : run steps S = some T) :
    T.length = n ∧ (realLink (stateLists n T)).Embedded ∧
      ∀ L, IsRoundedBy (realLink (stateLists n S)) L →
        IsRoundedBy (realLink (stateLists n T)) L := by
  obtain ⟨s, hs, he⟩ := exists_realLink_eq_polyLink
  simp only [he] at hS ⊢
  exact spec_of_run hs hlen hS h

/-- Links around the two ends of a checked run are isotopic. -/
theorem isotopicB_of_run {steps : List Step} {S T : List (List IntPoint)} (hlen : S.length = n)
    (hS : (realLink (stateLists n S)).Embedded) (h : run steps S = some T)
    {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : IsRoundedBy (realLink (stateLists n S)) L)
    (hL' : IsRoundedBy (realLink (stateLists n T)) L') : L.IsotopicB L' := by
  obtain ⟨-, hT, hclass⟩ := spec_run hlen hS h
  exact (hclass L hL).isotopic hL' hT

/-- Two runs, one after the other. -/
theorem append_run {a b : List Step} {S T U : List (List IntPoint)} (ha : run a S = some T)
    (hb : run b T = some U) : run (a ++ b) S = some U := by
  induction a generalizing S with
  | nil =>
    cases ha
    exact hb
  | cons st a ih =>
    obtain ⟨R, hR, ha⟩ := Option.bind_eq_some_iff.1 ha
    exact Option.bind_eq_some_iff.2 ⟨R, hR, ih ha⟩

/-- The states are embedded, with `n + 1` components, and every link rounding the first is related
to every link rounding the second. -/
structure RelatedStates (n : ℕ) (S T : List (List IntPoint)) : Prop where
  /-- The number of components of the first state. -/
  length_left : S.length = n + 1
  /-- The number of components of the second state. -/
  length_right : T.length = n + 1
  /-- The first state is embedded. -/
  embedded_left : (realLink (stateLists (n + 1) S)).Embedded
  /-- The second state is embedded. -/
  embedded_right : (realLink (stateLists (n + 1) T)).Embedded
  /-- The links around the states are related. -/
  related : ∀ L L', IsRoundedBy (realLink (stateLists (n + 1) S)) L →
    IsRoundedBy (realLink (stateLists (n + 1) T)) L' → IsRingRelated L L'

namespace RelatedStates

variable {S T U : List (List IntPoint)}

/-- A slide relates its two positions. -/
theorem of_isSlide {strands : List (Strand n)} {ccw : Bool}
    (h : IsSlide (stateLists (n + 1) S) (stateLists (n + 1) T) strands ccw)
    (hlen : S.length = n + 1) (hS : (realLink (stateLists (n + 1) S)).Embedded)
    (hlen' : T.length = n + 1) (hT : IsValid T) : RelatedStates n S T :=
  ⟨hlen, hlen', hS, embedded_of_isValid hlen' hT,
    fun _ _ => h.isRingRelated hS (embedded_of_isValid hlen' hT)⟩

/-- A checked run before the first state. -/
theorem left_run {steps : List Step} (hlen : S.length = n + 1)
    (hS : (realLink (stateLists (n + 1) S)).Embedded) (h : run steps S = some T)
    (hR : RelatedStates n T U) : RelatedStates n S U :=
  ⟨hlen, hR.length_right, hS, hR.embedded_right,
    fun L L' hL hL' => hR.related L L' ((spec_run hlen hS h).2.2 L hL) hL'⟩

/-- A checked run after the second state. -/
theorem right_run {steps : List Step} (hR : RelatedStates n S T) (h : run steps T = some U) :
    RelatedStates n S U := by
  obtain ⟨hlen, hU, hclass⟩ := spec_run hR.length_right hR.embedded_right h
  refine ⟨hR.length_left, hlen, hR.embedded_left, hU, fun L L' hL hL' => ?_⟩
  obtain ⟨M, hM⟩ := exists_isRoundedBy hR.embedded_right
  exact hR.related L L' hL (hM.trans_isotopic ((hclass M hM).isotopic hL' hU))

/-- The relation is transitive. -/
theorem trans (h : RelatedStates n S T) (h' : RelatedStates n T U) : RelatedStates n S U := by
  refine ⟨h.length_left, h'.length_right, h.embedded_left, h'.embedded_right,
    fun L L' hL hL' => ?_⟩
  obtain ⟨M, hM⟩ := exists_isRoundedBy h.embedded_right
  exact (h.related L M hL hM).trans (h'.related M L' hM hL')

/-- The first vertices of the components of the second state do not matter. -/
theorem rotate_right (hR : RelatedStates n S T) (hlen : U.length = n + 1)
    (hrot : ∀ i : Fin (n + 1), (T.getD i []).IsRotated (U.getD i [])) : RelatedStates n S U := by
  have hr : ∀ i, (realLink (stateLists (n + 1) T) i).IsRotated
      (realLink (stateLists (n + 1) U) i) := fun i => (hrot i).map _
  exact ⟨hR.length_left, hlen, hR.embedded_left, hR.embedded_right.of_isRotated hr,
    fun L L' hL hL' => hR.related L L' hL (hL'.of_isRotated fun i => (hr i).symm)⟩

end RelatedStates

end Kirby.DualHandles

end
