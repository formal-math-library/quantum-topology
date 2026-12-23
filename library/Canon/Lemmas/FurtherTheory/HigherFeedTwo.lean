/-
The feed of the `2`-triangulation is that of the arrows in the triangles.
-/
import Canon.Lemmas.FurtherTheory.HigherFeed

/-!
# The feed for `SL₂`

Fock and Goncharov attach a feed to the `m`-triangulation of every ideal triangulation.  For `m = 2`
it is the feed on the edges that counts the arrows in the triangles.

## Main results

* `FurtherTheory.exists_equiv_higherFeed_two`
-/

namespace FurtherTheory

open FareySet FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Finite ι]

/-- **The feed on the edges is that of the `2`-triangulation**: its nodes are the edges `i`, each
with its two ends as a multiset, and the matrices, the frozen nodes and the multipliers agree. -/
theorem exists_equiv_higherFeed_two (T : IdealTriangulation G p cusp ι) :
    ∃ e : ι ≃ Node T 2,
      (∀ (i : ι) (s : Sym C 2), s ∈ (e i).1 ↔
        ∃ a b, (s : Multiset C) = {a, b} ∧ T.label s(a, b) = some i) ∧
      (∀ i j, (higherFeed T 2).ε (e i) (e j) = (triangleFeed T).ε i j) ∧
      (∀ i, e i ∈ (higherFeed T 2).frozen ↔ i ∈ (triangleFeed T).frozen) ∧
      ∀ i, (higherFeed T 2).d (e i) = (triangleFeed T).d i := by
  obtain ⟨e, he, hc⟩ := exists_equiv_node_two T
  refine ⟨e, he, fun i j => ?_, fun i => ⟨?_, fun hi => ?_⟩, fun _ => rfl⟩
  · show (arrowCount T (e i) (e j) : ℤ) - arrowCount T (e j) (e i) = _
    rw [hc, hc]
    rfl
  · rintro ⟨s, hs, a, b, j, hab, hj, hjb⟩
    obtain ⟨c, d, hcd, hl⟩ := (he i s).1 hs
    have hmem : ∀ x ∈ ({c, d} : Multiset C), x = a ∨ x = b := fun x hx =>
      hab x (Multiset.mem_of_le hcd.ge hx)
    have hne := (T.isEdge_of_label_eq_some hl).ne
    have hs' : s(c, d) = s(a, b) := by
      rcases hmem c (by simp) with rfl | rfl <;> rcases hmem d (by simp) with rfl | rfl
      · exact absurd rfl hne
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hne
    rw [hs', hj] at hl
    exact Option.some_injective _ hl ▸ hjb
  · obtain ⟨⟨a, b⟩, hs⟩ := T.exists_label_eq i
    exact ⟨⟨{a, b}, rfl⟩, (he i _).2 ⟨a, b, rfl, hs⟩, a, b, i,
      fun c (hc : c ∈ ({a, b} : Multiset C)) => by simpa using hc, hs, hi⟩

end FurtherTheory
