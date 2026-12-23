/-
Spanning trees as rooted trees.
-/
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Sym.Sym2
import Mathlib.Logic.Relation

/-!
# Rooted trees

* `exists_rootedTree`: a connected finite graph with one edge less than vertices is, for every
  choice of a root, the graph of a map to parents: the edge of a vertex other than the root joins
  it to its parent, whose rank is smaller.
-/

/-- In a connected finite graph, given by the ends of its edges, with one edge less than
vertices, every vertex other than a chosen root has a parent of smaller rank, and the edges join
these vertices to their parents, one edge for each. -/
theorem exists_rootedTree {V E : Type*} [Fintype V] [Fintype E] (ends : E → V × V) (v₀ : V)
    (hconn : ∀ x y, Relation.ReflTransGen
      (fun a b => ∃ e, s((ends e).1, (ends e).2) = s(a, b)) x y)
    (hcard : Fintype.card E + 1 = Fintype.card V) :
    ∃ (par : V → V) (rank : V → ℕ) (edge : {v // v ≠ v₀} ≃ E),
      (∀ v, v ≠ v₀ → rank (par v) < rank v) ∧
        ∀ v : {v // v ≠ v₀}, s((ends (edge v)).1, (ends (edge v)).2) = s(v.1, par v.1) := by
  classical
  let P : ℕ → V → Prop := fun k => Nat.rec (motive := fun _ => V → Prop) (fun v => v = v₀)
    (fun _ ih v => ∃ w, (∃ e, s((ends e).1, (ends e).2) = s(v, w)) ∧ ih w) k
  have hP : ∀ v, ∃ k, P k v := fun v => by
    induction hconn v v₀ using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, rfl⟩
    | head h _ ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, _, h, hk⟩
  let rank : V → ℕ := fun v => Nat.find (hP v)
  have hstep : ∀ v : {v // v ≠ v₀}, ∃ w, (∃ e, s((ends e).1, (ends e).2) = s(v.1, w)) ∧
      rank w < rank v.1 := by
    rintro ⟨v, hv⟩
    have hk := Nat.find_spec (hP v)
    cases hn : Nat.find (hP v) with
    | zero => rw [hn] at hk; exact absurd hk hv
    | succ k =>
      rw [hn] at hk
      obtain ⟨w, he, hw⟩ := hk
      exact ⟨w, he, lt_of_le_of_lt (Nat.find_min' (hP w) hw) (show k < Nat.find (hP v) by omega)⟩
  choose next hnext hrank using hstep
  choose edge hedge using hnext
  have hinj : Function.Injective edge := by
    intro v w h
    have hs : s(v.1, next v) = s(w.1, next w) := by rw [← hedge v, ← hedge w, h]
    rcases Sym2.eq_iff.1 hs with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact Subtype.ext h1
    · have hv := hrank v
      have hw := hrank w
      rw [← h1] at hw
      rw [h2] at hv
      exact absurd (hv.trans hw) (lt_irrefl _)
  have hbij : Function.Bijective edge := by
    refine (Fintype.bijective_iff_injective_and_card edge).2 ⟨hinj, ?_⟩
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  refine ⟨fun v => if h : v = v₀ then v else next ⟨v, h⟩, rank, Equiv.ofBijective edge hbij,
    fun v hv => by simpa [hv] using hrank ⟨v, hv⟩, fun v => ?_⟩
  simpa [v.2] using hedge v
