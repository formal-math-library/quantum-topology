/-
Lemmas only: the subsquares of a face are joined to entries by climbing a potential.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.CollarSplit
import Mathlib.Order.WellFounded

/-!
# Climbing to the entries

A potential that grows from every subsquare of positive rank, unless it is a base one, to a
neighbour of no lower rank joins the subsquare to whatever the base ones are joined to
(`FloerLinks.Lattice.Layout.exists_joined_of_climb`).  There are finitely many subsquares, so
every climb ends.
-/

open Grid.Cubical Relation
open FloerLinks.Detection (refinedCurve refinedNext)

namespace FloerLinks.Lattice.Layout

variable {L : Layout} {M : ℕ} {slab : Finset Vertex} {above : Vertex → Bool} {c₁ : Vertex}
  {S : Finset Vertex} {next : Equiv.Perm Vertex}

open Classical in
/-- **Climbing to the entries.**  A subsquare of positive rank is joined through no lower ranks to
an entry if every one is a base one, which is joined so, or can be reached by a step from one of no
lower rank and higher potential. -/
theorem exists_joined_of_climb {α : Type*} [Preorder α] (hS : IsCurve S next) (V : Square → α)
    (base entry : (L.refined M).squares → Prop)
    (hclimb : ∀ f : (L.refined M).squares, 0 < (L.refined M).splitRank slab above c₁ f →
      base f ∨ ∃ b : (L.refined M).squares,
        (L.refined M).splitRank slab above c₁ f ≤ (L.refined M).splitRank slab above c₁ b ∧
        V f < V b ∧ ((∃ s ∈ L.squares, IsNextSubsquare M s b f) ∨
          ∃ s t, s ≠ t ∧ IsSubsquare M s b ∧ IsSubsquare M t f ∧
            (L.refined M).Passes (refinedCurve M S next) (refinedNext M hS) b f))
    (hbase : ∀ f : (L.refined M).squares, 0 < (L.refined M).splitRank slab above c₁ f → base f →
      ∃ g : (L.refined M).squares,
        (L.refined M).splitRank slab above c₁ f ≤ (L.refined M).splitRank slab above c₁ g ∧
        entry g ∧ ReflTransGen (fun a b : (L.refined M).squares =>
          (L.refined M).splitRank slab above c₁ f ≤ (L.refined M).splitRank slab above c₁ b ∧
            ((∃ s ∈ L.squares, IsNextSubsquare M s a b) ∨
              ∃ s t, s ≠ t ∧ IsSubsquare M s a ∧ IsSubsquare M t b ∧
                (L.refined M).Passes (refinedCurve M S next) (refinedNext M hS) a b)) g f)
    (f : (L.refined M).squares) (hf : 0 < (L.refined M).splitRank slab above c₁ f) :
    ∃ g : (L.refined M).squares,
      (L.refined M).splitRank slab above c₁ f ≤ (L.refined M).splitRank slab above c₁ g ∧
      entry g ∧ ReflTransGen (fun a b : (L.refined M).squares =>
        (L.refined M).splitRank slab above c₁ f ≤ (L.refined M).splitRank slab above c₁ b ∧
          ((∃ s ∈ L.squares, IsNextSubsquare M s a b) ∨
            ∃ s t, s ≠ t ∧ IsSubsquare M s a ∧ IsSubsquare M t b ∧
              (L.refined M).Passes (refinedCurve M S next) (refinedNext M hS) a b)) g f := by
  have : IsTrans (L.refined M).squares fun a b => V b < V a := ⟨fun _ _ _ h h' => h'.trans h⟩
  have : Std.Irrefl fun a b : (L.refined M).squares => V b < V a := ⟨fun _ h => lt_irrefl _ h⟩
  induction f using (Finite.wellFounded_of_trans_of_irrefl
    fun a b : (L.refined M).squares => V b < V a).induction with
  | h f ih =>
    rcases hclimb f hf with hbf | ⟨b, hle, hlt, hstep⟩
    · exact hbase f hf hbf
    · obtain ⟨g, hg, he, hpath⟩ := ih b hlt (lt_of_lt_of_le hf hle)
      exact ⟨g, hle.trans hg, he,
        (ReflTransGen.mono (fun _ _ h => ⟨hle.trans h.1, h.2⟩) _ _ hpath).tail ⟨le_rfl, hstep⟩⟩

end FloerLinks.Lattice.Layout
