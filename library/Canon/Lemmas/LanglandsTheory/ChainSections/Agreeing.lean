import Canon.LanglandsStatement.SatakeFunctor.ChainSections
import Canon.Lemmas.LanglandsStatement.ChainPointFixtures

/-!
# Agreeing sections of the bundles of a chain

Agreement of sections of two nodes off some labels does not depend on the node at which it is
tested: the pairs are those with one restriction to any node between the two punctured ones.  So
the relation is symmetric and transitive.  On the chain of trivial bundles, for any group, a
section agrees with the same section at every other node.

## Main results

* `LanglandsTheory.ChainSections.mem_agreeing_iff`: agreement at any equivalent punctured node.
* `LanglandsTheory.ChainSections.swap_mem_agreeing_iff`: agreement is symmetric.
* `LanglandsTheory.ChainSections.mem_agreeing_trans`: agreement is transitive.
* `LanglandsTheory.ChainSections.mem_agreeing_trivialPoint_iff`: agreement on a trivial chain.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat

namespace LanglandsTheory.ChainSections

open LanglandsStatement FactorisationOperation

section Nodes

variable {ρ : FactorisationOperation.{w}} {n n' n'' : ChainNode ρ} {L : Set (Label ρ)}

/-- Differing off no further labels is symmetric. -/
theorem agreesOff_symm (h : ChainNode.AgreesOff n n' L) : ChainNode.AgreesOff n' n L :=
  fun a ha => h a fun e => ha e.symm

/-- Differing off no further labels is transitive. -/
theorem agreesOff_trans (h : ChainNode.AgreesOff n n' L) (h' : ChainNode.AgreesOff n' n'' L) :
    ChainNode.AgreesOff n n'' L := fun a ha => by
  by_cases he : a ∈ n.inputs ↔ a ∈ n'.inputs
  · exact h' a fun e => ha (he.trans e)
  · exact h a he

/-- The punctured nodes of two nodes that agree off the labels restrict to each other. -/
theorem offPoints_le_offPoints (h : ChainNode.AgreesOff n n' L) :
    n.offPoints L ≤ n'.offPoints L :=
  ⟨subset_rfl, fun _ hj _ => hj, h⟩

end Nodes

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {A : ChainPoint.{u, w} X (hopfGroup k H)}

/-- The restriction of sections from a node to a node that it restricts to. -/
def restrictSections {n n' : ChainNode A.operation} (h : n ≤ n') :
    DiscSections (n.disc A.points) (A.torsor n) → DiscSections (n'.disc A.points) (A.torsor n') :=
  DiscSections.pullback (ChainNode.discHom A.disjoint h) (A.restrict h)

/-- Successive restrictions of sections compose. -/
theorem restrictSections_restrictSections {n n' n'' : ChainNode A.operation} (h : n ≤ n')
    (h' : n' ≤ n'') (s : DiscSections (n.disc A.points) (A.torsor n)) :
    restrictSections h' (restrictSections h s) = restrictSections (h.trans h') s :=
  DiscSections.pullback_pullback (A.restrict h) (A.restrict h') (A.restrict (h.trans h'))
    (A.restrict_trans h h') s

/-- Restriction along a reflexive step changes no section. -/
theorem restrictSections_refl {n : ChainNode A.operation} (h : n ≤ n)
    (s : DiscSections (n.disc A.points) (A.torsor n)) : restrictSections h s = s :=
  DiscSections.pullback_id (A.restrict h) (A.restrict_refl n) s

variable {L : Set (Label A.operation)} {n n' n'' : ChainNode A.operation}

/-- Agreeing sections have one restriction to every node under the punctured one. -/
theorem restrictSections_eq_of_mem_agreeing {h : ChainNode.AgreesOff n n' L}
    {p : A.SectionsOn L n × A.SectionsOn L n'} (hp : p ∈ A.agreeing h)
    {m : ChainNode A.operation} (hm : n'.offPoints L ≤ m) (hn : n.around L ≤ m)
    (hn' : n'.around L ≤ m) :
    restrictSections hn p.1 = restrictSections hn' p.2 :=
  (restrictSections_restrictSections h.around_le hm p.1).symm.trans
    ((congrArg (restrictSections hm) hp).trans
      (restrictSections_restrictSections (n'.around_le_offPoints L) hm p.2))

/-- Agreement can be tested at any node that restricts to and from the punctured node. -/
theorem mem_agreeing_iff (h : ChainNode.AgreesOff n n' L)
    (p : A.SectionsOn L n × A.SectionsOn L n') {m : ChainNode A.operation}
    (hm : n'.offPoints L ≤ m) (hm' : m ≤ n'.offPoints L) (hn : n.around L ≤ m)
    (hn' : n'.around L ≤ m) :
    p ∈ A.agreeing h ↔ restrictSections hn p.1 = restrictSections hn' p.2 :=
  ⟨fun hp => restrictSections_eq_of_mem_agreeing hp hm hn hn', fun hp =>
    (restrictSections_restrictSections hn hm' p.1).symm.trans
      ((congrArg (restrictSections hm') hp).trans (restrictSections_restrictSections hn' hm' p.2))⟩

/-- Agreement can be tested at the punctured node of the first node. -/
theorem mem_agreeing_iff_left (h : ChainNode.AgreesOff n n' L)
    (p : A.SectionsOn L n × A.SectionsOn L n') :
    p ∈ A.agreeing h ↔ restrictSections (n.around_le_offPoints L) p.1 =
      restrictSections (agreesOff_symm h).around_le p.2 :=
  mem_agreeing_iff h p (offPoints_le_offPoints (agreesOff_symm h)) (offPoints_le_offPoints h)
    (n.around_le_offPoints L) (agreesOff_symm h).around_le

/-- Agreement is symmetric in the two nodes. -/
theorem swap_mem_agreeing_iff (h : ChainNode.AgreesOff n n' L)
    (s : A.SectionsOn L n) (t : A.SectionsOn L n') :
    (t, s) ∈ A.agreeing (agreesOff_symm h) ↔ (s, t) ∈ A.agreeing h := by
  rw [mem_agreeing_iff_left h (s, t)]
  exact eq_comm

/-- Agreement is transitive. -/
theorem mem_agreeing_trans {h : ChainNode.AgreesOff n n' L} {h' : ChainNode.AgreesOff n' n'' L}
    {s : A.SectionsOn L n} {t : A.SectionsOn L n'} {v : A.SectionsOn L n''}
    (hst : (s, t) ∈ A.agreeing h) (htv : (t, v) ∈ A.agreeing h') :
    (s, v) ∈ A.agreeing (agreesOff_trans h h') :=
  (restrictSections_eq_of_mem_agreeing hst (offPoints_le_offPoints h')
    (agreesOff_trans h h').around_le h'.around_le).trans htv

section Trivial

open ChainPoint.Sanity

variable [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {R : CommAlgCat.{u} k} (ρ : FactorisationOperation.{w})
  (x : Label ρ → (testScheme R ⟶ X)) (hx : IsClusterDisjoint X (colour ρ) x)

/-- On the chain of trivial bundles two sections agree when their difference restricts to zero off
the points, whatever the modifications of the nodes. -/
theorem mem_agreeing_trivialPoint_iff {L : Set (Label ρ)} {n n' : ChainNode ρ}
    (h : ChainNode.AgreesOff n n' L)
    (s t : (trivialPoint (G := hopfGroup k H) ρ x hx).SectionsOn L n') :
    (s, t) ∈ (trivialPoint (G := hopfGroup k H) ρ x hx).agreeing
        (n := n) (n' := n') h ↔
      restrictSections (A := trivialPoint (G := hopfGroup k H) ρ x hx)
        (n'.around_le_offPoints L) (s - t) = 0 :=
  sub_eq_zero.symm.trans (Eq.congr_left (map_sub _ s t).symm)

/-- On the chain of trivial bundles a section agrees with itself at every other node. -/
theorem diag_mem_agreeing_trivialPoint {L : Set (Label ρ)} {n n' : ChainNode ρ}
    (h : ChainNode.AgreesOff n n' L)
    (s : (trivialPoint (G := hopfGroup k H) ρ x hx).SectionsOn L n') :
    (s, s) ∈ (trivialPoint (G := hopfGroup k H) ρ x hx).agreeing (n := n) (n' := n') h :=
  rfl

end Trivial

end LanglandsTheory.ChainSections

end
