/-
The space of coloured trees as a quotient: generators the trees, relations AS and IHX.
-/
import Canon.Jacobi.TreeSpace
import Canon.Lemmas.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.TreeAS
import Canon.Lemmas.Jacobi.TreeIHX

/-!
# The space of trees by generators and relations

`Jacobi.treeSpace k m j` is a submodule of the space of all coloured open Jacobi diagrams.  Here it
is compared with the module that has only the trees with `j` trivalent vertices as generators, and
as relations the identification of equal diagrams, AS and IHX between such trees: the two are
isomorphic, a tree going to its class.  So no relation among trees comes from diagrams with cycles
or from diagrams with another number of vertices.

## Main definitions

* `Jacobi.treeRelations k m j`: the relations between trees with `j` trivalent vertices.

## Main statements

* `Jacobi.exists_linearEquiv_quotient_treeRelations`: the free module on the trees modulo these
  relations is `Jacobi.treeSpace k m j`.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram Finsupp

/-- The trees with `j` trivalent vertices and legs of `m` colours. -/
abbrev CountedTree (m j : ℕ) : Type 1 :=
  {D : TangleDiagram (Fin m) // D.IsTree ∧ Fintype.card D.V = j}

/-- The relations between trees with `j` trivalent vertices and legs of `m` colours, in the free
module on these trees: isomorphic trees are equal, exchanging two half-edges at a vertex changes
the sign (AS), and the three trees that differ at one edge satisfy IHX. -/
def treeRelations (k : Type*) [CommRing k] (m j : ℕ) :
    Submodule k (CountedTree m j →₀ k) :=
  Submodule.span k
    ({x | ∃ D E : CountedTree m j,
        TangleDiagram.Iso (fun _ : Fin m => SiteKind.asterisk) D.1 E.1 ∧
          x = single E 1 - single D 1} ∪
      {x | ∃ D E : CountedTree m j, ∃ (v : D.1.V) (i l : Fin 3), i ≠ l ∧ E.1 = D.1.swapSlots v i l ∧
        x = single E 1 + single D 1} ∪
      {x | ∃ D E F : CountedTree m j, ∃ (v w : D.1.V)
        (h : D.1.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)),
        v ≠ w ∧ E.1 = D.1.ihxSwap v w 1 h (by decide) ∧ F.1 = D.1.ihxSwap v w 2 h (by decide) ∧
        x = single D 1 - (single E 1 + single F 1)})

variable {k : Type*} [CommRing k] {m j : ℕ}

/-- The linear map from the space of all coloured diagrams to the trees modulo their relations that
keeps the trees with `j` trivalent vertices and is zero on every other diagram. -/
private theorem exists_linearMap_quotient_treeRelations :
    ∃ φ : TangleSpace k (fun _ : Fin m => SiteKind.asterisk) →ₗ[k] _ ⧸ treeRelations k m j,
      ∀ D : CountedTree m j,
        φ (of k _ D.1) = Submodule.Quotient.mk (single D 1) := by
  classical
  refine ⟨TangleSpace.lift
    (fun D => if h : D.IsTree ∧ Fintype.card D.V = j then Submodule.Quotient.mk (single ⟨D, h⟩ 1)
      else 0) (fun D E h => ?_) (fun D v i l hil => ?_) (fun D v w hD hvw => ?_)
    (fun _ _ _ _ _ _ _ hs _ => by rcases hs with hs | hs <;> exact absurd hs (by decide))
    (fun _ _ _ hs _ => absurd hs (by decide)), fun D => ?_⟩
  · have hV : Fintype.card D.V = Fintype.card E.V := Fintype.card_congr h.choose
    by_cases hD : D.IsTree ∧ Fintype.card D.V = j
    · have hE : E.IsTree ∧ Fintype.card E.V = j := ⟨h.isTree_iff.mpr hD.1, hV ▸ hD.2⟩
      rw [dif_pos hD, dif_pos hE]
      exact ((Submodule.Quotient.eq _).mpr
        (Submodule.subset_span (Or.inl (Or.inl ⟨⟨D, hD⟩, ⟨E, hE⟩, h, rfl⟩))))
    · rw [dif_neg hD, dif_neg fun hE => hD ⟨h.isTree_iff.mp hE.1, hV.trans hE.2⟩]
  · by_cases hD : D.IsTree ∧ Fintype.card D.V = j
    · have hE : (D.swapSlots v i l).IsTree ∧ Fintype.card (D.swapSlots v i l).V = j :=
        ⟨(D.isTree_swapSlots v i l).mpr hD.1, hD.2⟩
      rw [dif_pos hD, dif_pos hE, eq_neg_iff_add_eq_zero, ← Submodule.Quotient.mk_add,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span
        (Or.inl (Or.inr ⟨⟨D, hD⟩, ⟨_, hE⟩, v, i, l, hil, rfl, rfl⟩))
    · rw [dif_neg hD, dif_neg (fun hE : (D.swapSlots v i l).IsTree ∧
        Fintype.card (D.swapSlots v i l).V = j => hD ⟨(D.isTree_swapSlots v i l).mp hE.1, hE.2⟩),
        neg_zero]
  · have h1 : ∀ (l : Fin 3) (hl : l ≠ 0),
        ((D.ihxSwap v w l hD hl).IsTree ∧ Fintype.card (D.ihxSwap v w l hD hl).V = j) ↔
          (D.IsTree ∧ Fintype.card D.V = j) := fun l hl =>
      and_congr (D.isTree_ihxSwap hD hvw hl) Iff.rfl
    by_cases hT : D.IsTree ∧ Fintype.card D.V = j
    · rw [dif_pos hT, dif_pos ((h1 1 (by decide)).mpr hT), dif_pos ((h1 2 (by decide)).mpr hT),
        ← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
      exact Submodule.subset_span
        (Or.inr ⟨⟨D, hT⟩, ⟨_, (h1 1 (by decide)).mpr hT⟩, ⟨_, (h1 2 (by decide)).mpr hT⟩,
          v, w, hD, hvw, rfl, rfl, rfl⟩)
    · rw [dif_neg hT, dif_neg (fun hE => hT ((h1 1 (by decide)).mp hE)),
        dif_neg (fun hE => hT ((h1 2 (by decide)).mp hE)), add_zero]
  · rw [lift_of, dif_pos D.2]

/-- **The space of trees by generators and relations.**  `Jacobi.treeSpace k m j` is the free
module on the trees with `j` trivalent vertices and legs of `m` colours modulo the identification
of isomorphic trees, AS and IHX, a tree going to its class in the space of all coloured open
diagrams. -/
theorem exists_linearEquiv_quotient_treeRelations (k : Type*) [CommRing k] (m j : ℕ) :
    ∃ e : (_ ⧸ treeRelations k m j) ≃ₗ[k] treeSpace k m j,
      ∀ D, (e (Submodule.Quotient.mk (single D 1)) :
        TangleSpace k (fun _ : Fin m => SiteKind.asterisk)) = of k _ D.1 := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_quotient_treeRelations (k := k) (m := m) (j := j)
  let g : CountedTree m j → treeSpace k m j :=
    fun D => ⟨of k _ D.1, Submodule.subset_span ⟨D.1, D.2.1, D.2.2, rfl⟩⟩
  have hg : ∀ D, Finsupp.linearCombination k g (single D 1) = g D := fun D => by
    rw [linearCombination_single, one_smul]
  have hrel : treeRelations k m j ≤ LinearMap.ker (Finsupp.linearCombination k g) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ((⟨D, E, h, rfl⟩ | ⟨D, E, v, i, l, hil, h, rfl⟩) |
      ⟨D, E, F, v, w, hD, hvw, hE, hF, rfl⟩) <;> refine LinearMap.mem_ker.mpr (Subtype.ext ?_)
    · rw [map_sub, hg, hg]
      exact sub_eq_zero.mpr (of_iso h)
    · rw [map_add, hg, hg]
      refine eq_neg_iff_add_eq_zero.mp ?_
      exact (congrArg (of k _) h).trans (of_swapSlots D.1 v hil)
    · rw [map_sub, map_add, hg, hg, hg]
      refine sub_eq_zero.mpr ((of_ihx D.1 hD hvw).trans ?_)
      exact congrArg₂ (· + ·) (congrArg (of k _) hE.symm) (congrArg (of k _) hF.symm)
  let f := (treeRelations k m j).liftQ _ hrel
  have hf : ∀ D, f (Submodule.Quotient.mk (single D 1)) = g D := fun D =>
    ((treeRelations k m j).liftQ_apply _ _).trans (hg D)
  refine ⟨LinearEquiv.ofLinearMap f (φ.comp (treeSpace k m j).subtype) ?_ ?_, fun D =>
    congrArg Subtype.val (hf D)⟩
  · refine LinearMap.ext fun ⟨x, hx⟩ => ?_
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨D, hD, hj, rfl⟩ := hy
      exact (congrArg f (hφ ⟨D, hD, hj⟩)).trans (hf _)
    | zero => exact (map_zero _).trans (map_zero _).symm
    | add a b ha' hb' ha hb =>
      exact (map_add (f.comp (φ.comp (treeSpace k m j).subtype)) ⟨a, ha'⟩ ⟨b, hb'⟩).trans
        (congrArg₂ (· + ·) ha hb)
    | smul c a ha' ha =>
      exact (map_smul (f.comp (φ.comp (treeSpace k m j).subtype)) c ⟨a, ha'⟩).trans
        (congrArg (c • ·) ha)
  · refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_)
    exact (congrArg (φ.comp (treeSpace k m j).subtype) (hf D)).trans (hφ D)

end Jacobi

end
