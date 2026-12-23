import Canon.Jacobi.SupportConnSum
import Canon.Jacobi.Product
import Canon.Lemmas.Jacobi.ProductLaws
import Canon.Lemmas.Jacobi.SupportReindex

/-!
# Laws of the connected sum of chord diagrams along distinguished components

The value of `Jacobi.SupportSpace.connSumAlong` on chord diagrams, its independence of the two
removed arcs, the unit, the commutativity for two circles, and the comparison with the connected
sum `Jacobi.TangleSpace.connSum` of a closed Jacobi diagram with a Jacobi diagram on a skeleton.
For the last ones the empty family of the other components of a circle is forgotten
(`Jacobi.SupportSpace.forgetUnit`).
-/

noncomputable section

namespace Jacobi

namespace ListedDiagram

variable {X X' : Type} [DecidableEq X']

/-- The number of the vertices of the dashed graph of a chord diagram is even: the edges match the
half-edges in pairs. -/
theorem even_card_add_card (D : ListedDiagram X) :
    Even (Fintype.card D.V + Fintype.card D.L) := by
  classical
  have h2 : D.graph.pair ^ 2 = 1 := by
    ext x
    rw [pow_two, Equiv.Perm.mul_apply, D.graph.pair_pair, Equiv.Perm.one_apply]
  have hs : D.graph.pair.support = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun x => Equiv.Perm.mem_support.mpr (D.graph.pair_ne x)
  have h := Equiv.Perm.two_dvd_card_support h2
  rw [hs, Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  obtain ⟨r, hr⟩ := h
  exact ⟨r - Fintype.card D.V, by omega⟩

/-- The degree of a connected sum is the sum of the degrees. -/
theorem degree_connSumAlong (D : ListedDiagram X) (c : X) (D' : ListedDiagram X') (c' : X') :
    (D.connSumAlong c D' c').degree = D.degree + D'.degree := by
  obtain ⟨r, hr⟩ := D.even_card_add_card
  obtain ⟨r', hr'⟩ := D'.even_card_add_card
  change (Fintype.card (D.V ⊕ D'.V) + Fintype.card (D.L ⊕ D'.L)) / 2 = _
  rw [Fintype.card_sum, Fintype.card_sum]
  unfold degree
  omega

end ListedDiagram

namespace SupportSpace

open ListedDiagram

section connSum

variable (k : Type*) [CommRing k] [Invertible (2 : k)] {X X' : Type} [DecidableEq X']
  (closed' : X' → Bool) (c : X) (c' : X')

/-- The connected sum of the classes of two chord diagrams. -/
@[simp]
theorem connSumAlong_of_of (D : ListedDiagram X) (D' : ListedDiagram X') :
    connSumAlong k closed' c c' (of k _ D) (of k closed' D')
      = of k _ (D.connSumAlong c D' c') := by
  rw [connSumAlong, lift_of, lift_of]

/-- The connected sum of two chord diagrams without trivalent vertices is not zero. -/
theorem connSumAlong_of_of_ne_zero [Nontrivial k] (D : ListedDiagram X)
    (D' : ListedDiagram X') (hD : IsEmpty D.V) (hD' : IsEmpty D'.V) :
    connSumAlong k closed' c c' (of k _ D) (of k closed' D') ≠ 0 := by
  rw [connSumAlong_of_of]
  exact of_ne_zero_of_isEmpty _ (inferInstanceAs (IsEmpty (D.V ⊕ D'.V)))

/-- Degrees add under the connected sum. -/
theorem connSumAlong_mem_degreePart {i j : ℕ} {a : SupportSpace k (fun _ : X => true)}
    {b : SupportSpace k closed'} (ha : a ∈ degreePart k (fun _ : X => true) i)
    (hb : b ∈ degreePart k closed' j) :
    connSumAlong k closed' c c' a b ∈ degreePart k _ (i + j) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨D, hD, rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨D', hD', rfl⟩ := hb
      rw [connSumAlong_of_of, ← hD, ← hD', ← degree_connSumAlong D c D' c']
      exact of_mem_degreePart _
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      rw [map_smul]
      exact Submodule.smul_mem _ r hx
  | zero =>
    rw [map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ r hx

/-- The empty diagram on a circle is a unit for the connected sum: the connected sum with it is
the identity. -/
theorem forgetUnit_connSumAlong_empty (b : SupportSpace k closed') :
    forgetUnit k closed' (connSumAlong k closed' () c' (of k _ (ListedDiagram.empty Unit)) b)
      = b := by
  induction b using induction_on with
  | h0 => rw [map_zero, map_zero]
  | hof D' =>
    rw [connSumAlong_of_of, forgetUnit_of]
    have : IsEmpty (ListedDiagram.empty Unit).V := inferInstanceAs (IsEmpty Empty)
    have : IsEmpty (ListedDiagram.empty Unit).L := inferInstanceAs (IsEmpty Empty)
    refine of_iso ⟨(Equiv.emptySum (ListedDiagram.empty Unit).V D'.V).symm,
      (Equiv.emptySum (ListedDiagram.empty Unit).L D'.L).symm, ?_, fun y => ?_⟩
    · refine Diagram.ext fun a => ?_
      obtain ⟨a, rfl⟩ := (TangleDiagram.halfEdgeEquiv
        (Equiv.emptySum (ListedDiagram.empty Unit).V D'.V).symm
        (Equiv.emptySum (ListedDiagram.empty Unit).L D'.L).symm).surjective a
      have key : ∀ b : HalfEdge D'.V D'.L, TangleDiagram.halfEdgeEquiv
          (Equiv.emptySum (ListedDiagram.empty Unit).V D'.V).symm
          (Equiv.emptySum (ListedDiagram.empty Unit).L D'.L).symm b
          = Diagram.sumEquiv (ListedDiagram.empty Unit).V D'.V (ListedDiagram.empty Unit).L D'.L
            (Sum.inr b) := by
        rintro (⟨v, i⟩ | l) <;> rfl
      exact ((congrArg _ (key a)).trans
        (Diagram.sum_pair_inr (ListedDiagram.empty Unit).graph D'.graph a)).trans
        ((key _).symm.trans (Diagram.map_pair_apply _ D'.graph a).symm)
    · refine sameLegs_of_eq _ ?_
      change (if y = c' then (([] : List (ListedDiagram.empty Unit).L)).map Sum.inl else [])
          ++ (D'.legs y).map Sum.inr
        = (D'.legs y).map (Equiv.emptySum (ListedDiagram.empty Unit).L D'.L).symm
      split_ifs <;> rfl
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hsmul r a ha => rw [map_smul, map_smul, ha]

/-- For a closed Jacobi diagram and a Jacobi diagram on a skeleton, in which every component of
the graph has a univalent vertex, the connected sum along distinguished components is the
connected sum `Jacobi.TangleSpace.connSum` along the component `c'`. -/
theorem forgetUnit_connSumAlong_ofTangle
    (hs : skeletonKinds closed' c' = SiteKind.interval ∨
      skeletonKinds closed' c' = SiteKind.circle)
    (a : ClosedSpace k) (b : TangleSpace k (skeletonKinds closed')) :
    forgetUnit k closed' (connSumAlong k closed' () c' (ofClosedSpace k a) (ofTangle b))
      = ofTangle (TangleSpace.connSum k (skeletonKinds closed') c' hs a b) := by
  suffices h : ((connSumAlong k closed' () c').compl₁₂ (ofClosedSpace k) ofTangle).compr₂
      (forgetUnit k closed')
      = (TangleSpace.connSum k (skeletonKinds closed') c' hs).compr₂ ofTangle from
    LinearMap.congr_fun (LinearMap.congr_fun h a) b
  refine TangleSpace.hom_ext fun D => TangleSpace.hom_ext fun E => ?_
  rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.compr₂_apply,
    TangleSpace.connSum_of_of, ofClosedSpace_of, ofTangle_of, ofTangle_of, connSumAlong_of_of,
    forgetUnit_of]
  rfl

/-- The connected sum of two chord diagrams on a circle does not depend on their order. -/
theorem connSumAlong_comm (a b : SupportSpace k (fun _ : Unit => true)) :
    connSumAlong k (fun _ : Unit => true) () () a b
      = connSumAlong k (fun _ : Unit => true) () () b a := by
  suffices h : connSumAlong k (fun _ : Unit => true) () ()
      = (connSumAlong k (fun _ : Unit => true) () ()).flip by
    exact LinearMap.congr_fun (LinearMap.congr_fun h a) b
  refine hom_ext fun D => hom_ext fun E => ?_
  rw [LinearMap.flip_apply, connSumAlong_of_of, connSumAlong_of_of]
  refine of_iso ⟨Equiv.sumComm E.V D.V, Equiv.sumComm E.L D.L, Diagram.sum_comm E.graph D.graph,
    fun z => ?_⟩
  rcases z with x | y
  · exact absurd rfl x.2
  · rw [if_pos (show Sum.elim (fun _ : {x : Unit // x ≠ ()} => true) (fun _ : Unit => true)
      (Sum.inr y) = true from rfl)]
    change ((if y = () then (D.legs ()).map Sum.inl else []) ++ (E.legs y).map Sum.inr).IsRotated
      (((if y = () then (E.legs ()).map Sum.inl else []) ++ (D.legs y).map Sum.inr).map
        (Equiv.sumComm E.L D.L))
    rw [if_pos rfl, if_pos rfl, List.map_append, List.map_map, List.map_map]
    exact List.isRotated_append

end connSum

end SupportSpace

end Jacobi

end
