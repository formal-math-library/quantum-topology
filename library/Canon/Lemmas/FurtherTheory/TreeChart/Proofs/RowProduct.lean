/-
Classes of drawn links side by side have one product.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.Proofs.EmptyRow
import Canon.Lemmas.FurtherTheory.TreeChart.Proofs.Translation
import Canon.Lemmas.FurtherTheory.TreeChart.ShellReading

/-!
# The products of a row

Foams over diagrams on both sides of the line `x₀ = 0` can be put side by side, and so can foams
over diagrams on both sides of another vertical line, for the plane can be moved.  One after the
other, the classes of a row of drawn links have a product, and only one.

## Main results

* `FurtherTheory.TreeChart.exists_isSplitProduct`: the product of two classes.
* `FurtherTheory.TreeChart.isSplitProduct_unique`: it is the only one.
* `FurtherTheory.TreeChart.exists_isRowProduct`: **the product of the classes of a row.**
* `FurtherTheory.TreeChart.isRowProduct_unique`: **it is the only one.**
-/

open GlFoam FoamCat FloerLinks KhovanovStudies.LasagnaAlgebra
open FloerLinks.OrientedAffine (diagram_diagram_symm)
open FurtherProofs.LasagnaAlgebra (shiftPlane)
open FurtherProofs.SplitProduct
open scoped TensorProduct

noncomputable section

namespace FurtherTheory.TreeChart

variable {N : ℕ} {k : Type} [CommRing k] {D D' D'' : DrawnDiagram}

/-- The map that moves foams with their diagram keeps bidegrees. -/
theorem homologyMap_movedMap_mem (A : OrientedAffine) {p : ℤ × ℤ} {x : KhR N k D}
    (hx : x ∈ KhR.part N k D p) :
    (A.movedMap N D).homologyMap k x ∈ KhR.part N k (A.diagram D) p := by
  obtain ⟨c, rfl⟩ := exists_classOf k hx
  rw [homologyMap_movedMap]
  exact ⟨_, rfl⟩

/-- A class of a moved diagram is moved from a class of the same bidegree. -/
theorem exists_homologyMap_movedMap (A : OrientedAffine) {p : ℤ × ℤ} {x : KhR N k (A.diagram D)}
    (hx : x ∈ KhR.part N k (A.diagram D) p) :
    ∃ y ∈ KhR.part N k D p, (A.movedMap N D).homologyMap k y = x := by
  obtain ⟨c, rfl⟩ := exists_classOf k hx
  have key : ∀ x : (A.diagram D).SpecialChain N ℤ k p.1, (A.movedMap N D).specialMap k p.1
      ((unmovedMap N A D).specialMap k p.1 x) = x := fun x => by
    induction x using specialChain_induction with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a x =>
      rw [GradedChainMap.specialMap_tmul_mk, GradedChainMap.specialMap_tmul_mk]
      exact congrArg (fun y => a ⊗ₜ[ℤ] Submodule.Quotient.mk y)
        ((A.chainEquiv N D p.1).apply_symm_apply x)
  refine ⟨classOf k ⟨(unmovedMap N A D).specialMap k p.1 c.1, Submodule.mem_inf.2
    ⟨by simpa only [add_zero] using (unmovedMap N A D).specialMap_mem k p.1 p.2 c.2.1,
      ((unmovedMap N A D).cycleMap k p.1 p.2 c).2.2⟩⟩, ⟨_, rfl⟩, ?_⟩
  rw [homologyMap_movedMap]
  exact congrArg (classOf k) (Subtype.ext (key c.1))

/-- Diagrams on both sides of a vertical line are moved from diagrams on both sides of the line
`x₀ = 0`. -/
theorem exists_isSideBySide (h : IsJoined D D' D'') :
    ∃ (A : OrientedAffine) (E E' E'' : DrawnDiagram), IsSideBySide E E' E'' ∧
      A.diagram E = D ∧ A.diagram E' = D' ∧ A.diagram E'' = D'' := by
  obtain ⟨⟨b, hb, hb'⟩, hn, f, hf, hc⟩ := h
  obtain ⟨E, rfl⟩ : ∃ E, (shiftPlane (b, 0)).diagram E = D := ⟨_, diagram_diagram_symm _ D⟩
  obtain ⟨E', rfl⟩ : ∃ E, (shiftPlane (b, 0)).diagram E = D' := ⟨_, diagram_diagram_symm _ D'⟩
  obtain ⟨E'', rfl⟩ : ∃ E, (shiftPlane (b, 0)).diagram E = D'' := ⟨_, diagram_diagram_symm _ D''⟩
  refine ⟨_, E, E', E'', ⟨fun e => ?_, fun e => ?_, hn, f, fun e => ?_, hc⟩, rfl, rfl, rfl⟩
  · exact add_lt_iff_neg_left.1 (hb e)
  · exact (lt_add_iff_pos_right b).1 (hb' e)
  · rcases e with e | e
    · exact ⟨add_left_cancel (hf (.inl e)).1, add_left_cancel (hf (.inl e)).2⟩
    · exact ⟨add_left_cancel (hf (.inr e)).1, add_left_cancel (hf (.inr e)).2⟩

/-- **Classes of diagrams on both sides of a vertical line have a product.** -/
theorem exists_isSplitProduct (h : IsJoined D D' D'') (hD : D.IsUncoloured)
    (hD' : D'.IsUncoloured) (hD'' : D''.IsUncoloured) {p q : ℤ × ℤ} {x : KhR N k D}
    (hx : x ∈ KhR.part N k D p) {y : KhR N k D'} (hy : y ∈ KhR.part N k D' q) :
    ∃ z ∈ KhR.part N k D'' (p + q), IsSplitProduct N k x y z := by
  obtain ⟨A, E, E', E'', hs, rfl, rfl, rfl⟩ := exists_isSideBySide h
  obtain ⟨x₀, hx₀, ex⟩ := exists_homologyMap_movedMap A hx
  obtain ⟨y₀, hy₀, ey⟩ := exists_homologyMap_movedMap A hy
  rw [← ex, ← ey]
  exact ⟨_, homologyMap_movedMap_mem A (splitMul_mem_part N k hs hD hD' hD'' hx₀ hy₀),
    isSplitProduct_movedMap A (isSplitProduct_splitMul N k hs hD hD' hD'' hx₀ hy₀)⟩

/-- **Classes of diagrams on both sides of a vertical line have at most one product.** -/
theorem isSplitProduct_unique (h : IsJoined D D' D'') (hD : D.IsUncoloured)
    (hD' : D'.IsUncoloured) (hD'' : D''.IsUncoloured) {x : KhR N k D} {y : KhR N k D'}
    {z z' : KhR N k D''} (hz : IsSplitProduct N k x y z) (hz' : IsSplitProduct N k x y z') :
    z = z' := by
  obtain ⟨A, E, E', E'', hs, rfl, rfl, rfl⟩ := exists_isSideBySide h
  have hs' : IsSideBySide (A.symm.diagram (A.diagram E)) (A.symm.diagram (A.diagram E'))
      (A.symm.diagram (A.diagram E'')) := by
    rwa [A.diagram_symm_diagram, A.diagram_symm_diagram, A.diagram_symm_diagram]
  refine injective_homologyMap_movedMap A.symm ?_
  rw [← splitMul_eq N k hs' hD hD' hD'' (isSplitProduct_movedMap A.symm hz),
    splitMul_eq N k hs' hD hD' hD'' (isSplitProduct_movedMap A.symm hz')]

/-- A drawn link without components has the empty diagram. -/
theorem diagram_eq_emptyDiagram {X : DrawnLink} (hX : X.numComponents = 0) :
    X.diagram = Witness.emptyDiagram :=
  (EmptyMovie.facts_of_carrier_eq_empty X
    (Set.iUnion_eq_empty.2 fun i => absurd i.isLt (by omega))).2

/-- A drawn link without components has a class of the empty foam, in bidegree `(0, 0)`. -/
theorem exists_isEmptyClass (N : ℕ) (k : Type) [CommRing k] {X : DrawnLink}
    (hX : X.numComponents = 0) :
    ∃ y ∈ KhR.part N k X.diagram (0, 0), IsEmptyClass N k y := by
  rw [diagram_eq_emptyDiagram hX]
  exact ⟨_, emptyUnit_mem_part N k, isEmptyClass_emptyUnit⟩

/-- **Homogeneous classes of drawn links side by side have a product.** -/
theorem exists_isRowProduct (N : ℕ) (k : Type) [CommRing k] {n : ℕ} {X : Fin n → DrawnLink}
    {Y : Fin (n + 1) → DrawnLink} (hY : IsRow X Y) (x : ∀ i, KhR N k (X i).diagram)
    (hx : ∀ i, ∃ p, x i ∈ KhR.part N k (X i).diagram p) :
    ∃ y : ∀ j, KhR N k (Y j).diagram, IsRowProduct N k x y := by
  choose p hp using hx
  let G (j : Fin (n + 1)) := {y : KhR N k (Y j).diagram // ∃ q, y ∈ KhR.part N k (Y j).diagram q}
  obtain ⟨y₀, h₀, hy₀⟩ := exists_isEmptyClass N k hY.1
  have hstep (i : Fin n) (y : G i.castSucc) : ∃ z : G i.succ, IsSplitProduct N k y.1 (x i) z.1 := by
    obtain ⟨y, q, hy⟩ := y
    obtain ⟨z, hz, h⟩ := exists_isSplitProduct (hY.2 i).2.1 (Y i.castSucc).uncoloured
      (X i).uncoloured (Y i.succ).uncoloured hy (hp i)
    exact ⟨⟨z, _, hz⟩, h⟩
  choose step hstep using hstep
  exact ⟨fun j => (Fin.induction (motive := G) ⟨y₀, _, h₀⟩ step j).1, hy₀, fun i => hstep i _⟩

/-- **Classes of drawn links side by side have at most one product.** -/
theorem isRowProduct_unique {n : ℕ} {X : Fin n → DrawnLink} {Y : Fin (n + 1) → DrawnLink}
    (hY : IsRow X Y) {x : ∀ i, KhR N k (X i).diagram} {y y' : ∀ j, KhR N k (Y j).diagram}
    (hy : IsRowProduct N k x y) (hy' : IsRowProduct N k x y') : y = y' := by
  funext j
  induction j using Fin.induction with
  | zero =>
    exact eq_of_isEmptyClass (congrArg DrawnDiagram.numEdges (diagram_eq_emptyDiagram hY.1))
      hy.1 hy'.1
  | succ i ih =>
    have h := hy.2 i
    rw [ih] at h
    exact isSplitProduct_unique (hY.2 i).2.1 (Y i.castSucc).uncoloured (X i).uncoloured
      (Y i.succ).uncoloured h (hy'.2 i)

end FurtherTheory.TreeChart

end
