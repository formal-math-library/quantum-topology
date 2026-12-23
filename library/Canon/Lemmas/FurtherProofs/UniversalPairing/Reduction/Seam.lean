/-
The part of a manifold which meets the surface that bounds it.
-/
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.FurtherProofs.UniversalPairing.Blocks.Union
import Canon.Lemmas.FurtherProofs.UniversalPairing.Chain
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.SameKernel
import Canon.Lemmas.FieldTheoryResults.UniversalPairing.Connectivity
import Canon.Lemmas.FieldTheoryResults.UniversalPairing.EmptySurface

/-!
# Closed components

A manifold bounded by a surface `S` consists of the components which meet `S` and of a closed
manifold.  Both determine it, and an additive function of closed manifolds which does not see the
orientation has the same defect on two manifolds as on the parts which meet `S`.

## Main definitions and results

* `UniversalPairing.seamPart A`, `UniversalPairing.closedRest A`: the two parts.
* `UniversalPairing.additive_unionClass_eq_add`: additive functions of unions.
* `UniversalPairing.defect_seamPart`: defects.
* `UniversalPairing.equiv_of_seamPart`: the parts determine the manifold.
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace BordismB FieldTheoryResults.UniversalPairing

noncomputable section

namespace UniversalPairing

variable {m : ℕ} {S : ClosedOrientedManifold m}

open Classical in
/-- Whether the component of a point meets the boundary. -/
def seam (A : SigmaManifold S) : LocallyConstant A.carrier Bool :=
  ⟨fun x => decide (∃ p, A.boundaryMap p ∈ connectedComponent x),
    .of_constant_on_connected_components fun x y hy => by rw [connectedComponent_eq hy]⟩

theorem seam_eq_true_iff {A : SigmaManifold S} {x : A.carrier} :
    seam A x = true ↔ ∃ p, A.boundaryMap p ∈ connectedComponent x :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

theorem seam_boundaryMap (A : SigmaManifold S) (p : S.carrier) :
    seam A (A.boundaryMap p) = LocallyConstant.const S.carrier true p :=
  seam_eq_true_iff.2 ⟨p, mem_connectedComponent⟩

/-- The surface, as a part of itself. -/
abbrev wholePart (S : ClosedOrientedManifold m) : ClosedOrientedManifold m :=
  closedPart S (LocallyConstant.const S.carrier true) true

instance : IsEmpty (closedPart S (LocallyConstant.const S.carrier true) false).carrier :=
  ⟨fun p => Bool.noConfusion (show true = false from p.2)⟩

/-- The components which meet the boundary. -/
def seamPart (A : SigmaManifold S) : SigmaManifold (wholePart S) :=
  part A (seam A) (LocallyConstant.const S.carrier true) (seam_boundaryMap A) true

/-- The components which do not meet the boundary, as a closed manifold. -/
def closedRest (A : SigmaManifold S) : ClosedOrientedManifold (m + 1) :=
  toClosed (part A (seam A) (LocallyConstant.const S.carrier true) (seam_boundaryMap A) false)

/-- Every component of the first part meets the boundary. -/
theorem exists_mem_connectedComponent_seamPart (A : SigmaManifold S) (x : (seamPart A).carrier) :
    ∃ p, (seamPart A).boundaryMap p ∈ connectedComponent x := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨p, hp⟩ := seam_eq_true_iff.1 hx
  have h1 : connectedComponent x ⊆ (fibreOpens (seam A) true : Set A.carrier) := fun y hy =>
    ((seam A).apply_eq_of_isPreconnected isPreconnected_connectedComponent hy
      mem_connectedComponent).trans hx
  have h2 : IsPreconnected (Subtype.val ⁻¹' connectedComponent x :
      Set (fibreOpens (seam A) true : Set A.carrier)) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 h1]
    exact isPreconnected_connectedComponent
  exact ⟨⟨p, rfl⟩, h2.subset_connectedComponent mem_connectedComponent hp⟩

variable {A B : SigmaManifold S}

/-- The parts which meet the boundary have the same kernel when the manifolds have. -/
theorem SameKernel.seamPart (h : SameKernel A B) : SameKernel (seamPart A) (seamPart B) :=
  h.part (seam_boundaryMap A) (seam_boundaryMap B) true

/-- The part of an irreducible manifold which meets the boundary is irreducible. -/
theorem isIrreducible_seamPart {S : ClosedOrientedManifold 2} {A : SigmaManifold S}
    (h : Manifold3.IsIrreducible A.carrier) : Manifold3.IsIrreducible (seamPart A).carrier := by
  have hc : IsClosed (range (Subtype.val : fibreOpens (seam A) true → A.carrier)) := by
    rw [Subtype.range_coe]
    exact isClosed_fibreOpens (seam A) true
  exact h.of_isOpenEmbedding_of_isClosed_range
    (fibreOpens (seam A) true).isOpen.isOpenEmbedding_subtypeVal hc

/-- **The two parts determine the manifold.** -/
theorem equiv_of_seamPart (h : (seamPart A).Equiv (seamPart B))
    (h' : DiffeoClass.mk (closedRest A) = DiffeoClass.mk (closedRest B)) : A.Equiv B :=
  equiv_of_part_equiv (seam_boundaryMap A) (seam_boundaryMap B) fun k => by
    cases k
    · exact SigmaManifold.Class.mk_eq_mk.1 (mk_toClosed_eq_iff.1 h')
    · exact h

section Additive

variable {M : Type*} [AddCommMonoid M] {F : DiffeoClass (m + 1) → M}

/-- **An additive function of a union** is the sum of its values on the union of the parts which
meet the boundary and on the closed components. -/
theorem additive_unionClass_eq_add (h0 : F (DiffeoClass.mk (.empty (m + 1))) = 0)
    (hF : ∀ P Q, F (P.disjointUnion Q) = F P + F Q) :
    F (unionClass (.mk A) (.mk B)) = F (unionClass (.mk (seamPart A)) (.mk (seamPart B))) +
      (F (DiffeoClass.mk (closedRest A)) + F (DiffeoClass.mk (closedRest B)).reverse) := by
  rw [additive_unionClass_eq_sum h0 hF (seam_boundaryMap A) (seam_boundaryMap B),
    Fintype.sum_bool]
  obtain ⟨X, hX⟩ := SigmaManifold.exists_isUnion
    (part A (seam A) (LocallyConstant.const S.carrier true) (seam_boundaryMap A) false)
    (part B (seam B) (LocallyConstant.const S.carrier true) (seam_boundaryMap B) false)
  rw [unionClass_mk hX, mk_eq_disjointUnion_of_isEmpty hX, hF]
  rfl

end Additive

/-- The defect of an additive function which does not see orientations comes from the parts which
meet the boundary. -/
theorem defect_seamPart {F : DiffeoClass (m + 1) → ℝ}
    (h0 : F (DiffeoClass.mk (.empty (m + 1))) = 0)
    (hF : ∀ P Q, F (P.disjointUnion Q) = F P + F Q) (hr : ∀ P, F P.reverse = F P) :
    defect F (.mk A) (.mk B) = defect F (.mk (seamPart A)) (.mk (seamPart B)) := by
  rw [defect, defect, additive_unionClass_eq_add (A := A) (B := B) h0 hF,
    additive_unionClass_eq_add (A := A) (B := A) h0 hF,
    additive_unionClass_eq_add (A := B) (B := B) h0 hF, hr, hr]
  ring

end UniversalPairing
