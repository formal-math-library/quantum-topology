/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting
import Canon.Lemmas.Lie.CompactStrata.Faces
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# The map of a group to the alcove, for conjugation

For a group of unitary matrices with a compact frame the point of the alcove of a conjugacy class
is a continuous invariant map on the group acting on itself by conjugation.  Its skeleta are
closed invariant parts, and over an open face the group is induced from the face, on which the
centraliser of the face acts trivially.

## Main definitions

* `LieStrata.IsCompactFrame.classPoint`: the invariant map.
* `LieStrata.IsCompactFrame.skeletonPart`, `LieStrata.IsCompactFrame.facePart`: the parts.
* `LieStrata.IsCompactFrame.faceSlice`: the slice of a face, with the group
  `LieStrata.IsCompactFrame.faceGroup`.

## Main results

* `LieStrata.IsCompactFrame.isClosedEmbedding_faceSlice`,
  `LieStrata.IsCompactFrame.exists_smul_faceSlice`,
  `LieStrata.IsCompactFrame.mem_faceGroup_of_smul_faceSlice`: the slice.
-/

open Topology LieAlgebra KTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace KTheory

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}

/-- The matrix of an element is in the compact form. -/
theorem toMatrix_mem_matrixSubmonoid (g : G) : toMatrix G g ∈ matrixSubmonoid G :=
  Submonoid.mem_map_of_mem _ g.2

/-- Elements with one matrix are equal. -/
theorem toMatrix_injective : Function.Injective (toMatrix G) := fun _ _ h =>
  Subtype.ext (Subtype.ext h)

/-- Every element of the compact form is the matrix of an element. -/
theorem exists_toMatrix_eq {M : Matrix n n ℂ} (hM : M ∈ matrixSubmonoid G) :
    ∃ g : G, toMatrix G g = M := by
  obtain ⟨u, hu, rfl⟩ := Submonoid.mem_map.1 hM
  exact ⟨⟨u, hu⟩, rfl⟩

/-- The matrix of a conjugate. -/
theorem toMatrix_smul (g : G) (h : Conjugation G) :
    toMatrix G (g • h).out = toMatrix G g * toMatrix G h.out * toMatrix G g⁻¹ :=
  rfl

/-- The matrix of an element as an element of the compact form. -/
def formPoint (g : G) : matrixSubmonoid G :=
  ⟨toMatrix G g, toMatrix_mem_matrixSubmonoid g⟩

end KTheory

namespace LieStrata

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H} {τ : L →ₛₗ[starRingEnd ℂ] L}

namespace IsCompactFrame

variable (hF : IsCompactFrame (matrixSubmonoid G) φ b τ)

include hF

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The adjugate of the matrix of an element is that of its inverse. -/
theorem adjugate_toMatrix (g : G) : (toMatrix G g).adjugate = toMatrix G g⁻¹ := by
  refine left_inv_eq_right_inv (hF.adjugate_mul (toMatrix_mem_matrixSubmonoid g)) ?_
  show toMatrix G g * star (toMatrix G g) = 1
  exact Matrix.mem_unitaryGroup_iff.1 (g : Matrix.unitaryGroup n ℂ).2

/-- The element of the group at a torus point. -/
def torusElement (x : ι → ℝ) : G :=
  (exists_toMatrix_eq (hF.torusPoint_mem x)).choose

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The matrix of a torus element. -/
@[simp]
theorem toMatrix_torusElement (x : ι → ℝ) : toMatrix G (hF.torusElement x) = torusPoint b φ x :=
  (exists_toMatrix_eq (hF.torusPoint_mem x)).choose_spec

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The torus element depends continuously on the point. -/
theorem continuous_torusElement : Continuous hF.torusElement :=
  Topology.IsInducing.subtypeVal.continuous_iff.2 <|
    Topology.IsInducing.subtypeVal.continuous_iff.2 <|
      (continuous_torusPoint (b := b) (φ := φ)).congr fun x => (hF.toMatrix_torusElement x).symm

/-- **The point of the alcove of a conjugacy class.** -/
def classPoint (h : Conjugation G) : ι → ℝ :=
  hF.alcovePoint (formPoint h.out)

/-- The point of a class is in the alcove. -/
theorem classPoint_mem (h : Conjugation G) : hF.classPoint h ∈ hF.alcoveSystem.alcove :=
  hF.alcovePoint_mem _

/-- The point of a class depends continuously on the element. -/
theorem continuous_classPoint : Continuous hF.classPoint :=
  hF.continuous_alcovePoint.comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun g : G =>
      (toMatrix_mem_matrixSubmonoid g))

/-- The point of the class of a conjugate of a torus point. -/
theorem classPoint_smul_torusElement (g : G) {x : ι → ℝ} (hx : x ∈ hF.alcoveSystem.alcove) :
    hF.classPoint (g • Conjugation.mk (hF.torusElement x)) = x := by
  rw [classPoint, show formPoint (g • Conjugation.mk (hF.torusElement x)).out =
    hF.orbitMap (formPoint g, x) from Subtype.ext ?_]
  · exact hF.alcovePoint_orbitMap hx
  · show toMatrix G (g • Conjugation.mk (hF.torusElement x)).out =
      toMatrix G g * torusPoint b φ x * (toMatrix G g).adjugate
    rw [toMatrix_smul, hF.adjugate_toMatrix]
    exact congrArg (fun M => toMatrix G g * M * toMatrix G g⁻¹) (hF.toMatrix_torusElement x)

/-- Every point is a conjugate of the torus point of its class. -/
theorem exists_smul_torusElement (h : Conjugation G) :
    ∃ g : G, g • Conjugation.mk (hF.torusElement (hF.classPoint h)) = h := by
  obtain ⟨k, hk, hkh⟩ := hF.exists_conj_alcovePoint (formPoint h.out)
  obtain ⟨g, rfl⟩ := exists_toMatrix_eq hk
  refine ⟨g, toMatrix_injective ?_⟩
  show toMatrix G (g • Conjugation.mk (hF.torusElement (hF.classPoint h))).out = toMatrix G h.out
  rw [toMatrix_smul, ← hF.adjugate_toMatrix]
  exact (congrArg (fun M => toMatrix G g * M * (toMatrix G g).adjugate)
    (hF.toMatrix_torusElement (hF.classPoint h))).trans hkh

/-- **The point of a class is invariant.** -/
theorem classPoint_smul (g : G) (h : Conjugation G) :
    hF.classPoint (g • h) = hF.classPoint h := by
  obtain ⟨k, hk⟩ := hF.exists_smul_torusElement h
  conv_lhs => rw [← hk, smul_smul]
  exact hF.classPoint_smul_torusElement _ (hF.classPoint_mem h)

/-- The part of the group over a set of classes. -/
def classPart (C : Set (ι → ℝ)) : SubMulAction G (Conjugation G) where
  carrier := hF.classPoint ⁻¹' C
  smul_mem' g h hh := by rwa [Set.mem_preimage, hF.classPoint_smul]

/-- The part of the group over the points with faces of dimension at most `p`. -/
def skeletonPart (p : ℕ) : SubMulAction G (Conjugation G) :=
  hF.classPart (hF.skeleton p)

/-- The skeleta are closed. -/
theorem isClosed_skeletonPart (p : ℕ) : IsClosed (hF.skeletonPart p : Set (Conjugation G)) :=
  (hF.isClosed_skeleton p).preimage hF.continuous_classPoint

/-- The skeleta increase. -/
theorem skeletonPart_subset (p : ℕ) :
    (hF.skeletonPart p : Set (Conjugation G)) ⊆ hF.skeletonPart (p + 1) :=
  fun _ hh => ⟨hh.1, hh.2.trans p.le_succ⟩

/-- The last skeleton is the group. -/
theorem skeletonPart_card :
    (hF.skeletonPart (Fintype.card ι) : Set (Conjugation G)) = Set.univ :=
  Set.eq_univ_of_forall fun h => ⟨hF.classPoint_mem h, hF.faceDim_le_card _⟩

/-- The part of the group over the open face of a point. -/
def facePart (x₀ : ι → ℝ) : SubMulAction G (Conjugation G) :=
  hF.classPart (hF.openFace x₀)

/-- The centraliser of a face. -/
def faceGroup (x₀ : ι → ℝ) : Subgroup G where
  carrier := {g | toMatrix G g ∈ centralizerComponent φ τ (torusPoint b φ x₀)}
  one_mem' := show toMatrix G 1 ∈ centralizerComponent φ τ (torusPoint b φ x₀) from one_mem _
  mul_mem' {g h} hg hh := by
    show toMatrix G g * toMatrix G h ∈ centralizerComponent φ τ (torusPoint b φ x₀)
    exact mul_mem hg hh
  inv_mem' {g} hg := by
    show toMatrix G g⁻¹ ∈ centralizerComponent φ τ (torusPoint b φ x₀)
    rw [← hF.adjugate_toMatrix]
    exact hF.adjugate_mem_centralizerComponent hg

/-- The centraliser of a face fixes the torus points over the face. -/
theorem smul_torusElement_of_mem_faceGroup {x₀ x : ι → ℝ} (hx : x ∈ hF.openFace x₀) {g : G}
    (hg : g ∈ hF.faceGroup x₀) :
    g • Conjugation.mk (hF.torusElement x) = Conjugation.mk (hF.torusElement x) := by
  refine toMatrix_injective ?_
  show toMatrix G (g • Conjugation.mk (hF.torusElement x)).out = toMatrix G (hF.torusElement x)
  rw [toMatrix_smul, hF.toMatrix_torusElement, ← hF.adjugate_toMatrix]
  refine (congrArg (fun M => toMatrix G g * M * (toMatrix G g).adjugate)
    (hF.toMatrix_torusElement x)).trans
      (hF.conj_eq_self_of_commute (toMatrix_mem_matrixSubmonoid g)
        (commute_of_mem_centralizerComponent (φ := φ) (τ := τ) ?_))
  rw [hF.centralizerComponent_eq_of_mem_openFace hx]
  exact hg

/-- **The slice of a face**, with trivial action of its centraliser. -/
def faceSlice (x₀ : ι → ℝ) :
    WithTrivialAction (hF.faceGroup x₀) (hF.openFace x₀) → hF.facePart x₀ := fun y =>
  ⟨Conjugation.mk (hF.torusElement y.out), by
    show hF.classPoint _ ∈ hF.openFace x₀
    rw [← one_smul G (Conjugation.mk (hF.torusElement (y.out : ι → ℝ))),
      hF.classPoint_smul_torusElement 1 y.out.2.1]
    exact y.out.2⟩

/-- The point of the class of a point of the slice. -/
theorem classPoint_faceSlice {x₀ : ι → ℝ}
    (y : WithTrivialAction (hF.faceGroup x₀) (hF.openFace x₀)) :
    hF.classPoint (hF.faceSlice x₀ y : Conjugation G) = (y.out : ι → ℝ) := by
  rw [← one_smul G (hF.faceSlice x₀ y : Conjugation G)]
  exact hF.classPoint_smul_torusElement 1 y.out.2.1

-- the search for the action on an invariant part passes through the instances of matrices
set_option synthInstance.maxHeartbeats 80000 in
/-- The slice commutes with the actions of the centraliser. -/
theorem faceSlice_smul (x₀ : ι → ℝ) (k : hF.faceGroup x₀)
    (y : WithTrivialAction (hF.faceGroup x₀) (hF.openFace x₀)) :
    hF.faceSlice x₀ (k • y) = k • hF.faceSlice x₀ y :=
  Subtype.ext (hF.smul_torusElement_of_mem_faceGroup y.out.2 k.2).symm

/-- The slice is continuous. -/
theorem continuous_faceSlice (x₀ : ι → ℝ) : Continuous (hF.faceSlice x₀) :=
  ((hF.continuous_torusElement.comp continuous_subtype_val) :
    Continuous fun y : hF.openFace x₀ => (Conjugation.mk (hF.torusElement y) :
      Conjugation G)).subtype_mk _

/-- The slice is a closed embedding. -/
theorem isClosedEmbedding_faceSlice (x₀ : ι → ℝ) : IsClosedEmbedding (hF.faceSlice x₀) := by
  let inv : hF.facePart x₀ → WithTrivialAction (hF.faceGroup x₀) (hF.openFace x₀) := fun h =>
    WithTrivialAction.mk ⟨hF.classPoint h, h.2⟩
  have hinv : Continuous inv :=
    (hF.continuous_classPoint.comp continuous_subtype_val).subtype_mk fun h => h.2
  exact Function.LeftInverse.isClosedEmbedding (f := inv)
    (fun y => Subtype.ext (hF.classPoint_faceSlice y)) hinv (hF.continuous_faceSlice x₀)

-- the search for the action on an invariant part passes through the instances of matrices
set_option synthInstance.maxHeartbeats 80000 in
/-- Every point over a face is a conjugate of a point of the slice. -/
theorem exists_smul_faceSlice (x₀ : ι → ℝ) (h : hF.facePart x₀) :
    ∃ (g : G) (y : WithTrivialAction (hF.faceGroup x₀) (hF.openFace x₀)),
      g • hF.faceSlice x₀ y = h := by
  obtain ⟨g, hg⟩ := hF.exists_smul_torusElement (h : Conjugation G)
  exact ⟨g, WithTrivialAction.mk ⟨hF.classPoint h, h.2⟩, Subtype.ext hg⟩

-- the search for the action on an invariant part passes through the instances of matrices
set_option synthInstance.maxHeartbeats 80000 in
/-- Only the centraliser moves the slice into itself. -/
theorem mem_faceGroup_of_smul_faceSlice {x₀ : ι → ℝ} {g : G}
    {y y' : WithTrivialAction (hF.faceGroup x₀) (hF.openFace x₀)}
    (h : g • hF.faceSlice x₀ y = hF.faceSlice x₀ y') : g ∈ hF.faceGroup x₀ := by
  have h0 : (g • (hF.faceSlice x₀ y : Conjugation G)) = hF.faceSlice x₀ y' :=
    congrArg Subtype.val h
  have hyy : y = y' := Subtype.ext (by
    have h1 := congrArg hF.classPoint h0
    rwa [hF.classPoint_smul, hF.classPoint_faceSlice, hF.classPoint_faceSlice] at h1)
  subst hyy
  have h2 : toMatrix G g * torusPoint b φ y.out * (toMatrix G g).adjugate =
      torusPoint b φ y.out := by
    have h3 := congrArg (fun z : Conjugation G => toMatrix G z.out) h0
    rw [toMatrix_smul, ← hF.adjugate_toMatrix] at h3
    simpa [faceSlice, Conjugation.mk, Conjugation.out] using h3
  show toMatrix G g ∈ centralizerComponent φ τ (torusPoint b φ x₀)
  rw [← hF.centralizerComponent_eq_of_mem_openFace y.out.2]
  exact (hF.mem_centralizerComponent_iff y.out.2.1).2 ⟨(toMatrix_mem_matrixSubmonoid g),
    ((hF.conj_eq_iff (toMatrix_mem_matrixSubmonoid g)).1 h2).symm⟩

end IsCompactFrame

end LieStrata
