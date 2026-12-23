/-
Cubes of resolutions all of whose edges merge two circles or split one.
-/
import Canon.Lemmas.Khovanov.ResolveFace
import Canon.Lemmas.Khovanov.Incidence

/-!
# Diagrams whose cube of resolutions consists of merges and splits

The Khovanov differential of a diagram code squares to zero and respects the bigrading as soon
as every edge of the cube of resolutions merges two circles or splits one
(`KhovanovB.IsMergeSplit`).  Planar codes have this property, and it passes from a code to the
code with one crossing smoothed, because the cube of the smoothed code is a face of the cube of
the code.  So the partial smoothings of a planar diagram have Khovanov complexes, although no
planarity is proved for them.

## Main results

* `KhovanovB.CubeFace.IsFace.mergeOrSplit`: an edge of a face merges or splits if it does so in
  the large cube.
* `KhovanovB.isMergeSplit_of_isPlanar`, `KhovanovB.IsMergeSplit.resolve`.
* `KhovanovB.IsMergeSplit.incidence_eq_planarCube`, `KhovanovB.IsMergeSplit.incidence_comp_self`,
  `KhovanovB.IsMergeSplit.differential_comp_differential`,
  `KhovanovB.IsMergeSplit.incidence_ne_zero`, `KhovanovB.IsMergeSplit.differential_mem_bracketPiece`:
  the facts of `Canon.Lemmas.Khovanov.Incidence` under this hypothesis.
-/

namespace KhovanovB

namespace CubeFace

open Function ReidemeisterII CubeCommutes

variable {ι ι' X X' : Type*} [DecidableEq ι] [DecidableEq ι']
  {Circ : (ι → Bool) → Type*} {Circ' : (ι' → Bool) → Type*}
  {circ : ∀ s, X → Circ s} {p q : ι → X} {circ' : ∀ s, X' → Circ' s} {p' q' : ι' → X'}
  {j : ι → ι'} {ext : (ι → Bool) → ι' → Bool} {φ : X → X'} {O : Set X'}

/-- If, in the large cube, the circles of the state of the face given by `t` are those of the
state given by `s` with the two circles through the crossing `j c` merged, then the same holds in
the small cube for `s`, `t` and the crossing `c`. -/
theorem IsFace.refines (hF : IsFace circ p q circ' p' q' j ext φ O) (s t : ι → Bool) (c : ι)
    (h : Refines (circ' (ext s)) (circ' (ext t)) (p' (j c)) (q' (j c))) :
    Refines (circ s) (circ t) (p c) (q c) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun e => h1 ((hF.marked_eq_iff s c).2 e), (hF.marked_eq_iff t c).1 h2, fun u v => ?_⟩
  rw [← hF.iff t u v, h3 (φ u) (φ v), hF.iff s u v, hF.circ_marked_iff s c u,
    hF.circ_marked_iff s c v]

/-- An edge of the small cube merges two circles or splits one if the corresponding edge of the
large cube does. -/
theorem IsFace.mergeOrSplit (hF : IsFace circ p q circ' p' q' j ext φ O) (s t : ι → Bool) (c : ι)
    (h : MergeOrSplit (circ' (ext s)) (circ' (ext t)) (p' (j c)) (q' (j c))) :
    MergeOrSplit (circ s) (circ t) (p c) (q c) :=
  h.imp (hF.refines s t c) (hF.refines t s c)

end CubeFace

open Diagram CubeCommutes

/-- Every edge of the cube of resolutions of the diagram code `D` merges two circles or splits
one: for every state `s` with the `0`-smoothing at a crossing `c`, the circles of `s` and of the
state with the `1`-smoothing at `c` differ by merging the two circles through `c` or by splitting
the circle through `c`. -/
def IsMergeSplit (D : PD) : Prop :=
  ∀ (s : D.State) (c : D.Crossing), s c = false →
    MergeOrSplit (D.circleOf s) (D.circleOf (Function.update s c true)) (D.edgeOf (c, 0))
      (D.edgeOf (c, 2))

/-- Every edge of the cube of resolutions of a planar code merges or splits. -/
theorem isMergeSplit_of_isPlanar {D : PD} (h : D.IsPlanar) : IsMergeSplit D := by
  intro s c hs
  rcases h.circleOf_merge_or_split s c hs with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, h2, h3⟩
  · exact Or.inr ⟨h2, h1, h3⟩

/-- The merge-or-split property passes to the code with one crossing smoothed. -/
theorem IsMergeSplit.resolve {D : PD} (h : IsMergeSplit D) (c : D.Crossing) (e : Bool) :
    IsMergeSplit (D.resolve c e) := by
  intro t k ht
  have h1 := h (D.insertState c e t) (PD.skip c k) ((D.insertState_skip c e t k).trans ht)
  rw [← D.insertState_update c e t k true] at h1
  exact (D.isFace_resolve c e).mergeOrSplit t (Function.update t k true) k h1

/-- The merge-or-split property in the form used by `KhovanovB.CubeCommutes`. -/
theorem IsMergeSplit.mergeOrSplit {D : PD} (h : IsMergeSplit D) (s s' : D.State)
    (c : D.Crossing) (hc : s c = false) (hs' : s' = Function.update s c true) :
    MergeOrSplit (D.circleOf s) (D.circleOf s') (D.edgeOf (c, 0)) (D.edgeOf (c, 2)) := by
  subst hs'
  exact h s c hc

/-- Under the merge-or-split hypothesis the matrix of the Khovanov differential is the matrix of
incidence numbers of the cube of resolutions. -/
theorem IsMergeSplit.incidence_eq_planarCube {D : PD} (h : IsMergeSplit D)
    (x y : EnhancedState D) :
    incidence D x y =
      PlanarCube.incidence D (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y) := by
  unfold incidence cubeIncidence PlanarCube.incidence CubeCommutes.cubeIncidence
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold edgeIncidence
  show _ = if x.state c = false ∧ y.state = Function.update x.state c true ∧
        (∀ z : D.Edge, D.circleOf x.state z ≠ D.dartCircle x.state (c, 0) →
          D.circleOf x.state z ≠ D.dartCircle x.state (c, 2) →
          y.label (D.circleOf y.state z) = x.label (D.circleOf x.state z)) then
      CubeCommutes.edgeSign x.state c *
        (if D.dartCircle x.state (c, 0) = D.dartCircle x.state (c, 2) then
          CubeCommutes.comulCoeff (x.label (D.dartCircle x.state (c, 0)))
            (y.label (D.dartCircle y.state (c, 0))) (y.label (D.dartCircle y.state (c, 2)))
        else
          CubeCommutes.mulCoeff (x.label (D.dartCircle x.state (c, 0)))
            (x.label (D.dartCircle x.state (c, 2))) (y.label (D.dartCircle y.state (c, 0))))
    else 0
  have hloop : (∀ l : Fin D.loops, D.loopCircle x.state l ≠ D.dartCircle x.state (c, 0) →
      D.loopCircle x.state l ≠ D.dartCircle x.state (c, 2) →
      y.label (D.loopCircle y.state l) = x.label (D.loopCircle x.state l)) ↔
      ∀ l : Fin D.loops,
        y.label (D.loopCircle y.state l) = x.label (D.loopCircle x.state l) := by
    constructor
    · intro h1 l
      exact h1 l (D.dartCircle_ne_loopCircle x.state _ l).symm
        (D.dartCircle_ne_loopCircle x.state _ l).symm
    · intro h1 l _ _
      exact h1 l
  by_cases hcond : x.state c = false ∧ y.state = Function.update x.state c true ∧
      (∀ d : D.Dart, D.dartCircle x.state d ≠ D.dartCircle x.state (c, 0) →
        D.dartCircle x.state d ≠ D.dartCircle x.state (c, 2) →
        y.label (D.dartCircle y.state d) = x.label (D.dartCircle x.state d)) ∧
      ∀ l : Fin D.loops,
        y.label (D.loopCircle y.state l) = x.label (D.loopCircle x.state l)
  · have hcond' : x.state c = false ∧ y.state = Function.update x.state c true ∧
        (∀ z : D.Edge, D.circleOf x.state z ≠ D.dartCircle x.state (c, 0) →
          D.circleOf x.state z ≠ D.dartCircle x.state (c, 2) →
          y.label (D.circleOf y.state z) = x.label (D.circleOf x.state z)) :=
      ⟨hcond.1, hcond.2.1,
        (forall_edge_label_iff x y _ _).2 ⟨hcond.2.2.1, hloop.2 hcond.2.2.2⟩⟩
    rw [if_pos hcond, if_pos hcond']
    have hedge : edgeSign x.state c = CubeCommutes.edgeSign x.state c := rfl
    rw [hedge]
    congr 1
    rcases h.mergeOrSplit x.state y.state c hcond.1 hcond.2.1 with ⟨h1, h2, -⟩ | ⟨h2, h1, -⟩
    · have h1' : D.dartCircle x.state (c, 0) ≠ D.dartCircle x.state (c, 2) := h1
      have hm : D.dartCircle x.state (c, 0) ≠ D.dartCircle x.state (c, 2) ∧
          D.dartCircle y.state (c, 0) = D.dartCircle y.state (c, 2) := ⟨h1, h2⟩
      rw [if_pos hm, if_neg h1', mulCoeff_eq_cube]
    · have h1' : D.dartCircle x.state (c, 0) = D.dartCircle x.state (c, 2) := h1
      have hm : ¬ (D.dartCircle x.state (c, 0) ≠ D.dartCircle x.state (c, 2) ∧
          D.dartCircle y.state (c, 0) = D.dartCircle y.state (c, 2)) := fun hh => hh.1 h1
      have hs : D.dartCircle x.state (c, 0) = D.dartCircle x.state (c, 2) ∧
          D.dartCircle y.state (c, 0) ≠ D.dartCircle y.state (c, 2) := ⟨h1, h2⟩
      rw [if_neg hm, if_pos hs, if_pos h1', comulCoeff_eq_cube]
  · have hcond' : ¬ (x.state c = false ∧ y.state = Function.update x.state c true ∧
        (∀ z : D.Edge, D.circleOf x.state z ≠ D.dartCircle x.state (c, 0) →
          D.circleOf x.state z ≠ D.dartCircle x.state (c, 2) →
          y.label (D.circleOf y.state z) = x.label (D.circleOf x.state z))) := by
      rintro ⟨h1, h2, h3⟩
      have h4 := (forall_edge_label_iff x y _ _).1 h3
      exact hcond ⟨h1, h2, h4.1, hloop.1 h4.2⟩
    rw [if_neg hcond, if_neg hcond', mul_zero]

/-- Under the merge-or-split hypothesis the Khovanov differential squares to zero, entry by
entry. -/
theorem IsMergeSplit.incidence_comp_self {D : PD} (h : IsMergeSplit D) (x z : EnhancedState D) :
    ∑ y, incidence D x y * incidence D y z = 0 := by
  have key := cubeIncidence_comp_self_aux D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) D.circleOf_surjective h.mergeOrSplit
    (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D z)
  rw [← key]
  refine Fintype.sum_equiv (EnhancedState.equivSigma D) _ _ fun y => ?_
  rw [h.incidence_eq_planarCube, h.incidence_eq_planarCube]
  rfl

/-- Under the merge-or-split hypothesis a nonzero entry of the Khovanov differential goes from an
enhanced state to one of height one more and of the same degree. -/
theorem IsMergeSplit.incidence_ne_zero {D : PD} (h : IsMergeSplit D) {x y : EnhancedState D}
    (hxy : incidence D x y ≠ 0) : y.height = x.height + 1 ∧ y.qDegree = x.qDegree := by
  rw [h.incidence_eq_planarCube] at hxy
  have key := CubeDegree.qDegree_of_cubeIncidence_mulCoeff_ne_zero D.circleOf
    (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) D.circleOf_surjective h.mergeOrSplit hxy
  rw [height_eq_cube, height_eq_cube, qDegree_eq_cube, qDegree_eq_cube]
  exact key

section Differential

variable (R : Type*) [CommRing R] {D : PD}

/-- Under the merge-or-split hypothesis the Khovanov differential squares to zero. -/
theorem IsMergeSplit.differential_comp_differential (h : IsMergeSplit D) :
    differential R D ∘ₗ differential R D = 0 := by
  refine LinearMap.ext fun f => funext fun z => ?_
  rw [LinearMap.comp_apply, differential_apply, LinearMap.zero_apply, Pi.zero_apply]
  simp only [differential_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have key : ∀ x, ∑ y, f x * (incidence D x y : R) * (incidence D y z : R) = 0 := by
    intro x
    have h1 := congrArg (Int.cast : ℤ → R) (h.incidence_comp_self x z)
    rw [Int.cast_sum, Int.cast_zero] at h1
    simp only [Int.cast_mul] at h1
    simp only [mul_assoc, ← Finset.mul_sum, h1, mul_zero]
  exact Finset.sum_eq_zero fun x _ => key x

/-- Under the merge-or-split hypothesis the Khovanov differential sends the chains of height `i`
and degree `j` to chains of height `i + 1` and degree `j`. -/
theorem IsMergeSplit.differential_mem_bracketPiece (h : IsMergeSplit D)
    {f : EnhancedState D → R} {i j : ℤ} (hf : f ∈ bracketPiece R D i j) :
    differential R D f ∈ bracketPiece R D (i + 1) j := by
  intro y hy
  rw [differential_apply] at hy
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have hfx : f x ≠ 0 := fun h0 => hx (by rw [h0, zero_mul])
  have hinc : incidence D x y ≠ 0 := fun h0 => hx (by rw [h0, Int.cast_zero, mul_zero])
  obtain ⟨h1, h2⟩ := h.incidence_ne_zero hinc
  obtain ⟨h3, h4⟩ := hf x hfx
  exact ⟨by rw [h1, h3], by rw [h2, h4]⟩

end Differential

end KhovanovB
