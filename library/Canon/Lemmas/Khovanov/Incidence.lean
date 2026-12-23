/-
The Khovanov differential of a planar diagram: it squares to zero and respects the bigrading.
-/
import Canon.Khovanov.Homology
import Canon.Lemmas.Khovanov.PlanarCube

/-!
# The Khovanov differential of a planar diagram

The matrix `KhovanovB.incidence` of the Khovanov differential is compared with the incidence numbers
of the abstract cube of resolutions of `Canon.Lemmas.Khovanov.PlanarCube`.  For a planar diagram
the two agree, hence:

* `KhovanovB.incidence_comp_self`, `KhovanovB.differential_comp_differential`: the differential
  squares to zero;
* `KhovanovB.incidence_ne_zero`, `KhovanovB.differential_mem_bracketPiece`: the differential raises
  the height by one and preserves the degree.
-/

namespace KhovanovB

open Diagram

theorem mulCoeff_eq_cube (a b c : Bool) : mulCoeff a b c = CubeCommutes.mulCoeff a b c := by
  revert a b c
  decide

theorem comulCoeff_eq_cube (a b c : Bool) : comulCoeff a b c = CubeCommutes.comulCoeff a b c := by
  revert a b c
  decide

/-- The labels of two enhanced states agree away from two circles, tested on the darts and on the
components without crossings, or tested on all arcs. -/
theorem forall_edge_label_iff {D : PD} (x y : EnhancedState D) (P Q : D.Circle x.state) :
    (∀ z : D.Edge, D.circleOf x.state z ≠ P → D.circleOf x.state z ≠ Q →
        y.label (D.circleOf y.state z) = x.label (D.circleOf x.state z)) ↔
      (∀ d : D.Dart, D.dartCircle x.state d ≠ P → D.dartCircle x.state d ≠ Q →
        y.label (D.dartCircle y.state d) = x.label (D.dartCircle x.state d)) ∧
      ∀ l : Fin D.loops, D.loopCircle x.state l ≠ P → D.loopCircle x.state l ≠ Q →
        y.label (D.loopCircle y.state l) = x.label (D.loopCircle x.state l) := by
  constructor
  · intro h
    exact ⟨fun d => h (D.edgeOf d), fun l => h (Sum.inr l)⟩
  · rintro ⟨h1, h2⟩ z
    induction z using D.edge_cases with
    | dart d => exact h1 d
    | loop l => exact h2 l

/-- For a planar diagram the matrix of the Khovanov differential is the matrix of incidence
numbers of the cube of resolutions. -/
theorem incidence_eq_planarCube {D : PD} (h : D.IsPlanar) (x y : EnhancedState D) :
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
    have hms := h.circleOf_merge_or_split x.state c hcond.1
    rw [← hcond.2.1] at hms
    rcases hms with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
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

/-- The Khovanov differential of a planar diagram squares to zero, entry by entry. -/
theorem incidence_comp_self {D : PD} (h : D.IsPlanar) (x z : EnhancedState D) :
    ∑ y, incidence D x y * incidence D y z = 0 := by
  rw [← PlanarCube.incidence_comp_self h (EnhancedState.equivSigma D x)
    (EnhancedState.equivSigma D z)]
  refine Fintype.sum_equiv (EnhancedState.equivSigma D) _ _ fun y => ?_
  rw [incidence_eq_planarCube h, incidence_eq_planarCube h]

theorem height_eq_cube {D : PD} (x : EnhancedState D) :
    x.height = CubeDegree.height (EnhancedState.equivSigma D x) :=
  rfl

theorem qDegree_eq_cube {D : PD} (x : EnhancedState D) :
    x.qDegree = CubeDegree.qDegree (EnhancedState.equivSigma D x) := by
  unfold EnhancedState.qDegree CubeDegree.qDegree CubeDegree.labelSum
  rw [← height_eq_cube]
  congr 1
  show _ = ∑ C : D.Circle x.state, if x.label C = true then (-1 : ℤ) else 1
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  have hf : (Finset.univ.filter fun C => ¬ x.label C = true) =
      Finset.univ.filter fun C => x.label C = false := by
    ext C
    simp
  rw [hf]
  simp only [nsmul_eq_mul, mul_neg, mul_one]
  ring

/-- For a planar diagram a nonzero entry of the Khovanov differential goes from an enhanced state
to one of height one more and of the same degree. -/
theorem incidence_ne_zero {D : PD} (h : D.IsPlanar) {x y : EnhancedState D}
    (hxy : incidence D x y ≠ 0) : y.height = x.height + 1 ∧ y.qDegree = x.qDegree := by
  rw [incidence_eq_planarCube h] at hxy
  have key := PlanarCube.incidence_ne_zero h hxy
  rw [height_eq_cube, height_eq_cube, qDegree_eq_cube, qDegree_eq_cube]
  exact key

section Differential

universe u

variable (R : Type u) [CommRing R] (D : PD)

theorem differential_apply (f : EnhancedState D → R) (y : EnhancedState D) :
    differential R D f y = ∑ x, f x * (incidence D x y : R) :=
  rfl

variable {D}

/-- The Khovanov differential of a planar diagram squares to zero. -/
theorem differential_comp_differential (h : D.IsPlanar) :
    differential R D ∘ₗ differential R D = 0 := by
  refine LinearMap.ext fun f => funext fun z => ?_
  rw [LinearMap.comp_apply, differential_apply, LinearMap.zero_apply, Pi.zero_apply]
  simp only [differential_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have key : ∀ x, ∑ y, f x * (incidence D x y : R) * (incidence D y z : R) = 0 := by
    intro x
    have h1 := congrArg (Int.cast : ℤ → R) (incidence_comp_self h x z)
    rw [Int.cast_sum, Int.cast_zero] at h1
    simp only [Int.cast_mul] at h1
    simp only [mul_assoc, ← Finset.mul_sum, h1, mul_zero]
  exact Finset.sum_eq_zero fun x _ => key x

/-- The Khovanov differential of a planar diagram sends the chains of height `i` and degree `j`
to chains of height `i + 1` and degree `j`. -/
theorem differential_mem_bracketPiece (h : D.IsPlanar) {f : EnhancedState D → R} {i j : ℤ}
    (hf : f ∈ bracketPiece R D i j) : differential R D f ∈ bracketPiece R D (i + 1) j := by
  intro y hy
  rw [differential_apply] at hy
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have hfx : f x ≠ 0 := fun h0 => hx (by rw [h0, zero_mul])
  have hinc : incidence D x y ≠ 0 := fun h0 => hx (by rw [h0, Int.cast_zero, mul_zero])
  obtain ⟨h1, h2⟩ := incidence_ne_zero h hinc
  obtain ⟨h3, h4⟩ := hf x hfx
  exact ⟨by rw [h1, h3], by rw [h2, h4]⟩

end Differential

end KhovanovB
