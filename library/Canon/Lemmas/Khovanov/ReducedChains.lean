import Canon.Khovanov.ReducedComplex
import Canon.Lemmas.Khovanov.MarkedPointModTwo

/-!
# The reduced Khovanov complex as a quotient

In the reduced Khovanov complex of a link diagram with a marked arc the factor `V` of the circle
through this arc is replaced by `V / ⟨v₋⟩`. So it is the quotient of the Khovanov complex by the
subcomplex spanned by the enhanced states whose marked circle is labelled `v₋`.

## Main results

* `KhovanovB.exists_quotient_reducedChains`: the quotient map, height by height.
-/

namespace KhovanovB

open Diagram

universe u

variable (R : Type u) [CommRing R] {D : PD} (p : D.Edge) (i : ℤ)

/-- The part of degree `j` of a chain of height `i`, with the states whose marked circle is
labelled `v₋` set to zero. -/
def toReducedChainsPart (j : ℤ) :
    ({x : EnhancedState D // x.height = i} → R) →ₗ[R] reducedChainsPart R D p i j where
  toFun f x := f ⟨x.1, x.2.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A chain of height `i`, with the states whose marked circle is labelled `v₋` set to zero. -/
def toReducedChains : ({x : EnhancedState D // x.height = i} → R) →ₗ[R] reducedChains R D p i :=
  (DirectSum.lmk R ℤ (reducedChainsPart R D p i)
    (Finset.univ.image (EnhancedState.qDegree (D := D)))).comp
      (LinearMap.pi fun j => toReducedChainsPart R p i j.1)

/-- The parts of the reduced chain of `f`. -/
theorem component_toReducedChains (f : {x : EnhancedState D // x.height = i} → R) (j : ℤ) :
    DirectSum.component R ℤ (reducedChainsPart R D p i) j (toReducedChains R p i f) =
      toReducedChainsPart R p i j f := by
  funext x
  have hj : j ∈ Finset.univ.image (EnhancedState.qDegree (D := D)) :=
    Finset.mem_image.2 ⟨x.1, Finset.mem_univ _, x.2.2.2⟩
  exact congrFun (DFinsupp.mk_of_mem hj) x

/-- **The reduced complex is a quotient of the Khovanov complex.** The chains of height `i` of the
Khovanov complex of a planar diagram are the functions on the enhanced states of height `i`. There
are surjective maps `q i` onto the chains of height `i` of the reduced complex that keep the degree
and commute with the differentials, and whose kernels are spanned by the enhanced states with
label `v₋` (`true`) on the circle through the marked arc `p`. -/
theorem exists_quotient_reducedChains (hD : D.IsPlanar) :
    ∃ q : ∀ i, ({x : EnhancedState D // x.height = i} → R) →ₗ[R] reducedChains R D p i,
      (∀ i, Function.Surjective (q i)) ∧
      (∀ i, LinearMap.ker (q i) = Submodule.span R {f | ∃ x,
        x.1.label (D.circleOf x.1.state p) = true ∧ f = Pi.single x 1}) ∧
      (∀ i x, q i (Pi.single x 1) ∈
        LinearMap.range (DirectSum.lof R ℤ (reducedChainsPart R D p i) x.1.qDegree)) ∧
      ∀ i f, reducedChainDifferential R D p i (q i f) =
        q (i + 1) (Matrix.vecMulLinear
          (Matrix.of fun x y => (differentialCoeff D y.1 x.1 : R)) f) := by
  classical
  refine ⟨toReducedChains R p, fun i g => ?_, fun i => ?_, fun i x => ?_, fun i f => ?_⟩
  · refine ⟨fun x => if h : x.1.label (D.circleOf x.1.state p) = false then
      DirectSum.component R ℤ (reducedChainsPart R D p i) x.1.qDegree g ⟨x.1, h, x.2, rfl⟩ else 0,
      DirectSum.ext_component R fun j => ?_⟩
    rw [component_toReducedChains]
    funext ⟨x, hx, hi, hj⟩
    subst hj
    exact dif_pos hx
  · refine le_antisymm (fun f hf => ?_) (Submodule.span_le.2 ?_)
    · rw [pi_eq_sum_univ' f]
      refine Submodule.sum_mem _ fun x _ => ?_
      by_cases hx : x.1.label (D.circleOf x.1.state p) = true
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
      · have h := component_toReducedChains R p i f x.1.qDegree
        rw [LinearMap.mem_ker.1 hf] at h
        have h0 : f x = 0 := (congrFun h ⟨x.1, by simpa using hx, x.2, rfl⟩).symm
        rw [h0, zero_smul]
        exact Submodule.zero_mem _
    · rintro _ ⟨x, hx, rfl⟩
      refine LinearMap.mem_ker.2 (DirectSum.ext_component R fun j => ?_)
      rw [component_toReducedChains]
      refine funext fun y => Pi.single_eq_of_ne (fun h => ?_) _
      subst h
      exact Bool.false_ne_true (y.2.1.symm.trans hx)
  · refine ⟨toReducedChainsPart R p i x.1.qDegree (Pi.single x 1),
      DirectSum.ext_component R fun j => ?_⟩
    rw [component_toReducedChains]
    by_cases hj : x.1.qDegree = j
    · subst hj
      exact DirectSum.component.lof_self ..
    · have h0 : toReducedChainsPart R p i j (Pi.single x 1) = 0 :=
        funext fun y => Pi.single_eq_of_ne (fun h => hj (by rw [← h, y.2.2.2])) _
      exact ((DirectSum.component.of R (M := reducedChainsPart R D p i) ..).trans
        (dif_neg hj)).trans h0.symm
  · refine DirectSum.ext_component R fun j => ?_
    rw [component_toReducedChains]
    funext y
    change ∑ x : {x : EnhancedState D //
        x.label (D.circleOf x.state p) = false ∧ x.height = i ∧ x.qDegree = j},
      DirectSum.component R ℤ (reducedChainsPart R D p i) j (toReducedChains R p i f) x *
        (differentialCoeff D y.1 x.1 : R) =
      ∑ x : {x : EnhancedState D // x.height = i}, f x * (differentialCoeff D y.1 x.1 : R)
    rw [component_toReducedChains]
    let e : {x : EnhancedState D // x.label (D.circleOf x.state p) = false ∧ x.height = i ∧
        x.qDegree = j} ↪ {x : EnhancedState D // x.height = i} :=
      ⟨fun x => ⟨x.1, x.2.2.1⟩, fun x x' h => Subtype.ext (Subtype.mk.inj h)⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map]
    · rfl
    · intro x _ hx
      have h0 : differentialCoeff D y.1 x.1 = 0 := by
        by_contra h
        refine hx (Finset.mem_map.2 ⟨⟨x.1, ?_, x.2, ?_⟩, Finset.mem_univ _, rfl⟩)
        · by_contra hl
          exact h (incidence_marked_eq_zero hD p x.1 y.1 (by simpa using hl) y.2.1)
        · rw [← (incidence_ne_zero hD h).2, y.2.2.2]
      rw [h0, Int.cast_zero, mul_zero]

end KhovanovB
