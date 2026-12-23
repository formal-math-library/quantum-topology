/-
The matrices of the reduced Khovanov complex and of the action of a second point.
-/
import Canon.Khovanov.ReducedComplex
import Canon.Lemmas.FloerLinks.Detection.UnrolledChains

/-!
# The matrices of the reduced Khovanov complex

The complex of a link diagram reduced at an arc is given by a matrix on all its enhanced states,
and multiplication by `x` at a second arc by another one.  The first is the differential
`KhovanovB.reducedChainDifferential` of the complex given height by height; the second is induced
by the action `KhovanovB.basepointMap` of the second arc on the whole complex.

## Main results

* `Published2.Links.ReducedKhovanov.total_reducedChainDifferential`,
  `Published2.Links.ReducedKhovanov.total_bijective`;
* `Published2.Links.ReducedKhovanov.eq_pointMatrix_iff`.
-/

open KhovanovB Diagram Matrix FloerLinks.Detection

namespace Published2.Links.ReducedKhovanov

variable (R : Type) [CommRing R] {D : PD} (p : D.Edge)

/-- The states of height `i` and degree `j` whose marked circle is labelled `v₊`. -/
abbrev Part (i j : ℤ) : Type :=
  {x : EnhancedState D // x.label (D.circleOf x.state p) = false ∧ x.height = i ∧ x.qDegree = j}

/-- The chains of all heights of the reduced complex as functions on the enhanced states whose
marked circle is labelled `v₊`: the value at a state is the coefficient of the part of its height
and degree. -/
def total : (DirectSum ℤ fun i => reducedChains R D p i) →ₗ[R] (ReducedState D p → R) :=
  LinearMap.pi fun x =>
    (LinearMap.proj (R := R) (φ := fun _ => R)
      (⟨x.1, x.2, rfl, rfl⟩ : Part p x.1.height x.1.qDegree)) ∘ₗ
      DirectSum.component R ℤ (reducedChainsPart R D p x.1.height) x.1.qDegree ∘ₗ
        DirectSum.component R ℤ (reducedChains R D p) x.1.height

/-- The chain of height `i` with the part `v` of degree `j` and no other part, as a chain of the
whole complex. -/
def ofPart (i j : ℤ) (v : Part p i j → R) : DirectSum ℤ fun i => reducedChains R D p i :=
  DirectSum.lof R ℤ (reducedChains R D p) i (DirectSum.lof R ℤ (reducedChainsPart R D p i) j v)

/-- The values of a chain with one part: those of the part, extended by zero. -/
theorem total_ofPart (i j : ℤ) (v : Part p i j → R) (x : ReducedState D p) :
    total R p (ofPart R p i j v) x =
      if h : x.1.height = i ∧ x.1.qDegree = j then v ⟨x.1, x.2, h⟩ else 0 := by
  let c := DirectSum.component R ℤ (reducedChainsPart R D p x.1.height) x.1.qDegree
  by_cases hi : x.1.height = i
  · subst hi
    refine (congrFun (congrArg c (DirectSum.component.lof_self R (M := reducedChains R D p)
      x.1.height _)) _).trans ?_
    by_cases hj : x.1.qDegree = j
    · subst hj
      rw [dif_pos ⟨rfl, rfl⟩]
      exact congrFun (DirectSum.component.lof_self R (M := reducedChainsPart R D p x.1.height)
        x.1.qDegree v) _
    · rw [dif_neg fun h => hj h.2]
      exact congrFun ((DirectSum.component.of R (M := reducedChainsPart R D p x.1.height)
        x.1.qDegree j v).trans (dif_neg (Ne.symm hj))) _
  · rw [dif_neg fun h => hi h.1]
    exact congrFun ((congrArg c ((DirectSum.component.of R (M := reducedChains R D p) x.1.height i
      _).trans (dif_neg (Ne.symm hi)))).trans (map_zero c)) _

/-- **The chains of all heights are the functions on the states of the reduced complex.** -/
theorem total_bijective : Function.Bijective (total R p) := by
  classical
  refine ⟨fun f g h => DirectSum.ext_component R fun i => DirectSum.ext_component R fun j =>
    funext fun z => ?_, fun g => ⟨∑ x : ReducedState D p, ofPart R p x.1.height x.1.qDegree
      fun z => if z.1 = x.1 then g x else 0, funext fun y => ?_⟩⟩
  · obtain ⟨z, hz, rfl, rfl⟩ := z
    exact congrFun h ⟨z, hz⟩
  · rw [map_sum, Finset.sum_apply, Finset.sum_eq_single y]
    · rw [total_ofPart, dif_pos ⟨rfl, rfl⟩]
      exact if_pos rfl
    · intro x _ hx
      rw [total_ofPart]
      split_ifs with h h'
      · exact absurd (Subtype.ext h'.symm) hx
      · rfl
      · rfl
    · exact fun h => absurd (Finset.mem_univ _) h

/-- A sum over the states of the reduced complex against a chain with one part. -/
theorem sum_total_ofPart (i j : ℤ) (v : Part p i j → R) (c : ReducedState D p → R) :
    ∑ x, total R p (ofPart R p i j v) x * c x = ∑ x : Part p i j, v x * c ⟨x.1, x.2.1⟩ := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun x : ReducedState D p => x.1.height = i ∧ x.1.qDegree = j), add_eq_left.2]
  · refine Fintype.sum_equiv ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩ _ _ fun x => ?_
    rw [total_ofPart, dif_pos x.2]
    rfl
  · refine Finset.sum_eq_zero fun x _ => ?_
    rw [total_ofPart, dif_neg x.2, zero_mul]

/-- The image of a chain with one part under the matrix of the reduced complex is the part of the
next height and the same degree given by the coefficients of the Khovanov differential. -/
theorem total_ofPart_vecMul (i j : ℤ) (v : Part p i j → R) :
    total R p (ofPart R p i j v) ᵥ* reducedMatrix R p =
      total R p (ofPart R p (i + 1) j fun y => ∑ x, v x * (differentialCoeff D y.1 x.1 : R)) := by
  refine funext fun y => (sum_total_ofPart R p i j v fun x => (incidence D x.1 y.1 : R)).trans ?_
  rw [total_ofPart]
  split_ifs with hy
  · rfl
  · refine Finset.sum_eq_zero fun x _ => ?_
    rw [show incidence D x.1 y.1 = 0 from by_contra fun h => hy ?_, Int.cast_zero, mul_zero]
    obtain ⟨h3, h4⟩ := incidence_ne_zero D.isPlanar h
    exact ⟨h3.trans (congrArg (· + 1) x.2.2.1), h4.trans x.2.2.2⟩

/-- **The matrix of the reduced complex is its differential.**  For every diagram with a marked arc
`p`, every commutative ring and every height `i`, the differential of the reduced complex from
height `i` to height `i + 1` is multiplication of rows by the matrix `reducedMatrix R p`, when the
chains of all heights are read as functions on the states of the reduced complex. -/
theorem total_reducedChainDifferential (i : ℤ) (f : reducedChains R D p i) :
    total R p (DirectSum.lof R ℤ _ (i + 1) (reducedChainDifferential R D p i f)) =
      total R p (DirectSum.lof R ℤ _ i f) ᵥ* reducedMatrix R p := by
  have key : total R p ∘ₗ DirectSum.lof R ℤ _ (i + 1) ∘ₗ reducedChainDifferential R D p i =
      (reducedMatrix R p).vecMulLinear ∘ₗ total R p ∘ₗ DirectSum.lof R ℤ _ i := by
    refine DirectSum.linearMap_ext R fun j => LinearMap.ext fun v => ?_
    have h : reducedChainDifferential R D p i (DirectSum.lof R ℤ (reducedChainsPart R D p i) j v) =
        DirectSum.lof R ℤ (reducedChainsPart R D p (i + 1)) j fun y => ∑ x : Part p i j,
          (v : Part p i j → R) x * (differentialCoeff D y.1 x.1 : R) :=
      DirectSum.lmap_lof (M := reducedChainsPart R D p i)
        (N := reducedChainsPart R D p (i + 1)) _ j v
    exact (congrArg (fun c => total R p (DirectSum.lof R ℤ (reducedChains R D p) (i + 1) c))
      h).trans (total_ofPart_vecMul R p i j v).symm
  exact LinearMap.congr_fun key f

/-- **The point matrix is the action of the second arc.**  For every diagram with a marked arc `p`
and every second arc `b`, the matrix `pointMatrix R p b` is the only one by which multiplication by
`x` at `b` acts on the reduced complex: the restriction of chains of the diagram to the states of
the reduced complex carries `KhovanovB.basepointMap` to multiplication of rows by this matrix and
by no other. -/
theorem eq_pointMatrix_iff (b : D.Edge) (M : Matrix (ReducedState D p) (ReducedState D p) R) :
    (∀ f, restrict R p (basepointMap R D b f) = restrict R p f ᵥ* M) ↔ M = pointMatrix R p b := by
  classical
  refine ⟨fun h => Matrix.ext fun x y => ?_, fun h f => h ▸ restrict_basepointMap p b f⟩
  have hx := (h (extend R p (Pi.single x 1))).symm.trans (restrict_basepointMap p b _)
  rw [restrict_extend] at hx
  simpa using congrFun hx y

end Published2.Links.ReducedKhovanov
