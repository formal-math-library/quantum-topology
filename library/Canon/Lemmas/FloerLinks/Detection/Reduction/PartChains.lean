/-
Chain maps of one part of a disjoint union of codes.
-/
import Canon.Lemmas.FloerLinks.Detection.Reduction.PartEdge
import Canon.Lemmas.Khovanov.DisjointUnionHomology
import Mathlib.Algebra.CharP.Two

/-!
# Chain maps on one factor

A map of the chains of a part acts on the chains of a disjoint union in the factor of this part.
In characteristic two the differential of the union is the sum of the differentials of the parts,
and multiplication by `x` at an arc of a part is that of the part.

## Main results

* `FloerLinks.Detection.Reduction.differential_eq_sum_onPart`: the differential.
* `FloerLinks.Detection.Reduction.basepointMap_partEdge`: multiplication by `x`.
-/

namespace FloerLinks.Detection.Reduction

open Diagram Diagram.PD KhovanovB Function

variable {n : ℕ} {D : PD} {Dc : Fin n → PD} (E : D.Decomposition Dc) {R : Type*} [CommRing R]

/-- The enhanced state with the part `i` replaced. -/
noncomputable def setPart (x : EnhancedState D) (i : Fin n) (y : EnhancedState (Dc i)) :
    EnhancedState D :=
  E.enhancedEquiv.symm (update (E.parts x) i y)

/-- The parts after replacing one of them. -/
theorem parts_setPart (x : EnhancedState D) (i : Fin n) (y : EnhancedState (Dc i)) :
    E.parts (setPart E x i y) = update (E.parts x) i y :=
  E.enhancedEquiv.apply_symm_apply _

/-- A map of the chains of the part `i` in the factor of this part. -/
noncomputable def onPart (i : Fin n) (g : Module.End R (EnhancedState (Dc i) → R)) :
    Module.End R (EnhancedState D → R) where
  toFun f x := g (fun y => f (setPart E x i y)) (E.parts x i)
  map_add' f f' := funext fun x => congrFun
    (g.map_add (fun y => f (setPart E x i y)) fun y => f' (setPart E x i y)) _
  map_smul' r f := funext fun x => congrFun
    (g.map_smul r fun y => f (setPart E x i y)) _

/-- A map of a part at one enhanced state. -/
theorem onPart_apply (i : Fin n) (g : Module.End R (EnhancedState (Dc i) → R))
    (f : EnhancedState D → R) (x : EnhancedState D) :
    onPart E i g f x = g (fun y => f (setPart E x i y)) (E.parts x i) :=
  rfl

/-- A composition of maps of a part. -/
theorem onPart_mul (i : Fin n) (g g' : Module.End R (EnhancedState (Dc i) → R)) :
    onPart E i (g * g') = onPart E i g * onPart E i g' := by
  refine LinearMap.ext fun f => funext fun x => ?_
  simp only [onPart_apply, Module.End.mul_apply]
  refine congrFun (congrArg g (funext fun y => ?_)) _
  rw [parts_setPart, update_self]
  refine congrFun (congrArg g' (funext fun y' => congrArg f ?_)) y
  simp [setPart, update_idem,
    show E.parts (E.enhancedEquiv.symm (update (E.parts x) i y)) = update (E.parts x) i y
      from E.enhancedEquiv.apply_symm_apply _]

/-- A sum of maps of a part. -/
theorem onPart_add (i : Fin n) (g g' : Module.End R (EnhancedState (Dc i) → R)) :
    onPart E i (g + g') = onPart E i g + onPart E i g' :=
  rfl

/-- Maps of different parts commute. -/
theorem onPart_comm {i j : Fin n} (hij : i ≠ j) (g : Module.End R (EnhancedState (Dc i) → R))
    (g' : Module.End R (EnhancedState (Dc j) → R)) :
    Commute (onPart E i g) (onPart E j g') := by
  classical
  refine LinearMap.ext fun f => funext fun x => ?_
  simp only [onPart_apply, Module.End.mul_apply]
  have hsum : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (φ : Module.End R (ι → R)) (u : ι → R)
      (a : ι), φ u a = ∑ b, u b * φ (Pi.single b 1) a := by
    intro ι _ _ φ u a
    conv_lhs => rw [pi_eq_sum_univ u]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    congr 1
    refine congrFun (congrArg φ ?_) a
    funext k
    simp [Pi.single_apply, eq_comm]
  rw [hsum g, hsum g']
  conv_lhs => enter [2, a]; rw [hsum g', Finset.sum_mul]
  conv_rhs => enter [2, b]; rw [hsum g, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [parts_setPart, update_of_ne hij, update_of_ne hij.symm]
  have : setPart E (setPart E x i a) j b = setPart E (setPart E x j b) i a := by
    unfold setPart
    rw [show E.parts (E.enhancedEquiv.symm (update (E.parts x) i a)) = update (E.parts x) i a
      from E.enhancedEquiv.apply_symm_apply _,
      show E.parts (E.enhancedEquiv.symm (update (E.parts x) j b)) = update (E.parts x) j b
      from E.enhancedEquiv.apply_symm_apply _, update_comm hij]
  rw [this]
  ring

/-- **The differential of a disjoint union** in characteristic two. -/
theorem differential_eq_sum_onPart (h2 : (2 : R) = 0) :
    differential R D = ∑ i, onPart E i (differential R (Dc i)) := by
  classical
  refine LinearMap.ext fun f => funext fun z => ?_
  rw [differential_apply, LinearMap.sum_apply, Finset.sum_apply]
  simp only [onPart_apply, differential_apply]
  have hsign : ∀ {P : PD} (s : P.State) (c : P.Crossing),
      ((KhovanovB.edgeSign s c : ℤ) : R) = 1 := fun s c => by
    rw [KhovanovB.edgeSign, Int.cast_pow, Int.cast_neg, Int.cast_one,
      show (-1 : R) = 1 by linear_combination -h2, one_pow]
  have hinc : ∀ x, (incidence D x z : R) = ∑ i, if (∀ j, j ≠ i → E.parts x j = E.parts z j) then
      (incidence (Dc i) (E.parts x i) (E.parts z i) : R) else 0 := by
    intro x
    show ((cubeIncidence mulCoeff comulCoeff D x z : ℤ) : R) = _
    rw [cubeIncidence, ← (Equiv.ofBijective _ E.bijective).sum_comp, Fintype.sum_sigma,
      Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.cast_sum]
    simp only [Equiv.ofBijective_apply, Int.cast_mul, hsign, one_mul, E.edgeIncidence_eq]
    split_ifs with h
    · show _ = ((cubeIncidence mulCoeff comulCoeff (Dc i) _ _ : ℤ) : R)
      rw [cubeIncidence, Int.cast_sum]
      exact Finset.sum_congr rfl fun q _ => by rw [Int.cast_mul, hsign, one_mul]
    · simp
  simp only [hinc, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun x _ => E.parts x i) (fun y _ => setPart E z i y)
    (fun _ _ => Finset.mem_univ _) (fun y _ => ?_) (fun x hx => ?_) (fun y _ => ?_) fun x hx => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, parts_setPart]
    exact fun j hj => update_of_ne hj _ _
  · refine E.parts_bijective.1 ?_
    rw [parts_setPart]
    refine funext fun j => ?_
    by_cases hj : j = i
    · subst hj
      rw [update_self]
    · rw [update_of_ne hj]
      exact ((Finset.mem_filter.1 hx).2 j hj).symm
  · rw [parts_setPart, update_self]
  · have : setPart E z i (E.parts x i) = x := by
      refine E.parts_bijective.1 ?_
      rw [parts_setPart]
      refine funext fun j => ?_
      by_cases hj : j = i
      · subst hj
        rw [update_self]
      · rw [update_of_ne hj]
        exact ((Finset.mem_filter.1 hx).2 j hj).symm
    rw [this]

/-- **Multiplication by `x` at an arc of a part** is that of the part. -/
theorem basepointMap_partEdge (i : Fin n) (a : (Dc i).Edge) :
    basepointMap R D (partEdge E i a) = onPart E i (basepointMap R (Dc i) a) := by
  classical
  refine LinearMap.ext fun f => funext fun x => ?_
  rw [onPart_apply, basepointMap_apply, basepointMap_apply, circleOf_partEdge]
  refine if_congr Iff.rfl (congrArg f (E.parts_bijective.1 ?_)) rfl
  rw [parts_setPart]
  refine funext fun j => ?_
  by_cases hj : j = i
  · subst hj
    rw [update_self]
    show (⟨_, _⟩ : EnhancedState (Dc j)) = ⟨_, _⟩
    congr 1
    funext C
    exact (congrFun (Function.update_comp_eq_of_injective' (β := fun _ => Bool) x.label
      (fun C C' h => eq_of_heq (Sigma.mk.inj_iff.1
        ((E.circle_bijective x.state).1 (a₁ := ⟨j, C⟩) (a₂ := ⟨j, C'⟩) h)).2)
      ((Dc j).circleOf (fun q => x.state (E.crossing j q)) a) false) C)
  · rw [update_of_ne hj]
    show (⟨_, _⟩ : EnhancedState (Dc j)) = ⟨_, _⟩
    congr 1
    funext C
    refine update_of_ne (fun h => hj ?_) _ _
    exact (Sigma.mk.inj_iff.1 ((E.circle_bijective x.state).1 (a₁ := ⟨j, C⟩) h)).1

end FloerLinks.Detection.Reduction
