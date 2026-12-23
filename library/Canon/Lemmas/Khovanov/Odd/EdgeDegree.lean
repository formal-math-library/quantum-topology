/-
The odd differential has bidegree `(1, 0)`.
-/
import Canon.Lemmas.Khovanov.Odd.ChainBasis
import Canon.Lemmas.Khovanov.PlanarCube
import Canon.Lemmas.Khovanov.LadybugFace
import Canon.Lemmas.Diagram.MergeSplit
import Mathlib.Algebra.Algebra.Operations

/-!
# The degree of the odd edge maps

A merge keeps the exterior degree and removes a circle; a split raises the exterior degree by one
and adds a circle.  With the height, each raises the homological degree by one and keeps the
quantum degree, whatever the arrows and the signs.
-/

namespace KhovanovOdd

open Module Diagram OddKhovanov

variable {R : Type*} [CommRing R] {D : PD}

/-- The map of exterior algebras induced by a map of circles keeps the degree. -/
theorem transferHom_mem_exteriorPower (s t : D.State) {k : ℕ} {x : CircleExterior R D s}
    (hx : x ∈ ⋀[R]^k (D.Circle s →₀ R)) :
    transferHom R D s t x ∈ ⋀[R]^k (D.Circle t →₀ R) := by
  have h : (⋀[R]^k (D.Circle s →₀ R)).map (transferHom R D s t).toLinearMap ≤
      ⋀[R]^k (D.Circle t →₀ R) := by
    unfold ExteriorAlgebra.exteriorPower
    rw [Submodule.map_pow]
    refine pow_le_pow_left' ?_ k
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨_, (ExteriorAlgebra.map_apply_ι _ v).symm⟩
  exact h ⟨x, hx, rfl⟩

/-- A circle times an element of degree `k` has degree `k + 1`. -/
theorem circleGen_mul_mem (t : D.State) (d : D.Dart) {k : ℕ} {x : CircleExterior R D t}
    (hx : x ∈ ⋀[R]^k (D.Circle t →₀ R)) :
    circleGen R D t d * x ∈ ⋀[R]^(k + 1) (D.Circle t →₀ R) := by
  unfold ExteriorAlgebra.exteriorPower at hx ⊢
  rw [pow_succ']
  exact Submodule.mul_mem_mul ⟨_, rfl⟩ hx

/-- The chains at one state of exterior degree `k`, as a piece of the chain group. -/
theorem single_mem_chainPiece (o : D.Orientation) {i j : ℤ} {s : D.State} {k : ℕ}
    {x : CircleExterior R D s} (hx : x ∈ ⋀[R]^k (D.Circle s →₀ R))
    (hi : ((Finset.univ.filter fun c => s c = true).card : ℤ) -
      (Finset.univ.filter fun c => D.sign o c = -1).card = i)
    (hj : (Fintype.card (D.Circle s) : ℤ) - 2 * k + (Finset.univ.filter fun c => s c = true).card +
      (Finset.univ.filter fun c => D.sign o c = 1).card -
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card = j) :
    LinearMap.single R (CircleExterior R D) s x ∈ chainPiece R D o i j := by
  intro t _
  by_cases h : t = s
  · subst h
    rw [LinearMap.single_apply, Pi.single_eq_same]
    exact Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem ⟨hi, hj⟩ hx)
  · rw [LinearMap.single_apply, Pi.single_eq_of_ne h]
    exact Submodule.zero_mem _

/-- The map of an edge has bidegree `(1, 0)`. -/
theorem edgeHom_mem_chainPiece (o : D.Orientation) (a : Arrows D) (e : OddKhovanov.Edge D)
    {i j : ℤ} {f : (∀ s, CircleExterior R D s)} (hf : f ∈ chainPiece R D o i j) :
    edgeHom R a e f ∈ chainPiece R D o (i + 1) j := by
  have hf' := hf e.source (Set.mem_univ _)
  obtain ⟨⟨s, c⟩, hs⟩ := e
  change f s ∈ _ at hf'
  change LinearMap.single R (CircleExterior R D) (Function.update s c true)
    (edgeMap R a ⟨(s, c), hs⟩ (f s)) ∈ _
  have hcard : (Finset.univ.filter fun c' => Function.update s c true c' = true).card =
      (Finset.univ.filter fun c' => s c' = true).card + 1 := by
    have e1 : (Finset.univ.filter fun c' => Function.update s c true c' = true) =
        insert c (Finset.univ.filter fun c' => s c' = true) := by
      ext c'
      by_cases h : c' = c <;> simp [Function.update_apply, h]
    rw [e1, Finset.card_insert_of_notMem (by simpa using hs)]
  suffices h : (⨆ (k : ℕ) (_ : ((Finset.univ.filter fun c' => s c' = true).card : ℤ) -
      (Finset.univ.filter fun c' => D.sign o c' = -1).card = i ∧
      (Fintype.card (D.Circle s) : ℤ) - 2 * k + (Finset.univ.filter fun c' => s c' = true).card +
        (Finset.univ.filter fun c' => D.sign o c' = 1).card -
          2 * (Finset.univ.filter fun c' => D.sign o c' = -1).card = j),
      ⋀[R]^k (D.Circle s →₀ R)).map (LinearMap.single R (CircleExterior R D)
        (Function.update s c true) ∘ₗ edgeMap R a ⟨(s, c), hs⟩) ≤ chainPiece R D o (i + 1) j from
    h ⟨f s, hf', rfl⟩
  rw [Submodule.map_iSup]
  refine iSup_le fun k => ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun hk => ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hi, hj⟩ := hk
  rw [LinearMap.comp_apply]
  rcases KhovanovB.PlanarCube.card_circle_update D.isPlanar s c hs with ⟨hne, hm⟩ | ⟨heq, hsp⟩
  · rw [edgeMap, if_neg (show ¬ Edge.IsSplit ⟨(s, c), hs⟩ from hne)]
    exact single_mem_chainPiece o (transferHom_mem_exteriorPower _ _ hx)
      (by unfold PD.Crossing at *; omega) (by unfold PD.Crossing at *; omega)
  · rw [edgeMap, if_pos (show Edge.IsSplit ⟨(s, c), hs⟩ from heq), LinearMap.comp_apply,
      LinearMap.mulLeft_apply, splitDifference, sub_mul]
    refine single_mem_chainPiece o (k := k + 1) (Submodule.sub_mem _ ?_ ?_)
      (by unfold PD.Crossing at *; omega) (by unfold PD.Crossing at *; push_cast; omega)
    all_goals exact circleGen_mul_mem _ _ (transferHom_mem_exteriorPower _ _ hx)

/-- **The odd differential has bidegree `(1, 0)`.** -/
theorem map_differential_chainPiece_le (o : D.Orientation) (a : Arrows D)
    (ε : OddKhovanov.Edge D → ℤˣ) (i j : ℤ) :
    (chainPiece R D o i j).map (differential R a ε) ≤ chainPiece R D o (i + 1) j := by
  rintro _ ⟨f, hf, rfl⟩
  simp only [differential, LinearMap.sum_apply, LinearMap.smul_apply]
  exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (edgeHom_mem_chainPiece o a e hf)

end KhovanovOdd
