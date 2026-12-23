/-
The faces of the graphs that see two gauge fixings of the interval.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeDependence.Product
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexNeeded.Face

/-!
# The face where the two vertices meet

Where the two vertices meet, the propagator between them has two values, and each half of the
relative positions gives a product of these with the values at the right end.

## Main results

* `FurtherTheorems.BVBFVGluing.GaugeDependence.interiorClusterFace_graph`: **the form of the face.**

This file contains lemmas and auxiliary definitions only.
-/

open Filter MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing.GaugeDependence

open BVBFV IntervalModel IntervalPropagator IntervalBoundary QuantisationTheory.BVBFV
open Manifold.IntervalForms (dt dt_apply chartDirection)
open QuantisationTheory.BVBFV.TwoVertexNeeded (choice coord pairSign eventually_interiorPoints
  setIntegral_interiorDomain sideSign)

/-- The number of composite fields. -/
abbrev fieldCount (g : Bool) : ℕ := boundaryCount (data g) (marks g)

/-- The velocity of the point of collapse among the vectors of the outer configurations. -/
def centreVelocity {g : Bool} (w : Fin ((0 + 1) * (0 + 1) + fieldCount g * 0) →
    ConfigurationVector 0 (0 + 1) (fieldCount g)) : ℝ :=
  (w ⟨0, Nat.one_pos⟩).1 0 0

/-- The product of the values of the propagator where the two vertices meet at the parameter `p`;
`s` is one if the vertex with coefficient `dt` comes first, and else zero. -/
def collapseValue (g : Bool) (z : Fin 2 × Fin 2) (s p : ℝ) : ℝ :=
  (s - p ^ power g) ^ (3 - backward z) * (1 - s - p ^ power g) ^ backward z *
    (-p ^ power g) ^ backward z * (-p ^ power g) ^ (3 - backward z)

/-- The velocity of a point of the cluster. -/
theorem interiorClusterDeriv_apply {m : ℕ} {σ : Fin (0 + 2) ⊕ Fin 0 ≃ Fin 2}
    (hσ : ∀ i : Fin (0 + 2), σ (Sum.inl i) = i) {p : space.M} {ε t : ℝ}
    {u : ConfigurationVector 0 0 1}
    (h : ∀ v : Fin (0 + 2), (show (EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 0 1) →L[ℝ]
          EuclideanSpace ℝ (Fin (0 + 1)) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 0 1) (𝓡∂ (0 + 1))
          (fun z => interiorPoints p ε t z v) (0, u)) = interiorPointDeriv t v)
    (Z : ConfigurationVector 0 (0 + 1) m × ConfigurationVector 0 0 1) (v : Fin (0 + 2)) :
    (interiorClusterDeriv σ p ε t u Z).1 v = interiorPointDeriv t v (Z.1.1 0, Z.2) := by
  simp only [interiorClusterDeriv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply]
  rw [show σ.symm v = Sum.inl v from (Equiv.symm_apply_eq _).2 (hσ v).symm]
  exact DFunLike.congr_fun (h v) (Z.1.1 0, Z.2)

/-- One half of the relative positions. -/
theorem integral_side (σ : Fin (0 + 2) ⊕ Fin 0 ≃ Fin 2)
    (hσ : ∀ i : Fin (0 + 2), σ (Sum.inl i) = i) (g o : Bool) (z : Fin 2 × Fin 2)
    (x' : Fin (0 + 1) → space.M)
    (hint : (𝓡∂ (0 + 1)).IsInteriorPoint (x' 0)) (y : Fin (fieldCount g) → space.N)
    (w : Fin ((0 + 1) * (0 + 1) + fieldCount g * 0) →
      ConfigurationVector 0 (0 + 1) (fieldCount g))
    (e : Fin (0 * (0 + 1) + 1 * 0) →
      ConfigurationVector 0 (0 + 1) (fieldCount g) × ConfigurationVector 0 0 1)
    (ε : ℝ) (hε : ε ≠ 0) :
      (∫ u in interiorDomain (n := 0) (j := 0) ε, limUnder (𝓝[>] 0) fun t =>
        wedgeValue (valueList (data g) (graphPointFactors (graph g (choice o z)))
            (interiorClusterPoints σ x' ε t u) y)
          (interiorClusterDeriv (m := fieldCount g) σ (x' 0) ε t u ∘
            Fin.append (fun i => (w i, 0)) e)) =
        endFun 0 1 (y (0 : Fin 1)) ![] *
          collapseValue g z (if (if o then ε < 0 else 0 < ε) then 1 else 0) (coord (x' 0)) *
          (pairSign z * centreVelocity w) := by
  obtain ⟨hp0, hp1⟩ := pos_and_lt_one_of_isInteriorPoint hint
  set s : ℝ := if (if o then ε < 0 else 0 < ε) then 1 else 0 with hs
  rw [setIntegral_congr_fun (g := fun _ => endFun 0 1 (y (0 : Fin 1)) ![] *
    collapseValue g z s (coord (x' 0)) * (pairSign z * centreVelocity w)) ?_ fun u _ => ?_,
    setIntegral_interiorDomain ε hε]
  · exact (Set.toFinite _).measurableSet
  -- the propagators as functions of the scale
  let r : Fin 2 → ℝ := fun v => interiorRelative ε u (show Fin (0 + 2) from v) 0
  let F : ℝ → ℝ := fun t =>
    (s - (coord (x' 0) + t * r (constantVertex o)) ^ power g) ^ (3 - backward z) *
      (1 - s - (coord (x' 0) + t * r (lengthVertex o)) ^ power g) ^ backward z *
      (-(coord (x' 0) + t * r (constantVertex o)) ^ power g) ^ backward z *
      (-(coord (x' 0) + t * r (lengthVertex o)) ^ power g) ^ (3 - backward z)
  have hF : Tendsto F (𝓝[>] 0) (𝓝 (collapseValue g z s (coord (x' 0)))) := by
    have hc : Continuous F := by fun_prop
    exact (hc.tendsto' 0 _ (by simp [F, collapseValue])).mono_left nhdsWithin_le_nhds
  refine (Tendsto.congr' (EventuallyEq.symm ?_) ((hF.const_mul
    (endFun 0 1 (y (0 : Fin 1)) ![])).mul_const (pairSign z * centreVelocity w))).limUnder_eq
  filter_upwards [eventually_interiorPoints hint ε u, self_mem_nhdsWithin] with t ht htpos
  set x : Fin 2 → space.M := interiorClusterPoints σ x' ε t u with hxdef
  have hpoint : ∀ i : Fin (0 + 2), x i = interiorPoints (x' 0) ε t (0, u) i := fun i => by
    show Sum.elim _ _ (σ.symm i) = _
    rw [show σ.symm i = Sum.inl i from (Equiv.symm_apply_eq _).2 (hσ i).symm]
    rfl
  have hc : ∀ v : Fin 2, coord (x v) = coord (x' 0) + t * r v := fun v => by
    rw [hpoint v]
    exact (ht v).1
  have hlt : ∀ v : Fin 2, coord (x v) < 1 := fun v => by
    rw [hpoint v]
    exact (ht v).2.1
  have ht0 : (0 : ℝ) < t := htpos
  have h0 : r 0 = 0 := rfl
  have h1 : r 1 = ε := rfl
  have hstep : (if coord (x (lengthVertex o)) < coord (x (constantVertex o)) then (1 : ℝ) else 0) =
      s ∧ (if coord (x (constantVertex o)) < coord (x (lengthVertex o)) then (1 : ℝ) else 0) =
      1 - s := by
    rcases lt_or_gt_of_ne hε with h | h
    · have := mul_neg_of_pos_of_neg ht0 h
      cases o <;> simp [hs, hc, h0, h1, h, h.not_gt, this, this.not_gt]
    · have := mul_pos ht0 h
      cases o <;> simp [hs, hc, h0, h1, h, h.not_gt, this, this.not_gt]
  have hend : ∀ v, propagatorValue g (x v) rightEnd = -(coord (x' 0) + t * r v) ^ power g :=
    fun v => by
      rw [propagatorValue, if_neg (show ¬ coord rightEnd < coord (x v) from (hlt v).le.not_gt), hc,
        zero_sub]
  refine (wedgeValue_valueList g o z x y _).trans (congrArg₂ (· * ·) (congrArg (_ * ·) ?_)
    (congrArg (pairSign z * ·) ?_))
  · simp only [edgesValue, hend]
    rw [propagatorValue, propagatorValue, hstep.1, hstep.2, hc, hc]
  · refine (dt_apply _ _).trans ?_
    refine (congrArg (· * _) (show chartDirection (x (lengthVertex o)) = 1 from
      if_pos (hlt _))).trans ((one_mul _).trans ?_)
    show EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
      ((interiorClusterDeriv σ (x' 0) ε t u _).1 (lengthVertex o)) = centreVelocity w
    rw [interiorClusterDeriv_apply hσ fun v => (ht v).2.2]
    simp [interiorPointDeriv, centreVelocity, Fin.append, Fin.addCases]

/-- The difference of the two halves at the parameter `p`. -/
def sideDifference (g : Bool) (z : Fin 2 × Fin 2) (p : ℝ) : ℝ :=
  collapseValue g z 1 p - collapseValue g z 0 p

/-- **The form of the face.** -/
theorem interiorClusterFace_graph (σ : Fin (0 + 2) ⊕ Fin 0 ≃ Fin 2)
    (hσ : ∀ i : Fin (0 + 2), σ (Sum.inl i) = i) (g o : Bool) (z : Fin 2 × Fin 2)
    (x' : Fin (0 + 1) → space.M)
    (hint : (𝓡∂ (0 + 1)).IsInteriorPoint (x' 0)) (y : Fin (fieldCount g) → space.N)
    (w : Fin ((0 + 1) * (0 + 1) + fieldCount g * 0) →
      ConfigurationVector 0 (0 + 1) (fieldCount g)) :
    interiorClusterFace (m := fieldCount g) σ space.orientation
        (valueList (data g) (graphPointFactors (graph g (choice o z)))) x' y w =
      (-1 : ℝ) ^ (0 * fieldCount g + 1) *
        (((sortingSign (interiorClusterOrder (n := 0) (m := fieldCount g) σ) : ℤˣ) : ℤ) : ℝ) *
        (sideSign o * pairSign z * endFun 0 1 (y (0 : Fin 1)) ![] *
          (sideDifference g z (coord (x' 0)) * centreVelocity w)) := by
  have hframe : Manifold.frameSign (space.orientation.toFun (x' 0))
      (fun a => (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1 :
        EuclideanSpace ℝ (Fin (0 + 1)))) = 1 := chartSign_eq_one hint
  dsimp only [interiorClusterFace]
  erw [hframe]
  simp only [one_pow, mul_one]
  congr 1
  refine (congrArg₂ (fun a b : ℝ => a - b) (integral_side σ hσ g o z x' hint y w _ 1 one_ne_zero)
    (integral_side σ hσ g o z x' hint y w _ (-1) (by norm_num))).trans ?_
  cases o <;> simp [sideSign, sideDifference, show ¬(1 : ℝ) < 0 by norm_num] <;> ring

end FurtherTheorems.BVBFVGluing.GaugeDependence

end
