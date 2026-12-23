/-
The slice term on the ends of the product of the plane without two points and a double torus.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.LayerMap
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.NeckTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.NeckSheets
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CompactCover

/-!
# The slice term of the ends

The slices of the three ends of the product of the plane without two points and a double torus are
necks of genus two.  The two layers of loops on each of them give one term of the equation of
critical points on all slices.

## Main definitions

* `FurtherProofs.PropertyP.endInclusion α l`: the inclusion of the slices of the end `l`.
* `FurtherProofs.PropertyP.pantsTerm`: the slice term.

## Main results

* `FurtherProofs.PropertyP.pantsTerm_toFun_endInclusion`: on the slices of one end it is the term
  of the neck.
-/

open scoped ContDiff Manifold Topology Quaternion
open Set Function Real

noncomputable section

namespace FurtherProofs.PropertyP

variable {R : Type*} [TopologicalSpace R]

/-- The inclusion of one of the copies. -/
def EndSlices.copy (l : Fin 3) (y : CircleProduct R) : EndSlices R := (l, y)

theorem endRoots_copy (α : Fin 2 → C(R, Circle)) (l : Fin 3) (i : Fin 2) (y : CircleProduct R) :
    (endRoots α).toFun i (EndSlices.copy l y) =
      (fun _ _ => 1 : Fin 2 → CircleProduct R → ℂ) i y ^ 2 *
        (circleProductRoots α l).toFun i y := by
  rw [one_pow, one_mul]
  rfl

/-- The inclusion of the slices of the end `l`. -/
def endInclusion (α : Fin 2 → C(R, Circle)) (l : Fin 3) :
    (circleProductRoots α l).Cover → (endRoots α).Cover :=
  RootData.coverMap (endRoots_copy α l)

variable [ChartedSpace ℂ R]

theorem EndSlices.isLocalDiffeomorph_copy (l : Fin 3) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (EndSlices.copy (R := R) l) := fun y =>
  Manifold.isLocalDiffeomorphAt_copy (ι := Fin 3) (M := CircleProduct R) l y

variable [IsManifold 𝓘(ℝ, ℂ) ∞ R] {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r}

/-- The inclusion preserves the frame. -/
theorem EndSlices.mfderiv_copy (l i : Fin 3) (y : CircleProduct R) :
    mfderiv (𝓡 3) (𝓡 3) (EndSlices.copy l) y (circleProductFrame n u i y) =
      endSlicesFrame n u i (EndSlices.copy l y) := by
  have h1 := EndSlices.isLocalDiffeomorph_proj (R := R) (EndSlices.copy l y)
  refine (h1.mfderivToContinuousLinearEquiv (by simp)).injective ?_
  refine Eq.trans ?_ (mfderiv_mpullback EndSlices.isLocalDiffeomorph_proj _ _).symm
  refine (mfderiv_comp_apply y (h1.mdifferentiableAt (by simp))
    ((EndSlices.isLocalDiffeomorph_copy l y).mdifferentiableAt (by simp)) _).symm.trans ?_
  exact mfderiv_mpullback (CircleProduct.toProd R).isLocalDiffeomorph _ _

/-- **The slices of an end are an open part** of those of all ends. -/
theorem isFrameEmbedding_endInclusion (α : Fin 2 → C(R, Circle)) (l : Fin 3) :
    IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
      ((circleProductRoots α l).liftFrame (circleProductFrame n u))
      ((endRoots α).liftFrame (endSlicesFrame n u)) (endInclusion α l) where
  isLocalDiffeomorph := RootData.isLocalDiffeomorph_coverMap _ (EndSlices.isLocalDiffeomorph_copy l)
    fun _ => continuous_const
  injective := RootData.injective_coverMap _ (Prod.mk_right_injective l)
  map_smul := RootData.coverMap_smul _
  mfderiv_eq i y := by
    refine (RootData.isInvertible_mfderiv_proj (I := 𝓡 3) (endInclusion α l y)).injective ?_
    refine (RootData.mfderiv_proj_mfderiv_coverMap (endRoots_copy α l)
      (EndSlices.isLocalDiffeomorph_copy l).contMDiff (fun _ => continuous_const) y _).trans ?_
    rw [RootData.mfderiv_proj_liftFrame, EndSlices.mfderiv_copy, RootData.mfderiv_proj_liftFrame]
    rfl

variable [T2Space R] {α : Fin 2 → C(R, Circle)} {d d' : Fin 3 → Fin 3 → Fin 2 → ℤˣ}
  {p q : (l : Fin 3) → ℝ × ℂ → (circleProductRoots α l).Cover} {κ : Fin 2 → ℝ → ℝ → ℝ}
  (hN : ∀ l, IsFramedNeck (𝓡 3) ((circleProductRoots α l).liftFrame (circleProductFrame n u))
    pairTwist (d l) (d' l) (p l) (q l))
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    ((endRoots α).liftFrame (endSlicesFrame n u)) univ) (hκ : IsLoopProfile κ)

/-- The layer `k` of loops on the slices of the end `l`. -/
def pantsLayer (l : Fin 3) (k : Fin 2) : LoopLayer he pairTwist :=
  (((hN l).isLoopCoordinates k).comp (isFrameEmbedding_endInclusion α l)).loopLayer he
    (RootData.isTwist _ _) ((isLoopWeight (hN l).isSheet_up hκ k).comp
      (isFrameEmbedding_endInclusion (n := n) (u := u) α l))

variable {hN he hκ} {l : Fin 3}

omit [T2Space R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] in
/-- The slices of two ends are disjoint. -/
theorem endInclusion_notMem_range {m : Fin 3} (h : m ≠ l) (y : (circleProductRoots α l).Cover) :
    endInclusion α l y ∉ range (endInclusion α m) := by
  rintro ⟨x, hx⟩
  exact h (congrArg (fun z => ((endRoots α).proj z).index) hx)

theorem pantsLayer_weight_eq_zero {m : Fin 3} (h : m ≠ l) (k : Fin 2)
    (y : (circleProductRoots α l).Cover) :
    (pantsLayer hN he hκ m k).weight (endInclusion α l y) = 0 :=
  (isFrameEmbedding_endInclusion α m).weight_eq_zero ((hN m).isLoopCoordinates k) he
    (RootData.isTwist _ _) (isLoopWeight (hN m).isSheet_up hκ k) (endInclusion_notMem_range h y)

variable (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
  ((circleProductRoots α l).liftFrame (circleProductFrame n u)) univ)

theorem pantsLayer_term_endInclusion (k : Fin 2) (A : Fin 3 → (endRoots α).Cover → ℍ[ℝ]) (i : Fin 3)
    (y : (circleProductRoots α l).Cover) :
    (pantsLayer hN he hκ l k).term A i (endInclusion α l y) =
      ((hN l).layer hf hκ k).term (fun i y => A i (endInclusion α l y)) i y :=
  (isFrameEmbedding_endInclusion α l).term_apply ((hN l).isLoopCoordinates k) hf he (hN l).isTwist
    (RootData.isTwist _ _) (isLoopWeight (hN l).isSheet_up hκ k) A i y

theorem pantsLayer_termDeriv_endInclusion (k : Fin 2) (A a : Fin 3 → (endRoots α).Cover → ℍ[ℝ])
    (i : Fin 3) (y : (circleProductRoots α l).Cover) :
    (pantsLayer hN he hκ l k).termDeriv A a i (endInclusion α l y) =
      ((hN l).layer hf hκ k).termDeriv (fun i y => A i (endInclusion α l y))
        (fun i y => a i (endInclusion α l y)) i y :=
  (isFrameEmbedding_endInclusion α l).termDeriv_apply ((hN l).isLoopCoordinates k) hf he
    (hN l).isTwist (RootData.isTwist _ _) (isLoopWeight (hN l).isSheet_up hκ k) A a i y

variable [CompactSpace R] [MeasurableSpace (endRoots α).Cover] [BorelSpace (endRoots α).Cover]

variable (hN he hκ) in
/-- **The slice term of the ends**: the two layers of loops on each of them. -/
def pantsTerm : SliceTerm he pairTwist :=
  SliceTerm.sum Finset.univ fun z : Fin 3 × Fin 2 =>
    (pantsLayer hN he hκ z.1 z.2).sliceTerm (RootData.isTwist _ _)

variable [MeasurableSpace (circleProductRoots α l).Cover]
  [BorelSpace (circleProductRoots α l).Cover]

/-- **The slice term on the slices of one end** is the term of the neck. -/
theorem pantsTerm_toFun_endInclusion (A : Fin 3 → (endRoots α).Cover → ℍ[ℝ]) (i : Fin 3)
    (y : (circleProductRoots α l).Cover) :
    (pantsTerm hN he hκ).toFun A i (endInclusion α l y) =
      ((hN l).term hf hκ).toFun (fun i y => A i (endInclusion α l y)) i y := by
  rw [pantsTerm, SliceTerm.sum_toFun, Finset.sum_apply, Finset.sum_apply,
    Fintype.sum_prod_type, Finset.sum_eq_single l]
  · rw [Fin.sum_univ_two]
    exact congrArg₂ (· + ·) (pantsLayer_term_endInclusion hf 0 A i y)
      (pantsLayer_term_endInclusion hf 1 A i y)
  · refine fun m _ hm => Finset.sum_eq_zero fun k _ => ?_
    show (pantsLayer hN he hκ m k).term A i _ = 0
    rw [LoopLayer.term, pantsLayer_weight_eq_zero hm, zero_smul, ite_self]
  · simp

/-- The derivative of the slice term on the slices of one end. -/
theorem pantsTerm_deriv_endInclusion (A a : Fin 3 → (endRoots α).Cover → ℍ[ℝ]) (i : Fin 3)
    (y : (circleProductRoots α l).Cover) :
    (pantsTerm hN he hκ).deriv A a i (endInclusion α l y) =
      ((hN l).term hf hκ).deriv (fun i y => A i (endInclusion α l y))
        (fun i y => a i (endInclusion α l y)) i y := by
  rw [pantsTerm, SliceTerm.sum_deriv, Finset.sum_apply, Finset.sum_apply,
    Fintype.sum_prod_type, Finset.sum_eq_single l]
  · rw [Fin.sum_univ_two]
    exact congrArg₂ (· + ·) (pantsLayer_termDeriv_endInclusion hf 0 A a i y)
      (pantsLayer_termDeriv_endInclusion hf 1 A a i y)
  · refine fun m _ hm => Finset.sum_eq_zero fun k _ => ?_
    show (pantsLayer hN he hκ m k).termDeriv A a i _ = 0
    rw [LoopLayer.termDeriv, pantsLayer_weight_eq_zero hm, zero_smul, ite_self]
  · simp

end FurtherProofs.PropertyP
