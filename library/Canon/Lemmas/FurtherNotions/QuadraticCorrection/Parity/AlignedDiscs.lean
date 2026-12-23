/-
The values of a Chern cocycle on two discs with one rim and aligned frames.
-/
import Canon.Lemmas.EulerStructure.Vect.DiscDegree
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Parity.EndoLoop
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Parity.UprightFrame

/-!
# Two discs with aligned frames

Let two discs of an almost complex four-manifold have one rim, and frames that agree there in the
last vector and differ by a loop of endomorphisms in the others.  A Chern cocycle has on the two
discs values that differ by an even number exactly when this loop is null-homotopic.

## Main definitions

* `FurtherNotions.QuadraticCorrection.uprightPairs`: the pairs of vectors of upright frames.

## Main results

* `FurtherNotions.QuadraticCorrection.exists_uprightFrame`: upright frames over a disc.
* `FurtherNotions.QuadraticCorrection.discValue_eq_uprightPairs`: the value on a disc.
* `FurtherNotions.QuadraticCorrection.exists_discValue_sub_of_aligned`: the difference.
-/

open Module Set Function Metric AlgebraicTopology FloerAnalysis FloerAnalysis.LoopSurgery Gauge
  Manifold3.KKT FloerTheory.NegativeDefinite
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherNotions.QuadraticCorrection

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev V₃ : Type := ℝ × ℂ

/-- **Upright frames over a disc.** -/
theorem exists_uprightFrame {M : closedBall (0 : ℂ) 1 → TubeVector →L[ℝ] TubeVector}
    (hM : Continuous M) (hsq : ∀ z v, M z (M z v) = -v) (hpos : ∀ z, IsPositiveTubeMap (M z)) :
    ∃ B : C(closedBall (0 : ℂ) 1, posEndo), ∀ z, IsUprightFrame (M z) (B z) := by
  have hu : Continuous fun z => upright (M z) := ((hM.clm_apply continuous_const).fst).neg
  classical
  let v : ℂ → V₃ := fun ζ =>
    if h : ζ ∈ closedBall (0 : ℂ) 1 then tubeCoord (upright (M ⟨ζ, h⟩)) else 0
  have hv : ∀ z : closedBall (0 : ℂ) 1, v z = tubeCoord (upright (M z)) := fun z => dif_pos z.2
  obtain ⟨A, hA, hAv⟩ := EulerVect.exists_frame_of_ne_zero (v := v)
    (continuousOn_iff_continuous_domRestrict.2
      ((tubeCoord.continuous.comp hu).congr fun z => (hv z).symm)) fun ζ hζ => by
    rw [hv ⟨ζ, hζ⟩]
    exact tubeCoord.map_ne_zero_iff.2 (upright_ne_zero (hsq _))
  let y : closedBall (0 : ℂ) 1 → E3 := fun z => tubeCoord.symm (A z (0, 1))
  have hy : Continuous y := tubeCoord.symm.continuous.comp
    ((hA.comp_continuous continuous_subtype_val fun z => z.2).clm_apply continuous_const)
  let B : closedBall (0 : ℂ) 1 → V₃ →L[ℝ] V₃ := fun z =>
    coefficientFrames.symm ![upright (M z), y z, (M z (y z, 0)).1]
  have hB : Continuous B := by
    refine coefficientFrames.symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact hu
    · exact hy
    · exact (hM.clm_apply (hy.prodMk continuous_const)).fst
  have hBv : ∀ z i, B z ((![(1, 0), (0, 1), (0, Complex.I)] : Fin 3 → V₃) i) =
      tubeCoord (![upright (M z), y z, (M z (y z, 0)).1] i) := fun z i => by
    rw [← coefficientFrames.apply_symm_apply ![upright (M z), y z, (M z (y z, 0)).1],
      coefficientFrames_apply, ContinuousLinearEquiv.apply_symm_apply, tubeCoord_single]
  have hup : ∀ z, IsUprightFrame (M z) (B z) := fun z =>
    ⟨hBv z 0, by
      rw [show B z (0, 1) = tubeCoord (y z) from hBv z 1, ContinuousLinearEquiv.symm_apply_apply]
      exact hBv z 2⟩
  refine ⟨⟨fun z => ⟨B z, mem_posEndo.2 ((hup z).det_pos (hsq z) (hpos z) fun c hc => ?_)⟩,
    hB.subtype_mk _⟩, hup⟩
  rw [show B z (0, 1) = tubeCoord (y z) from hBv z 1, ContinuousLinearEquiv.symm_apply_apply] at hc
  have h3 : A z (0, 1) = A z (c, 0) := by
    have h4 : A z (c, 0) = c • A z (1, 0) := by
      rw [← map_smul]
      simp
    rw [h4, (hAv z z.2).2, hv, ← map_smul, ← hc, ContinuousLinearEquiv.apply_symm_apply]
  have h4 := congrArg Prod.snd ((hAv z z.2).1.1 h3)
  exact one_ne_zero h4

/-- A positive endomorphism is injective. -/
theorem injective_posEndo (B : posEndo) : Injective (B : V₃ →L[ℝ] V₃) :=
  (LinearMap.equivOfDetNeZero ((B : V₃ →L[ℝ] V₃) : V₃ →ₗ[ℝ] V₃)
    (mem_posEndo.1 B.2).ne').injective

/-- A loop of positive endomorphisms has an inverse. -/
theorem exists_mul_eq_one (B : C(Circle, posEndo)) : ∃ V : C(Circle, posEndo), B * V = 1 := by
  have hu : ∀ z, IsUnit (B z : V₃ →L[ℝ] V₃) := fun z => ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨injective_posEndo _, LinearMap.injective_iff_surjective
      (f := ((B z : V₃ →L[ℝ] V₃) : V₃ →ₗ[ℝ] V₃)).1 (injective_posEndo _)⟩
  have hc : Continuous fun z => Ring.inverse (B z : V₃ →L[ℝ] V₃) :=
    continuous_iff_continuousAt.2 fun z => ContinuousAt.comp (g := Ring.inverse)
      (f := fun z => (B z : V₃ →L[ℝ] V₃))
      (by simpa using NormedRing.inverse_continuousAt (hu z).unit)
      (continuous_subtype_val.comp B.continuous).continuousAt
  have hm : ∀ z, (B z : V₃ →L[ℝ] V₃) * Ring.inverse (B z : V₃ →L[ℝ] V₃) = 1 := fun z =>
    Ring.mul_inverse_cancel _ (hu z)
  refine ⟨⟨fun z => ⟨_, mem_posEndo.2 ?_⟩, hc.subtype_mk _⟩, ContinuousMap.ext fun z =>
    Subtype.ext (hm z)⟩
  have h1 : (1 : ℝ) = (B z : V₃ →L[ℝ] V₃).det * (Ring.inverse (B z : V₃ →L[ℝ] V₃)).det := by
    refine Eq.trans ?_ (LinearMap.det_comp _ _)
    exact (LinearMap.det_id.symm.trans (congrArg (fun f : V₃ →L[ℝ] V₃ => f.det) (hm z).symm))
  exact (pos_iff_pos_of_mul_pos (h1 ▸ one_pos)).1 (mem_posEndo.1 (B z).2)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {S : AlmostComplexPair oX}
  {ψ : singularCochain X ℚ 2} {ζ : singularCochain S.Pairs ℚ 1}

section Disc

variable {D : C(closedBall (0 : ℂ) 1, X)} {A : ∀ z, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (D z)}

/-- The pairs of the last vector of a frame and the vector of the plane of an upright frame. -/
def uprightPairs (S : AlmostComplexPair oX) (hA : IsTubeReading oX D A)
    (hD : ∀ z, D z ∉ S.punctures) (B : C(closedBall (0 : ℂ) 1, posEndo)) :
    C(closedBall (0 : ℂ) 1, S.Pairs) :=
  have hB : Continuous fun z => (B z : V₃ →L[ℝ] V₃) := continuous_subtype_val.comp B.continuous
  pairSection S (u := fun z => A z (0, 1))
    (w := fun z => A z (tubeCoord.symm ((B z : V₃ →L[ℝ] V₃) (0, 1)), 0))
    (hA.continuous.comp (f := fun z => (z, ((0, 1) : TubeVector))) (by fun_prop))
    (hA.continuous.comp (f := fun z =>
      (z, ((tubeCoord.symm ((B z : V₃ →L[ℝ] V₃) (0, 1)), (0 : ℝ)) : TubeVector)))
      (continuous_id.prodMk ((tubeCoord.symm.continuous.comp
        (hB.clm_apply continuous_const)).prodMk continuous_const))) hD

variable {hA : IsTubeReading oX D A} {hD : ∀ z, D z ∉ S.punctures}
  {B : C(closedBall (0 : ℂ) 1, posEndo)}

/-- These pairs are independent. -/
theorem uprightPairs_mem {z : closedBall (0 : ℂ) 1}
    (hB : IsUprightFrame (tubeRead (A z) (S.J (D z))) (B z)) :
    uprightPairs S hA hD B z ∈ S.independentPairs := by
  have hJ := (S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) _ (hD z)).1
  refine linearIndependent_quadruple
    (J := (S.J (D z) : TangentSpace (𝓡∂ 4) (D z) →ₗ[ℝ] TangentSpace (𝓡∂ 4) (D z))) hJ
    (fun h => ?_) fun a b h => ?_
  · have h0 : (((0 : E3), (1 : ℝ)) : TubeVector) = 0 :=
      (hA.bijective z).1 (h.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.snd h0 : (1 : ℝ) = 0)
  · have h1 : a • (((0 : E3), (1 : ℝ)) : TubeVector) + b • tubeRead (A z) (S.J (D z)) (0, 1) =
        (tubeCoord.symm ((B z : V₃ →L[ℝ] V₃) (0, 1)), 0) := (hA.bijective z).1 (by
      rw [map_add, map_smul, map_smul, hA.apply_tubeRead]
      exact h)
    have h2 := congrArg (fun v : TubeVector => tubeCoord v.1) h1
    simp only [Prod.fst_add, Prod.smul_fst, smul_zero, zero_add,
      ContinuousLinearEquiv.apply_symm_apply] at h2
    have h3 : (B z : V₃ →L[ℝ] V₃) (-b, 0) = (B z : V₃ →L[ℝ] V₃) (0, 1) := by
      rw [← h2, show ((-b, 0) : V₃) = -b • ((1, 0) : V₃) by simp, map_smul, hB.axis, upright]
      simp
    exact zero_ne_one (congrArg Prod.snd (injective_posEndo _ h3))

/-- **The value on a disc with an upright frame.** -/
theorem discValue_eq_uprightPairs (h : IsPairPrimitive S ψ ζ)
    (hB : ∀ z, IsUprightFrame (tubeRead (A z) (S.J (D z))) (B z)) :
    discValue ψ D = loopValue ζ ((uprightPairs S hA hD B).comp discRim) :=
  discValue_eq_loopValue h (s := uprightPairs S hA hD B) fun z => uprightPairs_mem (hB z)

end Disc

/-- **Two discs with aligned frames.** -/
theorem exists_discValue_sub_of_aligned (h : IsPairPrimitive S ψ ζ)
    {D D' : C(closedBall (0 : ℂ) 1, X)} {A : ∀ z, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (D z)}
    {A' : ∀ z, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (D' z)} (hA : IsTubeReading oX D A)
    (hA' : IsTubeReading oX D' A') (hD : ∀ z, D z ∉ S.punctures) (hD' : ∀ z, D' z ∉ S.punctures)
    (hrim : ∀ z, D' (discRim z) = D (discRim z)) {g : C(Circle, posEndo)}
    (hg : ∀ z v, (A' (discRim z) v : EuclideanSpace ℝ (Fin 4)) =
      A (discRim z) (tubeCoord.symm ((g z : V₃ →L[ℝ] V₃) (tubeCoord v.1)), v.2)) :
    ∃ k : ℤ, discValue ψ D - discValue ψ D' = k ∧ (g.Nullhomotopic ↔ Even k) := by
  obtain ⟨B, hB⟩ := exists_uprightFrame (continuous_tubeRead hA hD)
    (fun z => tubeRead_pair_sq hA (hD z)) fun z => isPositiveTubeMap_tubeRead hA (hD z)
  obtain ⟨B', hB'⟩ := exists_uprightFrame (continuous_tubeRead hA' hD')
    (fun z => tubeRead_pair_sq hA' (hD' z)) fun z => isPositiveTubeMap_tubeRead hA' (hD' z)
  let b : C(Circle, posEndo) := B.comp discRim
  let b' : C(Circle, posEndo) := B'.comp discRim
  obtain ⟨V, hV⟩ := exists_mul_eq_one b
  let U : C(Circle, posEndo) := V * (g * b')
  have hU : g * b' = b * U := by
    rw [← loop_mul_assoc, hV, loop_one_mul]
  have hUv : ∀ z v, (b z : V₃ →L[ℝ] V₃) ((U z : V₃ →L[ℝ] V₃) v) =
      (g z : V₃ →L[ℝ] V₃) ((b' z : V₃ →L[ℝ] V₃) v) := fun z v =>
    congrArg (fun f : C(Circle, posEndo) => (f z : V₃ →L[ℝ] V₃) v) hU.symm
  have hJ : ∀ z (v : EuclideanSpace ℝ (Fin 4)), (S.J (D (discRim z)) v : EuclideanSpace ℝ (Fin 4)) =
      S.J (D' (discRim z)) v := fun z v =>
    congrArg (fun p => (S.J p v : EuclideanSpace ℝ (Fin 4))) (hrim z).symm
  have key := fun z => (hB (discRim z)).comparison (hB' (discRim z)) (U := U z) (g := g z)
    (fun v => tubeRead_pair_sq hA (hD _) v) (injective_posEndo _) (fun v => (hA.bijective _).1 (by
      rw [hA.apply_tubeRead]
      refine Eq.trans ?_ (hg z (tubeRead (A' (discRim z)) (S.J (D' (discRim z))) v))
      exact (congrArg (S.J (D (discRim z))) (hg z v).symm).trans
        ((hJ z _).trans (hA'.apply_tubeRead _ _ _).symm))) (hUv z)
  choose h1 h2 α hα using key
  let β : C(Circle, ℂ) := ⟨fun z => ((U z : V₃ →L[ℝ] V₃) (0, 1)).2,
    ((continuous_subtype_val.comp U.continuous).clm_apply continuous_const).snd⟩
  have hβ : ∀ z, β z ≠ 0 := fun z e => by
    have h3 := mem_posEndo.1 (U z).2
    rw [det_eq_of_apply (h1 z) (h2 z), show ((U z : V₃ →L[ℝ] V₃) (0, 1)).2 = 0 from e] at h3
    simp at h3
  have hnull : ∀ E : C(closedBall (0 : ℂ) 1, posEndo), (E.comp discRim).Nullhomotopic := fun E =>
    ((id_nullhomotopic _).comp_right E).comp_left discRim
  refine ⟨Circle.degree (Circle.unitDirection β hβ), ?_,
    nullhomotopic_iff_even_degree (hnull B) (hnull B') hU hβ h1 h2⟩
  have h3 := h.turn ((uprightPairs S hA hD B).comp discRim)
    ((uprightPairs S hA' hD' B').comp discRim) (fun z => uprightPairs_mem (hA := hA) (hB _))
    (fun θ => ((1, 0), (α (Circle.exp θ), β (Circle.exp θ))))
    (fun θ => ?_) _ (by simpa [coordDet] using winds_unitDirection β hβ)
  · rw [discValue_eq_uprightPairs (hA := hA) (hD := hD) h hB,
      discValue_eq_uprightPairs (hA := hA') (hD := hD') h hB']
    linear_combination -h3
  · have hmk : ∀ {p q : X} (_ : p = q)
        {u w : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (_ : u = w),
        (⟨p, u⟩ : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
          ((TangentSpace (𝓡∂ 4) : X → Type) ×ᵇ (TangentSpace (𝓡∂ 4) : X → Type))) = ⟨q, w⟩ := by
      rintro p _ rfl u _ rfl
      rfl
    refine hmk (hrim _) (Prod.ext ((hg _ _).trans ?_) ((hg _ _).trans ?_))
    · have e : (tubeCoord.symm ((g (Circle.exp θ) : V₃ →L[ℝ] V₃) (tubeCoord (0 : E3))), (1 : ℝ)) =
          ((0, 1) : TubeVector) := by simp
      refine (congrArg (A (discRim (Circle.exp θ))) e).trans ?_
      have e1 : ∀ {x : X} (v w : TangentSpace (𝓡∂ 4) x), v = S.complexComb v w (1, 0) :=
        fun v w => by simp [combThrough]
      exact e1 _ _
    · have e := congrArg (A (discRim (Circle.exp θ))) (hα (Circle.exp θ))
      simp only [map_add, map_smul, hA.apply_tubeRead] at e
      refine Eq.trans ?_ e
      show A _ (tubeCoord.symm ((g _ : V₃ →L[ℝ] V₃) (tubeCoord (tubeCoord.symm _))), 0) = _
      rw [ContinuousLinearEquiv.apply_symm_apply]

end FurtherNotions.QuadraticCorrection

end
