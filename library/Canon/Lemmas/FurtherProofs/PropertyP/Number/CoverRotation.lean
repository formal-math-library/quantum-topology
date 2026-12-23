/-
The rotation of the circles on the slices of an end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CommonGap
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CylinderCover
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.EndMotion
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.LabelCover
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.PantsTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CompactCover

/-!
# The circles on the slices of an end

The slices of an end over a surface cover the product of the circle and the surface.  The rotations
of the circle lift to them and preserve their frame, and a full turn is an element of the group
which anticommutes with another one.  So connections of bounded energy on the cylinder over a slice
have a common gap.

## Main definition

* `FurtherProofs.PropertyP.coverRotation`: the rotations.

## Main results

* `FurtherProofs.PropertyP.isFrameCircle_coverRotation`
* `FurtherProofs.PropertyP.exists_hasGap_circleProduct`: the common gap.
-/

open scoped ContDiff Manifold Quaternion NNReal Topology
open Set Function Real Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {R : Type*} [TopologicalSpace R] (α : Fin 2 → C(R, Circle)) (l : Fin 3)

/-- The rotation of the circles on the slices. -/
def coverRotation (s : ℝ) : (circleProductRoots α l).Cover → (circleProductRoots α l).Cover :=
  RootData.coverMap (f := fun y => (Circle.exp (2 * π * s) * y.1, y.2))
    (r := fun i _ => Circle.exp (π * (endDegree l i * s))) fun i y =>
      endRoots_turn α s i (l, y)

/-- The slices in the coordinates of the line and the covering of the surface. -/
def lineCover : ℝ × (circleRoots α).Cover → (circleProductRoots α l).Cover :=
  sliceCover (r := fun _ _ => 1) (fun i x => by rw [one_pow, one_mul]; rfl) l

variable {α l}

theorem surjective_lineCover : Surjective (lineCover α l) := fun y => by
  obtain ⟨z, -, hz⟩ := exists_cylinderCover_eq (r := fun _ _ => 1) (a := circleRoots α)
    (fun i x => by rw [one_pow, one_mul]; rfl) l (0, y)
  exact ⟨(z.1.im, z.2), congrArg Prod.snd hz⟩

theorem coverRotation_lineCover (s t : ℝ) (p : (circleRoots α).Cover) :
    coverRotation α l s (lineCover α l (t, p)) = lineCover α l (t + s, p) := by
  refine RootData.Cover.ext (Prod.ext ?_ rfl) fun i => ?_
  · show Circle.exp (2 * π * s) * Circle.exp (2 * π * t) = Circle.exp (2 * π * (t + s))
    rw [← Circle.exp_add]
    congr 1
    ring
  · show (Circle.exp (π * (endDegree l i * s)) : ℂ) *
      (Circle.exp (endDegree l i * π * t) * 1 * (circleRoots α).root i p) =
        Circle.exp (endDegree l i * π * (t + s)) * 1 * (circleRoots α).root i p
    rw [← mul_assoc, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
    congr 5
    ring

/-- **The full turn** is an element of the group. -/
theorem coverRotation_one (y : (circleProductRoots α l).Cover) :
    coverRotation α l 1 y = (fun i => (-1) ^ endDegree l i : Fin 2 → ℤˣ) • y := by
  have h1 : endInclusion α l (coverRotation α l 1 y) = endTurn α 1 (endInclusion α l y) :=
    RootData.Cover.ext rfl fun _ => mul_left_comm (1 : ℂ) _ _
  exact RootData.injective_coverMap (endRoots_copy α l) (Prod.mk_right_injective l)
    (h1.trans ((endTurn_one _).trans (RootData.coverMap_smul _ _ _).symm))

variable [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R]

theorem isLocalDiffeomorph_lineCover :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (lineCover α l) :=
  isLocalDiffeomorph_sliceCover _ l fun _ => continuous_const

/-- **The rotation is smooth.** -/
theorem contMDiff_coverRotation : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
    fun z : ℝ × (circleProductRoots α l).Cover => coverRotation α l z.1 z.2 := by
  have h1 : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map id (lineCover α l)) :=
    (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph.prodMap isLocalDiffeomorph_lineCover
  refine (h1.contMDiff_comp_iff (surjective_id.prodMap surjective_lineCover)).1 ?_
  have h2 : (fun z : ℝ × (circleProductRoots α l).Cover => coverRotation α l z.1 z.2) ∘
      Prod.map id (lineCover α l) = fun z => lineCover α l (z.2.1 + z.1, z.2.2) :=
    funext fun z => coverRotation_lineCover _ _ _
  rw [h2]
  exact isLocalDiffeomorph_lineCover.contMDiff.comp (((contMDiff_fst.comp contMDiff_snd).add
    contMDiff_fst).prodMk (contMDiff_snd.comp contMDiff_snd))

variable {n : Fin 3 → R → ℝ} {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r}

/-- The fields of the frame in the coordinates of the line and the covering. -/
theorem mfderiv_lineCover (k : Fin 3) (z : ℝ × (circleRoots α).Cover) :
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (lineCover α l) z
        ((n k ((circleRoots α).proj z.2), (circleRoots α).liftFrame u k z.2) : ℝ × ℂ) =
      (circleProductRoots α l).liftFrame (circleProductFrame n u) k (lineCover α l z) :=
  mfderiv_sliceCover _ l (fun _ => continuous_const) k z

/-- **The circles on the slices.** -/
theorem isFrameCircle_coverRotation (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) :
    IsFrameCircle (I := 𝓡 3) ((circleProductRoots α l).liftFrame (circleProductFrame n u))
      (fun k y => n k ((circleProductRoots α l).proj y).2)
      (fun i => (-1) ^ endDegree l i : Fin 2 → ℤˣ) (coverRotation α l) where
  contMDiff := contMDiff_coverRotation
  continuous_velocity k := (hn.contMDiff_normal k).continuous.comp
    (continuous_snd.comp RootData.continuous_proj)
  zero x := by
    obtain ⟨⟨t, p⟩, rfl⟩ := surjective_lineCover x
    rw [coverRotation_lineCover, add_zero]
  one x := coverRotation_one x
  neg s x := by
    obtain ⟨⟨t, p⟩, rfl⟩ := surjective_lineCover x
    rw [coverRotation_lineCover, coverRotation_lineCover, add_neg_cancel_right]
  smul k s x := RootData.coverMap_smul _ k x
  mfderiv_time s x := by
    obtain ⟨⟨t, p⟩, rfl⟩ := surjective_lineCover x
    have h1 := (isLocalDiffeomorph_lineCover (α := α) (l := l) (t + s, p)).mdifferentiableAt
      (by simp)
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (fun s => (t + s, p)) s _ :=
      ((hasFDerivAt_id s).const_add t).hasMFDerivAt.prodMk (hasMFDerivAt_const p s)
    have h3 := ((h1.hasMFDerivAt.comp s h2).congr_of_eventuallyEq (.of_forall fun s =>
      coverRotation_lineCover s t p)).mfderiv
    have h4 : ((1, 0) : ℝ × ℂ) = ∑ k, n k ((circleRoots α).proj p) •
        ((n k ((circleRoots α).proj p), (circleRoots α).liftFrame u k p) : ℝ × ℂ) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        exact (hn.sum_mul_self _).symm
      · rw [Prod.snd_sum]
        exact ((hn.liftFrame (circleRoots α)).sum_smul p).symm
    let T : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (lineCover α l) (t + s, p)
    refine (congrArg (fun T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => T 1) h3).trans
      ((congrArg T h4).trans ((map_sum T _ _).trans (Finset.sum_congr rfl fun k _ =>
        (map_smul T _ _).trans ((congrArg (_ • ·) (mfderiv_lineCover k (t + s, p))).trans ?_))))
    exact congrArg (fun y => (n k ((circleProductRoots α l).proj y).2 •
      (circleProductRoots α l).liftFrame (circleProductFrame n u) k y : EuclideanSpace ℝ (Fin 3)))
        (coverRotation_lineCover s t p).symm
  mfderiv_frame i s x := by
    obtain ⟨⟨t, p⟩, rfl⟩ := surjective_lineCover x
    have h1 : ∀ z, MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (lineCover α l) z := fun z =>
      (isLocalDiffeomorph_lineCover z).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) (coverRotation α l s) (lineCover α l (t, p)) :=
      (contMDiff_coverRotation.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
        (by simp)
    have h3 : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
        (fun z : ℝ × (circleRoots α).Cover => (z.1 + s, z.2)) (t, p) (.id ℝ (ℝ × ℂ)) :=
      (((hasFDerivAt_id t).add_const s).hasMFDerivAt.comp (t, p) (hasMFDerivAt_fst (t, p))).prodMk
        (hasMFDerivAt_snd (t, p))
    have h4 := (((h1 (t + s, p)).hasMFDerivAt.comp (t, p) h3).congr_of_eventuallyEq
      (.of_forall fun z => coverRotation_lineCover s z.1 z.2)).mfderiv.symm.trans
        (mfderiv_comp (t, p) h2 (h1 _))
    refine (congrArg (mfderiv (𝓡 3) (𝓡 3) (coverRotation α l s) (lineCover α l (t, p)))
      (mfderiv_lineCover i (t, p)).symm).trans
        ((congrArg (fun T : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
          T (n i ((circleRoots α).proj p), (circleRoots α).liftFrame u i p)) h4).symm.trans
            ((mfderiv_lineCover i (t + s, p)).trans ?_))
    exact congrArg (fun y => ((circleProductRoots α l).liftFrame (circleProductFrame n u) i y :
      EuclideanSpace ℝ (Fin 3))) (coverRotation_lineCover s t p).symm

/-- The full turn anticommutes with an element of the group. -/
theorem exists_anticommute_endDegree (l : Fin 3) : ∃ k : Fin 2 → ℤˣ,
    pairTwist k * pairTwist (fun i => (-1) ^ endDegree l i) =
      -(pairTwist (fun i => (-1) ^ endDegree l i) * pairTwist k) := by
  fin_cases l
  · exact ⟨![1, -1], by simp [pairTwist, endDegree, unitJ_mul_unitI]⟩
  · exact ⟨![-1, 1], by simp [pairTwist, endDegree, unitJ_mul_unitI]⟩
  · exact ⟨![-1, 1], by simp [pairTwist, endDegree, mul_assoc, unitJ_mul_unitI]⟩

variable [T2Space R] [CompactSpace R] [ConnectedSpace (circleRoots α).Cover]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [MulAction (Fin 2 → ℤˣ) M] {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {T : (circleProductRoots α l).Cover → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × (circleProductRoots α l).Cover) M}

/-- **Connections of bounded energy on the cylinder over a slice have a common gap.** -/
theorem exists_hasGap_circleProduct (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    (h : IsProductPart (Fin 2 → ℤˣ) ((circleProductRoots α l).liftFrame (circleProductFrame n u)) e
      univ τ T j) (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e pairTwist) (b : ℝ) :
    ∃ C : ℝ≥0, ∀ A, IsConnection I pairTwist A →
      Integrable (energyDensity he A) (frameVolume e) →
        ∫ x, energyDensity he A x ∂frameVolume e ≤ b → HasGap (I := I) e pairTwist A C := by
  borelize (circleProductRoots α l).Cover
  have : ConnectedSpace (circleProductRoots α l).Cover := (surjective_lineCover (α := α)
    (l := l)).connectedSpace isLocalDiffeomorph_lineCover.contMDiff.continuous
  obtain ⟨k, hk⟩ := exists_anticommute_endDegree l
  exact h.exists_hasGap_of_circle he
    (RootData.isLocalFrameOn_liftFrame (isLocalFrameOn_circleProductFrame hn)) ht
      (RootData.isTwist _ _) (isFrameCircle_coverRotation hn) hk b

end FurtherProofs.PropertyP
