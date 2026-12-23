/-
All solutions near the connection zero on the product of pants and a double torus have one sign.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.WeightedBijective
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.WeightedBound
import Canon.Lemmas.FurtherProofs.PropertyP.SlowNeck.OneSign

/-!
# One sign

On the product of the plane without two points and a double torus let the perturbation be close to a
small slice term on the ends.  Then all solutions near the connection zero are regular, and the
relative signs of their linearised equations are `1`.

## Main result

* `FurtherProofs.PropertyP.IsFramedDoubleTorus.exists_hasOneSign`: the signs.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] [T2Space R]
  [CompactSpace R] [Nonempty R] {α : Fin 2 → C(R, Circle)} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r} {up low : ℂ → R}

variable (α) in
/-- The complex structure of the half is one of the whole manifold. -/
theorem isComplexField_pantsHalf (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) :
    IsComplexField (pantsHalf α hn).toPiece.isLocalFrameOn (Fin 2 → ℤˣ)
      (pantsHalf α hn).complexField where
  contMDiff := (pantsHalf α hn).contMDiff_complexField
  mul_self := (pantsHalf α hn).complexField_mul_self
  smul := (pantsHalf α hn).complexField_smul
  exists_bound := (pantsHalf α hn).exists_bound
  hasCompactSupport := by
    rw [funext (leftCommutator_pantsHalf α hn)]
    exact .zero

variable [MeasurableSpace (pantsRoots α).Cover] [BorelSpace (pantsRoots α).Cover]
  [MeasurableSpace (endRoots α).Cover] [BorelSpace (endRoots α).Cover]
  {he : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞
    ((pantsRoots α).liftFrame (pantsProductFrame n u)) univ}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    ((endRoots α).liftFrame (endSlicesFrame n u)) univ}
  {ht' : IsTwist ((endRoots α).liftFrame (endSlicesFrame n u)) pairTwist}
  {Q : (endRoots α).Cover → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × (endRoots α).Cover) (pantsRoots α).Cover}

/-- **The solutions near the connection zero have one sign** for small slice terms. -/
theorem IsFramedDoubleTorus.exists_hasOneSign (h : IsFramedDoubleTorus up low α n u)
    (hj : IsProductEnd (Fin 2 → ℤˣ) ((endRoots α).liftFrame (endSlicesFrame n u))
      ((pantsRoots α).liftFrame (pantsProductFrame n u)) (fun x => pantsTime (pantsProj x).1) Q j) :
    ∃ θ : ℝ≥0, 0 < θ ∧ HasOneSign he hf ht' (fun x => pantsTime (pantsProj x).1) Q j θ := by
  have hn := h.isStableFrame
  have ht : IsTwist ((pantsRoots α).liftFrame (pantsProductFrame n u)) pairTwist :=
    RootData.isTwist _ _
  have hτ : IsExhaustion ((pantsRoots α).liftFrame (pantsProductFrame n u))
    fun x => pantsTime (pantsProj x).1 := isExhaustion_pantsTime hn
  obtain ⟨B, hB⟩ := hj.hasTranslations.exists_structureFunction_le he (hτ.isCompact_le 1)
  have hm : MemLp (deformationPotential he (0 : Fin 4 → (pantsRoots α).Cover → ℍ[ℝ])) ∞
      (frameVolume ((pantsRoots α).liftFrame (pantsProductFrame n u))) :=
    memLp_top_deformationPotential (fun i => continuous_const) hB (K := 0) fun i x => by simp
  obtain ⟨μ, hμ, hb⟩ := h.exists_forall_bijective (ht := ht) (hτ := hτ) (hτG := fun g x => rfl)
    (h0 := isConnection_zero _) (hm := hm)
  have hδ : 0 < min μ 1 := lt_min hμ one_pos
  have hb := hb _ ⟨hδ, min_le_left _ _⟩
  obtain ⟨C, hC⟩ := h.exists_forall_norm_le hδ.le (min_le_right _ _) hb
  obtain ⟨r, η, hη, key⟩ := hC 2
  have := h.isDoubleTorus.pathConnectedSpace_circleRoots h.isTorusLabel
  have : PreconnectedSpace (MulAction.orbitRel.Quotient (Fin 2 → ℤˣ) (pantsRoots α).Cover) :=
    Quotient.mk_surjective.denseRange.preconnectedSpace continuous_quotient_mk'
  exact hj.exists_hasOneSign ht hτ (fun g x => rfl) (fun hF hF' => hF.integral_eq_zero_pants hF')
    (isComplexField_pantsHalf α hn) (leftCommutator_pantsHalf α hn) hδ.le hb hη key

end FurtherProofs.PropertyP
