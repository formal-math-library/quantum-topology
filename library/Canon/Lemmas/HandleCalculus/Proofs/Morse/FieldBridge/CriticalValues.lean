/-
Small offsets which are regular values of countably many maps of the plane.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.GeneralPosition.Coordinates
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Offsets for a sweep

By Sard's theorem in the plane the critical values of a map are null, and so are its values on a
line.  So there are arbitrarily small offsets which are regular values of countably many maps of
the parameter and the angle and are not taken at countably many given parameters.

## Main definitions

* `HandleCalculus.Cerf.Offset`: the last two coordinates of four-space.

## Main results

* `HandleCalculus.Cerf.exists_regular_offset`: the offset.
-/

noncomputable section

open Set Metric Function Module MeasureTheory

namespace HandleCalculus.Cerf

open GeneralPosition

/-- The last two coordinates of four-space, in which the offsets of pushes lie. -/
abbrev Offset : Type := EuclideanSpace ℝ {l : Fin 4 // 2 ≤ (l : ℕ)}

/-- The offsets form a plane. -/
theorem finrank_offset : finrank ℝ Offset = 2 :=
  finrank_coord_ge 4 2

/-- The image of a set on which the derivative is nowhere bijective is null. -/
theorem volume_image_eq_zero {F : ℝ × ℝ → Offset} {F' : ℝ × ℝ → ℝ × ℝ →L[ℝ] Offset}
    {S : Set (ℝ × ℝ)} (hd : ∀ q ∈ S, HasFDerivWithinAt F (F' q) S q)
    (hdeg : ∀ q ∈ S, ¬Bijective (F' q)) : volume (F '' S) = 0 := by
  set L : Offset ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.ofFinrankEq
    (by rw [finrank_offset, finrank_prod, finrank_self])
  have hdet : ∀ x ∈ L ⁻¹' S, ((F' (L x)).comp (L : Offset →L[ℝ] ℝ × ℝ)).det = 0 := by
    intro x hx
    by_contra hne
    have hb : Bijective ((F' (L x)).comp (L : Offset →L[ℝ] ℝ × ℝ)) :=
      (LinearMap.equivOfDetNeZero _ hne).bijective
    rw [ContinuousLinearMap.coe_comp] at hb
    exact hdeg _ hx ((Bijective.of_comp_iff _ L.bijective).1 hb)
  have h0 := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f := F ∘ L) (s := L ⁻¹' S)
    (fun x hx => (hd (L x) hx).comp x L.hasFDerivWithinAt (mapsTo_preimage _ _)) hdet
  rwa [image_comp, image_preimage_eq _ L.surjective] at h0

/-- The critical values are null. -/
theorem volume_criticalValues (F : ℝ × ℝ → Offset) :
    volume (F '' {q | DifferentiableAt ℝ F q ∧ ¬Bijective (fderiv ℝ F q)}) = 0 :=
  volume_image_eq_zero (F' := fderiv ℝ F) (fun _ hq => hq.1.hasFDerivAt.hasFDerivWithinAt)
    fun _ hq => hq.2

/-- The values on a line are null. -/
theorem volume_lineValues (F : ℝ × ℝ → Offset) (u : ℝ) :
    volume (F '' {q | DifferentiableAt ℝ F q ∧ q.1 = u}) = 0 := by
  set π : ℝ × ℝ →L[ℝ] ℝ × ℝ := (0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  refine volume_image_eq_zero (F' := fun q => (fderiv ℝ F q).comp π) (fun q hq => ?_)
    fun q _ hb => ?_
  · have hπ : HasFDerivAt (fun p : ℝ × ℝ => (u, p.2)) π q :=
      (hasFDerivAt_const u q).prodMk hasFDerivAt_snd
    have hq' : (u, q.2) = q := Prod.ext hq.2.symm rfl
    have hF : HasFDerivAt F (fderiv ℝ F q) ((u, q.2) : ℝ × ℝ) := by
      rw [hq']
      exact hq.1.hasFDerivAt
    refine (hF.comp q hπ).hasFDerivWithinAt.congr (fun p hp => ?_) ?_
    · exact congrArg F (Prod.ext hp.2 rfl)
    · exact congrArg F hq'.symm
  · exact one_ne_zero (congrArg Prod.fst (hb.injective
      (show ((fderiv ℝ F q).comp π) ((1 : ℝ), (0 : ℝ)) = ((fderiv ℝ F q).comp π) 0 by simp [π])))

/-- There are small offsets which countably many maps take only regularly, and not at countably
many given parameters. -/
theorem exists_regular_offset {ι : Type*} [Countable ι] (F : ι → ℝ × ℝ → Offset) {U : Set ℝ}
    (hU : U.Countable) {η : ℝ} (hη : 0 < η) :
    ∃ β : Offset, ‖β‖ < η ∧ ∀ i q, DifferentiableAt ℝ (F i) q → F i q = β →
      Bijective (fderiv ℝ (F i) q) ∧ q.1 ∉ U := by
  set N : Set Offset := ⋃ i,
    F i '' {q | DifferentiableAt ℝ (F i) q ∧ ¬Bijective (fderiv ℝ (F i) q)} ∪
    ⋃ u ∈ U, F i '' {q | DifferentiableAt ℝ (F i) q ∧ q.1 = u}
  have hN : volume N = 0 := measure_iUnion_null fun i => measure_union_null
    (volume_criticalValues _) ((measure_biUnion_null_iff hU).2 fun u _ => volume_lineValues _ u)
  obtain ⟨β, hβ, hβN⟩ := Set.not_subset.1 fun hsub : ball (0 : Offset) η ⊆ N =>
    (measure_ball_pos volume (0 : Offset) hη).ne' (measure_mono_null hsub hN)
  refine ⟨β, mem_ball_zero_iff.1 hβ, fun i q hd hq => ⟨by_contra fun hb => ?_, fun hu => ?_⟩⟩
  · exact hβN (mem_iUnion.2 ⟨i, Or.inl ⟨q, ⟨hd, hb⟩, hq⟩⟩)
  · exact hβN (mem_iUnion.2 ⟨i, Or.inr (mem_biUnion hu ⟨q, ⟨hd, rfl⟩, hq⟩)⟩)

end HandleCalculus.Cerf

end
