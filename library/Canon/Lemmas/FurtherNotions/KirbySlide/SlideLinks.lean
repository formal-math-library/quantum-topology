/-
Framed links before and after a handle slide in straight position.
-/
import Canon.Lemmas.FurtherNotions.KirbySlide.PlaneSlide
import Canon.Lemmas.FurtherNotions.KirbySlide.StraightSlide

/-!
# Every handle slide has a straight position

The framed links before and after a handle slide in the front boundary of 1-handles are isotopic to
the links before and after a slide in straight position.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.exists_straightSlide`: the isotopies.
-/

open Set Function Skein FurtherNotions.KirbyIsotopy FurtherNotions.KirbySlide
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {s t : ℕ}

/-- **Every handle slide is isotopic to one in straight position.** -/
theorem OneHandlebody.exists_straightSlide {V : OneHandlebody s t}
    {L L' : FramedLink (𝓡 3) V.region.Front} (h : IsLinkSlide L L') :
    ∃ (S : V.StraightSlide) (L₀ L₀' : FramedLink (𝓡 3) V.region.Front),
      L.IsotopicB L₀ ∧ L'.IsotopicB L₀' ∧
      (L₀ : Set V.region.Front) =
        bandSet (Fin.append S.bands fun i => uprightBand S.piece (slideCurves i)) ∧
      (L₀' : Set V.region.Front) =
        bandSet (Fin.append S.bands fun i => uprightBand S.piece (slidCurves i)) := by
  obtain ⟨p, -⟩ := id h
  let v := (Module.finBasis ℝ (ℂ × ℝ)).orientation
  obtain ⟨o, ho⟩ := V.region.exists_orientation_boxVector (p 0) v
  obtain ⟨P, C, hP, hPo, hw⟩ := exists_slide o finrank_euclideanSpace_fin v h
  obtain ⟨L₀, L₀', hL, hL', e, e'⟩ := hw (1 / 2) ⟨by norm_num, by norm_num⟩
  -- the piece in coordinates of the double thickness
  let A : (ℂ × ℝ) →L[ℝ] ℂ × ℝ :=
    (ContinuousLinearMap.id ℝ ℂ).prodMap ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  have hA : P ∘ A = fun y => P (y.1, y.2 / 2) :=
    funext fun y => congrArg P (Prod.ext rfl (div_eq_inv_mul y.2 2).symm)
  have hdet : 0 < A.det := by
    rw [ContinuousLinearMap.det, show (A : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) =
      (LinearMap.id : ℂ →ₗ[ℝ] ℂ).prodMap ((2 : ℝ)⁻¹ • LinearMap.id) from rfl, LinearMap.det_prodMap]
    simp
  have h0 : A 0 ∈ thick slideRegion := by
    rw [map_zero]
    exact mem_thick.2 ⟨closedBall_subset_slideRegion (by simp), by simp⟩
  obtain ⟨S, f, hf, hS, hC⟩ := exists_straightSlide_of_isPiece hP.double (hA ▸
    (hPo _ h0).comp (Manifold.Orientation.preservesAt_ofModel_of_det_pos v (by rwa [A.fderiv]))
      ((hP.contMDiffOn.contMDiffAt ((thick slideRegion).isOpen.mem_nhds h0)).mdifferentiableAt
        (by simp)) A.differentiableAt.mdifferentiableAt) ho
  obtain ⟨L₁, hL₁, h₁⟩ := hf.exists_image L₀
  obtain ⟨L₁', hL₁', h₁'⟩ := hf.exists_image L₀'
  have key : ∀ c : Fin 2 → ℝ → ℂ,
      f '' (C ∪ P '' ((range (c 0) ∪ range (c 1)) ×ˢ Icc (-(1 / 2)) (1 / 2))) =
        bandSet (Fin.append S.bands fun i => uprightBand S.piece (c i)) := fun c => by
    have hc : ⋃ i, range (c i) = range (c 0) ∪ range (c 1) := by
      ext z
      simp [Fin.exists_fin_two]
    rw [TangleStack.bandSet_append, bandSet_uprightBand, ← S.others_eq, hC, hS, image_comp,
      image_union, hc]
    congr 2
    ext x
    constructor
    · rintro ⟨⟨z, r⟩, ⟨hz, hr⟩, rfl⟩
      exact ⟨(z, 2 * r), ⟨hz, by linarith [hr.1], by linarith [hr.2]⟩, by simp⟩
    · rintro ⟨⟨z, r⟩, ⟨hz, hr⟩, rfl⟩
      exact ⟨(z, r / 2), ⟨hz, by linarith [hr.1], by linarith [hr.2]⟩, rfl⟩
  exact ⟨S, L₁, L₁', hL.trans _ _ _ h₁, hL'.trans _ _ _ h₁', by rw [hL₁, e, ← key]; rfl,
    by rw [hL₁', e', ← key]; rfl⟩

end FurtherNotions.RelativeHandlebody

end
