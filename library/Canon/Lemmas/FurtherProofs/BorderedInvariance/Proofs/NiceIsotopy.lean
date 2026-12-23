/-
Nice bordered diagrams by isotopies of the β-circles.
-/
import Canon.Lemmas.FloerTheory.BorderedMoves.CarriedIsotopy
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.PushIsotopy
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Existence

/-!
# Nice diagrams by isotopies

The fingers that make a bordered diagram nice are isotopies of the capped surface with compact
support outside the disc of radius `1/2` at the puncture.  So they are isotopies of the surface of
the diagram, and an isotopy of the β-circles leads from every diagram to a nice one.

## Main definitions

* `FurtherProofs.BorderedNice.IsFreeSystem.surfaceMatch`: the surface of a stage.

## Main results

* `FurtherProofs.BorderedNice.exists_ambientIsotopy_of_isIsotopicToIdIn`: isotopies on the side
  of the diagram.
* `FurtherProofs.BorderedNice.exists_ambientIsotopy`: the isotopy of a stage.
* `FurtherProofs.BorderedNice.exists_isBetaIsotopy_isNiceBordered`: nice diagrams by isotopies.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function HeegaardFloer Manifold3 BoundaryCoordinates
open BorderedFloer BorderedFloer.Gluing FloerTheory.BorderedMoves FloerTheory.BorderedUniqueness.Nice
open FloerAnalysis.Isotopy (AmbientIsotopy)

noncomputable section

namespace FurtherProofs.BorderedNice

attribute [local implicit_reducible] cappedFrame

universe u

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {γ : Fin C.genus → Circle → Capped C H}

/-- The disc of radius `1/2` at the puncture is a neighbourhood of it. -/
theorem halfDisc_mem_nhds (H : AnalyticBorderedDiagram Z) :
    H.endChart.symm '' closedBall 0 (1 / 2) ∈ 𝓝 H.puncture := by
  obtain ⟨hp, hp0, htgt, -, -⟩ := H.endChart_spec
  have h := H.endChart.symm.image_mem_nhds (x := 0) (by simp [htgt])
    (closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
  rwa [show H.endChart.symm 0 = H.puncture by rw [← hp0, H.endChart.left_inv hp]] at h

/-- **An isotopy on the side of the diagram** is one of the surface of the diagram that fixes the
disc of radius `1/2`. -/
theorem exists_ambientIsotopy_of_isIsotopicToIdIn {φ : Capped C H → Capped C H}
    (hφ : Canon.IsIsotopicToIdIn (𝓡 2) (outer C H) φ) :
    ∃ A : AmbientIsotopy 𝓘(ℝ, ℂ) (H.endChart.symm '' closedBall 0 (1 / 2)),
      ∀ z ∈ outer C H, φ z ∈ outer C H ∧ A.map 1 ((right C H).symm z) = (right C H).symm (φ z) := by
  obtain ⟨Φ, hΦ, hΦ', hΦ0, rfl, K, hK, hKo, hout⟩ := hφ
  let Ψ : AmbientIsotopy 𝓘(ℝ, ℂ) Kᶜ :=
    { map := fun x => (cappedFrame C H).toComplexDiffeomorph (Φ x)
      contMDiff_map := (cappedFrame C H).contMDiff_dom_complex hΦ
      contMDiff_symm := (cappedFrame C H).contMDiff_dom_complex hΦ'
      map_zero := hΦ0
      map_eq_self := fun x z hz => hout x z hz }
  have hsrc : outer C H ⊆ (right C H).symm.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact (right C H).map_source (outside_subset_source C H hy)
  obtain ⟨B, hB⟩ := FloerTheory.BorderedUniqueness.Glue.exists_ambientIsotopy_image
    (right C H).symm
    (StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn (right C H).open_target
      (ConformalSewing.contMDiffOn_toRight.mdifferentiableOn (by simp)))
    (StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn (right C H).open_source
      (ConformalSewing.contMDiffOn_toRight_symm.mdifferentiableOn (by simp)))
    hK (hKo.trans hsrc) Ψ
  refine ⟨B.restrict ?_, fun z hz => ⟨IsFreeSystem.apply_mem Φ hKo hout 1 hz, (hB 1 z (hsrc hz)).2⟩⟩
  rintro x hx ⟨z, hz, rfl⟩
  obtain ⟨y, hy, rfl⟩ := hKo hz
  exact hy ((right C H).left_inv (outside_subset_source C H hy) ▸ hx)

/-- **A finger is an isotopy of the surface of the diagram** that fixes the disc of radius `1/2`. -/
theorem IsFinger.exists_ambientIsotopy {b b' : Fin H.genus → Circle → Capped C H}
    (hf : IsFinger b b') (hm : ∀ j t, b j t ∈ outer C H) :
    (∀ j t, b' j t ∈ outer C H) ∧
      ∃ A : AmbientIsotopy 𝓘(ℝ, ℂ) (H.endChart.symm '' closedBall 0 (1 / 2)),
        ∀ j t, A.map 1 (pulled b j t) = pulled b' j t := by
  obtain ⟨c, Φ, K, -, -, hco, -, hK, hKc, hΦ, hΦ0, hout, hΦb⟩ := hf
  obtain rfl : b' = fun j => Φ 1 ∘ b j := funext hΦb
  obtain ⟨A, hA⟩ := exists_ambientIsotopy_of_isIsotopicToIdIn
    ⟨Φ, hΦ, Canon.contMDiff_symm_family Φ hΦ, hΦ0, rfl, K, hK, hKc.trans hco, hout⟩
  exact ⟨fun j t => (hA _ (hm j t)).1, A, fun j t => (hA _ (hm j t)).2⟩

/-- **The isotopy of a stage**: an isotopy of the surface that fixes the disc of radius `1/2`
carries the β-circles to the circles of a stage reached from them. -/
theorem exists_ambientIsotopy {b : Fin H.genus → Circle → Capped C H}
    (hb : IsFreeSystem γ (betaFamily C H) b) :
    ∃ A : AmbientIsotopy 𝓘(ℝ, ℂ) (H.endChart.symm '' closedBall 0 (1 / 2)),
      ∀ j t, A.map 1 (H.beta j t) = pulled b j t := by
  suffices (∀ j t, b j t ∈ outer C H) ∧
      ∃ A : AmbientIsotopy 𝓘(ℝ, ℂ) (H.endChart.symm '' closedBall 0 (1 / 2)),
        ∀ j t, A.map 1 (H.beta j t) = pulled b j t from this.2
  refine hb.reached.rec ?_ fun _ hf ih => ?_
  · refine ⟨fun j t => mem_image_of_mem _ (beta_mem_compl j t), .refl, fun j t => ?_⟩
    exact ((right C H).left_inv (outside_subset_source C H (beta_mem_compl j t))).symm
  · obtain ⟨hm, A, hA⟩ := ih
    obtain ⟨hm', B, hB⟩ := hf.exists_ambientIsotopy hm
    obtain ⟨D, hD⟩ := A.exists_trans Subset.rfl B
    exact ⟨hm', D, fun j t => by rw [(hD _).1, hA, hB]⟩

/-- The identity matches a diagram with the diagram of a stage. -/
def IsFreeSystem.surfaceMatch {b₀ b : Fin H.genus → Circle → Capped C H}
    (hb : IsFreeSystem γ b₀ b) : SurfaceMatch H hb.bordered where
  map := Diffeomorph.refl 𝓘(ℝ, ℂ) H.Surface ∞
  positive := (SurfaceMatch.refl H).positive
  map_puncture := rfl
  map_end q := eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) fun u hu =>
    have h2 : (1 / 2 : ℝ) ≠ 0 := by norm_num
    ⟨u / (1 / 2), ⟨div_pos hu.1 (by norm_num), (div_lt_one (by norm_num)).2 hu.2⟩, by
      show H.endChart.symm _ = (H.shrunkChart h2).symm _
      rw [AnalyticBorderedDiagram.shrunkChart_symm_apply, ← mul_assoc, ← Complex.ofReal_mul,
        mul_div_cancel₀ u h2]
      rfl⟩

/-- An isotopy of the surface that fixes the disc of radius `1/2` and carries the β-circles to the
circles of a stage is one from the diagram to that of the stage. -/
theorem isBetaIsotopy_bordered_of {b₀ b : Fin H.genus → Circle → Capped C H}
    (hb : IsFreeSystem γ b₀ b)
    (A : AmbientIsotopy 𝓘(ℝ, ℂ) (H.endChart.symm '' closedBall 0 (1 / 2)))
    (hA : ∀ j, A.map 1 '' range (H.beta j) = range (pulled b j)) : IsBetaIsotopy H hb.bordered :=
  ⟨hb.surfaceMatch, ⟨Equiv.refl _, fun _ => image_id _⟩, fun _ => image_id _, _,
    halfDisc_mem_nhds H, A, Equiv.refl _,
    fun j => (congrArg (A.map 1 '' ·) (image_id _)).trans (hA j)⟩

/-- **The β-circles of a diagram and of a stage reached from them are isotopic.** -/
theorem isBetaIsotopy_bordered {b : Fin H.genus → Circle → Capped C H}
    (hb : IsFreeSystem γ (betaFamily C H) b) : IsBetaIsotopy H hb.bordered := by
  obtain ⟨A, hA⟩ := exists_ambientIsotopy hb
  exact isBetaIsotopy_bordered_of hb A fun j => (range_comp _ _).symm.trans
    (congrArg range (funext fun t => hA j t))

/-- **Nice diagrams by isotopies.**  If the boundary is not a sphere, an isotopy of the β-circles
leads from a nice admissible diagram to the given one.  Any diagram of the reversed pointed
matched circle serves as the cap. -/
theorem exists_isBetaIsotopy_isNiceBordered (hk : 0 < k) (C : AnalyticBorderedDiagram Z.reverse)
    (H : AnalyticBorderedDiagram Z) :
    ∃ H' : AnalyticBorderedDiagram Z, IsBetaIsotopy H' H ∧ H'.IsProvinciallyAdmissible ∧
      IsNiceBordered H' := by
  obtain ⟨γ, b, hb, ha, hn⟩ := exists_isFreeSystem C H hk
  exact ⟨hb.bordered, (isBetaIsotopy_bordered hb).symm,
    fun n hn' _ => ha n hn', hn⟩

/-- **Nice diagrams of a bordered manifold by isotopies.** -/
theorem exists_isBetaIsotopy_isNiceBordered_of_represents (hk : 0 < k) {M : Type u}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {o : Manifold.Orientation (𝓡∂ 3) M} {ψ : Z.Surface → M}
    (hH : H.Represents o ψ) :
    ∃ H' : AnalyticBorderedDiagram Z, IsBetaIsotopy H' H ∧ H'.IsProvinciallyAdmissible ∧
      IsNiceBordered H' := by
  obtain ⟨C⟩ := nonempty_reverse hH.1
  exact exists_isBetaIsotopy_isNiceBordered hk C H

end FurtherProofs.BorderedNice

end
