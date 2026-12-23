/-
The B-move leads from a marking of a trinion to one marking only.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Rigid
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.TwoCharts
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.CyclicOrder

/-!
# The target of a B-move

A B-move turns two boundary circles of a trinion about each other, in any chart which draws the
graph of the marking after the half twist.  The result does not depend on the chart.

## Main results

* `FurtherTheorems.MaximalMarkings.equiv_of_halfTwist`: two half twists of one trinion.
* `FurtherTheorems.MaximalMarkings.IsBMove.equiv`: B-moves from one marking of a pair of pants.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M N N' : Marking X} {φ φ' : ℂ → S}

/-- **The half twist of a trinion of a marking** gives one marking, up to isotopy. -/
theorem equiv_of_halfTwist
    (hU : φ '' openHoledDisc 2 pantsHoles = φ' '' openHoledDisc 2 pantsHoles)
    (ho : Marking.AgreeOutside (φ '' openHoledDisc 2 pantsHoles) M N)
    (hM : IsDrawnBelow M 2 pantsHoles ∅ {s | -2 * Complex.I ∈ s} (φ ∘ halfTwist))
    (hN : IsDrawnBelow N 2 pantsHoles ∅ {s | -2 * Complex.I ∈ s} φ)
    (ho' : Marking.AgreeOutside (φ' '' openHoledDisc 2 pantsHoles) M N')
    (hM' : IsDrawnBelow M 2 pantsHoles ∅ {s | -2 * Complex.I ∈ s} (φ' ∘ halfTwist))
    (hN' : IsDrawnBelow N' 2 pantsHoles ∅ {s | -2 * Complex.I ∈ s} φ') : N ≈ N' := by
  rw [← hU] at ho'
  have hR := isRowDisc_pants
  have hvb := fun w hw => vertex_bounds (p := w) hR.mem hR.half_lt hw
  have hvD := vertices_subset_holedDisc hR.mem hR.half_lt
  set T := halfTwistHomeo
  have hTO : ∀ ψ : ℂ → S, ψ ∘ halfTwist '' openHoledDisc 2 pantsHoles =
      ψ '' openHoledDisc 2 pantsHoles := fun ψ => by rw [image_comp, halfTwist_image_open]
  have hTv : ∀ w ∈ vertices 2 pantsHoles, T w ∈ vertices 2 pantsHoles ∧
      T.symm w ∈ vertices 2 pantsHoles := fun w hw => by
    rw [PantsModel.vertices_eq] at hw ⊢
    simp only [mem_insert_iff, mem_singleton_iff, T.symm_apply_eq]
    rcases hw with rfl | rfl | rfl
    · exact ⟨.inl halfTwist_outerPoint, .inl halfTwist_outerPoint.symm⟩
    · exact ⟨.inr (.inr halfTwist_leftPoint), .inr (.inr halfTwist_rightPoint.symm)⟩
    · exact ⟨.inr (.inl halfTwist_rightPoint), .inr (.inl halfTwist_leftPoint.symm)⟩
  have h2 : (-(2 : ℝ) : ℂ) * Complex.I = -2 * Complex.I := by norm_num
  rw [← h2] at hM hM' hN hN'
  obtain ⟨A, hA, hAr⟩ := hM.exists_isRoot
  obtain ⟨A', hA', hAr'⟩ := hM'.exists_isRoot
  rw [hTO] at hA hA'
  obtain rfl : A = A' := singleton_injective (hA.symm.trans (hU ▸ hA'))
  have hv : ‖-Complex.I‖ < (2 : ℝ) := by simp
  have hv' : (-Complex.I).im < -1 / 2 := by norm_num
  have hL := hR.isLowerStar hv hv'
  have hLo : ∀ w ∈ vertices 2 pantsHoles, ∀ z ∈ segment ℝ (-Complex.I) w,
      z ∈ openHoledDisc 2 pantsHoles ∨ z = w := fun w hw z hz =>
    or_iff_not_imp_right.2 fun h => (hL.subset w hw ⟨hz, h⟩).1
  have hfin : (vertices 2 pantsHoles).Finite := (pantsHoles.finite_toSet.image _).insert _
  obtain ⟨g, τ, hg, hgo, hgφ, hτo, hτv, hτ⟩ := hM.isLowerChart.exists_isIsotopy hM'.isLowerChart
    (by rw [hTO, hTO, hU]) (M.distinguished_subset (hA.superset rfl).1) hAr hAr'
    (B := T ⁻¹' ⋃ w ∈ vertices 2 pantsHoles, segment ℝ (-Complex.I) w)
    (O := T ⁻¹' {z | z.im < 0})
    ((hfin.isClosed_biUnion fun w hw => (hL.isArc w hw).isClosed).preimage T.continuous)
    (by
      rintro z ⟨hz, hzo⟩
      obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 hz
      obtain h | rfl := hLo w hw _ hzw
      · exact (hzo (halfTwist_mem_iff.1 h)).elim
      · simpa using (hTv _ hw).2)
    ((isOpen_lt Complex.continuous_im continuous_const).preimage T.continuous)
    (fun w hw => show (T w).im < 0 by linarith [(hvb _ (hTv w hw).1).1])
  have hTm : ∀ z, T (T.symm z) ∈ openHoledDisc 2 pantsHoles ↔
      T.symm z ∈ openHoledDisc 2 pantsHoles := fun z => halfTwist_mem_iff
  simp only [T.apply_symm_apply] at hTm
  -- a leg of the star stays below, and its end stays where it is
  have key : ∀ w ∈ vertices 2 pantsHoles, ∀ z ∈ segment ℝ (-Complex.I) w,
      (T (τ (T.symm z)) ∈ openHoledDisc 2 pantsHoles ∨ z = w ∧ T (τ (T.symm z)) = w) ∧
        (T (τ (T.symm z))).im ≤ 0 := fun w hw z hz => by
    refine ⟨(hLo w hw z hz).imp (fun h => halfTwist_mem_iff.2 ((hτo _).2.2 ((hTm z).1 h)))
      fun h => ⟨h, by rw [h, hτv _ (hTv w hw).2, T.apply_symm_apply]⟩, ?_⟩
    obtain h | ⟨-, h⟩ := hτ (T.symm z) (mem_biUnion hw (by simpa using hz))
    · rw [h, T.apply_symm_apply]
      exact (hL.subset_lowerHalf hR hw hz).2
    · exact (show (T (τ (T.symm z))).im < 0 from h).le
  refine hN.equiv_of_image hN' hU ⟨ho.2.1, ho'.2.1, ho.2.2.1.symm.trans ho'.2.2.1,
    ho.2.2.2.1.symm.trans ho'.2.2.2.1, ho.2.2.2.2.1.symm.trans ho'.2.2.2.2.1,
    ho.2.2.2.2.2.symm.trans ho'.2.2.2.2.2⟩ hg (hTO φ ▸ hgo) hv hv' fun w hw =>
    ⟨(fun z => T (τ (T.symm z))) '' segment ℝ (-Complex.I) w, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨(key w hw z hz).1.elim (fun h => openHoledDisc_subset _ _ h) fun h =>
      mem_of_eq_of_mem h.2 (hvD hw), (key w hw z hz).2⟩
  · exact (convex_segment _ _).isPreconnected.image _
      (T.continuous.comp (τ.continuous.comp T.symm.continuous)).continuousOn
  · rw [← image_comp, ← image_comp]
    refine image_congr fun z hz => ?_
    have hz' : T.symm z ∈ holedDisc 2 pantsHoles := (hLo w hw z hz).elim
      (fun h => openHoledDisc_subset _ _ ((hTm z).1 h)) fun h => hvD (h ▸ (hTv w hw).2)
    have := hgφ _ hz'
    change (g : S ≃ₜ S) (φ (T (T.symm z))) = _ at this
    rw [T.apply_symm_apply] at this
    exact this.symm
  · refine ⟨fun ⟨z, hz, e⟩ => ?_, fun h => ⟨w, right_mem_segment ℝ _ _, ?_⟩⟩
    · obtain h | h := (key w hw z hz).1
      · exact ((hvb _ (mem_insert _ _)).2.2 (e ▸ h)).elim
      · exact h.2.symm.trans e
    · exact (congrArg T (hτv _ (hTv w hw).2)).trans ((T.apply_symm_apply w).trans h)

/-- **The B-move from a marking of a pair of pants** has one target only, up to isotopy. -/
theorem IsBMove.equiv (hS : IsOfType S 0 3 0) (hM : M.curves = ∅) (h : IsBMove M N)
    (h' : IsBMove M N') : N ≈ N' := by
  obtain ⟨φ, ho, hφ, hN⟩ := h
  obtain ⟨φ', ho', hφ', hN'⟩ := h'
  have hU : ∀ ψ : ℂ → S, IsDrawnBelow M 2 pantsHoles ∅ {s | -2 * Complex.I ∈ s} (ψ ∘ halfTwist) →
      ψ '' openHoledDisc 2 pantsHoles = I.interior S := fun ψ hψ => by
    have := hψ.isPieceChart.2.2.1
    rwa [hM, isCutComponent_empty_iff X hS, image_comp, halfTwist_image_open] at this
  exact equiv_of_halfTwist ((hU φ hφ).trans (hU φ' hφ').symm) ho hφ hN ho' hφ' hN'

end FurtherTheorems.MaximalMarkings
