/-
Strip surfaces whose strip runs across the boundary of a square.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.TopologicalIsotopy
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Plumbing.Plates
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Plumbing.Slide
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Shell.Proofs.StripSurface

/-!
# Short strips

A strip which runs across the boundary of a square can be pulled back to a short one, if the knot
passes along its edges and turns off at its ends.  The cap is moved in the same way.

## Main results

* `FurtherProofs.HaydenSundberg.Plumbing.top_iff`: where the short strip is.
* `FurtherProofs.HaydenSundberg.Plumbing.exists_short_strip`.
-/

open Set Metric Function Topology

noncomputable section

namespace FurtherProofs.HaydenSundberg.Plumbing

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev B4 := closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {j : ℝ × ℝ × ℝ → S3} {K : Set S3} {μ ν : ℝ}

/-- A homeomorphism of the ball that fixes the sphere is an isotopy. -/
private theorem topologicallyIsotopicRelBoundary_of_carries {T T' : Set B4}
    (h : Carries (Homeomorph.refl S3) T T') :
    Knot.TopologicallyIsotopicRelBoundary (Subtype.val '' T) (Subtype.val '' T') := by
  obtain ⟨H, hH, hT⟩ := h
  refine FarFloer.HaydenSundberg.topologicallyIsotopicRelBoundary_iff_exists_homeomorph.2
    ⟨by rintro _ ⟨x, -, rfl⟩; exact x.2, by rintro _ ⟨x, -, rfl⟩; exact x.2, H, fun x hx =>
      hH ⟨x, mem_sphere_zero_iff_norm.2 hx⟩, ?_⟩
  rw [preimage_image_eq _ Subtype.val_injective, ← image_image Subtype.val H]
  congr 1
  ext x
  rw [H.image_eq_preimage_symm, mem_preimage, hT, H.apply_symm_apply]

/-- The boundary of the square above a positive slope is in the upper side. -/
theorem top_iff {x : ℝ × ℝ} (hν : 1 < ν) :
    ‖x‖ = 1 ∧ 0 ≤ x.2 + -ν * |x.1| ↔ x.2 = 1 ∧ ν * |x.1| ≤ 1 := by
  have h0 := abs_nonneg x.1
  constructor
  · rintro ⟨hx, h⟩
    have h1 : |x.1| ≤ 1 := (norm_fst_le x).trans_eq hx
    have h2 : |x.2| ≤ 1 := (norm_snd_le x).trans_eq hx
    have h4 : 0 ≤ x.2 := by nlinarith
    rw [abs_of_nonneg h4] at h2
    have h3 : x.2 = 1 := by
      refine le_antisymm h2 (not_lt.1 fun h5 => ?_)
      have h6 : |x.1| < 1 := by nlinarith
      exact (max_lt h6 (by rwa [Real.norm_of_nonneg h4] : ‖x.2‖ < 1)).ne hx
    exact ⟨h3, by linarith⟩
  · rintro ⟨h, h'⟩
    refine ⟨?_, by linarith⟩
    rw [Prod.norm_def, h, norm_one, Real.norm_eq_abs, max_eq_right]
    nlinarith

/-- A short strip turns the knot into two components. -/
private theorem isStripSurgery (hj : IsOpenEmbedding j) (hμ : 0 ≤ μ) (hν : 1 < ν)
    (hK : BoundsStrip j μ K) :
    IsStripSurgery (Subtype.val '' K) (Subtype.val '' boundaryStrip j (-ν))
      (Subtype.val '' (K \ boundaryStrip j (-ν) ∪ boundaryEnds j (-ν))) := by
  have hν0 : 0 < ν := by linarith
  let b : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.1, p.2 / ν, 1)
  have hb : Continuous b := by fun_prop
  have hb' : Injective b := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext h1 ((div_left_inj' hν0.ne').1 (congrArg Prod.fst h2))
  have hn : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ‖(b p).2‖ = 1 := fun p hp => by
    have h1 : |p.2| / ν ≤ 1 := (div_le_one hν0).2 ((abs_le.2 hp.2).trans hν.le)
    show max |p.2 / ν| |(1 : ℝ)| = 1
    rw [abs_one, abs_div, abs_of_pos hν0, max_eq_right h1]
  have hd : ∀ p, (b p).2.2 + -ν * |(b p).2.1| = 1 - |p.2| := fun p => by
    show 1 + -ν * |p.2 / ν| = _
    rw [abs_div, abs_of_pos hν0]
    field_simp
    ring
  have key : ∀ q : ℝ × ℝ × ℝ, ‖q.2‖ = 1 ∧ |q.1| ≤ 1 ∧ 0 ≤ q.2.2 + -ν * |q.2.1| →
      ∃ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, b p = q := by
    rintro q ⟨h1, h2, h3⟩
    have h4 : b (q.1, ν * q.2.1) = q :=
      Prod.ext rfl (Prod.ext (mul_div_cancel_left₀ _ hν0.ne') ((top_iff hν).1 ⟨h1, h3⟩).1.symm)
    rw [← h4, hd, sub_nonneg] at h3
    exact ⟨_, ⟨abs_le.1 h2, abs_le.1 h3⟩, h4⟩
  have h1 : b '' Icc (-1) 1 ×ˢ Icc (-1) 1 =
      {q | ‖q.2‖ = 1 ∧ |q.1| ≤ 1 ∧ 0 ≤ q.2.2 + -ν * |q.2.1|} := by
    ext q
    refine ⟨?_, key q⟩
    rintro ⟨p, hp, rfl⟩
    exact ⟨hn p hp, abs_le.2 hp.1, by rw [hd]; exact sub_nonneg.2 (abs_le.2 hp.2)⟩
  have h2 : b '' Icc (-1) 1 ×ˢ {-1, 1} =
      {q | ‖q.2‖ = 1 ∧ |q.1| ≤ 1 ∧ q.2.2 + -ν * |q.2.1| = 0} := by
    have h0 : ∀ x : ℝ, x ∈ ({-1, 1} : Set ℝ) ↔ |x| = 1 := fun x => by
      rw [abs_eq zero_le_one, or_comm]
      rfl
    ext q
    constructor
    · rintro ⟨p, ⟨hp, hp'⟩, rfl⟩
      rw [h0] at hp'
      exact ⟨hn p ⟨hp, abs_le.1 hp'.le⟩, abs_le.2 hp, by rw [hd, hp', sub_self]⟩
    · rintro ⟨h2, h3, h4⟩
      obtain ⟨p, hp, rfl⟩ := key q ⟨h2, h3, h4.ge⟩
      rw [hd, sub_eq_zero, eq_comm, ← h0] at h4
      exact ⟨p, ⟨hp.1, h4⟩, rfl⟩
  have h3 : ∀ s, (fun p => (j (b p) : E4)) '' s = Subtype.val '' (j '' (b '' s)) := fun s => by
    rw [image_image, image_image]
  refine ⟨fun p => j (b p), (continuous_subtype_val.comp (hj.continuous.comp hb)).continuousOn,
    (Subtype.val_injective.comp (hj.injective.comp hb')).injOn, ?_, fun p hp => ?_, ?_⟩
  · rw [h3, h1]
    rfl
  · have h4 : 0 ≤ μ * |p.2 / ν| := mul_nonneg hμ (abs_nonneg _)
    rw [Subtype.val_injective.mem_set_image, hK (b p) ((abs_le.2 hp.1).trans_lt one_lt_two)
      (by rw [hn p hp]; norm_num) (by rw [hn p hp]; norm_num), and_iff_right (hn p hp)]
    show |p.1| = 1 ∧ 0 ≤ 1 + μ * |p.2 / ν| ∨ 1 ≤ |p.1| ∧ 1 + μ * |p.2 / ν| = 0 ↔ _
    rw [or_iff_left fun h => by linarith [h.2], and_iff_left (by linarith)]
  · rw [h3, h2, image_union, image_sdiff Subtype.val_injective]
    rfl

/-- **Short strips.** -/
theorem exists_short_strip (hj : IsOpenEmbedding j) (hμ : 0 ≤ μ) (hν : 1 < ν)
    (hK : BoundsStrip j μ K) {T : Set B4} (hT : IsSplitCap (Subtype.val '' T))
    (hTK : ∀ u, spherePoint u ∈ T ↔ u ∈ K \ boundaryStrip j μ ∪ boundaryEnds j μ) :
    ∃ L T', IsStripSurgery (Subtype.val '' K) (Subtype.val '' boundaryStrip j (-ν)) L ∧
      IsSplitCap T' ∧ T' ∩ sphere 0 1 = L ∧ Knot.TopologicallyIsotopicRelBoundary
        (stripSurface (Subtype.val '' K) (Subtype.val '' boundaryStrip j μ) (Subtype.val '' T))
        (stripSurface (Subtype.val '' K) (Subtype.val '' boundaryStrip j (-ν)) T') := by
  obtain ⟨Ψ, γ, h0, h1, hΨ, hγ⟩ := exists_slide hj (ν := ν) (by linarith) hK
  obtain ⟨T', hT'⟩ := exists_carries γ T
  refine ⟨_, Subtype.val '' T', isStripSurgery hj hμ hν hK, ?_, ?_, ?_⟩
  · obtain ⟨H, -, hH⟩ := hT'
    refine hT.of_homeomorph H.symm (by rintro _ ⟨x, -, rfl⟩; exact x.2) fun x => ?_
    rw [Subtype.val_injective.mem_set_image, Subtype.val_injective.mem_set_image, hH,
      H.apply_symm_apply]
  · obtain ⟨H, hH, hH'⟩ := hT'
    have h2 : ∀ u, spherePoint u ∈ T' ↔ u ∈ K \ boundaryStrip j (-ν) ∪ boundaryEnds j (-ν) := by
      intro u
      obtain ⟨v, rfl⟩ := γ.surjective u
      have h3 := (hΨ (v, 1)).2
      rw [h1] at h3
      rw [← hH, ← hH', hTK, mem_union, mem_union, mem_sdiff, mem_sdiff, (hγ v).1, (hγ v).2, h3]
    ext x
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hx'⟩
      exact ⟨⟨x, hx'⟩, (h2 ⟨x, hx'⟩).1 hx, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨_, (h2 u).2 hu, rfl⟩, u.2⟩
  · rw [stripSurface_eq, stripSurface_eq]
    refine topologicallyIsotopicRelBoundary_of_carries
      (Carries.attach (γ := γ) Ψ h0 h1 (fun p => ?_) ?_)
    · exact and_congr_left' (hΨ p).2.symm
    · have h2 := hT'.union (boundaryStrip j μ)
      rwa [show γ '' boundaryStrip j μ = boundaryStrip j (-ν) by
        ext u
        rw [γ.image_eq_preimage_symm, mem_preimage, ← (hγ _).1, γ.apply_symm_apply]] at h2

end FurtherProofs.HaydenSundberg.Plumbing
