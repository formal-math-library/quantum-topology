/-
The stars of a disc are joined.
-/
import Canon.Lemmas.BordismPresentation.Markings.DiscSupport
import Canon.Lemmas.BordismPresentation.Markings.VertexDisc
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.BallPush
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.GlueChart
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.PieceStars

/-!
# The stars of a disc

The star of a disc is one leg from an inner point to the marked point of the boundary circle.  Each
leg is a radius in some parametrisation of the disc.  Two parametrisations which agree on the circle
differ by a homeomorphism which fixes the circle, and this is isotopic to the identity by the
Alexander trick.  So any two stars of a disc are isotopic.

## Main result

* `FurtherTheorems.MaximalMarkings.starsJoined_disc`
-/

open scoped Manifold ContDiff
open Metric Set Topology Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- A disc has a parametrisation in which a given segment to the lowest point is a radius. -/
theorem exists_radialDisc {R : ℝ} {v : ℂ} (hv : ‖v‖ < R) :
    ∃ T : ℂ ≃ₜ ℂ, (∀ z, ‖T z‖ < R ↔ ‖z‖ < 1) ∧ (∀ z, ‖T z‖ ≤ R ↔ ‖z‖ ≤ 1) ∧
      (∀ z, ‖z‖ = 1 → T z = R * z) ∧
      (fun t : ℝ => T (-t * Complex.I)) '' Icc 0 1 = segment ℝ v (-R * Complex.I) := by
  have hR : 0 < R := (norm_nonneg v).trans_lt hv
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  obtain ⟨H, hH⟩ := exists_homeomorph_push (0 : ℂ) (r := 1) (v := v / R) (by
    rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR])
  have hfix : ∀ z : ℂ, 1 ≤ ‖z‖ → H z = z := fun z hz => by
    rw [hH, sub_zero, div_one, max_eq_left (sub_nonpos.2 hz), zero_smul, add_zero]
  have hlt : ∀ z, ‖H z‖ < 1 ↔ ‖z‖ < 1 := fun z => by
    refine ⟨fun h => not_le.1 fun h' => absurd h (by rw [hfix z h']; exact not_lt.2 h'),
      fun h => not_le.1 fun h' => ?_⟩
    rw [H.injective (hfix _ h')] at h'
    exact absurd h (not_lt.2 h')
  have hle : ∀ z, ‖H z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := fun z => by
    refine ⟨fun h => not_lt.1 fun h' => absurd h (by rw [hfix z h'.le]; exact not_le.2 h'),
      fun h => not_lt.1 fun h' => ?_⟩
    rw [H.injective (hfix _ h'.le)] at h'
    exact absurd h (not_le.2 h')
  have hn : ∀ z, ‖(R : ℂ) * H z‖ = R * ‖H z‖ := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
  refine ⟨H.trans (Homeomorph.mulLeft₀ (R : ℂ) hR'), fun z => ?_, fun z => ?_, fun z hz => ?_, ?_⟩
  · show ‖(R : ℂ) * H z‖ < R ↔ _
    rw [hn, ← hlt, mul_lt_iff_lt_one_right hR]
  · show ‖(R : ℂ) * H z‖ ≤ R ↔ _
    rw [hn, ← hle, mul_le_iff_le_one_right hR]
  · show (R : ℂ) * H z = R * z
    rw [hfix z hz.ge]
  · rw [segment_eq_image]
    refine image_congr fun t ht => ?_
    show (R : ℂ) * H (-t * Complex.I) = _
    have : ‖(-t * Complex.I : ℂ)‖ = t := by simp [abs_of_nonneg ht.1]
    rw [hH, sub_zero, div_one, this, max_eq_right (sub_nonneg.2 ht.2)]
    simp only [Complex.real_smul]
    push_cast
    field_simp
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {C : Set (Set S)} {P V : Set S} {φ ψ : ℂ → S}

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- A disc piece has a parametrisation in which the leg of a star is a radius. -/
theorem exists_discParam {R : ℝ} {v : ℂ} (hv : ‖v‖ < R) (hφ : IsPieceChart X C V R ∅ φ) :
    ∃ f : ℂ → S, ContinuousOn f (closedBall 0 1) ∧ InjOn f (closedBall 0 1) ∧
      f '' ball 0 1 = φ '' openHoledDisc R ∅ ∧ (∀ z ∈ sphere 0 1, f z = φ (R * z)) ∧
      (fun t : ℝ => f (-t * Complex.I)) '' Icc 0 1 = φ '' segment ℝ v (-R * Complex.I) := by
  obtain ⟨T, hlt, hle, hs, hseg⟩ := exists_radialDisc hv
  have hc : holedDisc R ∅ = closedBall 0 R := by simp [holedDisc]
  have ho : openHoledDisc R ∅ = ball 0 R := by simp [openHoledDisc]
  have hφi : InjOn φ (closedBall 0 R) := by
    have key : ∀ z ∈ closedBall (0 : ℂ) R, ∀ w ∈ closedBall (0 : ℂ) R, φ z = φ w →
        z ∈ ball (0 : ℂ) R → w ∈ ball (0 : ℂ) R := fun z _ w hw e hzo =>
      ho ▸ mem_open_of_apply_mem hφ (hc ▸ hw) (e ▸ mem_image_of_mem φ (ho ▸ hzo))
    intro z hz w hw e
    by_cases hzo : z ∈ ball (0 : ℂ) R
    · exact hφ.2.1 (ho ▸ hzo) (ho ▸ key z hz w hw e hzo) e
    · have hwo : w ∉ ball (0 : ℂ) R := fun h => hzo (key w hw z hz e.symm h)
      refine (hφ.2.2.2.2.1 (sphere 0 R) (mem_insert _ _)).1 ?_ ?_ e
      · exact (mem_closedBall.1 hz).antisymm (not_lt.1 hzo)
      · exact (mem_closedBall.1 hw).antisymm (not_lt.1 hwo)
  have hm : MapsTo T (closedBall 0 1) (closedBall 0 R) := fun z hz =>
    mem_closedBall_zero_iff.2 ((hle z).2 (mem_closedBall_zero_iff.1 hz))
  refine ⟨φ ∘ T, (hc ▸ hφ.1).comp T.continuous.continuousOn hm, hφi.comp T.injective.injOn hm, ?_,
    fun z hz => congrArg φ (hs z (mem_sphere_zero_iff_norm.1 hz)), ?_⟩
  · rw [image_comp, ho]
    congr 1
    ext w
    obtain ⟨z, rfl⟩ := T.surjective w
    rw [T.injective.mem_set_image, mem_ball_zero_iff, mem_ball_zero_iff, hlt]
  · rw [← hseg, image_image]
    rfl

/-- **Any two stars** of a disc are joined. -/
theorem starsJoined_disc (hC : IsCutSystem I C P) {R R' : ℝ} {G G' D D' : Set (Set ℂ)}
    (hG : IsStandardGraph R ∅ G D) (hG' : IsStandardGraph R' ∅ G' D')
    (hφ : IsPieceChart X C (P ∪ X.markedPoints) R ∅ φ)
    (hψ : IsPieceChart X C (P ∪ X.markedPoints) R' ∅ ψ)
    (h : φ '' openHoledDisc R ∅ = ψ '' openHoledDisc R' ∅) :
    StarsJoined X C P (φ '' openHoledDisc R ∅) ((fun s => φ '' s) '' G, (fun s => φ '' s) '' D)
      ((fun s => ψ '' s) '' G', (fun s => ψ '' s) '' D') := by
  obtain ⟨-, -, v, hv, -, rfl, rfl⟩ := hG
  obtain ⟨-, -, v', hv', -, rfl, rfl⟩ := hG'
  obtain ⟨f, hfc, hfi, hfo, hfs, hfl⟩ := exists_discParam hv hφ
  obtain ⟨f', hfc', hfi', hfo', hfs', hfl'⟩ := exists_discParam hv' hψ
  have hR : 0 < R := (norm_nonneg v).trans_lt hv
  have hR' : 0 < R' := (norm_nonneg v').trans_lt hv'
  have hI : -Complex.I ∈ sphere (0 : ℂ) 1 := by simp
  -- both discs are the closed piece
  have hcl : ∀ {f : ℂ → S}, ContinuousOn f (closedBall 0 1) →
      f '' closedBall 0 1 = closure (f '' ball 0 1) := fun {f} hf => by
    have := closure_ball (0 : ℂ) one_ne_zero
    rw [← this] at hf ⊢
    exact image_closure_of_isCompact (this ▸ isCompact_closedBall 0 1) hf
  have hsp : ∀ {f : ℂ → S}, ContinuousOn f (closedBall 0 1) → InjOn f (closedBall 0 1) →
      f '' sphere 0 1 = closure (f '' ball 0 1) \ f '' ball 0 1 := fun {f} hf hi => by
    rw [← hcl hf, ← hi.image_sdiff_subset ball_subset_closedBall, closedBall_sdiff_ball]
  have hss : f '' sphere 0 1 = f' '' sphere 0 1 := by
    rw [hsp hfc hfi, hsp hfc' hfi', hfo, hfo', h]
  have hp : f (-Complex.I) = f' (-Complex.I) := by
    obtain ⟨w, hw, hwe⟩ := hss.superset (mem_image_of_mem f' hI)
    have hmem : ∀ {r : ℝ}, 0 < r → ∀ z ∈ sphere (0 : ℂ) 1, (r : ℂ) * z ∈ sphere (0 : ℂ) r :=
      fun {r} hr z hz => by
        rw [mem_sphere_zero_iff_norm, norm_mul, mem_sphere_zero_iff_norm.1 hz, mul_one,
          Complex.norm_real, Real.norm_of_nonneg hr.le]
    have hlow : ∀ r : ℝ, (r : ℂ) * -Complex.I ∈ vertices r ∅ := fun r =>
      .inl (by rw [mul_neg, neg_mul])
    have e : (R : ℂ) * w = R * -Complex.I :=
      hC.eq_of_mem_circle hφ (mem_insert _ _) (hmem hR w hw) (hmem hR _ hI)
        (by rw [← hfs w hw, hwe, hfs' _ hI]; exact hψ.2.2.2.2.2 (hlow R'))
        (hφ.2.2.2.2.2 (hlow R))
    rw [← hwe, mul_left_cancel₀ (by exact_mod_cast hR.ne') e]
  -- the second disc is read in a parametrisation which agrees with the first one on the circle
  obtain ⟨g, hgn, hgf, hgl⟩ := exists_coneHomeo one_pos (hfc.mono sphere_subset_closedBall)
    (hfi.mono sphere_subset_closedBall) (hfc'.mono sphere_subset_closedBall)
    (hfi'.mono sphere_subset_closedBall) hss
  simp only [sub_zero, zero_add] at hgn hgl
  have hgm : MapsTo g (closedBall 0 1) (closedBall 0 1) := fun z hz =>
    mem_closedBall_zero_iff.2 ((hgn z).trans_le (mem_closedBall_zero_iff.1 hz))
  have hgI : g (-Complex.I) = -Complex.I :=
    hfi' (hgm (sphere_subset_closedBall hI)) (sphere_subset_closedBall hI) ((hgf _ hI).trans hp)
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  let F : closedBall (0 : ℂ) 1 → S := fun z => f z
  let F' : closedBall (0 : ℂ) 1 → S := fun z => f' (g z)
  have hF : IsEmbedding F := (hfc.domRestrict.isClosedEmbedding hfi.injective).isEmbedding
  have hF' : IsEmbedding F' :=
    ((hfc'.comp g.continuous.continuousOn hgm).domRestrict.isClosedEmbedding
      (hfi'.comp g.injective.injOn hgm).injective).isEmbedding
  have hrF : range F = f '' closedBall 0 1 := (image_eq_range f _).symm
  have hr : range F' = range F := by
    have hg : g '' closedBall 0 1 = closedBall 0 1 := by
      ext w
      obtain ⟨z, rfl⟩ := g.surjective w
      rw [g.injective.mem_set_image, mem_closedBall_zero_iff, mem_closedBall_zero_iff, hgn]
    have hrF' : range F' = f' '' closedBall 0 1 :=
      (image_eq_range (f' ∘ g) _).symm.trans ((image_comp f' g _).trans (congrArg _ hg))
    rw [hrF, hrF', hcl hfc, hfo, h, ← hfo', ← hcl hfc']
  let k : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
    hF'.toHomeomorph.trans ((Homeomorph.setCongr hr).trans hF.toHomeomorph.symm)
  have hFk : ∀ z, F (k z) = F' z := fun z =>
    congrArg Subtype.val (hF.toHomeomorph.apply_symm_apply _)
  have hU : range F \ F '' {z | ‖(z : ℂ)‖ = 1} = φ '' openHoledDisc R ∅ := by
    have hFs : F '' {z | ‖(z : ℂ)‖ = 1} = f '' sphere 0 1 := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact mem_image_of_mem f (mem_sphere_zero_iff_norm.2 hz)
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩
    rw [hrF, hFs, ← hfi.image_sdiff_subset sphere_subset_closedBall, closedBall_sdiff_sphere, hfo]
  have hUo : IsOpen (range F \ F '' {z | ‖(z : ℂ)‖ = 1}) :=
    hU ▸ hC.isOpen_piece Subset.rfl hφ.2.2.1
  obtain ⟨u, hu, hux⟩ := MarkedSurface.exists_homeomorph_of_isEmbedding_closedBall F hF hUo k
    fun z hz => hF.injective ((hFk z).trans (hgf _ (mem_sphere_zero_iff_norm.2 hz)))
  have hiso : Homeomorph.IsotopicThrough (Homeomorph.fixing (I.boundary S)) u 1 :=
    isotopicThrough_fixing_mono (subset_compl_comm.1 fun x hx =>
      (mem_region.1 (subset_region hφ.2.2.1 (hU ▸ hx))).1)
      (isotopicThrough_of_isDisk ⟨F, hF, rfl, rfl⟩ hUo hux)
  have hleg : u '' (φ '' segment ℝ v (-R * Complex.I)) = ψ '' segment ℝ v' (-R' * Complex.I) := by
    rw [← hfl, ← hfl', image_image]
    refine image_congr fun t ht => ?_
    have ht1 : (-t * Complex.I : ℂ) ∈ closedBall (0 : ℂ) 1 := by
      simpa [abs_of_nonneg ht.1] using ht.2
    have := hgl t ht.1 _ hI
    rw [hgI, mul_neg, ← neg_mul] at this
    exact (hu ⟨_, ht1⟩).trans ((hFk _).trans (congrArg f' this))
  refine .of_isotopy (h := ⟨u, mem_homeoGroup_of_isotopic hiso⟩) hiso hφ.2.2.1
    (fun x hx => hux x (hU ▸ hx)) ?_ ?_
  · simpa [vertices] using hleg
  · simpa using hleg

end FurtherTheorems.MaximalMarkings
