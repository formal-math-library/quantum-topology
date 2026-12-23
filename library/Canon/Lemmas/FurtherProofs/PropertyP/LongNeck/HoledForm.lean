/-
Flat connections on halves from which odd tori are removed.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.OneSheet
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HoledHalf
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PulledForm

/-!
# Flat connections on halves with a hole

An odd torus is removed from a half.  A flat connection on the half gives one on the rest, and this
connection is trivial on the torus ends, since the flat connection is trivial around the torus.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsHoled.isAsymptotic_pulledForm`: limits on the neck.
* `FurtherProofs.PropertyP.TwistedHalf.IsHoled.exists_norm_pulledForm_le`: bounded connections.
* `FurtherProofs.PropertyP.TwistedHalf.IsHoled.hasTrivialEnds_pulledForm`: trivial ends.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf.IsHoled

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {R L : TwistedHalf f A c} {m : Fin 2 → ℤ} {Z : PuncturedPlane 1}
  {φ : (torusHalf (.whole 1) m).toPiece → R.toPiece} {j : L.toPiece → R.toPiece}
  {ψ : (torusHalf Z m).toPiece → L.toPiece} {D : Fin 4 → R.toPiece → ℍ[ℝ]}
  (h : IsHoled R (torusFill Z m) φ L j ψ)
include h

/-- **The limits of flat connections** on the neck are the same. -/
theorem isAsymptotic_pulledForm [FiniteDimensional ℝ E'] [IsManifold J ∞ N]
    {hf : IsLocalFrameOn J E' ∞ f univ} (hD : IsConnection (𝓡 4) pairTwist D)
    (hF : ∀ i k x, curvature R.toPiece.isLocalFrameOn D i k x = 0) {Y : Fin 3 → N → ℍ[ℝ]}
    (hY : IsAsymptotic pairTwist hf A R.neck D Y) :
    IsAsymptotic pairTwist hf A L.neck (Piece.pulledForm j D) Y := by
  intro ε hε
  obtain ⟨a, ha, hYa⟩ := hY ε hε
  refine ⟨a, ha, fun t ht => ⟨?_, fun y => ?_⟩⟩
  · have h1 (i y) : productForm A L.neck (Piece.pulledForm j D) i (t, y) =
        productForm A R.neck D i (t, y) := by
      have ht0 := ha.trans_le ht
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Piece.pulledForm_eq (mfderiv_frame_of_apply_neck h.isPart.contMDiff h.apply_neck
        ((L.isProductEnd.height (t, y) ht0).symm ▸ ht0) k), h.apply_neck t y ht0]
    simpa only [h1] using (hYa t ht).exists_gauge
  · rw [L.isProductEnd.energyDensity_productForm hf L.toPiece.isLocalFrameOn (ha.trans_le ht)
      fun k => (h.isPart.isConnection_pulledForm hD k).1.mdifferentiable (by simp) _]
    simpa [energyDensity, h.isPart.curvature_pulledForm_eq_zero hD fun i k => hF i k _] using hε.le

variable (hφ : Piece.IsPart φ)
include hφ

/-- Far out on the torus ends there are only points of the new part. -/
theorem exists_lt_time (hR : R.card = 0) : ∃ r, ∀ x, r < L.time x → x ∈ range ψ := by
  have h1 : IsCompact ({x | R.neckTime x ≤ 0} ∩ (range φ)ᶜ) :=
    (R.isCompact_neckTime_le hR 0).inter_right hφ.isOpenEmbedding.isOpen_range.isClosed_compl
  have h2 : {x | R.neckTime x ≤ 0} ∩ (range φ)ᶜ ⊆ range j := fun x hx =>
    h.range_eq.superset fun ⟨w, _, hw⟩ => hx.2 ⟨w, hw⟩
  obtain ⟨r, hr⟩ := (((h.isPart.isOpenEmbedding.isInducing.isCompact_preimage' h1 h2).image
    L.contMDiff_time.continuous)).bddAbove
  refine ⟨max r 0, fun x hx => ?_⟩
  by_contra hxψ
  have h3 : j x ∈ {x | R.neckTime x ≤ 0} ∩ (range φ)ᶜ := by
    refine ⟨?_, fun h3 => hxψ (h.mem_range h3)⟩
    show R.neckTime (j x) ≤ 0
    rw [← h.neckTime_eq, L.neckTime_eq_of_time x ((le_max_right _ _).trans_lt hx)]
    norm_num
  exact (hr (mem_image_of_mem _ h3)).not_gt ((le_max_left _ _).trans_lt hx)

/-- The pull-back to the new part. -/
theorem pulledForm_pulledForm (p : (torusHalf Z m).toPiece) (i : Fin 4) :
    Piece.pulledForm ψ (Piece.pulledForm j D) i p =
      Piece.pulledForm (torusFill Z m) (Piece.pulledForm φ D) i p := by
  have hg := (isNeckPart_torusFill Z m).isPart
  rw [← Piece.pulledForm_comp (h.isPart.contMDiff.mdifferentiableAt (by simp))
    (h.isPart_end.contMDiff.mdifferentiableAt (by simp)), ← Piece.pulledForm_comp
    (hφ.contMDiff.mdifferentiableAt (by simp)) (hg.contMDiff.mdifferentiableAt (by simp))]
  exact congrArg (fun F => Piece.pulledForm F D i p) (funext h.apply_end)

variable (hD : IsConnection (𝓡 4) pairTwist D)
include hD

/-- **Bounded connections** on the half are bounded on the rest. -/
theorem exists_norm_pulledForm_le (hD' : ∃ K, ∀ i x, ‖D i x‖ ≤ K) :
    ∃ K, ∀ i x, ‖Piece.pulledForm j D i x‖ ≤ K := by
  obtain ⟨K, hK⟩ := hD'
  obtain ⟨C, hC⟩ := exists_mfderiv_torusFill Z m
  suffices key : ∀ i, ∃ K, ∀ x, ‖Piece.pulledForm j D i x‖ ≤ K by
    choose K' hK' using key
    obtain ⟨B, hB⟩ := (finite_range K').bddAbove
    exact ⟨B, fun i x => (hK' i x).trans (hB ⟨i, rfl⟩)⟩
  intro i
  obtain ⟨K₁, hK₁⟩ := ((torusHalf (.whole 1) m).isCompact_neckTime_le rfl 5
    ).exists_bound_of_continuousOn (hφ.isConnection_pulledForm hD i).1.continuous.continuousOn
  have h1 : IsCompact {p | 5 ≤ (torusHalf Z m).neckTime p ∧ (torusHalf Z m).neckTime p ≤ 6} := by
    have hc := (torusHalf Z m).isNeckTimeFunction.contMDiff.continuous
    refine ((torusHalf Z m).isCompact_le 6).of_isClosed_subset ((isClosed_le continuous_const
      hc).inter (isClosed_le hc continuous_const)) fun p hp => ⟨?_, hp.2⟩
    rw [(torusHalf Z m).time_eq_of_neckTime p (lt_of_lt_of_le (by norm_num) hp.1)]
    norm_num
  obtain ⟨K₂, hK₂⟩ := (h1.image h.isPart_end.contMDiff.continuous).exists_bound_of_continuousOn
    (h.isPart.isConnection_pulledForm hD i).1.continuous.continuousOn
  refine ⟨max K (max (C * K₁) K₂), fun x => ?_⟩
  by_cases hx : j x ∈ φ '' {z | (torusHalf (.whole 1) m).neckTime z ≤ 6}
  · obtain ⟨p, rfl⟩ := h.mem_range (image_subset_range _ _ hx)
    obtain ⟨w, hw, hwp⟩ := hx
    obtain rfl : w = torusFill Z m p := hφ.injective (hwp.trans (h.apply_end p))
    have hw' : (torusHalf Z m).neckTime p ≤ 6 :=
      ((isNeckPart_torusFill Z m).neckTime_eq p).symm.trans_le hw
    refine le_trans ?_ (le_max_right _ _)
    rcases lt_or_ge ((torusHalf Z m).neckTime p) 5 with hp | hp
    · refine le_trans ?_ (le_max_left _ _)
      obtain ⟨t, ht, ht'⟩ := hC i p
      rw [← Piece.pulledForm_eq (A := Piece.pulledForm j D) (h.mfderiv_frame_end i p hp),
        h.pulledForm_pulledForm hφ, Piece.pulledForm_eq_sum (c := Pi.single i t)
          (ht'.trans (by simp [Pi.single_apply]))]
      have h2 := hK₁ (torusFill Z m p)
        (((isNeckPart_torusFill Z m).neckTime_eq p).trans_le hp.le)
      have h3 := mul_le_mul ht h2 (norm_nonneg _) ((abs_nonneg t).trans ht)
      simpa [Pi.single_apply, norm_smul] using h3
    · exact (hK₂ _ ⟨p, ⟨hp, hw'⟩, rfl⟩).trans (le_max_right _ _)
  · rw [Piece.pulledForm_eq (h.mfderiv_frame i x hx)]
    exact (hK i _).trans (le_max_left _ _)

/-- **Flat connections** on the half have trivial ends on the rest. -/
theorem hasTrivialEnds_pulledForm [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
    (hR : R.card = 0) (hF : ∀ i k x, curvature R.toPiece.isLocalFrameOn D i k x = 0) :
    HasTrivialEnds L.toPiece.frame pairTwist L.time (Piece.pulledForm j D) := by
  have hg := (isNeckPart_torusFill Z m).isPart
  obtain ⟨u, ⟨hu, hu1, hut⟩, hu0⟩ : IsGaugeEquivalent (torusHalf (.whole 1) m).toPiece.frame
      pairTwist (Piece.pulledForm φ D) 0 :=
    isGaugeEquivalent_zero_of_isEndFrame (hφ.isConnection_pulledForm hD) (fun i k x =>
      hφ.curvature_pulledForm_eq_zero hD (fun i k => hF i k _) i k) (b := fun l => l.elim0)
        fun l => l.elim0
  obtain ⟨r, hr⟩ := h.exists_lt_time hφ hR
  have hψ := h.isPart_end
  let v : L.toPiece → ℍ[ℝ] := Function.extend ψ (fun p => u (torusFill Z m p)) 1
  have hv (p) : v (ψ p) = u (torusFill Z m p) := hψ.injective.extend_apply _ _ _
  have hvs (p) : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ v (ψ p) :=
    contMDiffAt_of_comp_isLocalDiffeomorphAt (hψ.isLocalDiffeomorph p)
      (((hu.comp hg.contMDiff) p).congr_of_eventuallyEq (Eventually.of_forall hv))
  have h0 (i) (x) (hx : max r 0 < L.time x) :
      gaugeTransform L.toPiece.frame v (Piece.pulledForm j D) i x = 0 := by
    obtain ⟨p, rfl⟩ := hr x ((le_max_left _ _).trans_lt hx)
    have hp : (torusHalf Z m).neckTime p < 5 := by
      rw [(torusHalf Z m).neckTime_eq_of_time p
        (by rw [← h.time_end]; exact (le_max_right _ _).trans_lt hx)]
      norm_num
    rw [← Piece.pulledForm_eq (A := gaugeTransform L.toPiece.frame v (Piece.pulledForm j D))
      (h.mfderiv_frame_end i p hp), ← Piece.gaugeTransform_pulledForm
      (hψ.contMDiff.mdifferentiableAt (by simp)) ((hvs p).mdifferentiableAt (by simp)),
      show Piece.pulledForm ψ (Piece.pulledForm j D) = _ from
        funext₂ fun i p => h.pulledForm_pulledForm hφ p i, funext hv,
      Piece.gaugeTransform_pulledForm (hg.contMDiff.mdifferentiableAt (by simp))
        (hu.mdifferentiableAt (by simp)), hu0]
    simp [Piece.pulledForm, ofFrameMap]
  refine ⟨v, max r 0, fun x hx => ?_, ?_, 0, fun x hx => ?_⟩
  · obtain ⟨p, rfl⟩ := hr x ((le_max_left _ _).trans_lt hx)
    refine ⟨hvs p, by rw [hv, hu1], fun g => ?_⟩
    rw [← hψ.map_smul, hv, hv, hg.map_smul, hut]
  · refine (memLp_congr_ae (ae_restrict_of_forall_mem (measurableSet_lt measurable_const
      L.contMDiff_time.continuous.measurable) fun x hx => ?_)).2 (MemLp.zero (ε := FormSpace))
    ext i : 1
    exact h0 i x hx
  · refine (norm_eq_zero.2 ?_).le
    ext i : 1
    exact h0 i x hx

end FurtherProofs.PropertyP.TwistedHalf.IsHoled
