/-
Slicings of halves of twisted spaces which differ by the frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Slicing
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ReframedTerm
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.NeckImage

/-!
# Slicings of halves with another frame

An isometry of two halves of twisted spaces carries slicings along.  The neck of the second half may
start later.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.IsReframing.exists_isSlicedBy`
-/

open scoped Manifold ContDiff Quaternion Topology NNReal ENNReal
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- A system of necks whose times are changed by a constant. -/
private theorem IsNeckSystem.sub_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {G : Type*} [Group G] [MulAction G M] {ι κ : Type*}
    [Fintype ι] {e : ι → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {Ω : Set M}
    {t : κ → M → ℝ} {Z : κ → Set M} {T : κ → Set ℝ} (h : IsNeckSystem G he Ω t Z T) (s : ℝ)
    (hZ : ∀ k, IsNeck he (fun x => t k x - s) (Z k) ((· + s) ⁻¹' T k)) :
    IsNeckSystem G he Ω (fun k x => t k x - s) Z fun k => (· + s) ⁻¹' T k where
  isOpen := h.isOpen
  isNeck := hZ
  mem_or_exists_mem := h.mem_or_exists_mem
  eq_of_mem := h.eq_of_mem
  smul_mem := h.smul_mem
  smul_mem_neck := h.smul_mem_neck
  exists_inter_eq k := by
    obtain ⟨O, hO, h1⟩ := h.exists_inter_eq k
    refine ⟨(· + s) ⁻¹' O, hO.preimage (continuous_add_const s), h1.trans ?_⟩
    ext x
    simp
  isPreconnected k O hO hOc hOT := h.isPreconnected k ((· - s) ⁻¹' O)
    (hO.preimage (continuous_sub_right s))
    (hOc.preimage_mono fun _ _ hab => sub_le_sub_right hab s) fun r hr => by
      simpa using hOT hr

namespace TwistedHalf.IsReframing

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c c' : N → ℍ[ℝ]}
  {L : TwistedHalf f A c} {L' : TwistedHalf f A' c'} [MeasurableSpace L.toPiece]
  [BorelSpace L.toPiece] [MeasurableSpace L'.toPiece] [BorelSpace L'.toPiece]
  {e' : Fin 4 → (x : L.toPiece) → TangentSpace (𝓡 4) x} {φ : L.toPiece ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ L'.toPiece}
  (h : L.IsReframing L' e' φ)
  {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {P' : Perturbation (I := 𝓡 4) L'.toPiece.frame pairTwist} [Nonempty N]
include h

/-- **Slicings of the other half**, whose neck may start later. -/
theorem exists_isSlicedBy (hP' : IsPushedTerm L.toPiece.isLocalFrameOn e' φ P P') {b b' : ℝ≥0}
    (hb : b ≤ b') {r : ℝ} {S : Slicing (Fin 2 → ℤˣ) L.toPiece.isLocalFrameOn L.time r}
    {n : N → S.index} (hn : S.IsEnd (L.later b).neckTime (L.later b).neck n) (hP : P.IsSlicedBy S) :
    ∃ (r' : ℝ) (S' : Slicing (Fin 2 → ℤˣ) L'.toPiece.isLocalFrameOn L'.time r') (n' : N → S'.index),
      S'.IsEnd (L'.later b').neckTime (L'.later b').neck n' ∧ P'.IsSlicedBy S' := by
  have hs : (0 : ℝ) ≤ b' - b := sub_nonneg.2 hb
  set s : ℝ := b' - b with hsb
  have htime := h.time_nonpos
  have hneck (s : ℝ) (l : S.index) : IsNeck L'.toPiece.isLocalFrameOn
      (fun y => S.time l (φ.symm y) - s) (φ '' S.neck l) ((· + s) ⁻¹' S.times l) :=
    (h.isNeck (S.isNeckSystem.isNeck l)).image h.isFrameIdentification (subset_univ _) (ε := 1)
      (c := -s) (.inl rfl) (fun x _ => by
        show S.time l (φ.symm (φ x)) - s = _
        rw [φ.symm_apply_apply]
        ring) fun r => by simp
  let S' : Slicing (Fin 2 → ℤˣ) L'.toPiece.isLocalFrameOn L'.time 0 :=
    { index := S.index
      free := φ '' S.free
      time := fun l y => S.time l (φ.symm y) - s
      neck := fun l => φ '' S.neck l
      times := fun l => (· + s) ⁻¹' S.times l
      isNeckSystem := (h.isNeckSystem S.isNeckSystem fun l => by simpa using hneck 0 l).sub_const s
        (hneck s)
      time_smul := fun l g => by
        rintro _ ⟨x, hx, rfl⟩
        rw [h.symm_smul, φ.symm_apply_apply, S.time_smul l g x hx]
      mem_free := fun x hx => absurd (htime x) hx.not_ge
      notMem_neck := fun l x hx => absurd (htime x) hx.not_ge }
  have hφ (t : ℝ) (y : N) (ht : 0 < t) :
      φ ((L.later b).neck (t + s, y)) = (L'.later b').neck (t, y) := h.apply_later_neck ht y
  have hsl := h.isSliced h.isLocalFrameOn L.toPiece.isTwist h.isTwist
    (fun hB ha i x => hP'.deriv_eq i x hB ha) hP.1
  refine ⟨0, S', n, ⟨fun {t} y ht => ?_, fun {t} y ht => ?_, fun {x} y hx hx' => ?_,
    fun y t ht => hn.Ioi_subset y (add_pos_of_pos_of_nonneg ht hs)⟩, ⟨hsl.deriv_eq_zero,
      fun hB ha hψ => hsl.deriv_smul hB ha ⟨hψ.contMDiff, hψ.smul, fun l x y hx hy hxy =>
        hψ.eq_of_mem l x y hx hy (congrArg (· - s) hxy)⟩⟩, fun x _ => htime x⟩
  · exact ⟨_, hn.mem_neck y (add_pos_of_pos_of_nonneg ht hs), hφ t y ht⟩
  · show S.time (n y) (φ.symm _) - s = t
    rw [← hφ t y ht, φ.symm_apply_apply, hn.time_eq y (add_pos_of_pos_of_nonneg ht hs),
      add_sub_cancel_right]
  · obtain ⟨x, hx, rfl⟩ := hx
    replace hx' : 0 < S.time (n y) (φ.symm (φ x)) - s := hx'
    rw [φ.symm_apply_apply, sub_pos] at hx'
    obtain ⟨y', hy', -, h1⟩ := hn.exists_eq (L.later b).isProductEnd.isNeckEnd hx
      (hn.pos y hx (hs.trans_lt hx'))
    rw [h1] at hx'
    have h2 := hφ _ y' (sub_pos.2 hx')
    rw [sub_add_cancel, hy'] at h2
    rw [h2]
    exact (sub_pos.2 hx').trans_eq ((L'.later b').isProductEnd.height (_, y') (sub_pos.2 hx')).symm

end TwistedHalf.IsReframing

end FurtherProofs.PropertyP
