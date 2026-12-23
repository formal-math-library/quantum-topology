/-
The halves of the ring have the numbers which give the law for crossings.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CircleRing
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.DoubleFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.HalfHulls
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingUnion
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SlitFlow
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.MirroredHalves
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.ResolvedCrossings
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckTorus
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Proofs.CircleHalves
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Proofs.HoledNumber

/-!
# The law for crossings

The covering of the ring without smooth holes is cut along a surface of genus two times a circle.
The half which one gets, and the halves in which the crossing holes and the folded ones replace the
smooth ones, are glued to mirror images of such halves.  The circle acts on all these unions, so
their numbers follow from their flat connections.

## Main results

* `FurtherProofs.PropertyP.hasRingHalves`: the halves.
* `FurtherProofs.PropertyP.resolvesCrossings_number`: the law for crossings.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- **The number of a union of halves of rings** is not zero if one covering has two sides and the
other one is pushed to one of them. -/
private theorem exists_hasNumber_of_ringHull [PreconnectedSpace N] [Nonempty N]
    {L : TwistedHalf f A c} {R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c}
    [PreconnectedSpace L.toPiece] [PreconnectedSpace R.toPiece] {m : ℕ}
    {Θ : ℝ → L.toPiece → L.toPiece} {ζ : L.toPiece → ℂ} {Θ' : ℝ → R.toPiece → R.toPiece}
    {ζ' : R.toPiece → ℂ} {ρ : ℝ → N → N} {η : N → ℂ} {ℓ : ℝ}
    (hL : L.IsCircleHalf ![(-1) ^ m, -1] Θ ζ ρ η ℓ)
    (hR : R.IsCircleHalf ![(-1) ^ m, -1] Θ' ζ' ρ η ℓ) (h0 : 0 < L.card ∨ 0 < R.card)
    {F₁ F₂ : RingHole} {s : smoothRing.piece m → ℝ} {y : smoothRing.piece m → N}
    (S₁ : L.RingHull F₁ m 1 s y) (S₂ : R.RingHull F₂ m 1 s y)
    (hs : Continuous s) {x : smoothRing.piece m} (hx : s x < 1) {v w : ℂ × ℂ → ℝ}
    (hv : (∀ q, v q = q.2.im) ∨ ∀ q, v q = Real.log ‖q.1‖)
    (hO : ∃ O : ℤˣ → Set (F₁.piece m), IsRingSides v w O)
    (hP : ∀ {a : ℝ}, a ≠ 0 → ∃ P : ℝ × F₂.piece m → F₂.piece m, IsRingPush (fun q => a * v q) P) :
    ∃ n ≠ 0, L.HasNumber R n := by
  obtain ⟨O, hO⟩ := hO
  obtain ⟨P, hP⟩ := hP one_ne_zero
  simp only [one_mul] at hP
  exact hL.exists_hasNumber hR h0 ((pairTwist_mul_rotation m ![-1, 1]).2 (by simp))
    fun X i k hX A hA => hX.exists_isDoubleGauge_of_ringHull S₁ S₂ hs hx hv hO hP hA

end

/-- **The halves of the ring** and the numbers of their unions. -/
theorem hasRingHalves (m : ℕ) : HasRingHalves m := by
  obtain ⟨S, α, β, hα, hβ⟩ := exists_slitFilling_crossingRing m
  obtain ⟨S', α', β', hα', hβ'⟩ := exists_slitFilling_foldRing m
  obtain ⟨K, hK, D, hKD, hD, hD4⟩ := S.exists_isFilledPart_comp hα
  obtain ⟨K', hK', D', hKD', hD', hD4'⟩ := S'.exists_isFilledPart_comp hα'
  obtain ⟨D'', hD'', hD4'', v, hv⟩ :=
    (S'.isRingMap_comp hα' hβ').exists_isFoldPhase hK' hKD' hD' hD4'
  obtain ⟨N, _, _, _, _, _, _, o, f, d, d', up, low, A, L, R, σ, τ, hN, _, _, hL, hR, hn, -, hRn,
    hσ, hτ, F, G, h, c, hc, hc', hσr, hτr⟩ :=
      exists_mirroredHalves m (hD.union (hD'.union hD'')) (by
        rintro x (hx | hx | hx)
        exacts [hD4 x hx, hD4' x hx, hD4'' x hx])
  rw [union_subset_iff, union_subset_iff] at hσ hτ
  have : Nonempty N := ⟨up 0⟩
  let : MeasurableSpace N := borel N
  have : BorelSpace N := ⟨rfl⟩
  have := hN.preconnectedSpace
  replace hn (p) : σ ((L.later 1).neck p) = ringMirror m (τ ((R.later 1).neck p)) := by
    rw [TwistedHalf.later_neck, TwistedHalf.later_neck, hn]
  -- the other fillings
  obtain ⟨R', τ', hR'⟩ := hK.exists_isFilling hR.card_eq hR.isPart hR.carriesField
    hR.isCompact_closure (hKD.trans hτ.1)
  obtain ⟨R'', τ'', hR''⟩ := hK'.exists_isFilling hR.card_eq hR.isPart hR.carriesField
    hR.isCompact_closure (hKD'.trans hτ.2.1)
  obtain ⟨L'', σ'', hL''⟩ := hK'.exists_isFilling hL.card_eq hL.isPart hL.carriesField
    hL.isCompact_closure (hKD'.trans hσ.2.1)
  have hc₁ : 0 < R'.card := hR'.card_eq.trans_gt one_pos
  have hc₂ : 0 < R''.card := hR''.card_eq.trans_gt one_pos
  have hc₃ : 0 < L''.card := hL''.card_eq.trans_gt one_pos
  have : PreconnectedSpace (L.later 1).toPiece := ‹PreconnectedSpace L.toPiece›
  have : PreconnectedSpace (R.later 1).toPiece := ‹PreconnectedSpace R.toPiece›
  have := hR'.preconnectedSpace
  have := hR''.preconnectedSpace
  have := hL''.preconnectedSpace
  have {f' : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {A' c'} (H : TwistedHalf f' A' c') :
      Nonempty H.toPiece := ⟨H.neck (1, up 0)⟩
  -- the circle acts on the halves
  obtain ⟨Ξ, hΞ, hΞξ⟩ := RingHole.exists_isRotation (m := m) isRound_smoothRing
  obtain ⟨Θ, ζ, ρ, η, hΘ, hΘτ⟩ := (hRn.later 1).exists_isCircleHalf hR.card_eq hR.isPart
    (fun u q hq => h.mul_mem_region _ u hq) hτr hΞ hΞξ (fun _ => rfl) (1 / 2)
  obtain ⟨Θ', ζ', hΘ', hΘσ⟩ := hΘ.exists_mirror (L := L.later 1) hΞξ hΘτ hL.card_eq hL.isPart
    (hσr.trans hτr.symm) (isCircleHom_ringMirror hΞ) hn
  obtain ⟨Ψ, ψ, hΨ, hΦ, hΨΞ⟩ := S.exists_isCircleAction hα (RingHole.isRound_ofBall _ _)
    (RingHole.isRound_ofBall _ _) isRound_smoothRing hΞ
  obtain ⟨Ψ', ψ', hΨ', hΦ', hΨΞ'⟩ := S'.exists_isCircleAction hα' (RingHole.isRound_ofBall _ _)
    (RingHole.isRound_ofBall _ _) isRound_smoothRing hΞ
  obtain ⟨Θ₁, ζ₁, h₁, -⟩ := hR'.exists_isCircleHalf hK.isPartOn.injOn hΘ hΘτ hΨ hΨΞ hΦ
  obtain ⟨Θ₂, ζ₂, h₂, -⟩ := hR''.exists_isCircleHalf hK'.isPartOn.injOn hΘ hΘτ hΨ' hΨΞ' hΦ'
  obtain ⟨Θ₃, ζ₃, h₃, -⟩ := hL''.exists_isCircleHalf hK'.isPartOn.injOn hΘ' hΘσ hΨ' hΨΞ' hΦ'
  -- the hulls of the halves
  have hcore {f' : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {A' c'} {H : TwistedHalf f' A' c'}
      {θ : H.toPiece → smoothRing.piece m} {t : ℝ} (ht : 0 ≤ t) :
      θ '' {x | H.neckTime x ≤ 0} ⊆ θ '' {x | (H.later 1).neckTime x ≤ t} :=
    image_mono fun x hx => by
      have hx : H.neckTime x ≤ 0 := hx
      show lateTime (H.neckTime x - (1 : ℝ≥0)) ≤ t
      rw [NNReal.coe_one, lateTime_of_nonpos (by linarith)]
      linarith
  have hF (q) (hq : 4 < ringHeight q) : crossingRing q = 0 ↔ smoothRing q = 0 :=
    (ringHole_eq_zero_iff (.inl rfl) (by linarith)).trans
      (ringHole_eq_zero_iff (.inr (.inl rfl)) (by linarith)).symm
  have hF' (q) (hq : 4 < ringHeight q) : foldRing q = 0 ↔ smoothRing q = 0 :=
    (ringHole_eq_zero_iff (.inr (.inr rfl)) (by linarith)).trans
      (ringHole_eq_zero_iff (.inr (.inl rfl)) (by linarith)).symm
  have hS := hK.compl_subset.trans (interior_subset.trans hKD)
  have hS' := hK'.compl_subset.trans (interior_subset.trans hKD')
  obtain ⟨s, y, hs, ⟨x, hx⟩, hl, hr⟩ :=
    h.exists_ringHull hc hc' (hL.later 1) (hR.later 1) hn hσr hτr
  obtain ⟨T⟩ := hr (hR.later 1).isHullMap
  obtain ⟨T'⟩ := hl (hL.later 1).isHullMap
  obtain ⟨T₁⟩ := hr (S.isHullMap hα hβ (hR.later 1) hR'
    (hS.trans (hτ.1.trans (hcore (by norm_num)))) hF)
  obtain ⟨T₂⟩ := hr (S'.isHullMap hα' hβ' (hR.later 1) hR''
    (hS'.trans (hτ.2.1.trans (hcore (by norm_num)))) hF')
  obtain ⟨T₃⟩ := hl (S'.isHullMap hα' hβ' (hL.later 1) hL''
    (hS'.trans (hσ.2.1.trans (hcore (by norm_num)))) hF')
  -- an odd torus is removed from the mirror image
  obtain ⟨C, -⟩ := hN.exists_isColumnSystem
  obtain ⟨n, φ, hφ, hφc, hφL⟩ := (C ()).exists_isPart_later L
  obtain ⟨M, hM, hM'⟩ := TwistedHalf.exists_forall_hasNumber (R := L.later 1) hL.card_eq hφ hφc hφL
  refine ⟨N, _, _, inferInstance, _, inferInstance, inferInstance, inferInstance, _, o, f, d, d',
    up, low, A, _, M, L'', R.later 1, R', R'', τ, hN, hR.later 1,
    (S.isRingMap_comp hα hβ).isRingRefill hK.isField hR'.toIsRefill hR.ringHeight_le hR'.range_eq
      (fun t y ht => hR'.neck_mem y ht) hF,
    (S'.isRingMap_comp hα' hβ').isRingRefill hK'.isField hR''.toIsRefill hR.ringHeight_le
      hR''.range_eq (fun t y ht => hR''.neck_mem y ht) hF', hc₁, hc₂, hM,
    (exists_hasNumber_of_ringHull hΘ' h₁ (.inr hc₁) T' T₁ hs hx (.inl fun _ => rfl)
      (exists_isRingSides_smooth m) (exists_isRingPush_crossing_im m)).imp fun n => .imp_right hM',
    (exists_hasNumber_of_ringHull hΘ' h₂ (.inr hc₂) T' T₂ hs hx (.inl fun _ => rfl)
      (exists_isRingSides_smooth m) (exists_isRingPush_fold m)).imp fun n => .imp_right hM',
    exists_hasNumber_of_ringHull h₃ hΘ (.inl hc₃) T₃ T hs hx (.inr fun _ => rfl)
      (exists_isRingSides_fold m) (exists_isRingPush_smooth m),
    exists_hasNumber_of_ringHull h₃ h₁ (.inl hc₃) T₃ T₁ hs hx (.inr fun _ => rfl)
      (exists_isRingSides_fold m) (exists_isRingPush_crossing_log m), ?_⟩
  have := (Ioo_infinite (zero_lt_one (α := ℝ))).to_subtype
  exact h₃.hasNumber_zero h₂ (.inl hc₃) ((pairTwist_mul_rotation m ![-1, 1]).2 (by simp))
    fun X i k hX => hv.exists_flatFamily hL'' hR'' (fun r y _ => hn (r, y)) hR.ringHeight_le
      (hτ.2.2.trans (hcore le_rfl)) hX

/-- **Crossings are resolved.** -/
theorem resolvesCrossings_number : ResolvesCrossings number :=
  ResolvesCrossings.of_hasRingHalves hasRingHalves

end FurtherProofs.PropertyP
