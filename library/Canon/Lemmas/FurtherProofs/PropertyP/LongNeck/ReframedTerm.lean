/-
Perturbations of halves of twisted spaces which differ by the frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Piecewise
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Perturbation
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Reframing
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.StartTerm

/-!
# Perturbations of halves with another frame

An isometry of two halves of twisted spaces carries perturbations along.  If a perturbation is a
term of the slices on the end of one half, then its image is the same term on the other half.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.IsReframing.exists_isEndTerm`
-/

open scoped Manifold ContDiff Quaternion Topology NNReal ENNReal
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf.IsReframing

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c c' : N → ℍ[ℝ]}
  {L : TwistedHalf f A c} {L' : TwistedHalf f A' c'} [MeasurableSpace L.toPiece]
  [BorelSpace L.toPiece] [MeasurableSpace L'.toPiece] [BorelSpace L'.toPiece]
  {e' : Fin 4 → (x : L.toPiece) → TangentSpace (𝓡 4) x} {φ : L.toPiece ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ L'.toPiece}
  (h : L.IsReframing L' e' φ) {hf : IsLocalFrameOn J E' ∞ f univ} {S : SliceTerm hf pairTwist}
  {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {P' : Perturbation (I := 𝓡 4) L'.toPiece.frame pairTwist} [Nonempty N]

section

variable {b : ℝ≥0} (hP : P.IsEndTerm S (L.later b).neckTime A (L.later b).neck fun _ => 1)
  (hP' : IsPushedTerm L.toPiece.isLocalFrameOn e' φ P P') {B a : Fin 4 → L'.toPiece → ℍ[ℝ]}
  (hB : IsConnection (𝓡 4) pairTwist B) (ha : IsConnection (𝓡 4) pairTwist a) {t : ℝ}
  (ht : 2 + b < t) (i : Fin 3) (y : N)

omit [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] in
private theorem sliceForm_later (B : Fin 4 → L.toPiece → ℍ[ℝ]) (b : ℝ≥0) (t : ℝ) :
    sliceForm A (L.later b).neck B (t - 2 - b) = sliceForm A L.neck B t :=
  funext₂ fun i y => congrArg (fun x => ∑ k, A y i.succ k • B k x)
    ((L.later_neck b _ y).trans (by rw [show t - 2 - b + 2 + b = t by ring]))

include h hP hP' hB ht

/-- **The image of a term of the slices** is the same term. -/
theorem sum_toFun_push : ∑ k, selfDualTurn (A' y) i k • P'.toFun B k (L'.neck (t, y)) =
    S.toFun (sliceForm A' L'.neck B t) i y := by
  have ht' : 0 < t := lt_of_le_of_lt (by positivity) ht
  obtain ⟨B, hB', rfl⟩ := h.exists_pushForm_eq (he := L.toPiece.isLocalFrameOn) L.toPiece.isTwist
    h.isTwist h.isLocalFrameOn hB
  have h1 := hP.toFun_eq i y hB' (t := t - 2 - b) (by linarith)
  rw [later_neck, show t - 2 - b + 2 + b = t by ring, sliceForm_later, one_smul] at h1
  rw [h.sliceForm_push B ht', ← h1, ← h.apply_neck t y ht']
  simp only [hP'.toFun_eq _ _ hB']
  exact h.sum_selfDualTurn_mul ht' y _ i

include ha

theorem sum_deriv_push : ∑ k, selfDualTurn (A' y) i k • P'.deriv B a k (L'.neck (t, y)) =
    S.deriv (sliceForm A' L'.neck B t) (sliceForm A' L'.neck a t) i y := by
  have ht' : 0 < t := lt_of_le_of_lt (by positivity) ht
  obtain ⟨B, hB', rfl⟩ := h.exists_pushForm_eq (he := L.toPiece.isLocalFrameOn) L.toPiece.isTwist
    h.isTwist h.isLocalFrameOn hB
  obtain ⟨a, ha', rfl⟩ := h.exists_pushForm_eq (he := L.toPiece.isLocalFrameOn) L.toPiece.isTwist
    h.isTwist h.isLocalFrameOn ha
  have h1 := hP.deriv_eq i y hB' ha' (t := t - 2 - b) (by linarith)
  rw [later_neck, show t - 2 - b + 2 + b = t by ring, sliceForm_later, sliceForm_later,
    one_smul] at h1
  rw [h.sliceForm_push B ht', h.sliceForm_push a ht', ← h1, ← h.apply_neck t y ht']
  simp only [hP'.deriv_eq _ _ hB' ha']
  exact h.sum_selfDualTurn_mul ht' y _ i

end

variable [BoundarylessManifold J N] [CompactSpace N] [T2Space N] {ht : IsTwist f pairTwist}
  {V : Set N}
include h

/-- **The perturbation on the other half.** -/
theorem exists_isEndTerm (hS : S.IsLoopSum ht V) {b : ℝ≥0}
    (hP : P.IsEndTerm S (L.later b).neckTime A (L.later b).neck fun _ => 1) :
    ∃ (P' : Perturbation (I := 𝓡 4) L'.toPiece.frame pairTwist) (b₀ : ℝ≥0),
      IsPushedTerm L.toPiece.isLocalFrameOn e' φ P P' ∧ P'.support = φ '' P.support ∧
        ∀ b ≥ b₀, P'.IsEndTerm S (L'.later b).neckTime A' (L'.later b).neck fun _ => 1 := by
  obtain ⟨P₁, h1, h2, -⟩ := h.exists_isPushedTerm L.toPiece.isTwist h.isTwist h.isLocalFrameOn
    L'.toPiece.isLocalFrameOn h.isBoundedFunction P
  obtain ⟨Q, hQ⟩ := L'.exists_isStartTerm hS
  set O : Set L'.toPiece := {x | 2 + (b : ℝ) < L'.neckTime x}
  have hO : IsOpen O := isOpen_lt continuous_const L'.isNeckTimeFunction.contMDiff.continuous
  have hneck : ∀ x ∈ O, ∃ y, L'.neck (L'.neckTime x, y) = x := fun x hx =>
    L'.isProductEnd.isNeckEnd.exists_eq x (lt_of_le_of_lt (by positivity) hx)
  have hpos : ∀ x ∈ O, 0 < L'.neckTime x := fun x hx => lt_of_le_of_lt (by positivity) hx
  have h3 : ∀ x ∈ O, startCut (L'.neckTime x) = 1 := fun x hx =>
    startCut_eq_one (by linarith [b.2, show 2 + (b : ℝ) < L'.neckTime x from hx])
  have h4 : ∀ {u v : Fin 3 → L'.toPiece → ℍ[ℝ]}, (∀ x ∈ O, ∀ y i, L'.neck (L'.neckTime x, y) = x →
      ∑ k, selfDualTurn (A' y) i k • u k x = ∑ k, selfDualTurn (A' y) i k • v k x) →
        ∀ i, EqOn (u i) (v i) O := fun {u v} huv i x hx => by
    obtain ⟨y, hy⟩ := L'.isProductEnd.isNeckEnd.exists_eq x (hpos x hx)
    refine sub_eq_zero.1 (congrFun (eq_zero_of_sum_selfDualTurn (L'.isProductEnd.turn_mem y)
      (w := fun k => u k x - v k x) fun i => ?_) i)
    simp only [smul_sub, Finset.sum_sub_distrib, huv x hx y i hy, sub_self]
  have h5 : ∀ B, IsConnection (𝓡 4) pairTwist B → ∀ i, EqOn (P₁.toFun B i) (Q.toFun B i) O :=
    fun B hB => h4 fun x hx y i hy => by
      have h5 := h.sum_toFun_push hP h1 hB hx i y
      have h6 := hQ.isEndTerm.toFun_eq i y hB (hpos x hx)
      rw [h3 x hx, one_smul] at h6
      rw [hy] at h5 h6
      exact h5.trans h6.symm
  have h6 : ∀ B a, IsConnection (𝓡 4) pairTwist B → IsConnection (𝓡 4) pairTwist a →
      ∀ i, EqOn (P₁.deriv B a i) (Q.deriv B a i) O := fun B a hB ha => h4 fun x hx y i hy => by
    have h5 := h.sum_deriv_push hP h1 hB ha hx i y
    have h6 := hQ.isEndTerm.deriv_eq i y hB ha (hpos x hx)
    rw [h3 x hx, one_smul] at h6
    rw [hy] at h5 h6
    exact h5.trans h6.symm
  obtain ⟨P', h7, h8, h9, hJ⟩ := P₁.exists_majorant_eq Q L'.toPiece.isTwist
    L'.toPiece.isLocalFrameOn hO h5 h6
  -- before the time `2 + b` the averages are taken over a compact set
  have hK : IsCompact Oᶜ := (L'.isCompact_le (2 + b)).of_isClosed_subset hO.isClosed_compl
    fun x hx => ⟨(h.time_nonpos x).trans (by positivity), not_lt.1 hx⟩
  obtain ⟨K, hK', h10⟩ := P₁.exists_isCompact hK
  obtain ⟨b₀, hb₀⟩ := hK'.bddAbove_image L'.isNeckTimeFunction.contMDiff.continuous.continuousOn
  refine ⟨P', max b b₀.toNNReal, ⟨fun i x hB => ?_, fun i x hB ha => ?_⟩, h9.trans h2,
    fun b' hb' => ?_⟩
  · rw [h7, h1.toFun_eq i x hB]
  · rw [h8, h1.deriv_eq i x hB ha]
  have hbb : b ≤ b' := (le_max_left _ _).trans hb'
  have hbb₀ : b₀ ≤ b' := Real.toNNReal_le_iff_le_coe.1 ((le_max_right _ _).trans hb')
  have hQ' := isEndTerm_later hQ.isEndTerm (fun _ => startCut_eq_one) b'
  have hlate : ∀ {t : ℝ} (y : N), 0 < t → (L'.later b').neck (t, y) ∈ O := fun {t} y ht => by
    rw [later_neck]
    have h11 := L'.isProductEnd.height (t + 2 + b', y) (by positivity)
    exact lt_of_lt_of_eq (by linarith [show (b : ℝ) ≤ b' from hbb]) h11.symm
  refine ⟨fun u v x huv => ?_, fun i y hB ht => ?_, fun i y hB ha ht => ?_⟩
  · by_cases hx : x ∈ O
    · rw [(hJ u x).1 hx, (hJ v x).1 hx, hQ'.isLocalOver u v x huv]
    · have h11 : ∀ y, L'.neckTime y ≤ 2 + b' → max 0 (lateTime (L'.neckTime y - b')) = 0 :=
        fun y hy => max_eq_left (lateTime_nonpos (by linarith))
      rw [(hJ u x).2 hx, (hJ v x).2 hx]
      refine h10 u v (fun y hy => huv y ?_) hx
      refine (h11 y ?_).trans (h11 x ?_).symm
      · linarith [hb₀ (mem_image_of_mem _ hy)]
      · exact (not_lt.1 hx).trans (by simpa using hbb)
  · simp only [h7, h5 _ hB _ (hlate y ht)]
    exact hQ'.toFun_eq i y hB ht
  · simp only [h8, h6 _ _ hB ha _ (hlate y ht)]
    exact hQ'.deriv_eq i y hB ha ht

end FurtherProofs.PropertyP.TwistedHalf.IsReframing
