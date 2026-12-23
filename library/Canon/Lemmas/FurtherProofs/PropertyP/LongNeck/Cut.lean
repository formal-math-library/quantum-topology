/-
Twisted spaces are cut along necks.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Counting
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CutHalf
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SegmentFrame

/-!
# Cutting twisted spaces

If a neck, a cylinder over a closed three-manifold, cuts a twisted space in two parts, then the
space is the union of two halves along a neck of any length, up to a change of the frame in the
middle of the neck.  The three-manifold and the parts need not be connected.

## Main results

* `FurtherProofs.PropertyP.TwistedSpace.exists_halves`
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- If two halves fit in a twisted space with a stretched neck, then the space is their union up to
the frame in the middle of the neck. -/
theorem TwistedSpace.exists_isUnion [CompactSpace N] (X : TwistedSpace) {σ : X → ℝ}
    (hσ : IsNeckTimeFunction (Fin 2 → ℤˣ) X.frame σ) {Φ : ℝ × N → X}
    (hA : ∀ y, A y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (h : IsCylinder J Eq (fun (g : Fin 2 → ℤˣ) (y : N) => g • y) (sliceFrame f A) X.frame σ Φ
      (Ioo (-1) 1)) {S T : ℝ} (hS : 1 / 2 ≤ S) (hT : 1 ≤ T) {L : TwistedHalf f A c}
    {R : TwistedHalf f' A' c} {i : OpenPartialHomeomorph L.toPiece X}
    {k : OpenPartialHomeomorph R.toPiece X} {ρ : X → ℝ}
    (hik : IsLongNeck (Fin 2 → ℤˣ) L.toPiece.frame R.toPiece.frame (neckFrame X.frame σ S) i k
      L.neckTime R.neckTime ρ T)
    (hn : ∀ t y, 0 < t → t < 2 * T → i (L.neck (t, y)) = k (R.neck (2 * T - t, y)))
    (hi : ∀ x ∈ i.source, X.complexField (i x) = L.complexField x)
    (hk : ∀ x ∈ k.source, X.complexField (k x) = R.complexField x) :
    ∃ (X' : TwistedSpace) (F : X'.toPiece → X.toPiece) (i' : OpenPartialHomeomorph L.toPiece X')
      (k' : OpenPartialHomeomorph R.toPiece X'), L.IsUnion R X' i' k' T ∧
      (Piece.IsPart F ∧ Function.Surjective F ∧
        Piece.CarriesField F X'.complexField X.complexField ∧ ∃ K, IsCompact K ∧
          ∀ x ∉ K, ∀ i, mfderiv (𝓡 4) (𝓡 4) F x (X'.frame i x) = X.frame i (F x)) ∧
      (∀ x, F (i' x) = i x) ∧ ∀ x, F (k' x) = k x := by
  have hw : ∀ y : N, ∑ i, (sliceFrame f A i y).1 • sliceFrame f A i y = (1, 0) := sum_sliceFrame hA
  have hσc : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ σ := hσ.contMDiff
  obtain ⟨b, hb0, hb⟩ := h.exists_time_le X.isEndSystem.contMDiff.continuous
  have hb' : ∀ x, b < X.time x → ∀ i, X.frame i x = neckFrame X.frame σ S i x :=
    fun x hx i => (neckFrame_eq_self X.frame _ (by
      by_contra! h3
      exact (hb x h3).not_gt hx) i).symm
  let X' : TwistedSpace := X.reframe (h.isLocalFrameOn_neckFrame X.isLocalFrameOn hσc hw hS)
    (X.isTwist.stretchFrame hσc hσ.smul) hb0 hb'
  choose B hB hB' using fun x => exists_matrix_stretchFrame (e := X.frame) (σ := σ) (x := x)
    (ρ := fun t => (deriv (neckTime S) t)⁻¹)
    (inv_pos.2 (one_pos.trans_le (one_le_deriv_neckTime hS _)))
    ((h.deriv_neckTime_eq_one_or hσc hw S x).imp_left fun h5 => by rw [h5, inv_one])
  have hpart : Piece.IsPart (X := X'.toPiece) (Y := X.toPiece) (id : X → X) :=
    X.toPiece.isPart_reframe _ _ fun x =>
      ⟨B x, by simpa using hB x 1 ⟨zero_le_one, le_rfl⟩, hB' x⟩
  refine ⟨X', id, i, k, ⟨hT, ⟨ρ, hik⟩, hn, hi, hk⟩, ⟨hpart, Function.surjective_id,
    hpart.carriesField_of_segment (fun x => ⟨B x, fun t ht => (hB x t ht).ne', fun i =>
      (congrArg (fun B => B (neckFrame X.frame σ S i x)) (mfderiv_id (M := X))).trans (hB' x i)⟩)
        fun _ => rfl, {x | |σ x| ≤ 1 / 2}, ?_, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · exact (X.isEndSystem.isCompact_le b).of_isClosed_subset (isClosed_le hσc.continuous.abs
      continuous_const) fun x hx => hb x hx
  · intro x hx i
    exact (congrArg (fun B => B (neckFrame X.frame σ S i x)) (mfderiv_id (M := X))).trans
      (neckFrame_eq_self X.frame _ (not_le.1 hx) i)

/-- **A twisted space is cut along a neck**: with another frame in the middle of the neck it is the
union of two halves along a neck of any length. -/
theorem TwistedSpace.exists_halves [CompactSpace N] [Nonempty N] (X : TwistedSpace) {σ : X → ℝ}
    {j : OpenPartialHomeomorph (ℝ × N) X}
    (h : IsProductPart (Fin 2 → ℤˣ) f X.frame (Ioo (-1) 1) σ A j)
    (hσ : IsNeckTimeFunction (Fin 2 → ℤˣ) X.frame σ)
    (hc : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ y, X.complexField (j (t, y)) = c y) :
    ∃ (L : TwistedHalf f A c) (R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c)
      (l : L.toPiece → X.toPiece) (r : R.toPiece → X.toPiece),
      L.IsSide σ l ∧ R.IsSide (fun x => -σ x) r ∧
      ∀ T, 1 ≤ T → ∃ (X' : TwistedSpace) (F : X'.toPiece → X.toPiece)
        (i : OpenPartialHomeomorph L.toPiece X') (k : OpenPartialHomeomorph R.toPiece X'),
        L.IsUnion R X' i k T ∧ (Piece.IsPart F ∧ Function.Surjective F ∧ ∃ K, IsCompact K ∧
          ∀ x ∉ K, ∀ i, mfderiv (𝓡 4) (𝓡 4) F x (X'.frame i x) = X.frame i (F x)) ∧
        (∀ x, σ (l x) < -1 / 2 → F (i x) = l x) ∧ ∀ x, 1 / 2 < σ (r x) → F (k x) = r x := by
  have h1 := h.isCylinder
  obtain ⟨L, l, hl', hl⟩ := X.exists_half hσ h.contMDiff_turn h.turn_mem h1 hc
  obtain ⟨R, r, hr', hr⟩ := X.exists_half hσ.neg (c := c)
    (fun i k => (h.contMDiff_turn i k).neg) (fun y => neg_mem_specialOrthogonalGroup (h.turn_mem y))
    h1.neg_slice fun t ht y => hc (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ y
  refine ⟨L, R, l, r, hl', hr', fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  obtain ⟨i, hi, hi1, hi2, hi3⟩ := hl T (T + 2) hT0 (by linarith)
  obtain ⟨k, hk, hk1, hk2, hk3⟩ := hr T (T + 2) hT0 (by linarith)
  have hik : IsLongNeck (Fin 2 → ℤˣ) L.toPiece.frame R.toPiece.frame (neckFrame X.frame σ (T + 2))
      i k L.neckTime R.neckTime (fun x => lateNeckTime T (neckTime (T + 2) (σ x))) T := by
    refine ⟨hi.late_neck hT0, ?_, (h1.isNeckTimeFunction_neck hσ (sum_sliceFrame h.turn_mem)
      (by linarith)).late_neck hT0.le, L.isNeckTimeFunction, R.isNeckTimeFunction⟩
    have h3 := hk.late_neck hT0
    rw [neckFrame_neg X.frame hσ.contMDiff] at h3
    simpa only [neckTime_neg, lateNeckTime_neg] using h3
  obtain ⟨X', F, i', k', h3, ⟨h4, h4', -, h4''⟩, h5, h6⟩ := X.exists_isUnion hσ h.turn_mem h1
    (by linarith) hT hik
    (fun t y ht ht' => by
      obtain ⟨u, hu, hu'⟩ : t - T ∈ neckTime (T + 2) '' Ioo (-1) 1 := by
        rw [image_neckTime (by linarith)]
        exact ⟨by linarith, by linarith⟩
      rw [hi3 u hu t ht' (by linarith), hk3 (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ _
        (by linarith) (by rw [neckTime_neg]; linarith), neg_neg]) hi1 hk1
  exact ⟨X', F, i', k', h3, ⟨h4, h4', h4''⟩, fun x hx => (h5 x).trans (hi2 x hx),
    fun x hx => (h6 x).trans (hk2 x (by linarith))⟩

end FurtherProofs.PropertyP
