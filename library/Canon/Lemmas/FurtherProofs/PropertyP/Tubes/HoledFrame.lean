/-
Frames of flat connections near an odd torus which is removed from a half.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CarriedFrames
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.HalfSigns
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.OneSheet
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HoledHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.TrivialEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PulledForm

/-!
# Frames near a hole

An odd torus is removed from a half.  If a flat connection on the rest is trivial on the torus ends,
then it has a twisted frame near the torus.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.IsHoled.exists_isTwistedFrame`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf.IsHoled

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {R L : TwistedHalf f A c} {m : Fin 2 → ℤ} {Z : PuncturedPlane 1}
  {φ : (torusHalf (.whole 1) m).toPiece → R.toPiece} {j : L.toPiece → R.toPiece}
  {ψ : (torusHalf Z m).toPiece → L.toPiece} {D : Fin 4 → L.toPiece → ℍ[ℝ]}
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]

/-- **Flat connections with trivial ends** have twisted frames near the torus. -/
theorem exists_isTwistedFrame (h : IsHoled R (torusFill Z m) φ L j ψ)
    (hD : IsConnection (𝓡 4) pairTwist D)
    (hF : ∀ i k x, curvature L.toPiece.isLocalFrameOn D i k x = 0)
    (hT : HasTrivialEnds L.toPiece.frame pairTwist L.time D) :
    ∃ a, IsTwistedFrame (𝓡 4) L.toPiece.frame pairTwist D id (range ψ) a := by
  have hψ := h.isPart_end
  let P := torusHalf Z m
  let _ : MeasurableSpace P.toPiece := borel _
  have : BorelSpace P.toPiece := ⟨rfl⟩
  have hD' := hψ.isConnection_pulledForm hD
  have hF' : ∀ i k x, curvature P.toPiece.isLocalFrameOn (Piece.pulledForm ψ D) i k x = 0 :=
    fun i k x => hψ.curvature_pulledForm_eq_zero hD (fun i k => hF i k _) i k
  have hP {p : P.toPiece} (hp : 0 < P.time p) : P.neckTime p < 5 := by
    rw [P.neckTime_eq_of_time p hp]
    norm_num
  have : Nonempty P.toPiece := ⟨P.neck (1, Classical.arbitrary _)⟩
  obtain ⟨a, ha, has, hai⟩ := hψ.exists_identification (O := {p | P.neckTime p < 5})
    (isOpen_lt P.isNeckTimeFunction.contMDiff.continuous continuous_const)
    fun p hp i => h.mfderiv_frame_end i p hp
  have h1 : HasTrivialEnds P.toPiece.frame pairTwist P.time (Piece.pulledForm ψ D) := by
    refine hT.comp hai L.contMDiff_time.continuous P.contMDiff_time.continuous (fun g p _ => ?_)
      (fun r => ⟨max r 0, fun p hp => ?_⟩) fun p hp l => ?_
    · rw [ha, hψ.map_smul]
    · rw [has, ha, h.time_end]
      exact ⟨hP ((le_max_right _ _).trans_lt hp), (le_max_left _ _).trans_lt hp⟩
    · rw [ha, Piece.pulledForm_eq (h.mfderiv_frame_end l p (hP hp))]
  obtain ⟨b, hb⟩ := exists_isEndFrame_one hD' hF' h1
  obtain ⟨u, hu⟩ := exists_carriesFrames_of_isGaugeEquivalent
    (isGaugeEquivalent_zero_of_isEndFrame hD' hF' hb).symm
  have h2 : IsTwistedFrame (𝓡 4) P.toPiece.frame pairTwist 0 id univ 1 :=
    ⟨fun y _ => ⟨univ, 1, isOpen_univ, trivial, ⟨contMDiffOn_const, fun i x _ => by
      simp [frameDeriv]
      rfl⟩, .of_forall fun _ => rfl⟩, fun g y _ => by simp⟩
  have h3 := (carriesFrames_one_of_pullback (q := pairTwist) (e := L.toPiece.frame)
    (e' := P.toPiece.frame) (A := D) (A' := Piece.pulledForm ψ D) (φ := ψ) (f' := id) (S := univ)
    isOpen_univ hψ.contMDiff.contMDiffOn (mapsTo_univ _ _) fun p _ i =>
      ⟨_, eq_sum_coeff L.toPiece.isLocalFrameOn _, Piece.pulledForm_eq_sum
        (eq_sum_coeff L.toPiece.isLocalFrameOn _)⟩).symm P.toPiece.isLocalFrameOn
          (fun i => (hD' i).2.1) (fun _ _ => continuousAt_id) fun p _ =>
            IsFlatFrameAt.exists_of_flat hD (.of_forall fun x i k => hF i k x)
  obtain ⟨v, hv, -⟩ := ((h2.mul hu).mul h3).exists_image (f := id) (k := ψ) isOpen_univ
    (fun _ _ _ => trivial) hψ.injective.injOn (fun p _ => hψ.isOpenEmbedding.isOpenMap.nhds_le p)
      fun g p _ => hψ.map_smul g p
  exact ⟨v, image_univ ▸ hv⟩

end FurtherProofs.PropertyP.TwistedHalf.IsHoled
