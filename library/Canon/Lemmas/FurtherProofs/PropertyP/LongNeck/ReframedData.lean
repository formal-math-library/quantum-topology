/-
Data for insertions on halves of twisted spaces which differ by the frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Places
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfData
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ReframedSlicing

/-!
# Data of halves with another frame

An isometry of two halves of twisted spaces carries a perturbation and insertions at places along.
If these are data for the number of solutions on one half, then so are their images on the other
half, whose neck may start later.

## Main definitions

* `FurtherProofs.PropertyP.TwistedHalf.IsReframing.insertions`: the images of insertions.
* `FurtherProofs.PropertyP.TwistedHalf.IsReframing.solution`: the images of solutions.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.IsReframing.isCountData`: the data.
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
  {l : List (Place L.toPiece)} {l' : List (Place L'.toPiece)}
  (hl : List.Forall₂ (Place.IsImage φ) l l') {κ : Type} {V : Set N}

/-- The images of insertions at the places `l`. -/
abbrev insertions (C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) κ ℂ) :
    Insertions L'.toPiece.frame (Fin 2 → ℤˣ) (Fin l'.length) κ ℂ :=
  (C.push h.toIsFrameDiffeo L.toPiece.isLocalFrameOn h.isLocalFrameOn).reindex
    (finCongr hl.length_eq.symm)

/-- **The data on the other half.** -/
theorem isCountData (hP' : IsPushedTerm L.toPiece.isLocalFrameOn e' φ P P')
    (hsupp : P'.support = φ '' P.support) {b b' : ℝ≥0} (hb : b ≤ b')
    (hend : P'.IsEndTerm S (L'.later b').neckTime A' (L'.later b').neck fun _ => 1)
    {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) κ ℂ}
    (hC : (L.later b).IsCountData S V l P C) :
    (L'.later b').IsCountData S V l' P' (h.insertions hl C) := by
  have hb' : (0 : ℝ) ≤ b' - b := sub_nonneg.2 hb
  exact
  { isEndTerm := hend
    exists_hasDomain := ⟨0, fun u v huv => congrArg _ (funext fun x => huv (h.time_nonpos x))⟩
    exists_isSlicedBy := by
      obtain ⟨r, S, n, h1, h2⟩ := hC.exists_isSlicedBy
      exact h.exists_isSlicedBy hP' hb h1 h2
    isAdmissible := (hC.isAdmissible.push h.toIsFrameDiffeo L.toPiece.isLocalFrameOn
      h.isLocalFrameOn hsupp).reindex _
    isAt := hC.isAt.push h.toIsFrameDiffeo h.isLocalFrameOn _ fun i =>
      (List.forall₂_iff_get.1 hl).2 i (i.2.trans_eq hl.length_eq.symm) i.2
    runsIn := fun i k y hy t => by
      show φ.symm (φ _) ∈ C.region _
      rw [φ.symm_apply_apply]
      exact hC.runsIn _ k _ hy t
    exists_region_subset := by
      obtain ⟨r, hr⟩ := hC.exists_region_subset
      refine ⟨r, fun i y hy => le_trans (monotone_lateTime ?_) (hr _ hy)⟩
      rw [← φ.apply_symm_apply y, h.neckTime_eq, φ.symm_apply_apply]
      linarith
    exists_isFreePart := by
      obtain ⟨W, hW, hCW⟩ := hC.exists_isFreePart
      refine ⟨φ '' W, ⟨φ.toHomeomorph.isOpenMap _ hW.isOpen, ?_, fun y => ?_, fun {t y} ht => ?_,
        hsupp ▸ (disjoint_image_iff φ.injective).2 hW.disjoint,
        0, fun y hy => absurd (h.time_nonpos y) hy.not_ge⟩,
        fun i y hy => ⟨_, hCW _ hy, φ.apply_symm_apply y⟩⟩
      · rintro g _ ⟨x, hx, rfl⟩
        exact ⟨g • x, hW.smul_mem g hx, h.map_smul g x⟩
      · have h1 := φ.toHomeomorph.image_connectedComponentIn (mem_univ (φ.symm y))
        simp only [connectedComponentIn_univ, image_univ, φ.toHomeomorph.range_coe] at h1
        exact (image_inter φ.injective).trans (congrArg (φ '' W ∩ ·) (h1.trans
          (congrArg connectedComponent (φ.apply_symm_apply y)))) ▸
            (hW.isPreconnected (φ.symm y)).image φ φ.continuous.continuousOn
      · rw [← h.apply_later_neck (b := b) ht y]
        exact φ.injective.mem_set_image.trans (hW.neck_mem_iff (by positivity)) }

end FurtherProofs.PropertyP.TwistedHalf.IsReframing
