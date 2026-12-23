/-
The perturbation of a half of a twisted space with which the counting of solutions starts.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.LoopSum
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.SmallSupport
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Half

/-!
# The perturbation on the end of a half

On the end of a half the equation of anti-self-duality is perturbed by a term of the connections on
the slices, which is switched on between two times.

## Main definitions

* `FurtherProofs.PropertyP.startCut`: the function of the time.
* `FurtherProofs.PropertyP.TwistedHalf.startPart L V`: the part where the term vanishes.
* `FurtherProofs.PropertyP.TwistedHalf.IsStartTerm L S V P`: the perturbations.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.exists_isStartTerm`: they exist.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- A smooth function which rises from zero before the time `1 / 2` to one after the time `1`. -/
def startCut (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1)

theorem contDiff_startCut : ContDiff ℝ ∞ startCut :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem monotone_startCut : Monotone startCut := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

theorem startCut_eq_zero {t : ℝ} (h : t ≤ 1 / 2) : startCut t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem startCut_eq_one {t : ℝ} (h : 1 ≤ t) : startCut t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem tsupport_startCut_subset : tsupport startCut ⊆ Ioi 0 :=
  (closure_minimal (s := Function.support startCut) (t := Ici (1 / 2)) (fun _ ht =>
    le_of_lt (not_le.1 fun h => ht (startCut_eq_zero h))) isClosed_Ici).trans
      (Ici_subset_Ioi.2 one_half_pos)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {hf : IsLocalFrameOn J E' ∞ f univ}

namespace TwistedHalf

/-- The points of a half which come before the time `1 / 2` of the end or over the set `V`. -/
def startPart (L : TwistedHalf f A c) (V : Set N) : Set L.toPiece :=
  {x | 1 / 2 ≤ L.neckTime x → (L.neck.symm x).2 ∈ V}

/-- The perturbation of the half `L` by the term `S` of the slices, which vanishes over `V`. -/
structure IsStartTerm (L : TwistedHalf f A c) [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
    (S : SliceTerm hf pairTwist) (V : Set N)
    (P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist) : Prop where
  isEndTerm : P.IsEndTerm S L.neckTime A L.neck startCut
  support_eq : P.support = (L.startPart V)ᶜ
  majorant_eq_zero (h : L.toPiece → ℝ≥0∞) (x : L.toPiece) : L.neckTime x ≤ 0 →
    P.majorant.toFun h x = 0

/-- **The perturbation** of a half by a sum of terms of loops. -/
theorem exists_isStartTerm (L : TwistedHalf f A c) [MeasurableSpace L.toPiece]
    [BorelSpace L.toPiece] {S : SliceTerm hf pairTwist} {ht : IsTwist f pairTwist} {V : Set N}
    (hS : S.IsLoopSum ht V) :
    ∃ P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist, L.IsStartTerm S V P := by
  obtain ⟨P, hP, hPs, hP0⟩ := hS.exists_isEndTerm L.isProductEnd L.isNeckTimeFunction
    L.toPiece.isLocalFrameOn L.toPiece.isTwist contDiff_startCut tsupport_startCut_subset
      fun t ht => startCut_eq_one ht
  obtain ⟨Q, hQ, hQd, hQm, hQs⟩ := P.exists_support_eq (Z := (L.startPart V)ᶜ)
    L.toPiece.isLocalFrameOn L.toPiece.isTwist fun B hB i x hx => by
      by_cases hx0 : 0 < L.neckTime x
      swap
      · exact P.eq_zero i fun h => hx0 (hPs h)
      obtain ⟨y, hy⟩ := L.isProductEnd.isNeckEnd.exists_eq x hx0
      refine congrFun (eq_zero_of_sum_selfDualTurn (L.isProductEnd.turn_mem y)
        (w := fun k => P.toFun B k x) fun i => ?_) i
      have h1 := hP.toFun_eq i y hB hx0
      rw [hy] at h1
      rcases le_or_gt (L.neckTime x) (1 / 2) with h2 | h2
      · rw [h1, startCut_eq_zero h2, zero_smul]
      · have h3 : (L.neck.symm x).2 ∈ V := not_not.1 hx h2.le
        rw [← hy, L.neck.left_inv (L.isProductEnd.mem_source hx0)] at h3
        rw [h1, hS.toFun_eq_zero _ i h3, smul_zero]
  exact ⟨Q, ⟨fun f g x h => by rw [hQm, hP.isLocalOver f g x h],
    fun i y hA ht => by rw [hQ _ hA, hP.toFun_eq i y hA ht],
    fun i y hA ha ht => by rw [hQd, hP.deriv_eq i y hA ha ht]⟩, hQs, fun f x hx => by
      rw [hQm, hP0 f x hx]⟩

end TwistedHalf

end FurtherProofs.PropertyP
