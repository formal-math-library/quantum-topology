/-
Constant solutions on tubes with a hole.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HoledDegree
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HoledForm
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.HoledData
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.Proofs.TubeLevel

/-!
# Constant solutions on tubes with a hole

An odd torus is removed from a tube.  The constant paths of critical points are also solutions on
the rest, and near the torus they have trivial ends.  The degree does not change.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsHoledTube.exists_isSolution`: the constant solutions.
* `FurtherProofs.PropertyP.TwistedHalf.IsHoledTube.degree_eq`: the degree.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Function
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (Form OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf.IsHoledTube

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MulAction (Fin 2 → ℤˣ) N] [Nonempty N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [MulAction (Fin 2 → ℤˣ) M]
  {A : M → Matrix (Fin 4) (Fin 4) ℝ} {c : M → ℍ[ℝ]} {B : N → Matrix (Fin 4) (Fin 4) ℝ}
  {b : N → ℍ[ℝ]} {φ : ℤˣ → M → N} {K : Set M} {ε : ℝ}

/-- **The constant solutions** on a tube with a hole. -/
theorem exists_isSolution [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
    [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M} {f : OrientedFrame o}
    {g : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
    {hg : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ g univ} {R H : TwistedHalf g B b}
    {τ : R.toPiece → ℝ} {j : OpenPartialHomeomorph (ℝ × M) R.toPiece} {i : H.toPiece → R.toPiece}
    [MeasurableSpace R.toPiece] [BorelSpace R.toPiece] [MeasurableSpace H.toPiece]
    [BorelSpace H.toPiece] (h : IsHoledTube f.toFun A c φ τ j K ε H i)
    (hB : ∀ (s : ℤˣ) y, B (φ s y) = -((s : ℤ) : ℝ) • A y) (ht : IsTwist f.toFun pairTwist)
    {S : SliceTerm f.isFrame pairTwist} {a : ℝ} (ha : 0 < a) (hε : 8 * ε ≤ a)
    {P : Perturbation (I := 𝓡 4) H.toPiece.frame pairTwist} (hP : IsHoledTerm S A τ j a i P)
    {κ : Type*} {x : κ → Form M} {m : κ → ℝ} (hS : S.IsFlatSystem x m) (k : κ)
    {Y : Fin 3 → N → ℍ[ℝ]} (hY : ∀ (s : ℤˣ) i y, Y i (φ s y) = -((s : ℤ) : ℝ) • x k i y) :
    ∃ D, IsSolution H.toPiece.isLocalFrameOn P D ∧ (∃ K, ∀ i x, ‖D i x‖ ≤ K) ∧
      IsAsymptotic pairTwist hg B H.neck D Y ∧ charge H.toPiece.isLocalFrameOn D = 0 ∧
        HasTrivialEnds H.toPiece.frame pairTwist H.time D := by
  obtain ⟨n, χ, ψ, hχ, -, hH, hχτ⟩ := h.exists_isHoled
  have hT := h.isTube
  have h0 := hT.isProductPart
  have he := R.toPiece.isLocalFrameOn
  have ht' := R.toPiece.isTwist
  obtain ⟨X, hX, hXx⟩ := h0.exists_isConnection he ht' ht h0.contMDiff_time.continuous isOpen_univ
    isClosed_univ subset_rfl (hS.isCritical k).1
  have hX0 (t) (y) := (hXx t trivial y).1
  have hXs (t) : sliceForm A j X t = x k := funext₂ fun i y => (hXx t trivial y).2 i
  have hE : energyDensity he X = 0 :=
    h0.energyDensity_eq_zero ht' ht hX hX0 hXs (hS.curvature_eq_zero k)
  have hF (i k x) : curvature he X i k x = 0 := by
    have h1 := sq_norm_curvature_le he X i k x
    rw [hE, Pi.zero_apply] at h1
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)))
  have hDF (l k x) : curvature H.toPiece.isLocalFrameOn (Piece.pulledForm i X) l k x = 0 :=
    hH.isPart.curvature_pulledForm_eq_zero hX (fun i k => hF i k _) l k
  obtain ⟨Q, hQ, hPQ, -⟩ := hP.exists_isProductTerm
  have hQ0 := (h0.mem_solutionsNear (he := he) ht' ht hX hX0 hXs (hS.curvature_eq_zero k) hQ
    (hS.toFun_eq_zero k)).1
  have hD := hH.isPart.isConnection_pulledForm hX
  refine ⟨Piece.pulledForm i X, ⟨hD, fun l x => ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hPQ _ X hD hX fun k x hx => ?_]
    · simpa [selfDualCurvature, selfDual, hF, hDF] using hQ0.selfDualCurvature_add l (i x)
    · refine (Piece.pulledForm_eq (hH.mfderiv_frame k x fun ⟨w, _, hw⟩ => ?_)).symm
      have h1 := (hχτ w).1
      rw [hw] at h1
      linarith
  · have h1 : energyDensity H.toPiece.isLocalFrameOn (Piece.pulledForm i X) = 0 :=
      funext fun x => by simp [energyDensity, hDF]
    exact h1 ▸ MeasureTheory.integrable_zero _ _ _
  · exact hH.exists_norm_pulledForm_le hχ hX (h0.exists_norm_le_of_sliceForm_eq
      (fun i => ((hS.isCritical k).1 i).1.continuous) hX0 hXs)
  · exact hH.isAsymptotic_pulledForm hX hF ((isAsymptotic_later hX 0).2
      (hT.isAsymptotic hB hT.exists_eq hX (fun t => hXx t trivial) hE hY))
  · simp [charge, chargeDensity, hDF]
  · exact hH.hasTrivialEnds_pulledForm hχ hX hT.card_eq hF

/-- **The degree of a tube** does not change with the hole. -/
theorem degree_eq [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N]
    {f : Fin 3 → (y : M) → TangentSpace (𝓡 3) y} {o : Manifold.Orientation (𝓡 3) N}
    {g : OrientedFrame o} {R H : TwistedHalf g.toFun B b} {τ : R.toPiece → ℝ}
    {j : OpenPartialHomeomorph (ℝ × M) R.toPiece} {i : H.toPiece → R.toPiece}
    [MeasurableSpace R.toPiece] [BorelSpace R.toPiece] [MeasurableSpace H.toPiece]
    [BorelSpace H.toPiece] (h : IsHoledTube f A c φ τ j K ε H i) (hε : ε ≤ 2)
    (Q : TwistedHalf (fun i y => -g.toFun i y) (fun y => -B y) b) {ht : IsTwist g.toFun pairTwist}
    {δ : ℝ} (hδ : Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms g.isFrame)
      (sliceOperator ht g.isFrame) (δ • ContinuousLinearMap.id ℝ _))) :
    H.degree δ = R.degree δ := by
  obtain ⟨m, χ, ψ, hχ, hχc, hH, hK⟩ := h.exists_isHoled
  rw [← R.degree_later hδ 0]
  refine hH.degree_eq h.isTube.card_eq hχ hχc (fun x => lateTime_of_nonpos ?_) Q hδ
  rw [NNReal.coe_zero, sub_zero, h.isTube.neckTime_eq]
  exact not_lt.1 fun h1 => (lineEndTime_pos_iff.1 h1).not_ge ((hK x).1.trans hε)

end FurtherProofs.PropertyP.TwistedHalf.IsHoledTube
