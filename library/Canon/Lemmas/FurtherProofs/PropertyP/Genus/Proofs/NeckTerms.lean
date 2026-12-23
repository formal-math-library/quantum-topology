/-
The terms of the loops on the neck of genus two in any frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.MovedLoops
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Proofs.MovedSystem
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TurnedLetters
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CopiesPiece
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckColumn
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Proofs.NeckSystem

/-!
# Terms on the neck of genus two

The loops on the neck of genus two give two opposite terms.  In every frame their critical points
are flat and regular, and there is one for each choice of signs.

## Main results

* `FurtherProofs.PropertyP.IsFramedNeck.exists_neckTerms_point_eq`: the terms for a profile, with
  given critical points.
* `FurtherProofs.PropertyP.IsFramedNeck.exists_neckTerms`: the terms for a profile.
* `FurtherProofs.PropertyP.IsFramedNeck.exists_hasSignLevels`: terms exist.
-/

open scoped ContDiff Manifold Quaternion
open Set Manifold MeasureTheory
open FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame matForm)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  [MulAction (Fin 2 → ℤˣ) N] {o : Manifold.Orientation (𝓡 3) N} {e f : OrientedFrame o}
  {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}
  (hN : IsFramedNeck (𝓡 3) e.toFun pairTwist d d' up low) {ht : IsTwist f.toFun pairTwist}
  {κ : ℤˣ → Fin 2 → ℝ → ℝ → ℝ} {hκ : ∀ σ, IsLoopProfile (κ σ)}

/-- **The terms of the loops in any frame** with given critical points are regular. -/
theorem IsFramedNeck.exists_neckTerms_point_eq (hκ' : IsSmallProfile (κ 1))
    (hκ0 : ∀ k t r, κ 1 k t r ≤ 0) (hκ1 : ∀ k t r, κ (-1) k t r = -κ 1 k t r) {w : ℝ}
    (hw : ∀ k, ∫ y, (hN.layer e.isFrame (hκ 1) k).weight y ∂frameVolume e.toFun = w)
    (hw' : |w| ≤ Real.pi ^ 2)
    {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}
    (hK₀ : K₀ ∈ symmOps _) {x : (Fin 3 → ℤˣ) → Form N}
    (hx : ∀ s, IsConnection (𝓡 3) pairTwist (x s))
    (hxs : ∀ s, ∃ g g', IsNeckFrame e.isFrame pairTwist d d' up low (x s) s g g') :
    ∃ T : ℤˣ → NeckTerm f.isFrame (Fin 3 → ℤˣ), HasSignLevels T ∧ ∀ σ,
      (T σ).term = (hN.term e.isFrame (hκ σ)).moved hN.isTwist ht ∧
      (∀ s, (T σ).point s = matForm (e.transition f) (x s)) ∧
      (T σ).IsRegular ht (lowStrip (Fin 2 → ℤˣ) low) K₀ ∧
      (T σ).term.IsFlatSystem (T σ).point (T σ).level := by
  have := hN.preconnectedSpace
  have : ConnectedSpace N := { toNonempty := ⟨up 0⟩ }
  choose g g' h using hxs
  have hx' : ∀ s, IsConnection (𝓡 3) pairTwist (matForm (e.transition f) (x s)) := fun s =>
    (hx s).matForm (contMDiff_transition e f) (hN.isTwist.transition_smul ht)
  have h1 : κ (-1) = fun k t r => (-1 : Fin 2 → ℝ) k * κ 1 k t r :=
    funext fun k => funext fun t => funext fun r => by simp [hκ1]
  have h2 : ∀ σ, (hN.term e.isFrame (hκ σ)).IsFlatSystem x fun s =>
      (hN.term e.isFrame (hκ σ)).level hN.isTwist 0 (hx s) := fun σ => by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · exact hN.isFlatSystem hκ' hx (fun s => ⟨_, _, h s⟩) zero_mem_symmOps hw hw' (.inr hκ0)
    · refine hN.isFlatSystem (w := -w) (h1 ▸ hκ'.const_mul fun _ => by simp) hx
        (fun s => ⟨_, _, h s⟩) zero_mem_symmOps (fun k => ?_) (by rwa [abs_neg])
        (.inl fun k t r => by rw [hκ1]; exact neg_nonneg.2 (hκ0 k t r))
      have h3 : ∀ {κ' : Fin 2 → ℝ → ℝ → ℝ} (h' : IsLoopProfile κ'),
          (κ' = fun k t r => (-1 : Fin 2 → ℝ) k * κ 1 k t r) →
            ∫ y, (hN.layer e.isFrame h' k).weight y ∂frameVolume e.toFun = -w := by
        rintro _ h' rfl
        refine (integral_congr_ae (.of_forall fun y => hN.weight_const_mul (he := e.isFrame)
          (hκ := hκ 1) (-1) k y)).trans ?_
        simp [integral_neg, hw]
      exact h3 (hκ (-1)) h1
  obtain ⟨c, hc⟩ := hN.exists_level_moved_eq (ht := ht) (hκ := hκ) hκ' hκ0 hκ1 zero_mem_symmOps hK₀
  let T (σ : ℤˣ) : NeckTerm f.isFrame (Fin 3 → ℤˣ) :=
    ⟨(hN.term e.isFrame (hκ σ)).moved hN.isTwist ht, fun s => matForm (e.transition f) (x s),
      fun s => ((hN.term e.isFrame (hκ σ)).moved hN.isTwist ht).level ht K₀ (hx' s)⟩
  have h3 : ∀ σ, (T σ).term.IsFlatSystem (T σ).point (T σ).level := fun σ =>
    (h2 σ).moved hN.isTwist ht fun s => hc σ (hx s) (hx' s) (h s)
  refine ⟨T, hN.hasSignLevels hκ' hκ0 hκ1 hx hx' (fun s => ⟨_, _, h s⟩) hK₀ (fun _ _ => rfl)
    fun _ _ => rfl, fun σ => ⟨rfl, fun s => rfl,
      ⟨SliceTerm.IsLoopSum.moved (hN.isLoopSum e.isFrame (hκ σ)) ht, (h3 σ).isNeckSystem ht
        ⟨low (columnCoord 0), 1, columnCoord 0, columnCoord_mem 0, (one_smul _ _).symm⟩,
        fun k => ?_, fun k => rfl⟩, h3 σ⟩⟩
  obtain ⟨P, π, hP⟩ := (h3 σ).isHolonomyGradient.exists_gradient_eq
  exact SliceTerm.injective_of_isRegular (P := P) (π := π) ht ((h3 σ).isCritical k).1
    (fun b hb => SliceTerm.gradientDeriv_eq hP ((h3 σ).isCritical k).1 hb) ((h3 σ).isRegular k)

/-- **The terms of the loops in any frame** are regular, and their critical points are flat. -/
theorem IsFramedNeck.exists_neckTerms (hκ' : IsSmallProfile (κ 1)) (hκ0 : ∀ k t r, κ 1 k t r ≤ 0)
    (hκ1 : ∀ k t r, κ (-1) k t r = -κ 1 k t r) {w : ℝ}
    (hw : ∀ k, ∫ y, (hN.layer e.isFrame (hκ 1) k).weight y ∂frameVolume e.toFun = w)
    (hw' : |w| ≤ Real.pi ^ 2)
    {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}
    (hK₀ : K₀ ∈ symmOps _) :
    ∃ T : ℤˣ → NeckTerm f.isFrame (Fin 3 → ℤˣ), HasSignLevels T ∧ ∀ σ,
      (T σ).term = (hN.term e.isFrame (hκ σ)).moved hN.isTwist ht ∧
      (∀ s, ∃ g g', IsNeckFrame f.isFrame pairTwist d d' up low ((T σ).point s) s g g') ∧
      (T σ).IsRegular ht (lowStrip (Fin 2 → ℤˣ) low) K₀ ∧
      (T σ).term.IsFlatSystem (T σ).point (T σ).level := by
  have := hN.preconnectedSpace
  have : ConnectedSpace N := { toNonempty := ⟨up 0⟩ }
  choose x hx h using fun s => hN.toIsGenusTwoNeck.exists_isNeckFrame_sign (he := e.isFrame)
    hN.isTwist hN.toIsNeckTwist s
  obtain ⟨T, hT, h'⟩ := hN.exists_neckTerms_point_eq (ht := ht) (hκ := hκ) hκ' hκ0 hκ1 hw hw' hK₀ hx
    fun s => ⟨_, _, h s⟩
  exact ⟨T, hT, fun σ => ⟨(h' σ).1, fun s => ⟨_, _, (h' σ).2.1 s ▸ (h s).matForm f⟩, (h' σ).2.2⟩⟩

/-- **Two opposite terms** on the neck of genus two in any frame. -/
theorem IsFramedNeck.exists_hasSignLevels (hN : IsFramedNeck (𝓡 3) e.toFun pairTwist d d' up low)
    (ht : IsTwist f.toFun pairTwist)
    {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}
    (hK₀ : K₀ ∈ symmOps _) :
    ∃ T : ℤˣ → NeckTerm f.isFrame (Fin 3 → ℤˣ), HasSignLevels T ∧ ∀ σ,
      (T σ).IsRegular ht (lowStrip (Fin 2 → ℤˣ) low) K₀ ∧
      (T σ).term.IsFlatSystem (T σ).point (T σ).level := by
  obtain ⟨κ, hκ, hκ', hκ0, w, hw0, hw⟩ := hN.exists_isLoopProfile e.isFrame
    (sq_pos_of_pos Real.pi_pos)
  obtain ⟨T, hT, h⟩ := hN.exists_neckTerms (ht := ht)
    (hκ := fun σ : ℤˣ => hκ.const_mul fun _ => ((σ : ℤ) : ℝ)) (w := w)
    (hκ'.const_mul fun _ => by simp) (fun k t r => by simpa using (hκ0 k t r).2)
    (fun k t r => by simp) (fun k => (integral_congr_ae (.of_forall fun y =>
      hN.weight_const_mul (he := e.isFrame) (hκ := hκ) (fun _ => _) k y)).trans
        (by simpa using hw k)) (by rw [abs_of_neg hw0.2]; exact neg_le.1 hw0.1) hK₀
  exact ⟨T, hT, fun σ => (h σ).2.2⟩

end FurtherProofs.PropertyP
