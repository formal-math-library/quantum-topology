/-
Linearised equations of curves seen in affine coordinates with scaled covectors.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Reparametrise
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Naturality
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.SignedDisc

/-!
# Curves seen at another scale

Near a building a disc is seen in affine coordinates, with its covectors multiplied by a number.
Where the targets match, its linearised equation is the same there.

## Main definition

* `KnotContact.FramedTarget.MatchesAt F L G s y`: multiplication of the covectors by `s` carries the
  data of `F` to those of `G` near `y`.

## Main results

* `KnotContact.FramedTarget.MatchesAt.potential_eq`,
  `KnotContact.FramedTarget.MatchesAt.boundaryFrame_eq`,
  `KnotContact.FramedTarget.MatchesAt.inverse_frame`
-/

open Set Filter Topology
open KnotContact.Compactness (fibreScaling)

noncomputable section

namespace KnotContact.FramedTarget

/-- Near the point `y` multiplication of the covectors by `s` carries the structure and the frames
of `F` to those of `G`, those of the boundary along `L`. -/
def MatchesAt (F : FramedTarget) (L : Set Phase) (G : FramedTarget) (s : ℝ) (y : Phase) : Prop :=
  ∀ᶠ x in 𝓝 y, (∀ v, G.acs (scaleFibre s x) (scaleFibre s v) = scaleFibre s (F.acs x v)) ∧
    (∀ ζ, G.frame (scaleFibre s x) ζ = scaleFibre s (F.frame x ζ)) ∧
      (x ∈ L → ∀ e, G.boundary (scaleFibre s x) e = scaleFibre s (F.boundary x e))

variable {F G : FramedTarget} {L : Set Phase} {s : ℝ} {y : Phase}

/-- Targets that do not see the scale match themselves at all scales. -/
theorem IsConic.matchesAt (h : F.IsConic L) (hs : 0 < s) (hy : y.2 ≠ 0) : F.MatchesAt L F s y := by
  filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds hy] with x hx
  exact ⟨(h.1 s x hs hx).1, (h.1 s x hs hx).2, fun hL => h.2 s hs x hL⟩

/-- Every target matches itself. -/
theorem matchesAt_one (F : FramedTarget) (L : Set Phase) (y : Phase) : F.MatchesAt L F 1 y := by
  have h : scaleFibre 1 = id := funext fun x => by simp [scaleFibre]
  exact .of_forall fun x => by simp [h]

/-- Where a target agrees with one that does not see the scale, it matches this at all scales. -/
theorem AgreesOn.matchesAt {S : Set Phase} (h : F.AgreesOn L G S) (hG : G.IsConic L) (hs : 0 < s)
    (hS : S ∈ 𝓝 y) (hy : y.2 ≠ 0) : F.MatchesAt L G s y := by
  filter_upwards [hS, hG.matchesAt hs hy] with x hx hx'
  obtain ⟨h1, h2, h3⟩ := h x hx
  exact ⟨h1 ▸ hx'.1, h2 ▸ hx'.2.1, fun hL => h3 hL ▸ hx'.2.2 hL⟩

namespace MatchesAt

variable (h : F.MatchesAt L G s y)

include h

/-- The vectors of a frame at matching points. -/
theorem inverse_frame (hF : F.IsComplex) (hG : G.IsComplex) (hs : 0 < s) (hy : y.2 ≠ 0)
    (v : Phase) : (G.frame (scaleFibre s y)).inverse (scaleFibre s v) = (F.frame y).inverse v := by
  have hy' : (scaleFibre s y).2 ≠ 0 := smul_ne_zero hs.ne' hy
  refine (hG.isInvertible hy').inverse_apply_eq.2 ?_
  rw [h.self_of_nhds.2.1, (hF.isInvertible hy).self_apply_inverse]

/-- The boundary condition at matching points. -/
theorem boundaryFrame_eq (hF : F.IsComplex) (hG : G.IsComplex) (hs : 0 < s) (hy : y.2 ≠ 0)
    (hL : y ∈ L) : (G.frame (scaleFibre s y)).inverse.comp (G.boundary (scaleFibre s y)) =
      (F.frame y).inverse.comp (F.boundary y) :=
  ContinuousLinearMap.ext fun e =>
    (congrArg _ (h.self_of_nhds.2.2 hL e)).trans (h.inverse_frame hF hG hs hy _)

end MatchesAt

/-- The derivative of a curve in an affine coordinate, with scaled covectors. -/
theorem _root_.KnotContact.hasFDerivWithinAt_scaleFibre_affine {u : ℂ → Phase} {α β : ℝ} {z : ℂ}
    (hα : 0 < α) (hu : DifferentiableWithinAt ℝ u upperHalf (β + α * z)) (s : ℝ) :
    HasFDerivWithinAt (fun w : ℂ => scaleFibre s (u (β + α * w)))
      ((fibreScaling s).comp (α • fderivWithin ℝ u upperHalf (β + α * z))) upperHalf z := by
  have h1 : HasFDerivWithinAt (fun w : ℂ => (β + α * w : ℂ)) (α • ContinuousLinearMap.id ℝ ℂ)
      upperHalf z := by
    refine (((hasFDerivAt_id z).const_mul (α : ℂ)).const_add (β : ℂ)).hasFDerivWithinAt.congr_fderiv
      ?_
    ext v
    simp
  refine ((fibreScaling s).hasFDerivAt.comp_hasFDerivWithinAt z
    (hu.hasFDerivWithinAt.comp z h1 fun w hw => ?_)).congr_fderiv ?_
  · have := mul_nonneg hα.le hw
    simpa [upperHalf] using this
  · ext v <;> simp

/-- The term of order zero where the targets match. -/
theorem MatchesAt.potential_eq (hF : F.IsComplex) (hG : G.IsComplex) (hs : 0 < s) {u : ℂ → Phase}
    {α β : ℝ} {z : ℂ} (hα : 0 < α) (hz : z ∈ upperHalf) (h : F.MatchesAt L G s (u (β + α * z)))
    (hu : DifferentiableWithinAt ℝ u upperHalf (β + α * z)) (hy : (u (β + α * z)).2 ≠ 0)
    (hJ : fderivWithin ℝ u upperHalf (β + α * z) 1 +
      F.acs (u (β + α * z)) (fderivWithin ℝ u upperHalf (β + α * z) Complex.I) = 0) :
    G.potential (fun w => scaleFibre s (u (β + α * w))) z = α • F.potential u (β + α * z) := by
  have hz' : (β + α * z : ℂ) ∈ upperHalf := by
    have := mul_nonneg hα.le hz
    simpa [upperHalf] using this
  have hy' : (scaleFibre s (u (β + α * z))).2 ≠ 0 := smul_ne_zero hs.ne' hy
  have h1 := hasFDerivWithinAt_scaleFibre_affine hα hu s
  have hf : ∀ x, fderiv ℝ (scaleFibre s) x = fibreScaling s := fun x => (fibreScaling s).fderiv
  have h2 := zeroTerm_comp (L := scaleFibre s) hF hG hy hy' (fibreScaling s).contDiff.contDiffAt
    (h.mono fun x hx => ContinuousLinearMap.ext fun v => by rw [hf]; exact hx.1 v)
    (h.mono fun x hx => ContinuousLinearMap.ext fun v => by rw [hf]; exact hx.2.1 v)
    (A := α • fderivWithin ℝ u upperHalf (β + α * z)) (by
      simp only [smul_apply, map_smul, ← smul_add, hJ, smul_zero])
  rw [hf] at h2
  rw [FramedTarget.potential_eq, FramedTarget.potential_eq,
    hG.termOn_eq (uniqueDiffOn_upperHalf z hz) h1.differentiableWithinAt hy',
    hF.termOn_eq (uniqueDiffOn_upperHalf _ hz') hu hy,
    h1.fderivWithin (uniqueDiffOn_upperHalf z hz)]
  refine h2.trans ?_
  simp only [zeroTerm, smul_apply, map_smul, ContinuousLinearMap.comp_smul]
  ext ζ
  simp [smul_add]

/-- The velocities where the targets match. -/
theorem MatchesAt.inverse_fderivWithin (hF : F.IsComplex) (hG : G.IsComplex) (hs : 0 < s)
    {u : ℂ → Phase} {α β : ℝ} {z : ℂ} (hα : 0 < α) (hz : z ∈ upperHalf)
    (h : F.MatchesAt L G s (u (β + α * z)))
    (hu : DifferentiableWithinAt ℝ u upperHalf (β + α * z)) (hy : (u (β + α * z)).2 ≠ 0) (a : ℂ) :
    (G.frame (scaleFibre s (u (β + α * z)))).inverse
        (fderivWithin ℝ (fun w => scaleFibre s (u (β + α * w))) upperHalf z a) =
      α • (F.frame (u (β + α * z))).inverse (fderivWithin ℝ u upperHalf (β + α * z) a) := by
  rw [(hasFDerivWithinAt_scaleFibre_affine hα hu s).fderivWithin (uniqueDiffOn_upperHalf z hz),
    ← map_smul]
  exact h.inverse_frame hF hG hs hy (α • fderivWithin ℝ u upperHalf (β + α * z) a)

end KnotContact.FramedTarget

end
