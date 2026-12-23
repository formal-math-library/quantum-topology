/-
The change between two complex frames along a map converges where the map tends to a cylinder.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Invariant

/-!
# Limits of changes of frame

Along a map two complex frames of one almost complex structure differ by a family of complex linear
maps.  If the frames do not see the scale of covectors, the family has a limit at every end where
the map tends to a cylinder: the family that belongs to the cylinder.

## Main results

* `KnotContact.FramedTarget.exists_gauge_limit`
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact.FramedTarget

variable {T T₁ : FramedTarget}

/-- The inverse frame of an invariant target is invariant. -/
theorem IsComplex.inverse_scaleFibre (hT : T.IsComplex) (hi : T.IsInvariant) {c : ℝ} (hc : 0 < c)
    {y : Phase} (hy : y.2 ≠ 0) (v : Phase) :
    (T.frame (scaleFibre c y)).inverse (scaleFibre c v) = (T.frame y).inverse v := by
  rw [(hT.isInvertible (x := scaleFibre c y) (smul_ne_zero hc.ne' hy)).inverse_apply_eq,
    (hi c y hc hy).2, (hT.isInvertible hy).self_apply_inverse]

/-- **The limit of a change of frame.**  It is enough that `Φ` is the change of frame far out. -/
theorem exists_gauge_limit (hT : T.IsComplex) (hT₁ : T₁.IsComplex) (h : T.acs = T₁.acs)
    (hi : T.IsInvariant) (hi₁ : T₁.IsInvariant) {u U : ℂ → Phase} {κ x σ R : ℝ}
    (hU : IsCylinderMap U κ) (hσ : σ = 1 ∨ σ = -1)
    (hu : ContDiffOn ℝ ∞ (fun w => u (x + Complex.exp w)) {w ∈ endStrip | R ≤ σ * w.re})
    (ha : IsAsymptoticToCylinder u x σ U) {Φ : ℂ → Vec →L[ℂ] Vec} {N : ℝ}
    (hΦ : ∀ w ∈ endStrip, N < σ * w.re → (u (x + Complex.exp w)).2 ≠ 0 ∧ ∀ ζ,
      T₁.frame (u (x + Complex.exp w)) ζ = T.frame (u (x + Complex.exp w))
        (Φ (x + Complex.exp w) ζ)) :
    ∃ G : ℝ → Vec →L[ℂ] Vec, ContDiffOn ℝ ∞ G (Icc 0 Real.pi) ∧
      (∀ θ ∈ Icc 0 Real.pi, Function.Bijective (G θ)) ∧
        IsExpDecaying σ fun w => Φ (x + Complex.exp w) - G w.im := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (ContinuousLinearMap.restrictScalarsₗ ℂ Vec Vec ℝ ℝ) (LinearMap.ker_eq_bot.2 fun _ _ h =>
      ContinuousLinearMap.ext fun v => DFunLike.congr_fun h v)
  let A (y : Phase) : Vec →L[ℂ] Vec :=
    g.toContinuousLinearMap ((T.frame y).inverse.comp (T₁.frame y))
  -- a change of frame is given by `A`
  have hA {y : Phase} (hy : y.2 ≠ 0) {B : Vec →L[ℂ] Vec}
      (hB : ∀ ζ, T₁.frame y ζ = T.frame y (B ζ)) : B = A y := by
    have h1 : B.restrictScalars ℝ = (T.frame y).inverse.comp (T₁.frame y) :=
      ContinuousLinearMap.ext fun ζ => by
        rw [ContinuousLinearMap.comp_apply, hB, (hT.isInvertible hy).inverse_apply_self]
        rfl
    exact (LinearMap.congr_fun hg B).symm.trans (congrArg g h1)
  obtain ⟨Ψ, hΨs, hΨ⟩ := exists_gauge hT hT₁ h (x := (Fin.elim0 : Fin 0 → ℝ)) (u := U)
    hU.1.contDiffOn fun z _ => hU.2.1 z
  have hθ : ∀ θ ∈ Icc 0 Real.pi, (θ * Complex.I : ℂ) ∈ puncturedHalf (Fin.elim0 : Fin 0 → ℝ) :=
    fun θ hθ => ⟨by simpa using hθ.1, fun i => i.elim0⟩
  refine ⟨fun θ => Ψ (θ * Complex.I), hΨs.comp
    (Complex.ofRealCLM.contDiff.mul contDiff_const).contDiffOn hθ, fun θ h => (hΨ _ (hθ θ h)).1, ?_⟩
  refine (isExpDecaying_comp (G := A) ?_ (fun c y hc hy => ?_) hU hσ hu ha).congr
    (R := N) fun w hw hR => ?_
  · exact g.toContinuousLinearMap.contDiff.comp_contDiffOn
      ((hT.contDiffOn_inverse contDiffOn_id fun _ h => h).clm_comp hT₁.contDiffOn_frame)
  · refine congrArg g (ContinuousLinearMap.ext fun ζ => ?_)
    rw [ContinuousLinearMap.comp_apply, (hi₁ c y hc hy).2, hT.inverse_scaleFibre hi hc hy]
    rfl
  · exact congrArg₂ _ (hA (hΦ w hw hR).1 (hΦ w hw hR).2) (hA (hU.2.1 _) (hΨ _ (hθ _ hw)).2.1)

end KnotContact.FramedTarget

end
