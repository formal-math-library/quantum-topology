/-
Multiplication of jets by bounded functions is the multiplication operator of the Sobolev space.
-/
import Canon.Lemmas.Manifold.JetCutoff
import Canon.Published2.FrameSobolev

/-!
# Multiplication operators on the Sobolev space

The proofs multiply jets of class `L²₁` by a smooth function that is bounded with its derivatives
along the frame.  This is the official multiplication operator on the Sobolev space `L²₁`.

## Main result

* `Published2.Links.FrameSobolev.jetSmul_eq`: the two operators are equal.
-/

open MeasureTheory Set
open scoped Manifold ContDiff

namespace Published2.Links.FrameSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] {ι : Type*} [Fintype ι]
  {e : ι → (x : M) → TangentSpace I x} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Almost everywhere the official product of a function with a jet is given by the rule of
Leibniz. -/
theorem coeFn_mulLeft [CompleteSpace V] (he : IsLocalFrameOn I E ∞ e univ) {θ : M → ℝ}
    (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (h : ∃ C, ∀ x, |θ x| ≤ C ∧ ∀ i, |Manifold.frameDeriv e i θ x| ≤ C)
    (J : Manifold.frameSobolevJets V he) :
    (Published2.FrameSobolev.mulLeft he θ hθ h J).1 =ᵐ[Manifold.frameVolume e] fun x =>
      (θ x • (J.1 x).1, fun i => θ x • (J.1 x).2 i + Manifold.frameDeriv e i θ x • (J.1 x).1) := by
  simp only [Published2.FrameSobolev.mulLeft, LinearMap.mkContinuousOfExistsBound_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  generalize_proofs
  exact MemLp.coeFn_toLp ‹_›

/-- The multiplication of jets by a smooth function that is bounded with its derivatives along the
frame is the official multiplication operator on the Sobolev space. -/
theorem jetSmul_eq [FiniteDimensional ℝ V] [CompleteSpace V] (he : IsLocalFrameOn I E ∞ e univ)
    {θ : M → ℝ} (hθ : Manifold.IsBoundedCutoff e θ) :
    Manifold.jetSmul (V := V) he hθ =
      Published2.FrameSobolev.mulLeft he θ hθ.contMDiff hθ.exists_bound :=
  ContinuousLinearMap.ext fun J => Subtype.ext <| Lp.ext <|
    (Manifold.coeFn_jetSmul he hθ J).trans (coeFn_mulLeft he hθ.contMDiff hθ.exists_bound J).symm

end Published2.Links.FrameSobolev
