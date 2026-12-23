/-
The cohomology of degree one of the trivial connection on the Hantzsche–Wendt manifold.
-/
import Canon.Lemmas.Gauge.Stabilizer
import Canon.Lemmas.Gauge.TorusCohomology
import Canon.Lemmas.Manifold.HantzscheWendtDeRham

/-!
# The cohomology of degree one of the trivial connection on the Hantzsche–Wendt manifold

For a group `G` inside a finite-dimensional algebra and the trivial connection on the
Hantzsche–Wendt manifold, a closed flat three-manifold with first Betti number zero, the
cohomology of degree one of the covariant derivative complex vanishes: every closed one-form
with values in the Lie algebra is the derivative of a function with values in the Lie algebra.

## Main results

* `Gauge.subsingleton_twistedCohomology_one_trivial_hantzscheWendt`: `H^1` of the trivial
  connection on the Hantzsche–Wendt manifold is zero.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

open Manifold

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- For the trivial connection on the Hantzsche–Wendt manifold, and a group inside a
finite-dimensional algebra, the cohomology of degree one vanishes: every closed one-form with
values in the Lie algebra is the derivative of a function with values in the Lie algebra. -/
theorem subsingleton_twistedCohomology_one_trivial_hantzscheWendt [FiniteDimensional ℝ 𝔸] :
    Subsingleton ((Connection.trivial (𝓡 3) HantzscheWendt G).twistedCohomology 1) := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  rw [Connection.subsingleton_twistedCohomology_succ_iff]
  intro η hη hd
  rw [Connection.covariantExtDeriv_trivial] at hd
  obtain ⟨f, hf, hfη⟩ := HantzscheWendt.exists_extDeriv_eq hη.1 hd
  -- project the primitive to the span of the Lie algebra
  obtain ⟨P₀, hP₀⟩ :=
    Submodule.ClosedComplemented.of_finiteDimensional (Submodule.span ℝ (lieAlgebra G))
  set P : 𝔸 →L[ℝ] 𝔸 := (Submodule.span ℝ (lieAlgebra G)).subtypeL.comp P₀ with hP
  have hPid : ∀ X ∈ Submodule.span ℝ (lieAlgebra G), P X = X := fun X hX =>
    congrArg Subtype.val (hP₀ ⟨X, hX⟩)
  set f' : HantzscheWendt → 𝔸 := fun Q => P (f Q) with hf'
  have hf'sm : ContMDiff (𝓡 3) 𝓘(ℝ, 𝔸) ∞ f' := P.contMDiff.comp hf
  refine ⟨fun Q : HantzscheWendt => ContinuousAlternatingMap.constOfIsEmpty ℝ
    (TangentSpace (𝓡 3) Q) (Fin 0) (f' Q),
    ⟨(Manifold.isSmoothForm_constOfIsEmpty_iff f').mpr hf'sm, fun Q _ => (P₀ (f Q)).2⟩, ?_⟩
  rw [Connection.covariantExtDeriv_trivial]
  funext Q
  refine ContinuousAlternatingMap.ext fun w => ?_
  have hw : w = ![w 0] := by
    funext j
    fin_cases j
    rfl
  rw [hw]
  have hfd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, 𝔸) f Q := (hf Q).mdifferentiableAt (by simp)
  have hcomp : HasMFDerivAt (𝓡 3) 𝓘(ℝ, 𝔸) f' Q (P.comp (mfderiv (𝓡 3) 𝓘(ℝ, 𝔸) f Q)) :=
    (P.hasMFDerivAt (x := f Q)).comp Q hfd.hasMFDerivAt
  have h1 : Manifold.extDeriv (𝓡 3) (fun Q : HantzscheWendt =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 3) Q) (Fin 0) (f' Q)) Q
      ![w 0] = P (Manifold.extDeriv (𝓡 3) (fun Q : HantzscheWendt =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 3) Q) (Fin 0) (f Q)) Q
        ![w 0]) := by
    rw [Manifold.extDeriv_constOfIsEmpty_apply f' Q hcomp.mdifferentiableAt (w 0),
      Manifold.extDeriv_constOfIsEmpty_apply f Q hfd (w 0), hcomp.mfderiv]
    rfl
  rw [h1, hfη, hPid _ (hη.2 Q ![w 0])]

end Gauge

end
