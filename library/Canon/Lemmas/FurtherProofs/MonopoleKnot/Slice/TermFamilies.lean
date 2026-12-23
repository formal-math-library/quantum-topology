/-
The linear part of the monopole equations on a three-manifold whose metric moves.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Solvable
import Canon.Lemmas.SeibergWitten.Compactness.FrameFamily
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Terms of order zero for families of metrics

In a frame, the linear part of the monopole equations is a system of first order with constant
symbol.  Only its term of order zero depends on the frame.  It depends smoothly on it.

## Main result

* `FurtherProofs.MonopoleKnot.contMDiff_sliceTerm_family`
-/

open scoped ContDiff Manifold Quaternion
open Set Manifold
open SeibergWitten (direction imQ)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] {f : W → Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (hf : ∀ t, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (f t) univ)

/-- The terms of order zero of a smooth family of frames are smooth in the parameter and the
point. -/
theorem contMDiff_sliceTerm_family (hA : ∀ i j, ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun p : W × Y => frameMatrix he (f p.1) p.2 i j)
    {u : W → (y : Y) → TangentSpace (𝓡 3) y}
    (hn : ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : W × Y => direction (hf p.1) (u p.1) p.2) :
    ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞
      fun p : W × Y => sliceTerm (u p.1) 0 (hf p.1) p.2 := by
  refine contMDiff_clm_of_apply fun v => tripleValue.contMDiff.comp ?_
  set w := valueTriple v
  have hN : ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : W × Y => imQ (direction (hf p.1) (u p.1) p.2) :=
    SeibergWitten.imQCLM.contMDiff.comp hn
  have hdN (i : Fin 3) := SeibergWitten.contMDiff_frameDeriv_family' he hA i
    (F := fun t y => imQ (direction (hf t) (u t) y)) hN
  have hc := SeibergWitten.contMDiff_structureFunction_family he hf hA
  have hs := SeibergWitten.contMDiff_spinCoeff_family he hf hA
  have hmul {p q : W × Y → ℍ[ℝ]} (hp : ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ p)
      (hq : ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ q) :
      ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => p x * q x :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hp hq
  have hhalf {p : W × Y → ℍ[ℝ]} (hp : ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ p) :
      ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => (1 / 2 : ℝ) • p x :=
    ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hp
  have h : ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ∞ fun p : W × Y =>
      (∑ i, SeibergWitten.clifford (Pi.single i 1) ((1 / 2 : ℝ) •
        (SeibergWitten.spinCoeff (hf p.1) i p.2 * w.1) - (1 / 2 : ℝ) • (w.1 *
          frameDeriv (f p.1) i (fun y => imQ (direction (hf p.1) (u p.1) y)) p.2 *
            imQ (direction (hf p.1) (u p.1) p.2))),
        fun k => ∑ m, structureFunction (hf p.1) (k + 1) (k + 2) m p.2 * w.2.1 m,
        -2 * ∑ i, frameDivergence (hf p.1) i p.2 * w.2.1 i) := by
    refine ContMDiff.prodMk_space (.sum fun i _ => hmul contMDiff_const ((hhalf (hmul (hs i)
      contMDiff_const)).sub (hhalf (hmul (hmul contMDiff_const (hdN i)) hN)))) (.prodMk_space
        (contMDiff_pi_space.2 fun k => .sum fun m _ => (hc _ _ m).mul contMDiff_const)
          (contMDiff_const.mul (.sum fun i _ => (ContMDiff.sum fun j _ => hc j i j).mul
            contMDiff_const)))
  refine h.congr fun p => ?_
  have h0 (v : Fin 3 → ℝ) : SeibergWitten.clifford v 0 = 0 := mul_zero _
  change SeibergWitten.linearizationSymbol (hf p.1) (u p.1) p.2 _ _ (w, 0) = _
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · simp [SeibergWitten.linearizationSymbol, SeibergWitten.linearizationSpinor,
      SeibergWitten.dirac, SeibergWitten.spinorDeriv, SeibergWitten.clifford,
      SeibergWitten.spinorSMul]
  · simp [SeibergWitten.linearizationSymbol, SeibergWitten.linearizationForm,
      SeibergWitten.quadraticPolar_im, h0, SeibergWitten.spinorInner, SeibergWitten.spinorSMul]
  · simp [SeibergWitten.linearizationSymbol, SeibergWitten.linearizationFunction,
      SeibergWitten.spinorInner, SeibergWitten.spinorSMul]

end FurtherProofs.MonopoleKnot
