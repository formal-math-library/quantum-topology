/-
The numbers of solutions of a family over an orbifold, for other sets and coordinates of parameters
and in other frames.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Along
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CoordinateChange
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FrameSystems

/-!
# The numbers of solutions of families over orbifolds

The solutions of a family of equations are counted with signs.  Their number does not change if the
parameters are restricted to those of the solutions of dimension zero, and in other coordinates of
the parameters it changes by a sign.  It is the same in the frames of another metric.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem.number_univ_eq`: fewer parameters.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem.number_comp`: other coordinates.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem.IsInFrames.number_eq`: other frames.
-/

open Set Filter
open FurtherProofs.InstantonKnot (basisSign basisSign_refl)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {Q : Perturbation F} {r : κ → ℕ}
  {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs} (σ : W.SignSystem Q r d o₀)
  {Λ Λ' : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ'] {P : Family F Λ}
  (hP : P.IsOver W Q)

/-- The number of solutions, if those of dimension zero lie over `U`. -/
theorem number_univ_eq [Finite κ] (hN : ∀ k, (N k).IsMorse) {U : Set Λ}
    (h : P.HasDimensionsAlong W (𝓟 Uᶜ) 1) (x : ∀ k, (N k).CriticalClass) :
    σ.number hP univ x = σ.number hP U x := by
  have h1 := eventually_principal.1 (h.eventually hN hP.toIsCylindrical)
  refine σ.number_congr hP fun z hz hz0 => ⟨fun _ => ?_, fun _ => trivial⟩
  by_contra hU
  exact absurd (h1 _ hU z ⟨hz.1, hz.2, hz0⟩ rfl) (by norm_num)

/-- **The number of solutions in other coordinates** of the parameters. -/
theorem number_comp (e : Λ' ≃L[ℝ] Λ) (U : Set Λ) (x : ∀ k, (N k).CriticalClass) :
    σ.number (hP.comp e.contDiff) (e ⁻¹' U) x = basisSign e * σ.number hP U x := by
  classical
  have h1 := ((σ.isCoherent hP).isInvariant x).number_change e (.refl ℝ Unit) (C := fun _ _ => ())
    (F.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const) U
  rw [basisSign_refl, mul_one] at h1
  refine Eq.trans ?_ h1
  refine congrArg (Problem.number _ _) (funext₂ fun z L =>
    dite_congr rfl (fun h => ?_) fun _ => rfl)
  exact (σ.sign_eq hP (hP.comp e.contDiff) (P.agreesAt_comp _ _).symm x h _).symm

variable {σ} {G : T.Stretch} {hG : ∀ x, 0 < W.time x → G.toFun x = 1}
  {σ' : (W.inFrames hG).SignSystem (Q.inFrames W hG) r d o₀}

/-- **The numbers of solutions in the frames of another metric.** -/
theorem IsInFrames.number_eq (h : σ'.IsInFrames hG σ)
    (hP' : (P.inFrames W hG).IsOver (W.inFrames hG) (Q.inFrames W hG)) (hPG : P.IsStraightFrom G)
    (U : Set Λ) (x : ∀ k, (N k).CriticalClass) : σ'.number hP' U x = σ.number hP U x := by
  have h1 : ((P.inFrames W hG).problem fun _ _ => ()).Coincides
      ((P.inFrames W hG).problem fun _ _ => ()) := ⟨rfl, rfl, fun _ _ _ => rfl⟩
  exact ((h1.number_eq_mul (o := σ'.signs hP' x) (h hP hP' hPG x)).trans (one_mul _)).trans
    (σ.number_stretch hP _ _ hG U x)

end FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem
