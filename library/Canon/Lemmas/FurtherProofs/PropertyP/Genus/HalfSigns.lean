/-
The solutions on the product of a torus and a covering of the plane without insertions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.EmptyHalf
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.NeckTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.SheetSigns
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TrivialEnd

/-!
# The solutions without insertions

On the product of a torus and a covering of the plane a solution without charge is flat.  The signs
of its limit on the neck are those of a double-valued gauge transformation, and if the solution is
trivial on the ends at the zeros, then the number of the negative signs is even.

## Main results

* `FurtherProofs.PropertyP.exists_isDoubleGauge_of_mem_insertionsToward`
* `FurtherProofs.PropertyP.prod_sign_eq_one_of_mem_insertionsToward`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {k : ℕ} [NeZero k] {Z : PuncturedPlane k} {n : Fin 2 → ℤ}
  [MeasurableSpace (torusHalf Z n).toPiece] [BorelSpace (torusHalf Z n).toPiece]
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i y => -slicesFrame k i y) univ}
  {ι ϑ Φ : Type*} [Fintype ϑ] [NormedAddCommGroup Φ]
  {C : Insertions (torusHalf Z n).toPiece.frame (Fin 2 → ℤˣ) ι ϑ Φ}
  {ε : rootsOfUnity k ℂ → ℤˣ} {u : rootsOfUnity k ℂ → (Fin 3 → ℝ) → ℍ[ℝ]}
  {x : Fin 3 → HalfTori k → ℍ[ℝ]}
  {z : (Fin 4 → (torusHalf Z n).toPiece → ℍ[ℝ]) × (ι → (torusHalf Z n).toPiece)}

omit [NeZero k] in
/-- The opposite of the limit in the coordinates of the neck. -/
theorem isTurned_neg (hu : ∀ ζ, IsSignedTurn (ε ζ) (u ζ) ∧ ∀ i y,
      x i (Sheets.mk ζ (HalfTorus.mk y)) = (u ζ y)⁻¹ * fderiv ℝ (u ζ) y (Pi.single i 1)) :
    IsTurned slicePoint (fun ζ y => u ζ (-y)) (-x) := fun ζ i y => by
  have h1 := (((hu ζ).1.contDiff.differentiable (by simp) (-y)).hasFDerivAt.comp y
    (hasFDerivAt_id y).neg).fderiv
  refine Eq.trans ?_ (congrArg ((u ζ (-y))⁻¹ * ·) (DFunLike.congr_fun h1 (Pi.single i 1)).symm)
  simp [slicePoint, (hu ζ).2]

/-- **Trivial ends at the zeros**: the double-valued gauge transformations have no signs there. -/
theorem exists_isEndFrame_one {A : Fin 4 → (torusHalf Z n).toPiece → ℍ[ℝ]}
    (hA : IsConnection (𝓡 4) pairTwist A)
    (hF : ∀ i j x, curvature (torusHalf Z n).toPiece.isLocalFrameOn A i j x = 0)
    (ht : HasTrivialEnds (torusHalf Z n).toPiece.frame pairTwist (torusHalf Z n).time A) :
    ∃ b : Fin Z.card → ℝ × (Fin 3 → ℝ) → ℍ[ℝ],
      ∀ l, (Z.innerEnd l).IsEndFrame (hv := Z.isLocalFrameOn_frame) A 1 (b l) := by
  choose τ b hb using fun l => (Z.innerEnd l).exists_isEndFrame hA hF
  refine ⟨b, fun l => ?_⟩
  let _ : MeasurableSpace (torusPiece n Z.isLocalFrameOn_frame) :=
    inferInstanceAs (MeasurableSpace (torusHalf Z n).toPiece)
  have : BorelSpace (torusPiece n Z.isLocalFrameOn_frame) :=
    inferInstanceAs (BorelSpace (torusHalf Z n).toPiece)
  have h1 := (hb l).sign_eq_one hA (torusHalf Z n).contMDiff_time.continuous
    ((torusHalf Z n).time_toFun l) ht
  exact h1 ▸ hb l

variable (hu : ∀ ζ, IsSignedTurn (ε ζ) (u ζ) ∧ ∀ i y,
    x i (Sheets.mk ζ (HalfTorus.mk y)) = (u ζ y)⁻¹ * fderiv ℝ (u ζ) y (Pi.single i 1))
  (hz : z ∈ insertionsToward (torusHalf Z n).toPiece.isLocalFrameOn
    (0 : Perturbation (I := 𝓡 4) _ pairTwist) hf (fun y => -slicesTurn n y) (torusHalf Z n).neck C
      (-x) 0)
include hu hz

/-- **A double-valued gauge transformation** carries the trivial connection to a transform of a
solution without charge.  On the neck it does not depend on the time, and its signs there are those
of the limit. -/
theorem exists_isDoubleGauge_of_mem_insertionsToward :
    ∃ g ∈ gaugeGroup (𝓡 4) pairTwist, ∃ w, IsDoubleGauge (torusHalf Z n).toPiece.frame pairTwist w 0
      (gaugeTransform (torusHalf Z n).toPiece.frame g z.1) ∧ ∀ ζ, ∃ u, IsSignedTurn (ε ζ) u ∧
        ∀ t y, 2 ≤ t → w ((torusHalf Z n).neck (t, slicePoint ζ y)) = u y ∨
          w ((torusHalf Z n).neck (t, slicePoint ζ y)) = -u y :=
  exists_isDoubleGauge_neck hz.1.isConnection (hz.1.curvature_eq_zero_of_charge hz.2.2.2.1)
    (fun ζ => (hu ζ).1.neg) (isTurned_neg hu) hz.2.2.1

/-- **The signs of the limit** of a solution without charge which is trivial on the ends at the
zeros. -/
theorem prod_sign_eq_one_of_mem_insertionsToward [Fintype (rootsOfUnity k ℂ)]
    (ht : HasTrivialEnds (torusHalf Z n).toPiece.frame pairTwist (torusHalf Z n).time z.1) :
    ∏ ζ, ε ζ = 1 := by
  have hA := hz.1.isConnection
  have hF := hz.1.curvature_eq_zero_of_charge hz.2.2.2.1
  choose σ a ha using fun ζ => (Z.outerEnd ζ).exists_isEndFrame hA hF
  obtain ⟨b, hb⟩ := exists_isEndFrame_one hA hF ht
  rw [← sign_eq_of_isAsymptotic ha (fun ζ => (hu ζ).1.neg) (isTurned_neg hu) hz.2.2.1]
  exact PuncturedPlane.prod_sign_eq_one hA hF ha hb

end FurtherProofs.PropertyP
