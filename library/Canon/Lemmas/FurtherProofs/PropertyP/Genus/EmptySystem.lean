/-
The solutions on the product of a torus and a covering of the plane without insertions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.HalfSigns
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LaterNumber
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckSystemUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.TrivialSolution
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.SignedTransform

/-!
# The system of solutions without insertions

On the product of a torus and a covering of the plane the solutions without insertions which are
trivial on the ends at the zeros are transforms of the trivial connection by signed fields.  The
neck starts later twice, as in unions of other halves.

## Main results

* `FurtherProofs.PropertyP.isRegularData_later_later_torusHalf`: the data.
* `FurtherProofs.PropertyP.exists_isSolutionSystem_torusHalf`: the solutions.
-/

open scoped Manifold ContDiff NNReal Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

attribute [local instance] isEmpty_fin_length_nil

variable {k : ℕ} [NeZero k] {Z : PuncturedPlane k} {n : Fin 2 → ℤ}
  {R : TwistedHalf (fun i y => -slicesFrame k i y) (fun y => -slicesTurn n y) fun _ => unitI}
  {b b' : ℝ≥0} (hR : R = ((torusHalf Z n).later b).later b') [MeasurableSpace R.toPiece]
  [BorelSpace R.toPiece] [MeasurableSpace (HalfTori k)] [BorelSpace (HalfTori k)]
  {hf' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i y => -slicesFrame k i y) univ}
  {ϑ : Type} [Fintype ϑ] (C : Insertions R.toPiece.frame (Fin 2 → ℤˣ)
    (Fin ([] : List (Place R.toPiece)).length) ϑ ℂ)

include hR

/-- **The product of a torus and a covering of the plane** is in general position. -/
theorem isRegularData_later_later_torusHalf {κ : Type*} (x : κ → Fin 3 → HalfTori k → ℍ[ℝ])
    (m : ℝ) : R.IsRegularData ((0 : SliceTerm (isLocalFrameOn_slicesFrame k) pairTwist).reverse hf')
      univ x (fun _ => m) m [] 0 C := by
  subst hR
  exact (((torusHalf Z n).later b).later b').isRegularData_nil smul_mem_connectedComponent_halfTori
    (fun _ => rfl) (fun _ _ => rfl) x m C fun hC _ hB hB' hF z =>
      (isRegularInsertion_torusHalf Z n hC hB hB' hF z (isComplexField_torusHalf Z n)).1

variable {x : (rootsOfUnity k ℂ → ℤˣ) → Fin 3 → HalfTori k → ℍ[ℝ]} {a : ℝ}

/-- **The solutions without insertions** on the product of a torus and a covering of the plane. -/
theorem exists_isSolutionSystem_torusHalf
    (hS : (0 : SliceTerm (isLocalFrameOn_slicesFrame k) pairTwist).IsNeckSystem univ x fun _ => a)
    (hx1 : x 1 = 0)
    (hxu : ∀ ε, ∃ u : rootsOfUnity k ℂ → (Fin 3 → ℝ) → ℍ[ℝ], ∀ ζ, IsSignedTurn (ε ζ) (u ζ) ∧
      ∀ i y, x ε i (Sheets.mk ζ (HalfTorus.mk y)) = (u ζ y)⁻¹ * fderiv ℝ (u ζ) y (Pi.single i 1))
    (hRc : ∀ U : Set R.toPiece, IsClopen U → U.Nonempty → ∃ y ∈ U, 1 < R.endTime y) :
    ∃ G : (rootsOfUnity k ℂ → ℤˣ) → Finset ((Fin 4 → R.toPiece → ℍ[ℝ]) ×
        (Fin ([] : List (Place R.toPiece)).length → R.toPiece)),
      R.IsSolutionSystem hf' (fun ε => -x ε) (fun _ => -a) (-a) 0 C G ∧
      R.HasRegularLimit 0 C 0 0 0 isEmptyElim ∧
      (∃ z ∈ G 1, HasTrivialEnds R.toPiece.frame pairTwist R.time z.1) ∧
      ∀ ε, ∀ z ∈ G ε, HasTrivialEnds R.toPiece.frame pairTwist R.time z.1 → ∏ᶠ ζ, ε ζ = 1 ∧
        ∃ w, IsSignedField (𝓡 4) pairTwist univ w ∧
          (∀ ζ, ∃ v, IsSignedTurn (ε ζ) v ∧ ∀ t y, 0 < t →
            w (R.neck (t, slicePoint ζ y)) = v y ∨ w (R.neck (t, slicePoint ζ y)) = -v y) ∧
          IsGaugeEquivalent R.toPiece.frame pairTwist z.1
            (signedTransform R.toPiece.frame w 0) := by
  have hdata := isRegularData_later_later_torusHalf hR (hf' := hf') C (fun ε => -x ε) (-a)
  have hS' := hS.neg (hf' := hf') SliceTerm.reverse_toFun_neg
  have ht := isHalfTorusUnion_slicePoint (k := k).isTwist
  obtain ⟨G, hG⟩ := hdata.exists_finset_insertionsToward hS' ht hRc
  have h1 : (0, isEmptyElim) ∈ insertionsToward R.toPiece.isLocalFrameOn
      (0 : Perturbation (I := 𝓡 4) _ pairTwist) hf' (fun y => -slicesTurn n y) R.neck C (-x 1)
        0 := by
    rw [hx1, neg_zero]
    exact TwistedHalf.zero_mem_insertionsToward
  have h2 := fun ε => hG ε 0 (by simp)
  refine ⟨G, fun ε r hr => hG ε r (by simpa using hr),
    TwistedHalf.hasRegularLimit_zero (hdata.isCountData.isQuietHalf ht hS'.isQuietSystem hRc)
      (hdata.isRegularInsertion (k := 1) (b := 0) (by simp) h1), ?_, fun ε z hz hze => ?_⟩
  · obtain ⟨w, ⟨hw, h3, -⟩, -⟩ := (h2 1).2 _ h1
    exact ⟨w, hw, (TwistedHalf.hasTrivialEnds_congr h3 R.contMDiff_time.continuous).2
      (hasTrivialEnds_zero _)⟩
  · let _ := Fintype.ofFinite (rootsOfUnity k ℂ)
    obtain ⟨u, hu⟩ := hxu ε
    obtain ⟨h3, h4, h5, h6⟩ := (h2 ε).1 z hz
    subst hR
    have hz' : z ∈ insertionsToward (torusHalf Z n).toPiece.isLocalFrameOn
        (0 : Perturbation (I := 𝓡 4) _ pairTwist) hf' (fun y => -slicesTurn n y)
          (torusHalf Z n).neck C (-x ε) 0 :=
      ⟨h3, h4, (TwistedHalf.isAsymptotic_later (L := torusHalf Z n) h3.isConnection b).1
        ((TwistedHalf.isAsymptotic_later (L := (torusHalf Z n).later b) h3.isConnection b').1 h5),
          h6⟩
    obtain ⟨g, hg, w, hw, hwn⟩ := exists_isDoubleGauge_of_mem_insertionsToward hu hz'
    refine ⟨(finprod_eq_prod_of_fintype _).trans
      (prod_sign_eq_one_of_mem_insertionsToward hu hz' hze), w, hw.isSignedField, fun ζ => ?_, g,
        hg, hw.signedTransform_eq.symm⟩
    obtain ⟨v, hv, hwv⟩ := hwn ζ
    exact ⟨v, hv, fun t y ht => by
      rw [TwistedHalf.later_neck, TwistedHalf.later_neck]
      exact hwv _ y (by linarith [b.2, b'.2])⟩

end FurtherProofs.PropertyP
