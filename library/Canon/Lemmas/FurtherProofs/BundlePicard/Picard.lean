/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Scheme
import Canon.Lemmas.ClassicalLanglands.FormalDiscAtPoint.Laurent
import Canon.Lemmas.FurtherProofs.BasicBundle.Disc
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.LineCover
import Canon.Lemmas.FurtherProofs.BasicBundle.VacuumModule
import Canon.Lemmas.FurtherProofs.BundlePicard.BasicExponent
import Canon.Lemmas.FurtherProofs.BundlePicard.CocycleExponent
import Canon.Lemmas.FurtherProofs.BundlePicard.LineFrames
import Canon.Lemmas.FurtherProofs.BundlePicard.LongRoot
import Canon.Lemmas.FurtherProofs.BundlePicard.PowerIso

/-!
# The line bundles on the stack of bundles

Every line bundle on the stack of bundles of a simple simply connected group on a curve is a power
of a root of determinant bundles or the inverse of a power.

## Main results

* `FurtherNotions.IsDeterminantRoot.exists_iso_tensorPow`
* `FurtherNotions.IsDeterminantRoot.nonempty_iso`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra TensorProduct
open ClassicalLanglands StackVerlinde StackVerlinde.Bridge

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A smooth projective curve has a point with a uniformiser. -/
theorem StackVerlinde.Bridge.exists_isUniformizerAt (X : Over (Spec (CommRingCat.of ℂ)))
    [IsSmoothProjectiveCurve X.hom] :
    ∃ (x : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ X) (t : _), IsUniformizerAt x t := by
  have := CurveBridge.isIntegral X.hom
  have := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨z, hz⟩ : (closedPoints X.left).Nonempty := by
    rw [← closure_nonempty_iff, closure_closedPoints]
    exact ⟨genericPoint X.left, trivial⟩
  obtain ⟨⟨p, hp⟩, -⟩ := (pointEquivClosedPoint X.hom).surjective ⟨z, hz⟩
  let x : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ X := Over.homMk p hp
  have := CurveBridge.isDomain_stalk X.hom (ratPointImage x)
  have := CurveBridge.isDiscreteValuationRing_stalk X.hom (isClosed_singleton_ratPointImage x)
  exact ⟨x, AlgebraicGeometry.exists_isUniformizerAt x⟩

open HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FiniteType ℂ H]
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum ℂ H ι X Y}
  {Z : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve Z.hom]
  {M L : StackModule (Bun.toBase (C := Z) (G := (Spec (.of H)).asOver (Spec (.of ℂ))))}
  [ConnectedSpace (PrimeSpectrum H)] [LieAlgebra.IsSimple ℂ (PointDerivation ℂ H)]
  [Module.Finite ℤ X] (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤)
  {I : Type} [Fintype I] [DecidableEq I] {A : LieAlgebra.AffineDatum I (PointDerivation ℂ H)}
  (hA : ∀ a, ∃ c : I → ℤ, c ≠ 0 ∧ ∀ i, ⁅A.gen.h i, D.rootVector a⁆ = c i • D.rootVector a)

include hD hA in
/-- **Every line bundle is a power of a root of determinant bundles** or the inverse of a power. -/
theorem FurtherNotions.IsDeterminantRoot.exists_iso_tensorPow
    (hL : FurtherNotions.IsDeterminantRoot Z A.form L) (hM : M.IsLineBundle) :
    ∃ m : ℕ, Nonempty (M ≅ L.tensorPow m) ∨
      Nonempty (M.tensor (L.tensorPow m) ≅ L.tensorPow 0) := by
  have : Algebra.FinitePresentation ℂ H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨x, t, ht⟩ := exists_isUniformizerAt Z
  obtain ⟨P, L₀, l, hP, hL₀, hl, hLC⟩ := BasicBundle.Theta.exists_twoChartCover_line x
  obtain ⟨E, -⟩ := exists_disc ht hP
  obtain ⟨i, hi⟩ := exists_long_root (D := D)
  obtain ⟨N⟩ := D.nonempty_vacuumModule (hκ := A.form_inv) (hκs := A.form_symm) hA rfl 1
  have hκ₀ : A.form ≠ 0 := fun h => by simpa [h] using A.form_E_F
  obtain ⟨τ, e, h⟩ := WordCocycle.exists_isFrame (D := D) (C := P) hM
  obtain ⟨τ', e', h'⟩ := WordCocycle.exists_isFrame (D := D) (C := P) hL.1
  obtain ⟨n, hn⟩ := τ.exists_hasExponent E i
  obtain ⟨n', hn', hn''⟩ := h'.hasExponent hD hA hL hL₀ hl hLC E hi
  -- the unit of the cocycle of `M` is a power of that of `L`
  have h1 {w w' : List (ι × ℂ ⊗[ℂ] P.toTwoChartCurve.A)} {u₀ u₁}
      (hw : P.toTwoChartCurve.Carries u₀ u₁ (D.word w) (D.word w')) :
      τ.unit w w' u₀ u₁ = τ'.unit w w' u₀ u₁ ^ (n * n') := by
    have h2 := congrArg (· ^ n') (hn.unit_zpow hD one_ne_zero hκ₀ N hi hn'' hw)
    simp only [← zpow_mul] at h2
    rwa [show n' * n' = 1 by obtain rfl | rfl := hn' <;> norm_num, zpow_one] at h2
  refine ⟨(n * n').natAbs, (Int.natAbs_eq (n * n')).imp (fun hm => ?_) fun hm => ?_⟩
  · exact h.nonempty_iso hD hM hL.1 h' E fun hw => by
      rw [h1 hw, hm, zpow_natCast, Int.natAbs_natCast]
  · exact h.nonempty_tensor_iso hD hM hL.1 h' E fun hw => by
      rw [h1 hw, hm, zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast, inv_mul_cancel]

include hD hA in
/-- **Two roots of determinant bundles for one form are isomorphic.** -/
theorem FurtherNotions.IsDeterminantRoot.nonempty_iso (hL : FurtherNotions.IsDeterminantRoot Z A.form L)
    (hM : FurtherNotions.IsDeterminantRoot Z A.form M) : Nonempty (L ≅ M) := by
  have : Algebra.FinitePresentation ℂ H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨x, t, ht⟩ := exists_isUniformizerAt Z
  obtain ⟨P, L₀, l, hP, hL₀, hl, hLC⟩ := BasicBundle.Theta.exists_twoChartCover_line x
  obtain ⟨E, -⟩ := exists_disc ht hP
  obtain ⟨i, hi⟩ := exists_long_root (D := D)
  obtain ⟨N⟩ := D.nonempty_vacuumModule (hκ := A.form_inv) (hκs := A.form_symm) hA rfl 1
  obtain ⟨τ, e, h⟩ := WordCocycle.exists_isFrame (D := D) (C := P) hL.1
  obtain ⟨τ', e', h'⟩ := WordCocycle.exists_isFrame (D := D) (C := P) hM.1
  obtain ⟨n, hn, hτ⟩ := h.hasExponent hD hA hL hL₀ hl hLC E hi
  have hτ' : τ'.HasExponent E i n := fun hpz => by
    obtain ⟨n', -, hn'⟩ := h'.hasExponent hD hA hM hL₀ hl hLC E hi
    obtain rfl : n' = n := by
      exact_mod_cast (h'.coe_exponent hD hA hM hL₀ hl hLC hn' hpz).trans
        (h.coe_exponent hD hA hL hL₀ hl hLC hτ hpz).symm
    exact hn' hpz
  have h1 := h.nonempty_iso hD hL.1 hM.1 h' E (n := 1) fun hw => by
    have h2 := hτ.unit_zpow hD one_ne_zero (fun h => by simpa [h] using A.form_E_F) N hi hτ' hw
    obtain rfl | rfl := hn <;> simpa using h2
  rwa [← hL.1.class_eq_iff (hM.1.tensorPow 1), hM.1.class_tensorPow, pow_one,
    hL.1.class_eq_iff] at h1

end
