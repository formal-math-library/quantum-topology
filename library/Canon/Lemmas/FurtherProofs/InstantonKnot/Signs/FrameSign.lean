/-
The signs of bases under isomorphisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BasisSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SeveralEquations

/-!
# Signs of bases

Isomorphisms and bases have signs in the chosen bases of spaces.  An isomorphism changes the sign of
a basis by its own sign.

## Main result

* `FurtherProofs.InstantonKnot.frameSign_eq_basisSign_mul`
-/

open Module

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **The sign of the image of a basis.** -/
theorem frameSign_eq_basisSign_mul {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {n : ℕ}
    {b : Basis (Fin n) ℝ V} {c : Basis (Fin n) ℝ W} {f : V ≃L[ℝ] W} (h : ∀ i, f (b i) = c i) :
    frameSign c = basisSign f * frameSign b := by
  obtain rfl : b.map f.toLinearEquiv = c := Basis.eq_of_apply_eq h
  obtain rfl := (finrank_eq_card_basis b).trans (Fintype.card_fin n)
  have h1 := DFunLike.congr_fun (((finBasis ℝ W).reindex
    (finCongr f.finrank_eq.symm)).det.eq_smul_basis_det ((finBasis ℝ V).map f.toLinearEquiv))
      (⇑(b.map f.toLinearEquiv))
  rw [AlternatingMap.smul_apply, smul_eq_mul, Basis.det_map] at h1
  have h2 := congrArg (fun x : ℝ => (SignType.sign x : ℤ)) h1
  simp only [sign_mul, SignType.coe_mul] at h2
  refine h2.trans (congrArg₂ _ ?_ ?_)
  · change _ = (SignType.sign ((finBasis ℝ W).det
      (((finBasis ℝ V).map f.toLinearEquiv).reindex (finCongr f.finrank_eq))) : ℤ)
    rw [Basis.det_reindex, Basis.coe_reindex]
    rfl
  · have h3 : ⇑f.toLinearEquiv.symm ∘ ⇑(b.map f.toLinearEquiv) = b := by
      ext i
      simp
    rw [h3]
    rfl

end FurtherProofs.InstantonKnot
