/-
The blob complex is not contractible if all fields with the same boundary value are identified.
-/
import Canon.Lemmas.StatementNotions.PLBlobTensorProduct.Augmentation

/-!
# A blob complex that is not contractible

## Main results

* `FurtherNotions.BlobComplex.isEmpty_homotopy_sumZero`: identify all fields that have the same boundary
  value; then the blob complex is not contractible if there are fields.
-/

open CategoryTheory MonoidalCategory PLBlob LocalRelations

universe w

noncomputable section

namespace FurtherNotions.BlobComplex

variable (K : Type w) [CommRing K] [Nontrivial K]

/-- The unit complex is not contractible. -/
theorem isEmpty_homotopy_unit :
    IsEmpty (Homotopy (𝟙 (𝟙_ (ChainComplex (ModuleCat.{w} K) ℕ))) 0) := by
  refine ⟨fun h => ?_⟩
  let e := HomologicalComplex.singleObjXSelf (.down ℕ) 0 (ModuleCat.of K K)
  have h0 : e.hom = 0 := by
    have h1 := h.comm 0
    rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add,
      HomologicalComplex.zero_f, add_zero] at h1
    exact (Category.id_comp _).symm.trans ((congrArg (· ≫ e.hom) (h1.trans Limits.comp_zero)).trans
      Limits.zero_comp)
  have h1 : 𝟙 (ModuleCat.of K K) = 0 := e.inv_hom_id.symm.trans (by rw [h0, Limits.comp_zero])
  exact one_ne_zero (α := K) (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) 1)

/-- The blob complex is **not contractible** if all fields with the same boundary value are
identified. -/
theorem isEmpty_homotopy_sumZero {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)}
    {C : Set (S.Field X.boundary)} {x : S.Field X} (hx : S.bd x ∈ C) :
    IsEmpty (Homotopy (𝟙 ((sumZero S K).blobComplex C)) 0) := by
  obtain ⟨ε, hε⟩ := exists_coefficientSum K C
  refine ⟨fun h => (isEmpty_homotopy_unit K).false ?_⟩
  have := (h.compLeft ((sumZero S K).ofField C x)).compRight ε
  simpa [hε x hx] using this

end FurtherNotions.BlobComplex

end
