/-
Two nondegenerate braided fusion categories over super vector spaces.
-/
import Canon.HigherFusion.FusionTwo.Classification.SVectNondegenerate
import Canon.Lemmas.ShortProofs.HigherFusion.ToricCell
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.SuperModels

/-!
# Examples of braided fusion categories with Müger centre `sVect`

* `HigherFusion.SVectNondegenerate.ofSuperVec k`: super vector spaces.
* `HigherFusion.SVectNondegenerate.ofToric h2`: their product with the toric code.
* `HigherFusion.SVectNondegenerate.exists_cell_ofToric`: a non-trivial automorphism of the identity
  of the latter.
* `HigherFusion.parity_line_ne_id`: the parity is not the identity on the odd line.
-/

noncomputable section

namespace HigherFusion

open CategoryTheory MonoidalCategory TensorCat

namespace SVectNondegenerate

/-- Super vector spaces, identified with their own Müger centre. -/
def ofSuperVec (k : Type 1) [Field k] : SVectNondegenerate k where
  carrier := (SuperVec k).1
  isFusion := show IsFusion k (SuperVec k).1 from VecG.isFusion
  embedding := 𝟭 _
  embedding_linear := ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  essImage_embedding := by
    rw [show mugerCenter (SuperVec k).1 = ⊤ from VecG.mugerCenter_sVec k]
    ext X
    exact ⟨fun _ => trivial, fun _ => ⟨X, ⟨Iso.refl X⟩⟩⟩

variable {k : Type 1} [Field k]

/-- The product of super vector spaces and the toric code, identified by the first factor. -/
def ofToric (h2 : (2 : k) ≠ 0) : SVectNondegenerate k where
  carrier := VecG k (groupCohomology.mulAbelianCocycles₃.toCocycle (VecG.sVecToricCocycle k))
  isFusion := VecG.isFusion
  embedding := VecG.pushforward (VecG.sVecToSVecToric k).toCocycleHom
  braided := VecG.pushforward_braided _
  embedding_linear := ⟨VecG.pushforward_additive .., VecG.pushforward_linear ..,
    VecG.pushforward_sVecToSVecToric_full k, VecG.pushforward_faithful ..⟩
  essImage_embedding := VecG.essImage_sVecToSVecToric k h2

/-- A non-trivial automorphism of the identity that is trivial on super vector spaces. -/
theorem exists_cell_ofToric (h2 : (2 : k) ≠ 0) :
    ∃ θ : 𝟭 (ofToric h2).carrier ≅ 𝟭 (ofToric h2).carrier, NatTrans.IsMonoidal θ.hom ∧
      (∀ e, θ.hom.app ((ofToric h2).embedding.obj e) = 𝟙 _) ∧ θ.hom ≠ 𝟙 _ :=
  ShortProofs.HigherFusion.exists_cell_toric k h2

end SVectNondegenerate

/-- The parity is not the identity on the odd line. -/
theorem parity_line_ne_id {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    (parity k).natIso.hom.app (VecG.single k _ (Multiplicative.ofAdd 1)) ≠ 𝟙 _ := by
  intro h
  have h' := congrArg (fun f => VecG.mat f PUnit.unit PUnit.unit) h
  have h₁ : paritySign k (Multiplicative.ofAdd 1) = 1 := h'
  rw [paritySign, toAdd_ofAdd, VecG.zsign_one, Units.val_neg, Units.val_one] at h₁
  refine h2 ?_
  linear_combination -h₁

end HigherFusion

end
