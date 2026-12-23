/-
Scalar endomorphisms of simple objects pass to Deligne products and to monoidal opposites.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.SplitPureTensors
import Canon.Lemmas.TensorCat.Dual.MonoidalOppositeCat
import Canon.TensorCat.TC.Product

/-!
# Split products

If the simple objects of two finite categories have scalar endomorphisms then so do those of
their Deligne tensor product, and those of a monoidal opposite.

* `FusionFieldTheory.Dualizable.exists_eq_smul_id_of_isDeligneTensorProduct`: Deligne products.
* `FusionFieldTheory.Dualizable.exists_eq_smul_id_product`: products of tensor categories.
* `FusionFieldTheory.Dualizable.exists_eq_smul_id_mop`: monoidal opposites.
-/

namespace FusionFieldTheory.Dualizable

open CategoryTheory CategoryTheory.Limits MonoidalOpposite TensorCat

universe w v u

variable {k : Type w} [Field k]

section Deligne

variable {M : Type (v + 1)} [Category.{v} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
variable {N : Type (v + 1)} [Category.{v} N] [Preadditive N] [Linear k N] [IsFiniteAbelian k N]
variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]

/-- If the simple objects of both factors have scalar endomorphisms, so do those of a Deligne
tensor product. -/
theorem exists_eq_smul_id_of_isDeligneTensorProduct {T : M ⥤ N ⥤ P}
    (hT : IsDeligneTensorProduct k T)
    (hM : ∀ S : M, Simple S → ∀ x : S ⟶ S, ∃ c : k, x = c • 𝟙 S)
    (hN : ∀ S : N, Simple S → ∀ x : S ⟶ S, ∃ c : k, x = c • 𝟙 S) (X : P) (hX : Simple X)
    (x : X ⟶ X) : ∃ c : k, x = c • 𝟙 X := by
  obtain ⟨S, S', hS, hS', ⟨e⟩⟩ := exists_simple_iso_of_scalar_endomorphisms hT hN X
  obtain ⟨a, ha⟩ := hT.abelian
  subst ha
  obtain ⟨ε, -⟩ := hT.exists_linearEquiv_hom S S S' S'
  have h₁ : Module.finrank k (S ⟶ S) = 1 :=
    finrank_eq_one (𝟙 S) (id_nonzero S) fun f => (hM S hS f).imp fun c h => h.symm
  have h₂ : Module.finrank k (S' ⟶ S') = 1 :=
    finrank_eq_one (𝟙 S') (id_nonzero S') fun f => (hN S' hS' f).imp fun c h => h.symm
  have h : Module.finrank k (X ⟶ X) = 1 := by
    rw [← (Linear.homCongr k e e).finrank_eq, ← ε.finrank_eq, Module.finrank_tensorProduct, h₁,
      h₂]
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (𝟙 X) (id_nonzero X)).1 h x
  exact ⟨c, hc.symm⟩

end Deligne

variable {C D E : FinTensorCat.{w, w, w + 1} k}

/-- If the simple objects of two finite tensor categories have scalar endomorphisms, so do those
of their product. -/
theorem exists_eq_smul_id_product (T : FinTensorCat.Product C D E)
    (hC : ∀ S : C.carrier, Simple S → ∀ x : S ⟶ S, ∃ c : k, x = c • 𝟙 S)
    (hD : ∀ S : D.carrier, Simple S → ∀ x : S ⟶ S, ∃ c : k, x = c • 𝟙 S) (X : E.carrier)
    (hX : Simple X) (x : X ⟶ X) : ∃ c : k, x = c • 𝟙 X :=
  exists_eq_smul_id_of_isDeligneTensorProduct T.isDeligneTensorProduct hC hD X hX x

/-- If the simple objects of a finite tensor category have scalar endomorphisms, so do those of
its monoidal opposite. -/
theorem exists_eq_smul_id_mop
    (hC : ∀ S : C.carrier, Simple S → ∀ x : S ⟶ S, ∃ c : k, x = c • 𝟙 S) (X : C.mop.carrier)
    (hX : Simple X) (x : X ⟶ X) : ∃ c : k, x = c • 𝟙 X := by
  let _ : Preadditive C.carrierᴹᵒᵖ := mopPreadditiveStructure C.carrier
  let _ : Linear k C.carrierᴹᵒᵖ := mopLinearStructure C.carrier k
  let F : C.mop.carrier ⥤ C.carrier := (unmopEquiv C.carrier).functor
  have : F.Additive := unmopFunctor_additive C.carrier
  have : F.Linear k := unmopFunctor_linear C.carrier k
  have : F.IsEquivalence := (unmopEquiv C.carrier).isEquivalence_functor
  have : Simple (F.obj X) := simple_obj F X
  obtain ⟨c, hc⟩ := hC (F.obj X) this (F.map x)
  exact ⟨c, F.map_injective (by rw [hc, F.map_smul, F.map_id])⟩

end FusionFieldTheory.Dualizable
