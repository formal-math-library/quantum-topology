import Canon.Bridge.Proofs.Export.Invariant.SplitSetting
import Canon.Other.Proofs.Lemmas.Category.Center.Projector
import Canon.Published3.Category.CentralExpectationHom

/-!
# The conditional expectation onto the Drinfeld centre

Let `C` be a pivotal category with a finite splitting family `S` of simple objects, whose unit
object is simple.  The proofs sum the loops of the objects `S i` around a morphism `f` between
objects of the Drinfeld centre, with an arbitrary isomorphism `ψ i` of `S i` with its double dual
and with the right trace of its inverse as weight.  The choice of `ψ i` does not matter, and the sum
is the official conditional expectation `Published3.centralExpectation`, multiplied by the dimension
of `C`.

## Main results

* `Published3.Links.CentralExpectation.average_eq_smul`: the two operators on morphisms of `C`.
* `Published3.Links.CentralExpectation.averageHom_eq_smul`: the two maps to the morphisms of the
  Drinfeld centre.
-/

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso)

namespace Published3.Links.CentralExpectation

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]

/-- A loop closed with a multiple of an isomorphism `φ` is that multiple of the loop closed with
`φ`. -/
theorem loopVia_of_hom_eq_smul {A B U : C} {ψ φ : U ≅ ((Uᘁ)ᘁ : C)} {c : k}
    (h : ψ.hom = c • φ.hom) (f : A ⊗ U ⟶ B ⊗ U) :
    Canon.loopVia ψ f = c • Canon.loopVia φ f := by
  simp [Canon.loopVia, Canon.evalVia, h]

variable [PivotalCategoryB C]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A loop closed with the pivotal isomorphism is the partial trace of the pivotal category. -/
theorem loopVia_pivotalIso {A B U : C} (f : A ⊗ U ⟶ B ⊗ U) :
    Canon.loopVia (pivotalIso U) f =
      @Pivotal.rightPartialTrace C _ _ U (Uᘁ : C) _ (PivotalCategoryB.leftDualPairing U) _ _ f :=
  rfl

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The right trace of the inverse of the pivotal isomorphism is the dimension. -/
theorem rightQuantumTrace_pivotalIso (U : C) :
    Canon.rightQuantumTrace (pivotalIso U).inv = PivotalCategoryB.dim U := by
  simp [Canon.rightQuantumTrace, PivotalCategoryB.dim, PivotalCategoryB.leftTrace]

variable {ι : Type*} {S : ι → C}

/-- The weighted loop of a simple object does not depend on the isomorphism with its double dual. -/
theorem smul_loopVia (hS : IsSplittingFamily k S) (h1 : IsSimpleObject k (𝟙_ C)) (i : ι)
    (ψ : S i ≅ (((S i)ᘁ)ᘁ : C)) {δ : k} (hδ : Canon.rightQuantumTrace ψ.inv = δ • 𝟙 (𝟙_ C))
    {A B : C} (f : A ⊗ S i ⟶ B ⊗ S i) :
    δ • Canon.loopVia ψ f =
      PivotalCategoryB.scalarDim k (S i) • Canon.loopVia (pivotalIso (S i)) f := by
  obtain ⟨c, hc⟩ := hS.exists_smul_id_eq i (ψ.hom ≫ (pivotalIso (S i)).inv)
  have h : ψ.hom = c • (pivotalIso (S i)).hom := by
    rw [← cancel_mono (pivotalIso (S i)).inv, ← hc]
    simp
  have h' : (pivotalIso (S i)).inv = c • ψ.inv := by
    rw [← cancel_epi ψ.hom, ← hc]
    simp
  have hd : PivotalCategoryB.scalarDim k (S i) • 𝟙 (𝟙_ C) = (c * δ) • 𝟙 (𝟙_ C) := by
    refine (endScalar_smul_id_eq h1 (PivotalCategoryB.dim (S i))).trans ?_
    rw [← rightQuantumTrace_pivotalIso, h', Canon.rightQuantumTrace_smul, hδ, smul_smul]
  rw [loopVia_of_hom_eq_smul h, smul_smul, mul_comm,
    ← smul_left_injective k h1.id_ne_zero hd]

variable [Fintype ι]

/-- **The conditional expectation onto the Drinfeld centre.**  The weighted sum of loops around a
morphism `f` that the proofs use is the official conditional expectation of `f`, multiplied by the
dimension of `C`, whatever isomorphisms `ψ i` of the simple objects with their double duals close
the loops. -/
theorem average_eq_smul (hS : IsSplittingFamily k S) (h1 : IsSimpleObject k (𝟙_ C))
    (hC : PivotalCategoryB.categoryDim k S ≠ 0) (ψ : ∀ i, S i ≅ (((S i)ᘁ)ᘁ : C)) {δ : ι → k}
    (hδ : ∀ i, Canon.rightQuantumTrace (ψ i).inv = δ i • 𝟙 (𝟙_ C)) {X Y : DrinfeldCenter C}
    (f : (DrinfeldCenter.forget C).obj X ⟶ (DrinfeldCenter.forget C).obj Y) :
    Canon.DrinfeldCenter.average (C := C) S ψ δ (X := X) (Y := Y) f =
      PivotalCategoryB.categoryDim k S • centralExpectation k S X Y f := by
  refine Eq.trans ?_ (smul_inv_smul₀ hC _).symm
  exact Finset.sum_congr rfl fun i _ => smul_loopVia hS h1 i (ψ i) (hδ i) _

/-- **The conditional expectation with values in the Drinfeld centre.**  The morphism of the centre
that the proofs make of the weighted sum of loops around `f` is the official one, multiplied by the
dimension of `C`. -/
theorem averageHom_eq_smul (hS : IsSplittingFamily k S) (h1 : IsSimpleObject k (𝟙_ C))
    (hC : PivotalCategoryB.categoryDim k S ≠ 0) (ψ : ∀ i, S i ≅ (((S i)ᘁ)ᘁ : C)) {δ : ι → k}
    (hδ : ∀ i, Canon.rightQuantumTrace (ψ i).inv = δ i • 𝟙 (𝟙_ C)) {X Y : DrinfeldCenter C}
    (f : (DrinfeldCenter.forget C).obj X ⟶ (DrinfeldCenter.forget C).obj Y) :
    (Canon.DrinfeldCenter.averageHom (C := C) (Export.isSplittingFamily_toOther hS) h1.id_ne_zero hδ
        (X := X) (Y := Y) f : X ⟶ Y) =
      PivotalCategoryB.categoryDim k S • centralExpectationHom hS h1 X Y f :=
  DrinfeldCenter.hom_ext (average_eq_smul hS h1 hC ψ hδ f)

end Published3.Links.CentralExpectation
