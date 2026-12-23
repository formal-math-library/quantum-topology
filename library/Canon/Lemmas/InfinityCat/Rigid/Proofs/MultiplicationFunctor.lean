import Canon.InfinityCat.Rigid.Proofs.InternalHom
import Canon.Lemmas.FoundationalLemmas.UnitAndTensor
import Canon.Lemmas.InfinityCat.Operators.TensorFunctorial
import Canon.Lemmas.InfinityCat.Proofs.TensorInvariance
import Canon.Lemmas.InfinityCat.TensorAdjunction

/-!
# The multiplication is the tensor product functor

Let `A` be a presentable stable symmetric monoidal infinity-category.  Its tensor product preserves
colimits in each variable, so that it is the restriction of a functor `A ⊗ A ⟶ A` that preserves
colimits, unique up to equivalence, along the exterior product.  Gaitsgory and Rozenblyum take this
functor for the multiplication in the definition of a rigid category.  The symmetric monoidal
functors `m` that are called multiplications here have it as their underlying functor.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, Chapter 1, 9.1.1.

## Main results

* `InfinityCat.SymmetricMonoidalInfinityCategory.IsMultiplication.areNaturallyEquivalent_tensor`:
  on exterior products the multiplication is the tensor product, naturally.
* `InfinityCat.SymmetricMonoidalInfinityCategory.IsMultiplication.areNaturallyEquivalent_iff`: the
  multiplication is the only functor with this property that preserves colimits.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- Two functors out of a tensor product that preserve colimits are naturally equivalent if they are
so on exterior products. -/
theorem IsStableTensorProduct.areNaturallyEquivalent {C D T E : SSet.{u}} {P : C ⊗ D ⟶ T}
    (hP : IsStableTensorProduct.{w} P) [Quasicategory E] (hEp : IsPresentable.{w} E)
    (hEs : SSet.IsStableCategory E) {f g : T ⟶ E} (hf : SSet.PreservesSmallColimits.{w} f)
    (hg : SSet.PreservesSmallColimits.{w} g) (h : AreNaturallyEquivalent (P ≫ f) (P ≫ g)) :
    AreNaturallyEquivalent f g := by
  obtain ⟨R, hR, -, -, S, hS, -⟩ := hP.2.2.2 E inferInstance hEp hEs
  let v : ∀ χ : T ⟶ E, SSet.PreservesSmallColimits.{w} χ →
      (cocontinuousFunctors.{w} T E : SSet.{u}) _⦋0⦌ := fun χ hχ =>
    ⟨homVertexEquiv T E χ, (mem_cocontinuousFunctors_iff _).2 (by rwa [Equiv.symm_apply_apply])⟩
  have hv : ∀ χ hχ, (R.app _ (v χ hχ)).1 = homVertexEquiv (C ⊗ D) E (P ≫ χ) := fun χ hχ => by
    change (biCocontinuousFunctors.{w} C D E).ι.app _ (R.app _ (v χ hχ)) = _
    rw [← NatTrans.comp_app_apply, hR, NatTrans.comp_app_apply]
    exact congrArg (fun φ => homVertexEquiv (C ⊗ D) E (P ≫ φ))
      ((homVertexEquiv T E).symm_apply_apply χ)
  have h' : ((ihom (C ⊗ D)).obj E).VertexIso (R.app _ (v f hf)).1 (R.app _ (v g hg)).1 := by
    rw [hv f hf, hv g hg]
    exact areNaturallyEquivalent_iff_vertexIso.1 h
  obtain ⟨m⟩ := nonempty_hoIso_map S (vertexIso_fullSubcomplex h')
  obtain ⟨a⟩ := vertexIso_app_of_areNaturallyEquivalent hS (v f hf)
  obtain ⟨b⟩ := vertexIso_app_of_areNaturallyEquivalent hS (v g hg)
  exact areNaturallyEquivalent_iff_vertexIso.2
    (nonempty_hoIso_map (cocontinuousFunctors.{w} T E).ι ⟨a ≪≫ m ≪≫ b.symm⟩)

namespace SymmetricMonoidalInfinityCategory

variable {A B : SymmetricMonoidalInfinityCategory.{u}} {i : Fin 2 → (A.total ⟶ B.total)}
  {m : B.total ⟶ A.total}
  {S : (underlying A.proj : SSet.{u}) ⊗ (underlying A.proj : SSet.{u}) ⟶
    (underlying A.proj : SSet.{u})}
  {T : (underlying B.proj : SSet.{u}) ⊗ (underlying B.proj : SSet.{u}) ⟶
    (underlying B.proj : SSet.{u})}

/-- The exterior product `(a, b) ↦ a ⊠ b` of a tensor square, formed with any tensor product of the
square, is the universal functor that preserves colimits in each variable. -/
theorem IsSelfTensorSquare.isStableTensorProduct (h : A.IsSelfTensorSquare.{w} B i)
    (hi : ∀ k, i k ≫ B.proj = A.proj) (hT : B.IsTensorProduct T) :
    IsStableTensorProduct.{w}
      ((underlyingMap (i 0) (hi 0) ⊗ₘ underlyingMap (i 1) (hi 1)) ≫ T) := by
  have := FoundationalLemmas.quasicategory_underlying A
  obtain ⟨-, _, T', hT', hP⟩ := h
  exact hP.of_areNaturallyEquivalent
    ((FoundationalLemmas.areNaturallyEquivalent_of_isTensorProduct hT' hT).comp_left _)

/-- **On exterior products the multiplication is the tensor product**, by a natural equivalence of
functors of two variables. -/
theorem IsMultiplication.areNaturallyEquivalent_tensor (h : A.IsMultiplication.{w} i m)
    (hi : ∀ k, i k ≫ B.proj = A.proj) (hm : m ≫ A.proj = B.proj) (hS : A.IsTensorProduct S)
    (hT : B.IsTensorProduct T) :
    AreNaturallyEquivalent
      (((underlyingMap (i 0) (hi 0) ⊗ₘ underlyingMap (i 1) (hi 1)) ≫ T) ≫ underlyingMap m hm) S := by
  have := FoundationalLemmas.quasicategory_underlying A
  have he := areNaturallyEquivalent_multiplication_inclusion h hi hm
  obtain ⟨-, hs, -, -⟩ := h
  have e := Operators.areNaturallyEquivalent_lift_comp_tensor hs hT hS
    (fst _ _ ≫ underlyingMap (i 0) (hi 0)) (snd _ _ ≫ underlyingMap (i 1) (hi 1))
  have e' := (((he 0).comp_left (fst _ _)).prod_lift ((he 1).comp_left (snd _ _))).comp_right S
  rw [Category.comp_id, Category.comp_id, lift_fst_snd, Category.id_comp] at e'
  have hl : underlyingMap (i 0) (hi 0) ⊗ₘ underlyingMap (i 1) (hi 1) =
      lift (fst _ _ ≫ underlyingMap (i 0) (hi 0)) (snd _ _ ≫ underlyingMap (i 1) (hi 1)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  rw [hl]
  simp only [Category.assoc] at e e'
  exact e.symm.trans e'

/-- **The multiplication is the functor induced by the tensor product.**  A functor from the tensor
square that preserves colimits restricts to the tensor product along the exterior product if and
only if it is naturally equivalent to the multiplication. -/
theorem IsMultiplication.areNaturallyEquivalent_iff
    (hA : A.IsPresentablyStableSymmetricMonoidal.{w}) (h : A.IsMultiplication.{w} i m)
    (hi : ∀ k, i k ≫ B.proj = A.proj) (hm : m ≫ A.proj = B.proj) (hS : A.IsTensorProduct S)
    (hT : B.IsTensorProduct T)
    {G : (underlying B.proj : SSet.{u}) ⟶ (underlying A.proj : SSet.{u})}
    (hG : SSet.PreservesSmallColimits.{w} G) :
    AreNaturallyEquivalent
        (((underlyingMap (i 0) (hi 0) ⊗ₘ underlyingMap (i 1) (hi 1)) ≫ T) ≫ G) S ↔
      AreNaturallyEquivalent G (underlyingMap m hm) := by
  have := FoundationalLemmas.quasicategory_underlying A
  have e := h.areNaturallyEquivalent_tensor hi hm hS hT
  refine ⟨fun hGS => ?_, fun hGm => (hGm.comp_left _).trans e⟩
  obtain ⟨⟨_, hAp⟩, -⟩ := hA.1
  exact (h.1.isStableTensorProduct hi hT).areNaturallyEquivalent hAp hA.2 hG h.2.choose_spec.1
    (hGS.trans e.symm)

end SymmetricMonoidalInfinityCategory

end InfinityCat
