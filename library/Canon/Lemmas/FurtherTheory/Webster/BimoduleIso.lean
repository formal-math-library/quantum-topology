import Canon.FoamCategories.Webster.DerivedTensor
import Canon.Lemmas.FloerLinks.Webster.BimoduleTensor
import Canon.Lemmas.GradedModule.SimpleQuotient

/-!
# Isomorphic bimodules in Webster's derived tensor products

The quotients of a graded ring by the homogeneous parts of two sets of relations are isomorphic as
soon as two elements of degree `0` take each set into the left ideal of the other and are inverse
modulo these ideals. Over a tensor product of two algebras such an isomorphism is one of bimodules,
and isomorphic bimodules have the same derived tensor products.

## Main definitions

* `FurtherTheory.Webster.partsIdeal`: the left ideal of the homogeneous parts of a set.
* `FurtherTheory.Webster.mulRight`: multiplication from the right by an element of degree `0`.

## Main results

* `FurtherTheory.Webster.nonempty_quotObj_iso`: the isomorphism of two quotients.
* `FurtherTheory.Webster.nonempty_bimoduleOfLeft_iso`,
  `FurtherTheory.Webster.nonempty_bimoduleOfLeftSwap_iso`: the isomorphisms of bimodules.
* `FurtherTheory.Webster.isDerivedTensor_of_iso`: isomorphic bimodules have the same derived tensor
  products.
-/

universe u v w

open CategoryTheory MulOpposite FoamCat.Webster KLR KLR.CupCap QuantumGroup

namespace FurtherTheory.Webster

section Graded

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜] {R R' : Set A}

variable (𝒜) in
/-- The left ideal of the homogeneous parts of a set. -/
abbrev partsIdeal (R : Set A) : Submodule A (GradedModuleCatB.regular 𝒜) :=
  Submodule.span A {y : GradedModuleCatB.regular 𝒜 | ∃ z, z ∈ R ∧ ∃ n,
    y = GradedModule.component (GradedModuleCatB.regular 𝒜).isInternal n z}

variable (𝒜 R) in
/-- It is homogeneous. -/
theorem isHomogeneous_partsIdeal :
    (GradedModuleCatB.regular 𝒜).IsHomogeneous (partsIdeal 𝒜 R) :=
  GradedModuleCatB.isHomogeneous_span (by
    rintro y ⟨z, -, n, rfl⟩
    exact ⟨n, GradedModule.component_mem _ n z⟩)

/-- It contains the left ideal of the set. -/
theorem mem_partsIdeal {z : A} (hz : z ∈ Submodule.span A R) : z ∈ partsIdeal 𝒜 R := by
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s, hs⟩ :=
      GradedModule.exists_sum_component (GradedModuleCatB.regular 𝒜).isInternal y
    exact Eq.subst (motive := fun t => t ∈ partsIdeal 𝒜 R) hs
      (Submodule.sum_mem _ fun n _ => Submodule.subset_span ⟨y, hy, n, rfl⟩)
  | zero => exact zero_mem (partsIdeal 𝒜 R)
  | add _ _ _ _ h h' => exact add_mem (S := Submodule A (GradedModuleCatB.regular 𝒜)) h h'
  | smul c _ _ h => exact Submodule.smul_mem (partsIdeal 𝒜 R) c h

/-- Multiplication from the right by an element of degree `0`. -/
noncomputable def mulRight (U : A) (hU : U ∈ 𝒜 0) :
    GradedModuleCatB.regular 𝒜 ⟶ GradedModuleCatB.regular 𝒜 :=
  GradedModuleCatB.ofLinearMap
    (M := GradedModuleCatB.regular 𝒜) (N := GradedModuleCatB.regular 𝒜)
    (LinearMap.toSpanSingleton A A U) fun n (x : A) hx => by
      have := SetLike.mul_mem_graded (show x ∈ 𝒜 n from hx) hU
      rwa [add_zero] at this

/-- If it takes a set into the left ideal of another, it takes the homogeneous parts there. -/
theorem mulRight_mem {U : A} (hU : U ∈ 𝒜 0) (h : ∀ z ∈ R, z * U ∈ Submodule.span A R')
    (z : GradedModuleCatB.regular 𝒜) (hz : z ∈ partsIdeal 𝒜 R) :
    (mulRight U hU).1 z ∈ partsIdeal 𝒜 R' := by
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, hz, n, rfl⟩ := hy
    have hz' := mem_partsIdeal (𝒜 := 𝒜) (h z hz)
    exact Eq.subst (motive := fun t => t ∈ partsIdeal 𝒜 R')
      (GradedModuleCatB.component_hom_apply (mulRight U hU) n z)
      ((GradedModuleCatB.isHomogeneous_iff_component_mem _).1
        (isHomogeneous_partsIdeal 𝒜 R') n _ hz')
  | zero => rw [map_zero]; exact zero_mem _
  | add y y' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c y _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

/-- Two elements of degree `0` that take each of two sets to the left ideal of the other and are
inverse modulo these ideals make the quotients isomorphic. -/
theorem nonempty_quotObj_iso {U U' : A} (hU : U ∈ 𝒜 0) (hU' : U' ∈ 𝒜 0)
    (h : ∀ z ∈ R, z * U ∈ Submodule.span A R') (h' : ∀ z ∈ R', z * U' ∈ Submodule.span A R)
    (hinv : U * U' - 1 ∈ Submodule.span A R) (hinv' : U' * U - 1 ∈ Submodule.span A R') :
    Nonempty (GradedModuleCatB.quotObj _ (isHomogeneous_partsIdeal 𝒜 R) ≅
      GradedModuleCatB.quotObj _ (isHomogeneous_partsIdeal 𝒜 R')) := by
  have key : ∀ {M : Set A} {V V' : A}, V * V' - 1 ∈ Submodule.span A M → ∀ x : A,
      (x * V * V' - x : A) ∈ partsIdeal 𝒜 M := fun {M V V'} hV x => by
    have hV' := mem_partsIdeal (𝒜 := 𝒜) hV
    have := (partsIdeal 𝒜 M).smul_mem x hV'
    change (x * (V * V' - 1) : A) ∈ partsIdeal 𝒜 M at this
    rwa [mul_sub, mul_one, ← mul_assoc] at this
  exact ⟨GradedModuleCatB.quotObjDesc _ _
      (mulRight U hU ≫ GradedModuleCatB.quotObjπ _ (isHomogeneous_partsIdeal 𝒜 R'))
      fun z hz => (Submodule.Quotient.mk_eq_zero _).2 (mulRight_mem hU h z hz),
    GradedModuleCatB.quotObjDesc _ _
      (mulRight U' hU' ≫ GradedModuleCatB.quotObjπ _ (isHomogeneous_partsIdeal 𝒜 R))
      fun z hz => (Submodule.Quotient.mk_eq_zero _).2 (mulRight_mem hU' h' z hz),
    GradedModuleCatB.hom_ext_apply fun x => by
      induction x using Submodule.Quotient.induction_on with
      | H x => exact (Submodule.Quotient.eq _).2 (key hinv x),
    GradedModuleCatB.hom_ext_apply fun x => by
      induction x using Submodule.Quotient.induction_on with
      | H x => exact (Submodule.Quotient.eq _).2 (key hinv' x)⟩

end Graded

section Bimodule

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]

/-- Isomorphic graded modules over `A ⊗ B` are isomorphic bimodules. -/
theorem nonempty_bimoduleOfLeft_iso (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)
    {N N' : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)} (e : N ≅ N') :
    Nonempty (bimoduleOfLeft ψ hψ N ≅ bimoduleOfLeft ψ hψ N') := by
  let f : ∀ {M M' : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)}, (M ⟶ M') →
      (bimoduleOfLeft ψ hψ M ⟶ bimoduleOfLeft ψ hψ M') := fun f =>
    ⟨f.1.toAddMonoidHom, fun _ _ => f.1.map_smul _ _, fun _ _ => f.1.map_smul _ _,
      fun z _ hx => f.2 z _ hx⟩
  exact ⟨f e.hom, f e.inv,
    RightGradedModuleCat.GradedBimodule.hom_ext fun x =>
      LinearMap.congr_fun (congrArg Subtype.val e.hom_inv_id) x,
    RightGradedModuleCat.GradedBimodule.hom_ext fun x =>
      LinearMap.congr_fun (congrArg Subtype.val e.inv_hom_id) x⟩

/-- The same for the reflected bimodules. -/
theorem nonempty_bimoduleOfLeftSwap_iso (φ : A →ₐ[k] Aᵐᵒᵖ)
    (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
    {N N' : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)} (e : N ≅ N') :
    Nonempty (bimoduleOfLeftSwap φ hφ N ≅ bimoduleOfLeftSwap φ hφ N') :=
  nonempty_bimoduleOfLeft_iso φ hφ ((GradedModuleCatB.restrict (𝒜 := Submodule.tensorGrading ℬ 𝒜)
    (Algebra.TensorProduct.comm k B A).toAlgHom.toRingHom.toNonUnitalRingHom
    fun _ _ ha => Submodule.comm_mem_tensorGrading ha).mapIso e)

end Bimodule

/-- **Isomorphic bimodules have the same derived tensor products.** -/
theorem isDerivedTensor_of_iso {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
    {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)] {l l' : ℕ}
    {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ} {ν ν' : Multiset I}
    {P P' : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}
    {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'} (e : P ≅ P')
    (h : IsDerivedTensor P K) : IsDerivedTensor P' K := by
  obtain ⟨hfin, α, hα⟩ := h
  let f : RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier →ₗ[k]
      RestrictScalars k (TensorProductAlgebra Q ls ν) P'.carrier :=
    { toFun := fun x => e.hom.1 x
      map_add' := fun x y => map_add e.hom.1 x y
      map_smul' := fun c x => e.hom.2.1 (algebraMap k _ c) x }
  have hfin' := Module.Finite.of_surjective f fun y =>
    ⟨e.inv.1 y, DFunLike.congr_fun (congrArg Subtype.val e.inv_hom_id) y⟩
  let η : termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P) ≅
      termwise (tensorWith P') (isDegreeBounded_tensorWith C Q D P') :=
    NatIso.ofComponents
      (fun X => ObjectProperty.isoMk _
        ((NatIso.mapHomologicalComplex (FloerLinks.Webster.tensorWithIso e)
          (ComplexShape.up ℤ)).app X.obj))
      fun f => ObjectProperty.hom_ext _
        ((NatIso.mapHomologicalComplex (FloerLinks.Webster.tensorWithIso e)
          (ComplexShape.up ℤ)).hom.naturality f.hom)
  let η' := Functor.isoWhiskerRight η (scaledQuasiIso C Q D ls' ν').Q
  refine ⟨hfin', α ≫ η'.hom, ?_⟩
  rw [Functor.isLeftDerivedFunctor_iff_isRightKanExtension] at hα ⊢
  exact (Functor.isRightKanExtension_iff_of_iso₂ α (α ≫ η'.hom) η' (Iso.refl K) (by simp)).1 hα

end FurtherTheory.Webster
