/-
The functors of crossed red strands along reduced products of permutations.
-/
import Canon.Lemmas.FloerLinks.Webster.DerivedTensorExact
import Canon.Lemmas.FloerLinks.Webster.Moves.DerivedComposite
import Canon.Lemmas.FloerLinks.Webster.Moves.ReducedProduct
import Canon.Lemmas.FloerLinks.Webster.Isotopy.MoveDiagrams

/-!
# Functors of crossed red strands

The bimodule of diagrams in which the red strands cross along a permutation is graded like that
of one crossing. If the products along reduced products of permutations are bijective without
higher `Tor`, the functors of `σ` and then `τ` compose to that of `τσ`.

## Main definitions

* `FloerLinks.Webster.braidingGradedBimodule`: the graded bimodule of a permutation.
* `FloerLinks.Webster.braidingProductIso`: `B_σ ⊗ B_τ ≅ B_(τσ)` along a reduced product.
* `FloerLinks.Webster.IsBraidingFunctor`: block by block derived tensoring with it.

## Main results

* `FloerLinks.Webster.IsBraidingFunctor.comp`: composites along reduced products.
* `FloerLinks.Webster.IsBraidingFunctor.nonempty_iso_cast`: equal permutations give isomorphic
  functors.
-/

universe u v w

open CategoryTheory MulOpposite

noncomputable section

namespace FloerLinks.Webster

open RightGradedModuleCat.GradedBimodule in
/-- A bijective map of graded bimodules is an isomorphism. -/
def bimoduleIsoOfBijective {k : Type v} [CommRing k] {A B : Type w} [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
    {G G' : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ} (f : G ⟶ G')
    (hf : Function.Bijective f.1) : G ≅ G' where
  hom := f
  inv :=
    ⟨(AddEquiv.ofBijective f.1 hf).symm.toAddMonoidHom,
      fun a x => hf.1 (by
        show f.1 ((AddEquiv.ofBijective f.1 hf).symm (a • x)) =
          f.1 (a • (AddEquiv.ofBijective f.1 hf).symm x)
        rw [f.2.1, AddEquiv.ofBijective_apply_symm_apply f.1 hf,
          AddEquiv.ofBijective_apply_symm_apply f.1 hf]),
      fun b x => hf.1 (by
        show f.1 ((AddEquiv.ofBijective f.1 hf).symm (b • x)) =
          f.1 (b • (AddEquiv.ofBijective f.1 hf).symm x)
        rw [f.2.2.1, AddEquiv.ofBijective_apply_symm_apply f.1 hf,
          AddEquiv.ofBijective_apply_symm_apply f.1 hf]),
      fun z y hy => by
        classical
        show (AddEquiv.ofBijective f.1 hf).symm y ∈ G.deg z
        obtain ⟨x, rfl⟩ := hf.2 y
        rw [show (AddEquiv.ofBijective f.1 hf).symm (f.1 x) = x from
          (AddEquiv.ofBijective f.1 hf).symm_apply_apply x]
        obtain ⟨s, hs⟩ := G.toRight.exists_sum_proj x
        have hmem := fun w => G.toRight.proj_mem w x
        have h := congrArg (fun m : G.carrier => G'.toRight.proj z (f.1 m))
          (hs (insert z s) (Finset.subset_insert z s))
        simp only [map_sum] at h
        rw [Finset.sum_eq_single_of_mem z (Finset.mem_insert_self z s) (fun w _ hw =>
            G'.toRight.proj_of_mem_ne (f.2.2.2 w _ (hmem w)) hw),
          G'.toRight.proj_of_mem (f.2.2.2 z _ (hmem z)), G'.toRight.proj_of_mem hy] at h
        exact (hf.1 h) ▸ hmem z⟩
  hom_inv_id := hom_ext fun x => (AddEquiv.ofBijective f.1 hf).symm_apply_apply x
  inv_hom_id := hom_ext fun x => (AddEquiv.ofBijective f.1 hf).apply_symm_apply x

open FoamCat.Webster KLR KLR.CupCap QuantumGroup KLR.WStendhalDiagram

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ) [NeZero D]
  {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)] {l : ℕ}

/-- The graded bimodule of diagrams in which the red strands cross along a permutation, degrees
as for one crossing. -/
def braidingGradedBimodule (lam : Fin l → I → ℕ) (w : Equiv.Perm (Fin l)) (ν : Multiset I) :
    RightGradedModuleCat.GradedBimodule (grading C Q D lam ν) (grading C Q D (lam ∘ ⇑w⁻¹) ν) ℤ where
  carrier := BraidingBimodule Q lam w ν
  central := BraidingBimodule.central
  deg z := (BraidingBimodule.degreePiece Q lam w ν
    (fun x => pairDegree (scaledDatum C D) (redPair C D lam) x.2.2) z).toAddSubgroup
  isInternal := BraidingBimodule.isInternal_deg (C := scaledDatum C D) (pair := redPair C D lam)
  smul_mem {n z a p} ha hp := by
    refine BraidingBimodule.smul_mem_deg (C := scaledDatum C D) ?_ hp
    simpa only [scaledDatum_pairing, scaledDatum_d] using ha
  op_smul_mem {n z b p} hb hp := by
    refine BraidingBimodule.op_smul_mem_deg (C := scaledDatum C D) ?_ hp
    simpa only [scaledDatum_pairing, scaledDatum_d] using hb
  algebraMap_smul_mem r _ _ hp := BraidingBimodule.algebraMap_smul_mem_deg r hp

variable {C D Q}

/-- The crossing bimodule is that of its transposition. -/
theorem crossingBimodule_eq (lam : Fin l → I → ℕ) (i : Fin (l - 1)) (ν : Multiset I) :
    crossingBimodule C D Q lam i ν = braidingGradedBimodule C D Q lam (crossingPerm i) ν :=
  rfl

variable {lam : Fin l → I → ℕ} {ν : Multiset I} {σ τ : Equiv.Perm (Fin l)}
  (hlen : inversions (τ * σ) = inversions σ + inversions τ)

variable (C D Q) in
/-- The product, as a map of graded bimodules. -/
def braidingProductHom :
    prodBimodule (braidingGradedBimodule C D Q lam σ ν)
        (braidingGradedBimodule C D Q (lam ∘ ⇑σ⁻¹) τ ν) ⟶
      braidingGradedBimodule C D Q lam (τ * σ) ν :=
  ⟨composeBraidingTensor Q hlen,
    fun a x => DFunLike.congr_fun (BalancedTensorProduct.addHom_ext
      (φ := (composeBraidingTensor Q hlen).comp
        (RightGradedModuleCat.GradedBimodule.leftAct (braidingGradedBimodule C D Q lam σ ν)
          (braidingGradedBimodule C D Q (lam ∘ ⇑σ⁻¹) τ ν) a))
      (ψ := (DistribSMul.toAddMonoidHom (BraidingBimodule Q lam (τ * σ) ν) a).comp
        (composeBraidingTensor Q hlen))
      fun x y => composeBraiding_smul hlen Q a x y) x,
    fun b x => DFunLike.congr_fun (BalancedTensorProduct.addHom_ext
      (φ := (composeBraidingTensor Q hlen).comp
        (RightGradedModuleCat.GradedBimodule.rightAct (A := TensorProductAlgebra Q (lam ∘ ⇑σ⁻¹) ν)
          (M := (braidingGradedBimodule C D Q lam σ ν).carrier)
          (P := (braidingGradedBimodule C D Q (lam ∘ ⇑σ⁻¹) τ ν).carrier) b))
      (ψ := (DistribSMul.toAddMonoidHom (BraidingBimodule Q lam (τ * σ) ν)
        (show (TensorProductAlgebra Q (lam ∘ ⇑(τ * σ)⁻¹) ν)ᵐᵒᵖ from b)).comp
          (composeBraidingTensor Q hlen))
      fun x y => composeBraiding_op_smul hlen Q (unop b) x y) x,
    fun z _ hx => (AddSubgroup.closure_le
      (((braidingGradedBimodule C D Q lam (τ * σ) ν).deg z).comap
      (composeBraidingTensor Q hlen))).2
      (by
        rintro _ ⟨a, b, m, hm, p, hp, rfl, rfl⟩
        exact composeBraiding_mem_deg hlen Q (scaledDatum C D) (redPair C D lam) hm hp) hx⟩

/-- `B_σ ⊗ B_τ ≅ B_(τσ)` along a reduced product. -/
def braidingProductIso (hprod : HasReducedProducts k Q) :
    prodBimodule (braidingGradedBimodule C D Q lam σ ν)
        (braidingGradedBimodule C D Q (lam ∘ ⇑σ⁻¹) τ ν) ≅
      braidingGradedBimodule C D Q lam (τ * σ) ν :=
  bimoduleIsoOfBijective (braidingProductHom C D Q hlen) (hprod lam ν σ τ hlen).2

include hlen in
/-- The bimodule of a reduced product has finite dimension where those of the factors do. -/
theorem finite_braidingGradedBimodule_mul (hprod : HasReducedProducts k Q)
    (h₁ : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q lam ν)
      (braidingGradedBimodule C D Q lam σ ν).carrier))
    (h₂ : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q (lam ∘ ⇑σ⁻¹) ν)
      (braidingGradedBimodule C D Q (lam ∘ ⇑σ⁻¹) τ ν).carrier)) :
    Module.Finite k (RestrictScalars k (TensorProductAlgebra Q lam ν)
      (braidingGradedBimodule C D Q lam (τ * σ) ν).carrier) :=
  let e := braidingProductIso (C := C) (D := D) (lam := lam) (ν := ν) hlen hprod
  haveI := finite_tensorOver (braidingGradedBimodule C D Q lam σ ν)
    (braidingGradedBimodule C D Q (lam ∘ ⇑σ⁻¹) τ ν)
  Module.Finite.of_surjective
    ({ toFun := fun x => e.hom.1 x
       map_add' := map_add e.hom.1
       map_smul' := fun r x => e.hom.2.1 (algebraMap k _ r) x } :
      RestrictScalars k (TensorProductAlgebra Q lam ν)
          (prodBimodule (braidingGradedBimodule C D Q lam σ ν)
            (braidingGradedBimodule C D Q (lam ∘ ⇑σ⁻¹) τ ν)).carrier →ₗ[k]
        RestrictScalars k (TensorProductAlgebra Q lam ν)
          (braidingGradedBimodule C D Q lam (τ * σ) ν).carrier)
    fun y => ⟨e.inv.1 y, DFunLike.congr_fun (congrArg Subtype.val e.inv_hom_id) y⟩

variable (C D Q) in
/-- Block by block, the derived tensor product with the bimodule of a permutation. -/
def IsBraidingFunctor (lam : Fin l → I → ℕ) (w : Equiv.Perm (Fin l))
    (Φ : Cat C Q D lam ⥤ Cat C Q D (lam ∘ ⇑w⁻¹)) : Prop :=
  ∀ ν : Multiset I, ∃ K : ScaledDerivedCategory C Q D lam ν ⥤
      ScaledDerivedCategory C Q D (lam ∘ ⇑w⁻¹) ν,
    IsDerivedTensor (braidingGradedBimodule C D Q lam w ν) K ∧
      Nonempty (Φ ⋙ Pi.eval _ ν ≅ Pi.eval _ ν ⋙ K)

/-- A positive crossing is one. -/
theorem isBraidingFunctor_of_isPositiveCrossing {i : Fin (l - 1)}
    {Φ : Cat C Q D lam ⥤ Cat C Q D (lam ∘ ⇑(crossingPerm i)⁻¹)}
    (h : IsPositiveCrossing C D Q lam i Φ) : IsBraidingFunctor C D Q lam (crossingPerm i) Φ :=
  h

variable {Φ₁ : Cat C Q D lam ⥤ Cat C Q D (lam ∘ ⇑σ⁻¹)}
  {Φ₂ : Cat C Q D (lam ∘ ⇑σ⁻¹) ⥤ Cat C Q D ((lam ∘ ⇑σ⁻¹) ∘ ⇑τ⁻¹)}

include hlen in
/-- **The functors of a reduced product compose.** -/
theorem IsBraidingFunctor.comp (hprod : HasReducedProducts k Q)
    (hres : ∀ ν, HasUpperResolutions C Q D lam ν)
    (hres' : ∀ ν, HasUpperResolutions C Q D (lam ∘ ⇑σ⁻¹) ν)
    (h₁ : IsBraidingFunctor C D Q lam σ Φ₁)
    (h₂ : IsBraidingFunctor C D Q (lam ∘ ⇑σ⁻¹) τ Φ₂) :
    IsBraidingFunctor C D Q lam (τ * σ) (Φ₁ ⋙ Φ₂) := by
  intro ν
  obtain ⟨K₁, hK₁, ⟨e₁⟩⟩ := h₁ ν
  obtain ⟨K₂, hK₂, ⟨e₂⟩⟩ := h₂ ν
  let e := braidingProductIso (C := C) (D := D) (lam := lam) (ν := ν) hlen hprod
  have := hK₁.choose
  have := hK₂.choose
  have := finite_braidingGradedBimodule_mul (C := C) (D := D) (ν := ν) hlen hprod
    hK₁.choose hK₂.choose
  obtain ⟨K, hK⟩ := exists_isDerivedTensor C Q D (hres ν)
    (braidingGradedBimodule C D Q lam (τ * σ) ν)
  obtain ⟨c⟩ := nonempty_derivedTensor_comp_iso (hres ν) (hres' ν) (hprod lam ν σ τ hlen).1 e
    hK₁ hK₂ hK
  exact ⟨K, hK, ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Φ₁ e₂ ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₁ K₂ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ c⟩⟩

omit hlen in
/-- Functors of equal permutations are isomorphic, after renaming the labels. -/
theorem IsBraidingFunctor.nonempty_iso_cast {w w' : Equiv.Perm (Fin l)} (hw : w = w')
    {Φ : Cat C Q D lam ⥤ Cat C Q D (lam ∘ ⇑w⁻¹)} (h : IsBraidingFunctor C D Q lam w Φ)
    {Φ' : Cat C Q D lam ⥤ Cat C Q D (lam ∘ ⇑w'⁻¹)} (h' : IsBraidingFunctor C D Q lam w' Φ')
    (e : lam ∘ ⇑w⁻¹ = lam ∘ ⇑w'⁻¹) (e' : lam = lam) :
    Nonempty (Φ ⋙ castFunctor (C := C) (Q := Q) (D := D) e ≅
      castFunctor (C := C) (Q := Q) (D := D) e' ⋙ Φ') := by
  subst hw
  choose K hK c using h
  choose K' hK' c' using h'
  obtain ⟨i⟩ := nonempty_iso_of_glue id
    (fun ν => ⟨(c ν).some ≪≫ Functor.isoWhiskerLeft _
      (nonempty_iso_of_isDerivedTensor (hK ν) (hK' ν)).some ≪≫ (c' ν).some.symm⟩)
    (fun μ hμ => absurd rfl (hμ μ)) fun μ hμ => absurd rfl (hμ μ)
  exact ⟨Functor.rightUnitor _ ≪≫ i ≪≫ (Functor.leftUnitor _).symm⟩

end FloerLinks.Webster

end
