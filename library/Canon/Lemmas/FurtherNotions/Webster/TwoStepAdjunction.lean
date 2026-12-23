import Canon.Lemmas.FurtherNotions.Webster.ResolvedAdjunction
import Canon.Lemmas.FurtherNotions.Webster.TwoStepTrace

/-!
# The right adjoint of tensoring with a simple bimodule over a two-step algebra

Let the block `A` have nothing but scalars and let `B` be a two-step algebra. Tensoring with the
simple bimodule at the idempotent `e` has a right adjoint on the derived categories: tensoring with
the reflected bimodule, with the shift `(2d)[-2]` for arrows of degree `d`.

## Main results

* `FurtherNotions.Webster.nonempty_adjunction_of_twoStep`
-/

universe u

open CategoryTheory Limits MulOpposite ComplexShape
open RightGradedModuleCat RightGradedModuleCat.GradedBimodule
open scoped TensorProduct

noncomputable section

namespace FurtherNotions.Webster

open KhovanovStudies.WebsterCapValue (TwoStep)
open FloerLinks.Webster FoamCat.Webster
open KLR KLR.CupCap QuantumGroup
open KLR.TensorProductAlgebra (flipHom flip_flip)

section Reflected

variable {k A B : Type u} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)

/-- The generator of a simple bimodule, in the reflected bimodule. -/
theorem exists_swap_generator (hA : Function.Bijective (algebraMap k A))
    (N : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)) {p : N} (hp : p ∈ N.deg 0) (hp0 : p ≠ 0)
    {e a : B} (hep : ((1 : A) ⊗ₜ[k] e) • p = p) (hap : ((1 : A) ⊗ₜ[k] a) • p = 0)
    (hspan : ∀ y : N, ∃ z : A ⊗[k] B, z • p = y) :
    ∃ q : (bimoduleOfLeftSwap φ hφ N).carrier, q ∈ (bimoduleOfLeftSwap φ hφ N).deg 0 ∧ q ≠ 0 ∧
      e • q = q ∧ a • q = 0 ∧ ∀ x, ∃ b : B, b • q = x := by
  let c : B ⊗[k] A ≃ₐ[k] A ⊗[k] B := Algebra.TensorProduct.comm k B A
  let N' := GradedModuleCatB.restrictObj c.toAlgHom.toRingHom.toNonUnitalRingHom
    (fun _ _ ha => Submodule.comm_mem_tensorGrading ha) N
  let q : N' := ⟨p, by
    show c 1 • p = p
    rw [map_one, one_smul]⟩
  refine ⟨q, hp, fun h => hp0 (congrArg Subtype.val h), Subtype.ext hep, Subtype.ext hap,
    fun x => ?_⟩
  obtain ⟨z, hz⟩ := hspan (show N' from x).1
  obtain ⟨b, rfl⟩ := (scalarTensorEquiv hA).surjective z
  exact ⟨b, Subtype.ext hz⟩

end Reflected

attribute [local instance] RestrictScalars.moduleOrig Abelian.hasFiniteBiproducts

set_option backward.isDefEq.respectTransparency false

variable {I k : Type u} {C : CartanDatum I} [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ}
  [Fact (IsParameterPolynomials C Q)] {l l' : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}
  {ls' : Fin l' → I → ℕ} {ν' : Multiset I}
  (hA : Function.Bijective (algebraMap k (TensorProductAlgebra Q ls ν)))
  (T : TwoStep k (TensorProductAlgebra Q ls' ν')) (he : T.e ∈ grading C Q D ls' ν' 0)
  (hf : T.f ∈ grading C Q D ls' ν' 0) {d : ℤ} (ha : T.a ∈ grading C Q D ls' ν' d)
  (hb : T.b ∈ grading C Q D ls' ν' d)
  (hψe : unop (flipHom Q ls' T.e) = T.e) (hψf : unop (flipHom Q ls' T.f) = T.f)
  (hψa : unop (flipHom Q ls' T.a) = T.b) (hψb : unop (flipHom Q ls' T.b) = T.a)
  {N : GradedModuleCatB (Submodule.tensorGrading (grading C Q D ls ν) (grading C Q D ls' ν'))}
  {p : N} (hp : p ∈ N.deg 0) (hp0 : p ≠ 0)
  (hep : ((1 : TensorProductAlgebra Q ls ν) ⊗ₜ[k] T.e) • p = p)
  (hap : ((1 : TensorProductAlgebra Q ls ν) ⊗ₜ[k] T.a) • p = 0)
  (hspan : ∀ y : N, ∃ z : TensorProductAlgebra Q ls ν ⊗[k] TensorProductAlgebra Q ls' ν', z • p = y)

include hA he hf ha hb hψe hψf hψa hψb hp hp0 hep hap hspan in
/-- **The right adjoint of tensoring with a simple bimodule** over a two-step algebra is tensoring
with the reflected bimodule, with the shift `(2d)[-2]`. -/
theorem nonempty_adjunction_of_twoStep (hproj : ∀ M : Mod C Q D ls ν, Projective M)
    (hres : HasUpperResolutions C Q D ls ν) (hres' : HasUpperResolutions C Q D ls' ν')
    {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    {K' : ScaledDerivedCategory C Q D ls' ν' ⥤ ScaledDerivedCategory C Q D ls ν}
    (hK : IsDerivedTensor (bimoduleOfLeft (flipHom Q ls') (unop_flipHom_mem C Q D) N) K)
    (hK' : IsDerivedTensor (bimoduleOfLeftSwap (flipHom Q ls) (unop_flipHom_mem C Q D) N) K') :
    Nonempty (K ⊣ K' ⋙ shift C Q D ls ν (d + d) (-2)) := by
  obtain ⟨_, hK⟩ := hK
  obtain ⟨_, hK'⟩ := hK'
  let W := pairComplex (grading C Q D ls ν) hA T he hf ha hb
  let Ψ := tensorComplexFunctor (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
    (unop_flipHom_mem C Q D) W
  let Φ := pairHoms hA T he hf ha hb
  let s := Finset.Icc (-2 : ℤ) 0
  have hsub : ∀ q : ℤ, q ∉ s → Subsingleton (resBimodule (flipHom Q ls')
      (unop_flipHom_mem C Q D) W (-q)).carrier := fun q hq => by
    rw [Finset.mem_Icc] at hq
    exact subsingleton_pairBimodule (grading C Q D ls ν) hA T he hf ha hb (flipHom Q ls')
      (unop_flipHom_mem C Q D) (by omega)
  have hΨ : ∀ (M : Mod C Q D ls ν) (q : ℤ), q ∉ s → IsZero ((Ψ.obj M).X q) := fun M q hq =>
    haveI := hsub q hq
    isZero_finiteBimoduleFunctor_obj (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
      (unop_flipHom_mem C Q D) _ M
  have hΦ : ∀ (N : Mod C Q D ls' ν') (p : ℤ), p ∉ s → IsZero ((Φ.obj N).X (-p)) := fun N p hp =>
    haveI := hsub p hp
    isZero_bimoduleHomFunctor_obj (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
      (unop_flipHom_mem C Q D) _ N
  have : HasTotals Ψ :=
    ⟨fun X => hasTotal_of_finite _ (finite_of_secondSupport s fun p q hq => hΨ (X.X p) q hq)⟩
  have : HasTotals Φ :=
    ⟨fun Y => hasTotal_of_finite _ (finite_of_secondSupport (s.image (- ·)) fun p q hq => by
      have := hΦ (Y.X p) (-q) fun h => hq (Finset.mem_image.2 ⟨-q, h, neg_neg q⟩)
      rwa [neg_neg] at this)⟩
  have := preservesHomology_forget C Q D ls ν
  have := preservesHomology_forget C Q D ls' ν'
  have : ∀ q, (Φ ⋙ HomologicalComplex.eval _ (up ℤ) q).PreservesHomology := fun q =>
    Functor.preservesHomology_of_map_exact _ fun S hS => by
      have := projective_pairBimodule (grading C Q D ls ν) hA T he hf ha hb (flipHom Q ls')
        (unop_flipHom_mem C Q D) (flip_flip Q ls') hψe hψf q
      rw [← ShortComplex.exact_map_iff_of_faithful _ (TensorProductAlgebra.FMod.forget (form C D)
        (symmetrizer C D) Q ls' ν'),
        ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS
      rw [← ShortComplex.exact_map_iff_of_faithful _ (TensorProductAlgebra.FMod.forget (form C D)
        (symmetrizer C D) Q ls ν), ShortComplex.moduleCat_exact_iff]
      exact exists_bimoduleHom_lift (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
        (unop_flipHom_mem C Q D) (resBimodule (flipHom Q ls') (unop_flipHom_mem C Q D) W q) hS
  let T' := mapTwoStep T (scalarTensorEquiv hA)
  let u := stepAug T' (one_tmul_mem hA he) (one_tmul_mem hA hf) (one_tmul_mem hA ha)
    (one_tmul_mem hA hb) hp
  have hu : ∀ x, u.1 ((W.d 1 0).1 x) = 0 := stepAug_d T' (one_tmul_mem hA he) (one_tmul_mem hA hf)
    (one_tmul_mem hA ha) (one_tmul_mem hA hb) hp hap
  let G := bimoduleOfLeft (flipHom Q ls') (unop_flipHom_mem C Q D) N
  let u' : resBimodule (flipHom Q ls') (unop_flipHom_mem C Q D) W 0 ⟶ G :=
    bimoduleMap (flipHom Q ls') (unop_flipHom_mem C Q D) u
  let H := bimoduleOfLeftSwap (flipHom Q ls) (unop_flipHom_mem C Q D) N
  obtain ⟨q, hq, hq0, heq, haq, hqs⟩ := exists_swap_generator (flipHom Q ls)
    (unop_flipHom_mem C Q D) hA N hp hp0 hep hap hspan
  refine nonempty_adjunction_shift_of_resolution (Ψ := Ψ) (Φ := Φ)
    (tensorAugmentation (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
      (unop_flipHom_mem C Q D) W G u' hu) s
    (resolutionEquiv (flipHom Q ls) (unop_flipHom_mem C Q D) (flipHom Q ls')
      (unop_flipHom_mem C Q D) (flip_flip Q ls) (flip_flip Q ls') W)
    (resolutionEquiv_naturality_left (flipHom Q ls) _ (flipHom Q ls') _ _ _ W)
    (resolutionEquiv_naturality_right (flipHom Q ls) _ (flipHom Q ls') _ _ _ W)
    (resolutionEquiv_d (flipHom Q ls) _ (flipHom Q ls') _ _ _ W) (d + d) (-2)
    (traceMap hA T he hf ha hb H hq haq hψe hψf hψb) hproj hres hres'
    (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩) hΨ hΦ (fun q => ?_) (fun q => ?_) (fun M => ?_)
    (fun N hN => ?_) hK hK'
  · exact isDegreeBounded_tensorWith C Q D (resBimodule (flipHom Q ls') (unop_flipHom_mem C Q D) W
      (-q))
  · obtain ⟨r, hr⟩ := exists_bimoduleHom_deg_eq_bot (flipHom Q ls) (unop_flipHom_mem C Q D)
      (flipHom Q ls') (unop_flipHom_mem C Q D)
      (resBimodule (flipHom Q ls') (unop_flipHom_mem C Q D) W q)
    exact ⟨r, fun N j h => hr N j h⟩
  · exact quasiIso_tensorAugmentation (u := u') hu
      (surjective_stepAug T' (one_tmul_mem hA he) (one_tmul_mem hA hf) (one_tmul_mem hA ha)
        (one_tmul_mem hA hb) hp hep hspan)
      (exists_d_eq_of_stepAug T' (one_tmul_mem hA he) (one_tmul_mem hA hf) (one_tmul_mem hA ha)
        (one_tmul_mem hA hb) hp hep hap hp0)
      (fun i j l => exists_twoStepComplex_d_eq T' (one_tmul_mem hA he) (one_tmul_mem hA hf)
        (one_tmul_mem hA ha) (one_tmul_mem hA hb))
      (fun q hq => subsingleton_pairBimodule (grading C Q D ls ν) hA T he hf ha hb (flipHom Q ls')
        (unop_flipHom_mem C Q D) (Or.inl hq)) M (hproj M)
  · exact quasiIso_traceMap hA T he hf ha hb H hq haq hψe hψf hψb hψa hqs heq hq0 N hN

end FurtherNotions.Webster
