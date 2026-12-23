/-
Reductive groups and isomorphisms of Hopf algebras.
-/
import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.Lemmas.Hopf.UnipotentPoints
import Canon.RingTheory.HopfAlgebra.Radical

/-!
# Reductivity passes along isomorphisms of Hopf algebras

## Main results

* `LanglandsSatake.isHopfIdeal_comap`: Hopf ideals pass along isomorphisms.
* `LanglandsSatake.isReductive_of_bialgEquiv`: reductivity passes along isomorphisms.
-/

noncomputable section

open scoped TensorProduct
open HopfAlgebra WithConv

namespace LanglandsSatake

universe u v

variable {k : Type u} [Field k] {A B : Type v} [CommRing A] [HopfAlgebra k A] [CommRing B]
  [HopfAlgebra k B]

/-- The preimage of a Hopf ideal under an isomorphism of Hopf algebras is a Hopf ideal. -/
theorem isHopfIdeal_comap (e : A ≃ₐc[k] B) {J : Ideal B} (hJ : J.IsHopfIdeal k) :
    (J.comap (e.toAlgEquiv : A →ₐ[k] B)).IsHopfIdeal k := by
  let J' : Ideal A := J.comap (e.toAlgEquiv : A →ₐ[k] B)
  let π : (B ⧸ J.restrictScalars k) →ₗ[k] A ⧸ J'.restrictScalars k :=
    (J.restrictScalars k).mapQ (J'.restrictScalars k) e.toAlgEquiv.symm.toLinearMap fun b hb => by
      show e.toAlgEquiv (e.toAlgEquiv.symm b) ∈ J
      rwa [AlgEquiv.apply_symm_apply]
  have hπ : (J'.restrictScalars k).mkQ =
      π ∘ₗ (J.restrictScalars k).mkQ ∘ₗ (e : A →ₐc[k] B).toLinearMap := by
    ext a
    exact congrArg (J'.restrictScalars k).mkQ (e.toAlgEquiv.symm_apply_apply a).symm
  exact
    { counit_eq_zero := fun a ha => by
        rw [← CoalgHomClass.counit_comp_apply (e : A →ₐc[k] B) a]
        exact hJ.counit_eq_zero ha
      map_mkQ_comul_eq_zero := fun a ha => by
        rw [hπ, TensorProduct.map_comp, TensorProduct.map_comp, LinearMap.comp_apply,
          LinearMap.comp_apply]
        erw [CoalgHomClass.map_comp_comul_apply (e : A →ₐc[k] B) a]
        exact (congrArg _ (hJ.map_mkQ_comul_eq_zero ha)).trans (map_zero _)
      antipode_mem := fun a ha => by
        show (e : A →ₐc[k] B) (antipode k a) ∈ J
        rw [Hopf.bialgHom_antipode]
        exact hJ.antipode_mem ha }

/-- The convolution product of points commutes with an isomorphism of Hopf algebras. -/
theorem rightTranslation_comp (e : A ≃ₐc[k] B) (h : B →ₐ[k] k) (a : A) :
    rightTranslation k h (e a) =
      e (rightTranslation k (h.comp (e.toAlgEquiv : A →ₐ[k] B)) a) := by
  simp only [rightTranslation, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    Bialgebra.comulAlgHom_apply]
  rw [← CoalgHomClass.map_comp_comul_apply e a]
  induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp
  | add p q hp hq => simp only [map_add, hp, hq]

/-- A point is unipotent when its transport along an isomorphism is. -/
theorem isUnipotentPoint_comp (e : A ≃ₐc[k] B) {h : B →ₐ[k] k}
    (hh : IsUnipotentPoint k h) : IsUnipotentPoint k (h.comp (e.toAlgEquiv : A →ₐ[k] B)) := by
  intro a
  obtain ⟨n, hn⟩ := hh (e a)
  refine ⟨n, e.toAlgEquiv.injective ?_⟩
  rw [map_zero]
  have key : ∀ (n : ℕ) (a : A),
      (((rightTranslation k h).toLinearMap - 1) ^ n) (e a) =
        e ((((rightTranslation k (h.comp (e.toAlgEquiv : A →ₐ[k] B))).toLinearMap - 1) ^ n) a) := by
    intro n
    induction n with
    | zero => exact fun a => rfl
    | succ n ih =>
      intro a
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
      simp only [LinearMap.sub_apply, Module.End.one_apply, AlgHom.toLinearMap_apply,
        rightTranslation_comp, map_sub]
  exact (key n a).symm.trans hn

/-- The transport of the points of a group along an isomorphism is multiplicative. -/
theorem comp_mul (e : A ≃ₐc[k] B) {R : Type*} [CommRing R] [Algebra k R]
    (g h : WithConv (A →ₐ[k] R)) :
    toConv ((g * h).ofConv.comp (e.symm.toAlgEquiv : B →ₐ[k] A)) =
      toConv (g.ofConv.comp (e.symm.toAlgEquiv : B →ₐ[k] A)) *
        toConv (h.ofConv.comp (e.symm.toAlgEquiv : B →ₐ[k] A)) :=
  WithConv.ofConv_injective (AlgHom.convMul_comp_bialgHom_distrib g h (e.symm : B →ₐc[k] A))

/-- An isomorphism of Hopf algebras takes the identity point to the identity point. -/
theorem comp_one (e : A ≃ₐc[k] B) {R : Type*} [CommRing R] [Algebra k R] :
    (1 : WithConv (A →ₐ[k] R)).ofConv.comp (e.symm.toAlgEquiv : B →ₐ[k] A) =
      (1 : WithConv (B →ₐ[k] R)).ofConv :=
  AlgHom.ext fun x => congrArg (algebraMap k R)
    (CoalgHomClass.counit_comp_apply (e.symm : B →ₐc[k] A) x)

/-- A trivial unipotent radical stays trivial along an isomorphism of Hopf algebras. -/
theorem ker_counit_le_of_bialgEquiv (e : A ≃ₐc[k] B)
    (hleast : ∀ J : Ideal A, IsSmoothConnectedNormal k J →
      (∀ h : A →ₐ[k] k, (∀ b ∈ J, h b = 0) → IsUnipotentPoint k h) →
        RingHom.ker (Bialgebra.counitAlgHom k A) ≤ J)
    {J : Ideal B} (hJ : IsSmoothConnectedNormal k J)
    (hu : ∀ h : B →ₐ[k] k, (∀ b ∈ J, h b = 0) → IsUnipotentPoint k h) :
    RingHom.ker (Bialgebra.counitAlgHom k B) ≤ J := by
  let J' : Ideal A := J.comap (e.toAlgEquiv : A →ₐ[k] B)
  have hmap : J = J'.map (e.toAlgEquiv : A →ₐ[k] B) :=
    (Ideal.map_comap_of_surjective _ e.toAlgEquiv.surjective J).symm
  let q : (A ⧸ J') ≃ₐ[k] B ⧸ J :=
    Ideal.quotientEquivAlg J' J e.toAlgEquiv hmap
  have := hJ.smooth
  have := hJ.connected
  have hJ' : IsSmoothConnectedNormal k J' :=
    { isHopfIdeal := isHopfIdeal_comap e hJ.isHopfIdeal
      smooth := Algebra.Smooth.of_equiv q.symm
      connected := (PrimeSpectrum.homeomorphOfRingEquiv q.toRingEquiv).connectedSpace_iff.2
        inferInstance
      normal := fun R _ _ g h hh b hb => by
        let T : WithConv (A →ₐ[k] R) →* WithConv (B →ₐ[k] R) :=
          { toFun := fun g => toConv (g.ofConv.comp (e.symm.toAlgEquiv : B →ₐ[k] A))
            map_one' := by
              refine WithConv.ofConv_injective ?_
              rw [WithConv.ofConv_toConv]
              exact comp_one e
            map_mul' := comp_mul e }
        have h1 : ∀ c ∈ J, (Units.map T h).val.ofConv c = 0 := fun c hc => hh _ (by
          show e.toAlgEquiv (e.toAlgEquiv.symm c) ∈ J
          rwa [AlgEquiv.apply_symm_apply])
        have h2 := hJ.normal R (Units.map T g) (Units.map T h) h1 _ hb
        rw [← map_inv, ← map_mul, ← map_mul] at h2
        exact (congrArg _ (e.toAlgEquiv.symm_apply_apply b).symm).trans h2 }
  have hu' : ∀ h : A →ₐ[k] k, (∀ b ∈ J', h b = 0) → IsUnipotentPoint k h := by
    intro h hh
    have h1 := isUnipotentPoint_comp e (hu (h.comp (e.symm.toAlgEquiv : B →ₐ[k] A)) fun c hc =>
      hh _ (by show e.toAlgEquiv (e.toAlgEquiv.symm c) ∈ J; rwa [AlgEquiv.apply_symm_apply]))
    convert h1 using 1
    ext a
    exact congrArg h (e.toAlgEquiv.symm_apply_apply a).symm
  intro c hc
  have h3 : e.toAlgEquiv.symm c ∈ RingHom.ker (Bialgebra.counitAlgHom k A) := by
    rw [RingHom.mem_ker, Bialgebra.counitAlgHom_apply]
    exact (CoalgHomClass.counit_comp_apply (e.symm : B →ₐc[k] A) c).trans hc
  have h4 : e.toAlgEquiv (e.toAlgEquiv.symm c) ∈ J := hleast J' hJ' hu' h3
  rwa [AlgEquiv.apply_symm_apply] at h4

/-- Reductivity passes along isomorphisms of Hopf algebras. -/
theorem isReductive_of_bialgEquiv (e : A ≃ₐc[k] B) (hA : IsReductive k A) : IsReductive k B := by
  let K := AlgebraicClosure k
  let φ : K ⊗[k] A →ₐc[K] K ⊗[k] B :=
    Bialgebra.TensorProduct.map (BialgHom.id K K) (e : A →ₐc[k] B)
  let ψ : K ⊗[k] B →ₐc[K] K ⊗[k] A :=
    Bialgebra.TensorProduct.map (BialgHom.id K K) (e.symm : B →ₐc[k] A)
  have hψφ : ∀ a, ψ (φ a) = a := fun a => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul c a => simp [φ, ψ]
    | add p q hp hq => simp only [map_add, hp, hq]
  have hφψ : ∀ b, φ (ψ b) = b := fun b => by
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul c a => simp [φ, ψ]
    | add p q hp hq => simp only [map_add, hp, hq]
  let E : (K ⊗[k] A) ≃ₐc[K] (K ⊗[k] B) :=
    BialgEquiv.ofBijective φ
      ⟨Function.LeftInverse.injective hψφ, Function.RightInverse.surjective hφψ⟩
  obtain ⟨hsm, ⟨htriv, hunip⟩, hleast⟩ := hA
  have := hsm
  refine ⟨Algebra.Smooth.of_equiv e.toAlgEquiv, ⟨⟨?_, fun h hh b => ?_⟩, ?_⟩⟩
  · exact
      { isHopfIdeal := HopfPoint.isHopfIdeal_ker_counit K _
        smooth := HopfPoint.smooth_quotient_ker_counit K _
        connected := HopfPoint.connectedSpace_quotient_ker_counit K _
        normal := fun R _ _ g h hh => by
          rw [(HopfPoint.forall_mem_ker_counit_iff h).1 hh, mul_one, mul_inv_cancel]
          exact (HopfPoint.forall_mem_ker_counit_iff 1).2 rfl }
  · refine ⟨1, ?_⟩
    rw [HopfPoint.eq_counitAlgHom_of_forall_mem_ker hh, pow_one]
    exact sub_eq_zero.2 (DFunLike.congr_fun HopfPoint.translate_counit b)
  rintro J ⟨hJ, hu⟩
  exact ker_counit_le_of_bialgEquiv E (fun J' h h' => hleast ⟨h, h'⟩) hJ hu

end LanglandsSatake

end
