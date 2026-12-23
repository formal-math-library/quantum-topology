import Canon.Lemmas.RingTheory.BaseChangeMap
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Quotients by open submodules along changes of parameters

Let `φ : A → A'` lie over `R → R'` and let modulo the powers of an ideal `J` and of its image the
algebras change by extension of scalars along `R → R'`.  Then a base change of modules along `φ`
takes a submodule that contains the multiples by a power of `J` to one with the quotient extended
by scalars along `R → R'`; so it is finite projective of the same rank.

## Main results

* `LanglandsSpectral.exists_bijective_quotient_baseChange`
* `LanglandsSpectral.finite_projective_quotient_baseChange`
-/

noncomputable section

universe u

open TensorProduct

namespace LanglandsSpectral

variable {R R' A A' N N' : Type u} [CommRing R] [CommRing R'] [CommRing A] [CommRing A']
  [Algebra R R'] [Algebra R A] [Algebra R' A'] {φ : A →+* A'}
  (hφ : ∀ r, φ (algebraMap R A r) = algebraMap R' A' (algebraMap R R' r))
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N] [AddCommGroup N'] [Module A' N']
  [Module R' N'] [IsScalarTower R' A' N'] {J : Ideal A} {e : ℕ}
  (θ : R' ⊗[R] (A ⧸ J ^ e) →+ A' ⧸ J.map φ ^ e) (hθ : Function.Bijective θ)
  (hθe : ∀ b s, θ (b ⊗ₜ Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (algebraMap R' A' b * φ s))
  {f : N →+ N'} (hf : φ.IsBaseChangeMap f) {L : Submodule A N}
  (hL : J ^ e • (⊤ : Submodule A N) ≤ L)

include hφ hθ hθe hf hL in
/-- **The quotient by the image is the extension of scalars of the quotient.** -/
theorem exists_bijective_quotient_baseChange :
    ∃ Λ : R' ⊗[R] (N ⧸ L) →ₗ[R'] N' ⧸ Submodule.span A' (f '' (L : Set N)),
      Function.Bijective Λ ∧
        ∀ b v, Λ (b ⊗ₜ Submodule.Quotient.mk v) = b • Submodule.Quotient.mk (f v) := by
  set L' := Submodule.span A' (f '' (L : Set N)) with hL'
  let _ := φ.toAlgebra
  let _ : Module A N' := Module.compHom N' φ
  have : IsScalarTower A A' N' := .of_algebraMap_smul fun _ _ => rfl
  let _ : Module R (N' ⧸ L') := Module.compHom _ (algebraMap R R')
  have : IsScalarTower R R' (N' ⧸ L') := .of_algebraMap_smul fun _ _ => rfl
  have hmem : ∀ v ∈ L, f v ∈ L' := fun v hv => Submodule.subset_span ⟨v, hv, rfl⟩
  let f₁ : N →ₗ[A] N' := { f with map_smul' := hf.map_smul }
  let fq : N ⧸ L →ₗ[A] N' ⧸ L' := L.liftQ ((L'.mkQ.restrictScalars A) ∘ₗ f₁) fun v hv =>
    (Submodule.Quotient.mk_eq_zero L').2 (hmem v hv)
  let fqR : N ⧸ L →ₗ[R] N' ⧸ L' :=
    { fq with
      map_smul' := fun r z => by
        show fq (r • z) = r • fq z
        rw [← IsScalarTower.algebraMap_smul A r z, fq.map_smul]
        show φ (algebraMap R A r) • fq z = algebraMap R R' r • fq z
        rw [hφ, IsScalarTower.algebraMap_smul] }
  let Λ : R' ⊗[R] (N ⧸ L) →ₗ[R'] N' ⧸ L' := AlgebraTensorModule.lift
    { toFun := fun b => b • fqR
      map_add' := fun b c => add_smul b c fqR
      map_smul' := fun b c => mul_smul b c fqR }
  refine ⟨Λ, ?_, fun b v => rfl⟩
  -- the extension along `A` by the functions modulo the power
  let T := (A' ⧸ J.map φ ^ e) ⊗[A] (N ⧸ L)
  let i : N →+ T :=
    { toFun := fun v => (1 : A' ⧸ J.map φ ^ e) ⊗ₜ Submodule.Quotient.mk v
      map_zero' := by rw [Submodule.Quotient.mk_zero, tmul_zero]
      map_add' := fun v w => by rw [Submodule.Quotient.mk_add, tmul_add] }
  have hi : ∀ (a : A) v, i (a • v) = φ a • i v := fun a v => by
    show (1 : A' ⧸ J.map φ ^ e) ⊗ₜ Submodule.Quotient.mk (a • v) = φ a • i v
    rw [Submodule.Quotient.mk_smul, tmul_smul]
    exact (IsScalarTower.algebraMap_smul A' a (i v)).symm
  obtain ⟨w, hw, -⟩ := hf.existsUnique T i hi
  have hker : L' ≤ LinearMap.ker w := Submodule.span_le.2 fun _ ⟨v, hv, hve⟩ => by
    rw [← hve, SetLike.mem_coe, LinearMap.mem_ker, hw]
    show (1 : A' ⧸ J.map φ ^ e) ⊗ₜ[A] (Submodule.Quotient.mk v : N ⧸ L) = 0
    rw [(Submodule.Quotient.mk_eq_zero L).2 hv, tmul_zero]
  have hkill : ∀ s ∈ J.map φ ^ e, ∀ z : N', s • z ∈ L' := by
    intro s hs z
    rw [← Ideal.map_pow] at hs
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨t, ht, rfl⟩ := hs
      induction (hf.span_range.ge (Submodule.mem_top (x := z))) using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨v, rfl⟩ := hz
        exact hf.map_smul t v ▸ hmem _ (hL (Submodule.smul_mem_smul ht trivial))
      | zero => rw [smul_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
      | smul c z _ hz => rw [smul_comm]; exact L'.smul_mem c hz
    | zero => rw [zero_smul]; exact zero_mem _
    | add s t _ _ hs ht => rw [add_smul]; exact add_mem hs ht
    | smul c s _ hs => rw [smul_eq_mul, mul_smul]; exact L'.smul_mem c hs
  let fromT : T →ₗ[A'] N' ⧸ L' :=
    AlgebraTensorModule.lift
      { toFun := fun s => Submodule.liftQ _ (LinearMap.toSpanSingleton A' _ fq) (fun t ht => by
          refine LinearMap.ext fun z => ?_
          obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ z
          exact (Submodule.Quotient.mk_eq_zero L').2 (hkill t ht (f v))) s
        map_add' := fun s t => map_add _ s t
        map_smul' := fun c s => map_smul _ c s }
  have hfromT : ∀ s v, fromT (Ideal.Quotient.mk _ s ⊗ₜ Submodule.Quotient.mk v) =
      s • Submodule.Quotient.mk (f v) := fun s v => rfl
  let ω : (N' ⧸ L') ≃ₗ[A'] T := .ofLinearMap (L'.liftQ w hker) fromT
    (LinearMap.ext fun z => by
      induction z using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul s z =>
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        rw [LinearMap.comp_apply, hfromT, map_smul, Submodule.liftQ_apply, hw, LinearMap.id_apply]
        show s • ((1 : A' ⧸ J.map φ ^ e) ⊗ₜ[A] (Submodule.Quotient.mk v : N ⧸ L)) = _
        rw [smul_tmul', Algebra.smul_def, mul_one]
        rfl)
    (Submodule.linearMap_qext _ (hf.hom_ext fun v => by
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply, hw]
      exact (hfromT 1 v).trans (one_smul _ _)))
  -- the functions modulo the power are an extension of scalars
  let θA : (A ⧸ J ^ e) ⊗[R] R' ≃ₗ[A] A' ⧸ J.map φ ^ e :=
    { AddEquiv.ofBijective (θ.comp (TensorProduct.comm R (A ⧸ J ^ e) R').toAddMonoidHom)
        (hθ.comp (TensorProduct.comm R (A ⧸ J ^ e) R').bijective) with
      map_smul' := fun a z => by
        show θ (TensorProduct.comm R _ _ (a • z)) = a • θ (TensorProduct.comm R _ _ z)
        induction z using TensorProduct.induction_on with
        | zero => rw [smul_zero, map_zero, map_zero, smul_zero]
        | add x y hx hy => rw [smul_add, map_add, map_add, map_add, map_add, hx, hy, smul_add]
        | tmul s b =>
          obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
          rw [smul_tmul', TensorProduct.comm_tmul, TensorProduct.comm_tmul,
            show a • Ideal.Quotient.mk (J ^ e) s = Ideal.Quotient.mk (J ^ e) (a * s) from rfl,
            hθe, hθe]
          refine congrArg (Ideal.Quotient.mk _) ?_
          rw [map_mul, mul_left_comm]
          rfl }
  have htors : J ^ e • (⊤ : Submodule A (N ⧸ L)) = ⊥ := by
    refine le_bot_iff.1 (Submodule.smul_le.2 fun t ht z _ => ?_)
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact (Submodule.mem_bot A).2
      ((Submodule.Quotient.mk_eq_zero L).2 (hL (Submodule.smul_mem_smul ht trivial)))
  let τ : (N ⧸ L) ⊗[A] (A ⧸ J ^ e) ≃ₗ[A] N ⧸ L :=
    TensorProduct.tensorQuotEquivQuotSMul (N ⧸ L) (J ^ e) ≪≫ₗ Submodule.quotEquivOfEqBot _ htors
  let E : R' ⊗[R] (N ⧸ L) ≃+ N' ⧸ L' :=
    ((TensorProduct.comm R R' (N ⧸ L)).toAddEquiv.trans
      (TensorProduct.congr (τ.symm.restrictScalars R) (LinearEquiv.refl R R')).toAddEquiv).trans
    (((TensorProduct.AlgebraTensorModule.assoc R A A (N ⧸ L) (A ⧸ J ^ e) R').toAddEquiv.trans
      (TensorProduct.congr (LinearEquiv.refl A (N ⧸ L)) θA).toAddEquiv).trans
    ((TensorProduct.comm A (N ⧸ L) (A' ⧸ J.map φ ^ e)).toAddEquiv.trans ω.symm.toAddEquiv))
  have hE : ∀ z, E z = Λ z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul b z =>
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      have hτ : τ.symm (Submodule.Quotient.mk v) =
          (Submodule.Quotient.mk v : N ⧸ L) ⊗ₜ Ideal.Quotient.mk (J ^ e) 1 :=
        τ.symm_apply_eq.2 (by
          show _ = Submodule.quotEquivOfEqBot _ htors (TensorProduct.tensorQuotEquivQuotSMul _ _
            ((Submodule.Quotient.mk v : N ⧸ L) ⊗ₜ Ideal.Quotient.mk (J ^ e) 1))
          rw [TensorProduct.tensorQuotEquivQuotSMul_tmul_mk, one_smul]
          rfl)
      show fromT (TensorProduct.comm A _ _ (TensorProduct.congr (LinearEquiv.refl A (N ⧸ L)) θA
        (TensorProduct.AlgebraTensorModule.assoc R A A (N ⧸ L) (A ⧸ J ^ e) R'
          (τ.symm (Submodule.Quotient.mk v) ⊗ₜ b)))) = _
      rw [hτ]
      show fromT (θ (b ⊗ₜ Ideal.Quotient.mk (J ^ e) 1) ⊗ₜ[A] Submodule.Quotient.mk v) = _
      rw [hθe, hfromT, map_one, mul_one]
      exact algebraMap_smul A' b _
  exact (funext hE : ⇑E = ⇑Λ) ▸ E.bijective

include hφ hθ hθe hf hL in
/-- **The quotient by the image is finite projective of the rank of the quotient.** -/
theorem finite_projective_quotient_baseChange {n : ℕ} [Module.Finite R (N ⧸ L)]
    [Module.Projective R (N ⧸ L)] (hn : ∀ p, Module.rankAtStalk (R := R) (N ⧸ L) p = n) :
    Module.Finite R' (N' ⧸ Submodule.span A' (f '' (L : Set N))) ∧
      Module.Projective R' (N' ⧸ Submodule.span A' (f '' (L : Set N))) ∧
      ∀ p, Module.rankAtStalk (R := R') (N' ⧸ Submodule.span A' (f '' (L : Set N))) p = n := by
  obtain ⟨Λ, hΛ, -⟩ := exists_bijective_quotient_baseChange hφ θ hθ hθe hf hL
  let ε := LinearEquiv.ofBijective Λ hΛ
  refine ⟨Module.Finite.equiv ε, Module.Projective.of_equiv ε, fun p => ?_⟩
  rw [← Module.rankAtStalk_eq_of_equiv ε, Module.rankAtStalk_baseChange, hn]

end LanglandsSpectral
