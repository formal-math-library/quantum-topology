/-
Complex points of the connected subgroups of a connected reductive group.
-/
import Canon.CharacterStack.Points
import Canon.Lemmas.ShortProofs.GoodLocus.ClassicalFiniteType

/-!
# Complex points of connected subgroups

A subalgebra `S` of `U(𝔤)`, such as the enveloping algebra of the Lie algebra of a connected
subgroup, has as points the complex points of `G` at which every function vanishes that vanishes on
`S`.

## Main results

* `FurtherTheorems.PuncturedSurface.OpenCell.IsPointOf.mul`: these points are closed under products.
* `FurtherTheorems.PuncturedSurface.OpenCell.exists_expPoint`: the one-parameter subgroup of a root vector.
* `FurtherTheorems.PuncturedSurface.OpenCell.exists_torusPoint`: the points of the torus.
* `FurtherTheorems.PuncturedSurface.OpenCell.toPrime_mem_range_comap_iff`: the complex points of the image of the
  product of two closed subsets.
-/

noncomputable section

open TensorProduct QuantumGroup QuantumGroup.ReductiveDatum
  QuantumGroup.ReductiveDatum.envelopingAlgebra ChainFactorization AffineGroup ShortProofs.GoodLocus

set_option backward.isDefEq.respectTransparency false

namespace FurtherTheorems.PuncturedSurface.OpenCell

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

/-- The functions vanishing on `S` vanish at the point `x`. -/
def IsPointOf (S : Subalgebra ℂ (G.envelopingAlgebra ℂ))
    (x : Points ℂ (ClassicalFunctions G) ℂ) : Prop :=
  ∀ f, (∀ a ∈ S, functional G f a = 0) → x.hom f = 0

theorem IsPointOf.mono {S T : Subalgebra ℂ (G.envelopingAlgebra ℂ)} (h : S ≤ T)
    {x : Points ℂ (ClassicalFunctions G) ℂ} (hx : IsPointOf S x) : IsPointOf T x :=
  fun f hf => hx f fun a ha => hf a (h ha)

/-- The points of a subalgebra are closed under products. -/
theorem IsPointOf.mul {S : Subalgebra ℂ (G.envelopingAlgebra ℂ)}
    {x y : Points ℂ (ClassicalFunctions G) ℂ} (hx : IsPointOf S x) (hy : IsPointOf S y) :
    IsPointOf S (x * y) := by
  intro f hf
  -- the function `f (x ·)`
  let T : ClassicalFunctions G ⊗[ℂ] ClassicalFunctions G →ₗ[ℂ] ClassicalFunctions G :=
    (TensorProduct.lid ℂ _).toLinearMap ∘ₗ x.hom.toLinearMap.rTensor _
  have h1 : (x * y).hom f = y.hom (T (Coalgebra.comul f)) := by
    rw [Points.mul_hom]
    change Algebra.TensorProduct.lmul' ℂ (Algebra.TensorProduct.map x.hom y.hom
      (Coalgebra.comul f)) = _
    generalize Coalgebra.comul (R := ℂ) f = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u v => simp [T]
  rw [h1]
  refine hy _ fun a ha => ?_
  have h2 : functional G (T (Coalgebra.comul f)) a = x.hom (translate G a f) := by
    change _ = x.hom (translateLin G a f)
    change _ = x.hom ((RightComodule.self ℂ (ClassicalFunctions G)).reynolds (evalAt G a) f)
    rw [RightComodule.reynolds_apply]
    change _ = x.hom (TensorProduct.rid ℂ _ ((evalAt G a).lTensor _ (Coalgebra.comul f)))
    generalize Coalgebra.comul (R := ℂ) f = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
    | tmul u v => simp [T, evalAt_apply, mul_comm]
  rw [h2]
  exact hx _ fun b hb => by rw [functional_translate]; exact hf _ (S.mul_mem hb ha)

/-- **The one-parameter subgroup of a root vector**, at the parameter `s`: it lies in every
subalgebra with the vector, and on a representation in which the square of the vector vanishes it
is `1 + s y`. -/
theorem exists_expPoint (y : G.lieAlgebra ℂ) {β : Λ} (hβ : β ≠ 0)
    (hy : ∀ μ : Λ →+ ℤ, ⁅lieAlgebra.h G ℂ μ, y⁆ = (μ β : ℂ) • y) (s : ℂ) :
    ∃ x : Points ℂ (ClassicalFunctions G) ℂ,
      (∀ S : Subalgebra ℂ (G.envelopingAlgebra ℂ), ι G ℂ y ∈ S → IsPointOf S x) ∧
      ∀ (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V) (φ : Module.Dual ℂ V.V),
        V.ρ (ι G ℂ y) (V.ρ (ι G ℂ y) v) = 0 →
          x.hom (ClassicalFunctions.coeff V v φ) = φ v + s * φ (V.ρ (ι G ℂ y) v) := by
  obtain ⟨θ, hθ⟩ := exists_expHom (x := ι G ℂ y) hβ
    (fun μ => by rw [← ι_lie, hy, ← ιLinear_apply, map_smul, ιLinear_apply])
    ⟨y, ιLinear_apply ..⟩
  refine ⟨Points.of ((Polynomial.aeval s).comp θ), fun S hS f hf => ?_, fun V _ v φ hv => ?_⟩
  · have h : θ f = 0 := Polynomial.ext fun n => by
      rw [hθ, hf _ (S.pow_mem hS n), zero_div, Polynomial.coeff_zero]
    rw [Points.hom_of, AlgHom.comp_apply, h, map_zero]
  · have h0 : ∀ n, functional G (ClassicalFunctions.coeff V v φ) (ι G ℂ y ^ n) =
        φ (V.ρ (ι G ℂ y ^ n) v) := fun n => rfl
    have h : θ (ClassicalFunctions.coeff V v φ) =
        Polynomial.C (φ v) + Polynomial.C (φ (V.ρ (ι G ℂ y) v)) * Polynomial.X :=
      Polynomial.ext fun n => by
        rw [hθ, h0]
        rcases n with _ | _ | n
        · simp
        · simp
        · rw [pow_succ, pow_succ, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hv]
          simp
    rw [Points.hom_of, AlgHom.comp_apply, h, map_add, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_C, Polynomial.aeval_X, mul_comm s]
    rfl

variable (G) in
/-- **The points of the torus**: a character of the weight lattice gives a point that lies in every
subalgebra with the Cartan subalgebra and multiplies each weight vector by the value at its
weight. -/
theorem exists_torusPoint (t : Λ → ℂ) (ht0 : t 0 = 1) (ht : ∀ x y, t (x + y) = t x * t y) :
    ∃ p : Points ℂ (ClassicalFunctions G) ℂ,
      (∀ S : Subalgebra ℂ (G.envelopingAlgebra ℂ), (∀ μ, ι G ℂ (lieAlgebra.h G ℂ μ) ∈ S) →
        IsPointOf S p) ∧
      ∀ (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (x : Λ), ∀ v ∈ V.weight x,
        ∀ φ : Module.Dual ℂ V.V, p.hom (ClassicalFunctions.coeff V v φ) = t x * φ v := by
  classical
  have hint : DirectSum.IsInternal (weightSpace G ℂ (translate G)) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_weightSpace _)
      (iSup_weightSpace_translate G)
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (weightSpace G ℂ (translate G))) hint
  let T : ClassicalFunctions G →ₗ[ℂ] ℂ :=
    DirectSum.toModule ℂ Λ _ (fun x => t x • evalAt G 1 ∘ₗ
      (weightSpace G ℂ (translate G) x).subtype) ∘ₗ e.symm.toLinearMap
  have hT : ∀ x, ∀ f ∈ weightSpace G ℂ (translate G) x, T f = t x * functional G f 1 :=
    fun x f hf => by
      have he : e.symm f = DirectSum.lof ℂ Λ (fun y => weightSpace G ℂ (translate G) y) x ⟨f, hf⟩ :=
        e.symm_apply_eq.2 (DirectSum.coeLinearMap_of (weightSpace G ℂ (translate G)) x ⟨f, hf⟩).symm
      simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, he, DirectSum.toModule_lof]
      rfl
  have hmem : ∀ f : ClassicalFunctions G, f ∈ ⨆ x, weightSpace G ℂ (translate G) x := fun f =>
    (iSup_weightSpace_translate G).symm ▸ Submodule.mem_top
  have hmul : ∀ f g, T (f * g) = T f * T g := by
    intro f g
    induction hmem f using Submodule.iSup_induction' with
    | mem x f hf =>
      induction hmem g using Submodule.iSup_induction' with
      | mem y g hg =>
        rw [hT _ _ hf, hT _ _ hg, hT _ _ (mul_mem_weightSpace hf hg), functional_mul,
          Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
          LinearMap.mul'_apply, ht]
        ring
      | zero => rw [mul_zero, map_zero, mul_zero]
      | add u v _ _ hu hv => rw [mul_add, map_add, map_add, mul_add, hu, hv]
    | zero => rw [zero_mul, map_zero, zero_mul]
    | add u v _ _ hu hv => rw [add_mul, map_add, map_add, add_mul, hu, hv]
  refine ⟨Points.of (AlgHom.ofLinearMap T ?_ hmul), fun S hS f hf => ?_, fun V _ x v hv φ => ?_⟩
  · rw [hT 0 1 one_mem_weightSpace, show functional G (1 : ClassicalFunctions G) 1 = 1 from
      (Hopf.DualSubalgebra.val_one _).trans Bialgebra.counit_one, ht0, mul_one]
  · let P : Submodule ℂ (ClassicalFunctions G) :=
      { carrier := {f | ∀ a ∈ S, functional G f a = 0}
        add_mem' := fun hf hg a ha => by
          rw [map_add, LinearMap.add_apply, hf a ha, hg a ha, add_zero]
        zero_mem' := fun a _ => by rw [map_zero, LinearMap.zero_apply]
        smul_mem' := fun c f hf a ha => by
          rw [map_smul, LinearMap.smul_apply, hf a ha, smul_zero] }
    have hle := le_iSup_inf_weightSpace (translate G) (iSup_weightSpace_translate G) P
      (fun μ f hf a ha => by rw [functional_translate]; exact hf _ (S.mul_mem ha (hS μ)))
    have hker : ⨆ x, P ⊓ weightSpace G ℂ (translate G) x ≤ LinearMap.ker T :=
      iSup_le fun x f hf => by rw [LinearMap.mem_ker, hT x f hf.2, hf.1 1 S.one_mem, mul_zero]
    exact hker (hle hf)
  · refine (hT x _ (mem_weightSpace.2 fun μ => functional_injective G <|
      LinearMap.ext fun b => ?_)).trans ?_
    · rw [functional_translate, map_smul, LinearMap.smul_apply]
      change φ (V.ρ (b * _) v) = _ • φ (V.ρ b v)
      rw [map_mul, Module.End.mul_apply, mem_weightSpace.1 hv μ, map_smul, map_smul]
    · change t x * φ (V.ρ 1 v) = _
      rw [map_one, Module.End.one_apply]

/-- A subalgebra with the Cartan subalgebra of a torus is everything. -/
theorem mem_of_torus (S : Subalgebra ℂ ((torus Λ).envelopingAlgebra ℂ))
    (hS : ∀ μ, ι (torus Λ) ℂ (lieAlgebra.h (torus Λ) ℂ μ) ∈ S)
    (a : (torus Λ).envelopingAlgebra ℂ) : a ∈ S := by
  have h := map_mem_of_generators (Algebra.lmul ℂ ((torus Λ).envelopingAlgebra ℂ))
    (Subalgebra.toSubmodule S) (fun μ w hw => S.mul_mem (hS μ) hw) (fun i => i.elim0)
    (fun i => i.elim0) a S.one_mem
  simpa using h

section Product

variable {H : Type*} [CommRing H] [HopfAlgebra ℂ H]

/-- The prime ideal of a complex point. -/
def toPrime (x : Points ℂ H ℂ) : PrimeSpectrum H :=
  ⟨RingHom.ker x.hom, RingHom.ker_isPrime _⟩

/-- A complex point of an algebra of finite type above an ideal. -/
theorem exists_algHom_of_ne_top {A : Type*} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    {Q : Ideal A} (hQ : Q ≠ ⊤) : ∃ y : A →ₐ[ℂ] ℂ, Q ≤ RingHom.ker y := by
  obtain ⟨m, hm, hle⟩ := Q.exists_le_maximal hQ
  let := Ideal.Quotient.field m
  have : Module.Finite ℂ (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ m)
  have hb : Function.Bijective (algebraMap ℂ (A ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : ℂ ≃ₐ[ℂ] A ⧸ m := AlgEquiv.ofBijective (Algebra.ofId ℂ _) hb
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ m), fun a ha => ?_⟩
  rw [RingHom.mem_ker, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem.2 (hle ha), map_zero]

/-- **The complex points of the image of a product of closed subsets** are the products of their
complex points. -/
theorem toPrime_mem_range_comap_iff [Algebra.FiniteType ℂ H] (J K : Ideal H) (x : Points ℂ H ℂ) :
    toPrime x ∈ Set.range (PrimeSpectrum.comap ((Algebra.TensorProduct.map
        (Ideal.Quotient.mkₐ ℂ J) (Ideal.Quotient.mkₐ ℂ K)).comp
          (Bialgebra.comulAlgHom ℂ H)).toRingHom) ↔
      ∃ b c : Points ℂ H ℂ, J ≤ RingHom.ker b.hom ∧ K ≤ RingHom.ker c.hom ∧ x = b * c := by
  have : Algebra.FiniteType ℂ ((H ⧸ J) ⊗[ℂ] (H ⧸ K)) := .trans (S := H ⧸ J) inferInstance
    inferInstance
  constructor
  · rintro ⟨Q, hQ⟩
    obtain ⟨y, hy⟩ := exists_algHom_of_ne_top Q.2.ne_top
    let b : Points ℂ H ℂ :=
      .of (y.comp (Algebra.TensorProduct.includeLeft.comp (Ideal.Quotient.mkₐ ℂ J)))
    let c : Points ℂ H ℂ :=
      .of (y.comp (Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ ℂ K)))
    have hφ : y.comp (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ ℂ J)
        (Ideal.Quotient.mkₐ ℂ K)) =
          (Algebra.TensorProduct.lmul' ℂ).comp (Algebra.TensorProduct.map b.hom c.hom) := by
      ext f <;> simp [b, c, ← Algebra.TensorProduct.one_def]
    refine ⟨b, c, fun f hf => ?_, fun f hf => ?_, Points.ext fun f => ?_⟩
    · simp [b, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem.2 hf]
    · simp [c, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem.2 hf]
    · have h1 : f - algebraMap ℂ H (x.hom f) ∈ (toPrime x).asIdeal := by
        simp [toPrime, RingHom.mem_ker]
      rw [← hQ] at h1
      have h2 : y (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ ℂ J) (Ideal.Quotient.mkₐ ℂ K)
          (Bialgebra.comulAlgHom ℂ H (f - algebraMap ℂ H (x.hom f)))) = 0 := hy h1
      rw [← AlgHom.comp_apply, hφ, map_sub, map_sub, AlgHom.commutes, AlgHom.commutes,
        sub_eq_zero] at h2
      exact h2.symm
  · rintro ⟨b, c, hb, hc, rfl⟩
    let y : (H ⧸ J) ⊗[ℂ] (H ⧸ K) →ₐ[ℂ] ℂ := (Algebra.TensorProduct.lmul' ℂ).comp
      (Algebra.TensorProduct.map (Ideal.Quotient.liftₐ J b.hom hb)
        (Ideal.Quotient.liftₐ K c.hom hc))
    refine ⟨⟨RingHom.ker y, RingHom.ker_isPrime _⟩, PrimeSpectrum.ext (Ideal.ext fun f => ?_)⟩
    have hφ : y.comp (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ ℂ J)
        (Ideal.Quotient.mkₐ ℂ K)) =
          (Algebra.TensorProduct.lmul' ℂ).comp (Algebra.TensorProduct.map b.hom c.hom) := by
      ext f <;> simp [y]
    have h := DFunLike.congr_fun hφ (Bialgebra.comulAlgHom ℂ H f)
    exact iff_of_eq (congrArg (· = 0) h)

/-- The product with a closed subset through the identity covers the other factor. -/
theorem mem_range_comap_of_le (J K : Ideal H) (hK : K ≤ RingHom.ker (Bialgebra.counitAlgHom ℂ H))
    (p : PrimeSpectrum H) (hp : J ≤ p.asIdeal) :
    p ∈ Set.range (PrimeSpectrum.comap ((Algebra.TensorProduct.map
        (Ideal.Quotient.mkₐ ℂ J) (Ideal.Quotient.mkₐ ℂ K)).comp
          (Bialgebra.comulAlgHom ℂ H)).toRingHom) := by
  let ψ : (H ⧸ J) ⊗[ℂ] (H ⧸ K) →ₐ[ℂ] H ⧸ p.asIdeal :=
    (Algebra.TensorProduct.lmul' ℂ).comp (Algebra.TensorProduct.map
      (Ideal.Quotient.factorₐ ℂ hp) ((Algebra.ofId ℂ _).comp
        (Ideal.Quotient.liftₐ K (Bialgebra.counitAlgHom ℂ H) hK)))
  have hψ : ∀ f, ψ (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ ℂ J) (Ideal.Quotient.mkₐ ℂ K)
      (Coalgebra.comul f)) = Ideal.Quotient.mk p.asIdeal f := by
    intro f
    have h : ∀ t : H ⊗[ℂ] H, ψ (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ ℂ J)
        (Ideal.Quotient.mkₐ ℂ K) t) = Ideal.Quotient.mk p.asIdeal
          (TensorProduct.rid ℂ H (Coalgebra.counit.lTensor H t)) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul u v => simp [ψ, Algebra.smul_def, Algebra.ofId_apply, mul_comm]
    rw [h, Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]
  refine ⟨PrimeSpectrum.comap ψ.toRingHom ⊥, PrimeSpectrum.ext (Ideal.ext fun f => ?_)⟩
  change ψ _ = 0 ↔ _
  exact (iff_of_eq (congrArg (· = 0) (hψ f))).trans Ideal.Quotient.eq_zero_iff_mem

end Product

end FurtherTheorems.PuncturedSurface.OpenCell

end
