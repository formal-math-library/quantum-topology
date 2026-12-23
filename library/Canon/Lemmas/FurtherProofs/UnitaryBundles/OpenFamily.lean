/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Open families of points of an algebra

Functions on an algebra of finite type whose differentials span the cotangent space at a point
separate the points near it.  So a smooth family of points with an injective derivative and with
as many parameters as the tangent space has dimensions contains all points near its members.

## Main results

* `Derivation.exists_separating`: functions whose differentials span the cotangent space separate
  nearby points.
* `Algebra.FiniteType.exists_fderiv_eq`: every tangent vector is one of such a family.
* `Algebra.FiniteType.eventually_exists_eq`: families of points with a bijective derivative are
  open.
-/

open TensorProduct Filter Topology Algebra.TensorProduct Module

section Separating

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B] [Algebra B k] [IsScalarTower k B k]

/-- There are functions whose differentials are a basis of the cotangent space. -/
theorem Derivation.exists_coordinates [Algebra.FiniteType k B] :
    ∃ b : Fin (finrank k (Derivation k B k)) → B,
      ∀ D : Derivation k B k, (∀ i, D (b i) = 0) → D = 0 := by
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := k) (A := B)
  let ev : Derivation k B k →ₗ[k] S → k :=
    { toFun := fun D i => D i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have : FiniteDimensional k (Derivation k B k) := FiniteDimensional.of_injective ev
    fun D D' h => Derivation.ext_of_adjoin_eq_top S hS fun a ha => congrFun h ⟨a, ha⟩
  let e : B → Dual k (Derivation k B k) := fun c =>
    { toFun := fun D => D c, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have htop : Submodule.span k (Set.range e) = ⊤ := Submodule.span_eq_top_of_ne_zero fun D hD => by
    by_contra! h
    exact hD (Derivation.ext fun c => h _ ⟨c, rfl⟩)
  obtain ⟨f, hf, hspan, -⟩ := Submodule.exists_fun_fin_finrank_span_eq k (Set.range e)
  choose b hb using hf
  have hn : finrank k (Submodule.span k (Set.range e)) = finrank k (Derivation k B k) := by
    rw [htop, finrank_top, Subspace.dual_finrank_eq]
  refine ⟨fun i => b (Fin.cast hn.symm i), fun D hD => Derivation.ext fun c => ?_⟩
  have h1 : e c ∈ Submodule.span k (Set.range f) := by
    rw [hspan]
    exact Submodule.subset_span ⟨c, rfl⟩
  have h2 : Submodule.span k (Set.range f) ≤ LinearMap.ker (Dual.eval k _ D) :=
    Submodule.span_le.2 fun _ ⟨i, hi⟩ => by
      rw [← hi, ← hb i]
      exact hD (Fin.cast hn i)
  exact h2 h1

/-- **Functions whose differentials span the cotangent space separate nearby points.** -/
theorem Derivation.exists_separating [Algebra.FiniteType k B] {ι : Type*} {b : ι → B}
    (hb : ∀ D : Derivation k B k, (∀ i, D (b i) = 0) → D = 0) :
    ∃ s : B ⊗[k] B,
      productMap (IsScalarTower.toAlgHom k B k) (IsScalarTower.toAlgHom k B k) s = 1 ∧
        ∀ y y' : B →ₐ[k] k, (∀ i, y (b i) = y' (b i)) → productMap y y' s ≠ 0 → y = y' := by
  let x := IsScalarTower.toAlgHom k B k
  let m : Ideal (B ⊗[k] B) := RingHom.ker (productMap x x)
  let J := KaehlerDifferential.ideal k B
  let J' : Ideal (B ⊗[k] B) := Ideal.span (Set.range fun i => 1 ⊗ₜ[k] b i - b i ⊗ₜ[k] 1)
  have key : J ≤ J' ⊔ m • J := by
    by_contra h
    obtain ⟨j, hj, hjW⟩ := SetLike.not_le_iff_exists.1 h
    obtain ⟨φ, hφj, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
      (p := (J' ⊔ m • J).restrictScalars k) hjW inferInstance
    have hφ' : ∀ a ∈ J' ⊔ m • J, φ a = 0 := fun a ha =>
      (Submodule.mem_bot k).1 (hφ ▸ Submodule.mem_map_of_mem ha)
    have hmul : ∀ u, ∀ a ∈ J, φ (u * a) = productMap x x u * φ a := fun u a ha => by
      have h1 : u - algebraMap k _ (productMap x x u) ∈ m := by
        simp [m, RingHom.mem_ker]
      have h2 := hφ' _ (Submodule.mem_sup_right (Submodule.smul_mem_smul h1 ha))
      rw [smul_eq_mul, sub_mul, map_sub, ← Algebra.smul_def, sub_eq_zero] at h2
      exact h2.trans (φ.map_smul _ a)
    have hd : ∀ c : B, 1 ⊗ₜ[k] c - c ⊗ₜ[k] 1 ∈ J :=
      KaehlerDifferential.one_smul_sub_smul_one_mem_ideal k
    let D : Derivation k B k := Derivation.mk'
      (φ ∘ₗ (includeRight.toLinearMap - (includeLeft (S := k)).toLinearMap)) fun a c => by
        have h1 : (1 : B) ⊗ₜ[k] (a * c) - (a * c) ⊗ₜ[k] (1 : B) =
            1 ⊗ₜ[k] a * (1 ⊗ₜ[k] c - c ⊗ₜ[k] 1) + c ⊗ₜ[k] 1 * (1 ⊗ₜ[k] a - a ⊗ₜ[k] 1) := by
          simp only [mul_sub, tmul_mul_tmul, one_mul, mul_one, mul_comm c a]
          abel
        show φ (1 ⊗ₜ[k] (a * c) - (a * c) ⊗ₜ[k] 1) = a • φ (1 ⊗ₜ[k] c - c ⊗ₜ[k] 1) +
          c • φ (1 ⊗ₜ[k] a - a ⊗ₜ[k] 1)
        rw [h1, map_add, hmul _ _ (hd c), hmul _ _ (hd a), Algebra.smul_def, Algebra.smul_def]
        simp [x]
    have hD : D = 0 := hb D fun i => hφ' _ (Submodule.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
    refine hφj ?_
    clear hφj hjW
    have h3 : J = Ideal.span _ := (KaehlerDifferential.span_range_eq_ideal k B).symm
    rw [h3] at hj
    induction hj using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨c, rfl⟩ := ha
      exact DFunLike.congr_fun hD c
    | zero => exact map_zero φ
    | add a c _ _ ha hc => rw [map_add, ha, hc, add_zero]
    | smul u a ha h => rw [smul_eq_mul, hmul u a (h3 ▸ ha), h, mul_zero]
  obtain ⟨s, hs, hsJ⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (KaehlerDifferential.ideal_fg k B) le_rfl key
  refine ⟨s, by simpa [m, RingHom.mem_ker, sub_eq_zero] using hs, fun y y' h h0 => ?_⟩
  ext c
  have h1 : s * (1 ⊗ₜ[k] c - c ⊗ₜ[k] 1) ∈ J' := hsJ (Submodule.smul_mem_pointwise_smul _ _ _
    (KaehlerDifferential.one_smul_sub_smul_one_mem_ideal k c))
  have h2 : J' ≤ RingHom.ker (productMap y y') := Ideal.span_le.2 fun _ ⟨i, hi⟩ => by
    rw [← hi]
    simp [RingHom.mem_ker, h i]
  have h3 := h2 h1
  rw [RingHom.mem_ker, map_mul, mul_eq_zero, or_iff_right h0, map_sub, sub_eq_zero] at h3
  simpa using h3.symm

end Separating

section Families

variable {B : Type*} [CommRing B] [Algebra ℂ B] [Algebra B ℂ] [IsScalarTower ℂ B ℂ] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {χ : E → B →ₐ[ℂ] ℂ} {q₀ : E}

/-- The derivatives of a family of points of an algebra are derivations. -/
theorem Algebra.exists_derivation_eq_fderiv (hχ : ∀ b, DifferentiableAt ℝ (fun q => χ q b) q₀)
    (h₀ : χ q₀ = IsScalarTower.toAlgHom ℂ B ℂ) (e : E) :
    ∃ D : Derivation ℂ B ℂ, ∀ b, D b = fderiv ℝ (fun q => χ q b) q₀ e := by
  refine ⟨.mk'
    { toFun := fun b => fderiv ℝ (fun q => χ q b) q₀ e
      map_add' := fun b c => by
        simp only [map_add]
        rw [fderiv_fun_add (hχ b) (hχ c), add_apply]
      map_smul' := fun a b => by
        simp only [map_smul]
        rw [fderiv_fun_const_smul (hχ b)]
        rfl } fun b c => ?_, fun _ => rfl⟩
  show fderiv ℝ (fun q => χ q (b * c)) q₀ e = b • fderiv ℝ (fun q => χ q c) q₀ e +
    c • fderiv ℝ (fun q => χ q b) q₀ e
  simp only [map_mul]
  rw [fderiv_fun_mul (hχ b) (hχ c), Algebra.smul_def, Algebra.smul_def, h₀]
  rfl

variable [FiniteDimensional ℝ E] (hχ : ∀ b, ContDiffAt ℝ 1 (fun q => χ q b) q₀)
  (h₀ : χ q₀ = IsScalarTower.toAlgHom ℂ B ℂ)
  (hinj : ∀ e, (∀ b, fderiv ℝ (fun q => χ q b) q₀ e = 0) → e = 0)
  (hdim : finrank ℝ E = 2 * finrank ℂ (Derivation ℂ B ℂ))

include hχ h₀ hinj hdim

/-- In coordinates, an injective derivative is onto if the dimensions agree. -/
theorem Algebra.surjective_fderiv {b : Fin (finrank ℂ (Derivation ℂ B ℂ)) → B}
    (hb : ∀ D : Derivation ℂ B ℂ, (∀ i, D (b i) = 0) → D = 0) :
    Function.Surjective (fderiv ℝ (fun q i => χ q (b i)) q₀) := by
  have hd : ∀ b, DifferentiableAt ℝ (fun q => χ q b) q₀ := fun b =>
    (hχ b).differentiableAt one_ne_zero
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (fun q i => χ q (b i)) q₀).toLinearMap) ?_).1
    ((injective_iff_map_eq_zero _).2 fun e he => ?_)
  · rw [hdim, finrank_real_of_complex, finrank_fin_fun]
  · have h := fderiv_pi (𝕜 := ℝ) fun i => hd (b i)
    obtain ⟨D, hD⟩ := exists_derivation_eq_fderiv hd h₀ e
    have : D = 0 := hb _ fun i => Eq.trans (by rw [hD, h]; rfl) (congrFun he i)
    exact hinj e fun c => (hD c).symm.trans (DFunLike.congr_fun this c)

variable [Algebra.FiniteType ℂ B]

/-- If the derivative of a family of points is injective and the dimensions agree, every tangent
vector is one of the family. -/
theorem Algebra.FiniteType.exists_fderiv_eq (δ : Derivation ℂ B ℂ) :
    ∃ e, ∀ b, fderiv ℝ (fun q => χ q b) q₀ e = δ b := by
  obtain ⟨b, hb⟩ := Derivation.exists_coordinates (k := ℂ) (B := B)
  obtain ⟨e, he⟩ := Algebra.surjective_fderiv hχ h₀ hinj hdim hb fun i => δ (b i)
  obtain ⟨D, hD⟩ := Algebra.exists_derivation_eq_fderiv
    (fun b => (hχ b).differentiableAt one_ne_zero) h₀ e
  have h := fderiv_pi (𝕜 := ℝ) fun i => (hχ (b i)).differentiableAt one_ne_zero
  have : D - δ = 0 := hb _ fun i => by
    rw [Derivation.sub_apply, hD, sub_eq_zero]
    exact Eq.trans (by rw [h]; rfl) (congrFun he i)
  exact ⟨e, fun c => (hD c).symm.trans (DFunLike.congr_fun (sub_eq_zero.1 this) c)⟩

/-- **Families with a bijective derivative are open**: a smooth family of points of an algebra of
finite type, with as many real parameters as the tangent space has real dimensions and an injective
derivative, contains all points near one of its members. -/
theorem Algebra.FiniteType.eventually_exists_eq {X : Type*} [TopologicalSpace X]
    {f : X → B →ₐ[ℂ] ℂ} {x₀ : X} (hf₀ : f x₀ = χ q₀) (hf : ∀ b, ContinuousAt (fun x => f x b) x₀)
    {V : Set E} (hV : V ∈ 𝓝 q₀) : ∀ᶠ x in 𝓝 x₀, ∃ q ∈ V, f x = χ q := by
  have := FiniteDimensional.complete ℝ E
  obtain ⟨b, hb⟩ := Derivation.exists_coordinates (k := ℂ) (B := B)
  obtain ⟨s, hs, hs'⟩ := Derivation.exists_separating hb
  let F : E → Fin (finrank ℂ (Derivation ℂ B ℂ)) → ℂ := fun q i => χ q (b i)
  have hF : ContDiffAt ℝ 1 F q₀ := contDiffAt_pi.2 fun i => hχ (b i)
  have hF' : map F (𝓝 q₀) = 𝓝 (F q₀) := (hF.hasStrictFDerivAt one_ne_zero).map_nhds_eq_of_surj <|
    LinearMap.range_eq_top.2 <| Algebra.surjective_fderiv hχ h₀ hinj hdim hb
  have hc : ∀ t, ContinuousAt (fun p : X × E => productMap (f p.1) (χ p.2) t) (x₀, q₀) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simpa only [map_zero] using continuousAt_const
    | tmul b c =>
      exact (ContinuousAt.comp (f := Prod.fst) (x := (x₀, q₀)) (hf b) continuousAt_fst).mul
        (ContinuousAt.comp (f := Prod.snd) (x := (x₀, q₀)) (hχ c).continuousAt continuousAt_snd)
    | add t u ht hu =>
      simp only [map_add]
      exact ht.add hu
  have h1 : ∀ᶠ p in 𝓝 x₀ ×ˢ 𝓝 q₀, productMap (f p.1) (χ p.2) s ≠ 0 := by
    rw [← nhds_prod_eq]
    refine (hc s).eventually_ne ?_
    rw [hf₀, h₀, hs]
    exact one_ne_zero
  obtain ⟨p, hp, p', hp', h2⟩ := eventually_prod_iff.1 h1
  have h3 : F '' (V ∩ {q | p' q}) ∈ 𝓝 (F q₀) := hF' ▸ image_mem_map (inter_mem hV hp')
  have h4 : Tendsto (fun x i => f x (b i)) (𝓝 x₀) (𝓝 (F q₀)) :=
    tendsto_pi_nhds.2 fun i => by
      have h := hf (b i)
      rwa [ContinuousAt, hf₀] at h
  filter_upwards [hp, h4 h3] with x hx ⟨q, ⟨hq, hq'⟩, h⟩
  exact ⟨q, hq, hs' _ _ (fun i => (congrFun h i).symm) (h2 hx hq')⟩

end Families
