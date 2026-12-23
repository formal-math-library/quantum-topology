/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.TensorSection
import Canon.Lemmas.ClassicalLanglands.CurveBridge.OperationFrames
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Cech.TwoCover
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.BoxExtend
import Canon.Lemmas.RingTheory.BaseChangeMap
import Canon.ClassicalLanglands.AffineGrassmannian

/-!
# Sections over affine charts of tensor products and pullbacks

Over an affine open the sections of the tensor product of a module with a frame and a
quasi-coherent module are the tuples of sections of the latter.  The sections of the pullback of a
module on a curve to its product with the spectrum of an algebra `R` are those on the curve with
scalars extended to `R`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_tensorObj_equiv`: tensor products with a framed module.
* `AlgebraicGeometry.DetCohomology.exists_pullbackFst_equiv`: pullbacks to a product.
* `AlgebraicGeometry.DetCohomology.exists_restriction`: the sections over a chart as functions on a
  smaller one on which the module has a generator.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct
open ClassicalLanglands.CurveBridge

namespace AlgebraicGeometry

/-- **Sections of a tensor product with a framed module** over an affine open. -/
theorem Scheme.Modules.exists_tensorObj_equiv {X : Scheme.{u}} {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] {ι : Type*} [Fintype ι] {U W : X.Opens}
    {e : ι → Γ(M, U)} (he : IsFrame M e) (h : W ≤ U) (hW : IsAffineOpen W) :
    ∃ E : (ι → Γ(N, W)) ≃+ Γ(tensorObj M N, W), (∀ (r : Γ(X, W)) a, E (r • a) = r • E a) ∧
      ∀ a, E a = ∑ i, tensorProductSection M N W (M.res h (e i) ⊗ₜ a i) := by
  classical
  let E := (Finsupp.linearEquivFunOnFinite Γ(X, W) Γ(N, W) ι).symm.trans
    (equivFinsuppOfBasisLeft (N := Γ(N, W)) (he.basis h)).symm
  refine ⟨E.toAddEquiv.trans (.ofBijective _ (bijective_tensorProductSection M N hW)),
    fun r a => ?_, fun a => ?_⟩
  · exact (congrArg (tensorProductSection M N W) (E.map_smul r a)).trans
      (tensorProductSection_smul M N W r _)
  · refine Eq.trans (congrArg (tensorProductSection M N W) ?_) (map_sum _ _ _)
    refine (equivFinsuppOfBasisLeft_symm_apply ..).trans ?_
    exact (Finsupp.sum_fintype _ _ fun i => tmul_zero _ _).trans (Finset.sum_congr rfl fun i _ =>
      congrArg (· ⊗ₜ[Γ(X, W)] a i) (he.basis_apply h i))

/-- Change of the sections of the first factor in a sum of products of sections. -/
theorem Scheme.Modules.sum_tensorProductSection_change {X : Scheme.{u}} {M N : X.Modules}
    {ι κ : Type*} [Fintype ι] [Fintype κ] {W : X.Opens} {f : ι → Γ(M, W)} {f' : κ → Γ(M, W)}
    {g : ι → κ → Γ(X, W)} (hf : ∀ j, f' j = ∑ i, g i j • f i) (p : κ → Γ(N, W)) :
    ∑ j, tensorProductSection M N W (f' j ⊗ₜ p j) =
      ∑ i, tensorProductSection M N W (f i ⊗ₜ ∑ j, g i j • p j) := by
  simp only [hf, sum_tmul, tmul_sum, map_sum, smul_tmul]
  exact Finset.sum_comm

namespace DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {L : X.Modules}
  [L.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) (R : Type u) [CommRing R] [Algebra k R]

include hU

/-- **Sections of a pullback to a product with an affine scheme.** -/
theorem exists_pullbackFst_equiv :
    letI := Module.compHom Γ(L, U) (constants f U)
    let S := (Spec (.of R)).asOver (Spec (.of k))
    let σ (r : R) : Γ(S.left, ⊤) := (Scheme.ΓSpecIso (.of R)).inv r
    ∃ e : R ⊗[k] Γ(L, U) ≃+
        Γ((Scheme.Modules.pullback (Limits.pullback.fst f S.hom)).obj L, box f S U ⊤),
      (∀ r z, e (r • z) = σ r • e z) ∧
      ∀ r m, e (r ⊗ₜ m) = σ r • pullbackFst (f := f) (S := S) L U ⊤ m := by
  intro S σ
  let := Module.compHom Γ(L, U) (constants f U)
  have h := isBaseChangeMap_pullbackSection_fst (f := f) (S := S) (V := ⊤) L hU
    (isAffineOpen_top (Spec (.of R)))
  let τ : R ≃+* Γ(S.left, ⊤) := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm
  have hτ (b : k) : constants S.hom ⊤ b = τ (algebraMap k R b) := by
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap k R))) b).symm
    exact ConcreteCategory.congr_hom (S.left.presheaf.map_id _) _
  let N := Γ((Scheme.Modules.pullback (Limits.pullback.fst f S.hom)).obj L, box f S U ⊤)
  let := Module.compHom N τ.toRingHom
  let := Module.compHom N (algebraMap k R)
  have : IsScalarTower k R N := .of_algebraMap_smul fun _ _ => rfl
  have h' := h.of_addEquiv (φ' := algebraMap k R) (u' := pullbackFst (f := f) (S := S) L U ⊤)
    (.refl k) τ.symm (fun b => τ.symm_apply_eq.2 (hτ b) |>.symm) (.refl _) (.refl N)
    (fun _ _ => rfl) (fun r n => congrArg (· • n) (τ.apply_symm_apply r).symm) fun _ => rfl
  let u : Γ(L, U) →ₗ[k] N :=
    { pullbackFst (f := f) (S := S) L U ⊤ with map_smul' := fun b m => h'.map_smul b m }
  have hu : IsBaseChange R u := h'.isBaseChange rfl u fun _ => rfl
  exact ⟨hu.equiv.toAddEquiv, hu.equiv.map_smul, hu.equiv_tmul⟩

omit hU
variable {U' : X.Opens} [Algebra k Γ(X, U')]

include hU in
/-- The same with a generator. -/
theorem exists_function_equiv [Algebra k Γ(X, U)] (halg : algebraMap k Γ(X, U) = constants f U)
    {l : Γ(L, U)} (hl : Function.Bijective fun a : Γ(X, U) => a • l) :
    let S := (Spec (.of R)).asOver (Spec (.of k))
    let σ (r : R) : Γ(S.left, ⊤) := (Scheme.ΓSpecIso (.of R)).inv r
    ∃ e : R ⊗[k] Γ(X, U) ≃+
        Γ((Scheme.Modules.pullback (Limits.pullback.fst f S.hom)).obj L, box f S U ⊤),
      ∀ r a, e (r ⊗ₜ a) = σ r • pullbackFst (f := f) (S := S) L U ⊤ (a • l) := by
  intro S σ
  let := Module.compHom Γ(L, U) (constants f U)
  obtain ⟨e, -, he⟩ := exists_pullbackFst_equiv (f := f) (L := L) hU R
  let g : Γ(X, U) →ₗ[k] Γ(L, U) :=
    { toFun := fun a => a • l
      map_add' := fun a b => add_smul a b l
      map_smul' := fun c a => by
        rw [Algebra.smul_def, halg]
        exact mul_smul (constants f U c) a l }
  exact ⟨((LinearEquiv.ofBijective g hl).lTensor R).toAddEquiv.trans e, fun r a => he r (g a)⟩

variable {R} in
include hU in
/-- **Sections over a chart as functions on a smaller one.** -/
theorem exists_restriction (halg : algebraMap k Γ(X, U') = constants f U') (h : U' ≤ U)
    {l : Γ(L, U')} (hl : Function.Bijective fun a : Γ(X, U') => a • l)
    (hinj : Function.Injective (L.res h)) {N : Submodule k Γ(X, U')}
    (hN : ∀ a, a ∈ N ↔ ∃ c : Γ(L, U), L.res h c = a • l) :
    let S := (Spec (.of R)).asOver (Spec (.of k))
    let σ (r : R) : Γ(S.left, ⊤) := (Scheme.ΓSpecIso (.of R)).inv r
    let P := (Scheme.Modules.pullback (Limits.pullback.fst f S.hom)).obj L
    ∀ (Θ : R ⊗[k] Γ(X, U') ≃+ Γ(P, box f S U' ⊤)) (_ : ∀ r a, Θ (r ⊗ₜ a) =
        σ r • pullbackFst (f := f) (S := S) L U' ⊤ (a • l)),
    ∃ x : Γ(P, box f S U ⊤) →+ R ⊗[k] Γ(X, U'), Function.Injective x ∧
      Set.range x = LinearMap.range (N.subtype.lTensor R) ∧ (∀ r p, x (σ r • p) = r • x p) ∧
      ∀ p, P.res (box_mono h le_rfl) p = Θ (x p) := by
  intro S σ P Θ hΘ
  let := Module.compHom Γ(L, U) (constants f U)
  obtain ⟨E, hE', hE⟩ := exists_pullbackFst_equiv (f := f) (L := L) hU R
  let g := Equiv.ofBijective _ hl
  have hg c : g.symm c • l = c := g.apply_symm_apply c
  let ψ : Γ(L, U) →ₗ[k] Γ(X, U') :=
    { toFun := fun c => g.symm (L.res h c)
      map_add' := fun c d => hl.1 (by
        show g.symm (L.res h (c + d)) • l = (g.symm (L.res h c) + g.symm (L.res h d)) • l
        rw [hg, add_smul, hg, hg]
        exact map_add _ _ _)
      map_smul' := fun r c => hl.1 (by
        show g.symm (L.res h (constants f U r • c)) • l = (r • g.symm (L.res h c)) • l
        rw [hg, Algebra.smul_def, mul_smul, hg, halg, Scheme.Modules.res_smul]
        exact congrArg (· • L.res h c) (map_constants f h r)) }
  have hψ c : ψ c • l = L.res h c := hg _
  have hψi : Function.Injective ψ := fun c d hcd => hinj (by rw [← hψ, ← hψ, hcd])
  obtain rfl : LinearMap.range ψ = N := by
    ext a
    refine .trans (exists_congr fun c => ?_) (hN a).symm
    rw [← hψ]
    exact hl.1.eq_iff.symm
  refine ⟨(ψ.lTensor R).toAddMonoidHom.comp E.symm.toAddMonoidHom,
    (Module.Flat.lTensor_preserves_injective_linearMap (M := R) ψ hψi).comp E.symm.injective,
    ?_, fun r p => ?_, fun p => ?_⟩
  · rw [← LinearMap.lTensor_range]
    exact E.symm.surjective.range_comp (ψ.lTensor R)
  · obtain ⟨z, rfl⟩ := E.surjective p
    rw [← hE']
    suffices ψ.lTensor R (r • z) = r • ψ.lTensor R z by simpa
    exact (ψ.baseChange R).map_smul r z
  · obtain ⟨z, rfl⟩ := E.surjective p
    suffices P.res (box_mono h le_rfl) (E z) = Θ (ψ.lTensor R z) by simpa
    induction z with
    | zero =>
      rw [map_zero, map_zero, map_zero]
      exact map_zero _
    | add y z hy hz =>
      rw [map_add, map_add, map_add, ← hy, ← hz]
      exact map_add _ _ _
    | tmul r c =>
      rw [hE, LinearMap.lTensor_tmul, hΘ, hψ]
      refine (resSec_box_smul _ _ _).trans (congrArg (σ r • ·) ?_)
      exact (Scheme.Modules.res_pullbackSection L _ _ c).trans
        (Scheme.Modules.pullbackSection_res L _ h c).symm

end DetCohomology

end AlgebraicGeometry
