/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KLR.GrothendieckRing
import Canon.KLR.ParabolicInduction
import Canon.Lemmas.GradedModule.BiproductSum
import Canon.Lemmas.GradedModule.OuterDesc

/-!
# A restriction decomposition is an isomorphism with a direct sum of outer tensor products

For a graded module `X` over the Khovanov–Lauda–Rouquier algebra `R(ν' + ν'')`, the restriction
`1_{ν',ν''} X` is a graded module over `R(ν') ⊗ R(ν'')`
(`KLRAlgebra.parabolicRes`).  The predicate `KLRAlgebra.IsRestrictionDecomposition` says, in
terms of bilinear maps `φ a : M a × N a → X`, that this restriction is the direct sum of the
outer tensor products `M a ⊠ N a`.  This file shows that it holds exactly when the restriction
is isomorphic, as a graded module over `R(ν') ⊗ R(ν'')`, to the biproduct of the graded modules
`M a ⊠ N a` (`KLRAlgebra.isRestrictionDecomposition_iff_nonempty_iso`).

## Main statements

* `KLRAlgebra.parabolicResVal`: the inclusion of the restriction `1_{ν',ν''} X` in `X`.
* `KLRAlgebra.restrictionOuterHom`: the morphism `M ⊠ N ⟶ 1_{ν',ν''} X` of a bilinear map
  `φ : M × N → X` with `φ (r m) (s x) = ι(r ⊗ s) φ m x` that adds the degrees.
* `KLRAlgebra.outerHomBilinear`: the bilinear map `M × N → X` of a morphism
  `M ⊠ N ⟶ 1_{ν',ν''} X`.
* `KLRAlgebra.nonempty_parabolicRes_iso_biproduct_outer`,
  `KLRAlgebra.exists_bilinear_of_parabolicRes_iso`: the two directions.
-/

universe u v

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace KLRAlgebra

open GradedModuleCatB

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

section Val

variable {ν' ν'' : Multiset I} (X : GradedModuleCatB (grading c Q (ν' + ν'')))

/-- The inclusion of the restriction `1_{ν',ν''} X` of a graded `R(ν' + ν'')`-module in `X`. -/
noncomputable def parabolicResVal : (parabolicRes c Q ν' ν'').obj X →+ X :=
  (restrictCarrier (juxt Q ν' ν'' :
    KLRAlgebra Q ν' ⊗[k] KLRAlgebra Q ν'' →ₙ+* KLRAlgebra Q (ν' + ν'')) X).subtype

variable {X}

/-- An element of the restriction is determined by its image in `X`. -/
theorem parabolicResVal_injective : Function.Injective (parabolicResVal c Q X) :=
  Subtype.val_injective

/-- An element `t` of `R(ν') ⊗ R(ν'')` acts on the restriction as `ι(t)`. -/
theorem parabolicResVal_smul (t : KLRAlgebra Q ν' ⊗[k] KLRAlgebra Q ν'')
    (y : (parabolicRes c Q ν' ν'').obj X) :
    parabolicResVal c Q X (t • y) = juxt Q ν' ν'' t • parabolicResVal c Q X y :=
  rfl

/-- The elements of the restriction are fixed by `1_{ν',ν''}`. -/
theorem splitIdem_smul_parabolicResVal (y : (parabolicRes c Q ν' ν'').obj X) :
    splitIdem Q ν' ν'' • parabolicResVal c Q X y = parabolicResVal c Q X y := by
  rw [← juxt_coe_one]
  exact y.2

/-- The elements of `X` fixed by `1_{ν',ν''}` are those of the restriction. -/
theorem exists_parabolicResVal_eq {x : X} (hx : splitIdem Q ν' ν'' • x = x) :
    ∃ y : (parabolicRes c Q ν' ν'').obj X, parabolicResVal c Q X y = x := by
  rw [← juxt_coe_one] at hx
  exact ⟨⟨x, hx⟩, rfl⟩

/-- The degrees of the restriction are those of `X`. -/
theorem parabolicResVal_mem_deg {d : ℤ} {y : (parabolicRes c Q ν' ν'').obj X} :
    parabolicResVal c Q X y ∈ X.deg d ↔ y ∈ ((parabolicRes c Q ν' ν'').obj X).deg d :=
  Iff.rfl

/-- A scalar acts on the restriction as on `X`. -/
theorem parabolicResVal_algebraMap_smul (r : k) (y : (parabolicRes c Q ν' ν'').obj X) :
    parabolicResVal c Q X (algebraMap k (KLRAlgebra Q ν' ⊗[k] KLRAlgebra Q ν'') r • y) =
      algebraMap k (KLRAlgebra Q (ν' + ν'')) r • parabolicResVal c Q X y := by
  rw [parabolicResVal_smul, Algebra.algebraMap_eq_smul_one, map_smul, juxt_one,
    Algebra.smul_def, mul_smul, splitIdem_smul_parabolicResVal]

end Val

section Hom

variable {c Q} {ν' ν'' : Multiset I} {X : GradedModuleCatB (grading c Q (ν' + ν''))}
  {M₀ : GradedModuleCatB (grading c Q ν')} {N₀ : GradedModuleCatB (grading c Q ν'')}

/-- The values of a bilinear map `φ` with `φ (r m) (s x) = ι(r ⊗ s) φ m x` are fixed by
`1_{ν',ν''}`. -/
theorem juxt_one_smul_of_map_smul_smul
    (φ : Base M₀ →ₗ[k] Base N₀ →ₗ[k] Base X)
    (h1 : ∀ (r : KLRAlgebra Q ν') (s : KLRAlgebra Q ν'') (m : M₀) (x : N₀),
      φ (r • m) (s • x) = juxt Q ν' ν'' (r ⊗ₜ[k] s) • φ m x) (m : M₀) (x : N₀) :
    (juxt Q ν' ν'' :
      KLRAlgebra Q ν' ⊗[k] KLRAlgebra Q ν'' →ₙ+* KLRAlgebra Q (ν' + ν'')) 1 • (φ m x : X) =
        φ m x := by
  have h := h1 1 1 m x
  rw [one_smul, one_smul] at h
  exact h.symm

/-- A bilinear map `φ : M × N → X` with `φ (r m) (s x) = ι(r ⊗ s) φ m x`, as a biadditive map
into the restriction `1_{ν',ν''} X`. -/
noncomputable def restrictionBilinear (φ : Base M₀ →ₗ[k] Base N₀ →ₗ[k] Base X)
    (h1 : ∀ (r : KLRAlgebra Q ν') (s : KLRAlgebra Q ν'') (m : M₀) (x : N₀),
      φ (r • m) (s • x) = juxt Q ν' ν'' (r ⊗ₜ[k] s) • φ m x) :
    M₀ →+ N₀ →+ (parabolicRes c Q ν' ν'').obj X :=
  AddMonoidHom.mk' (fun m => AddMonoidHom.mk'
      (fun x => (⟨φ m x, juxt_one_smul_of_map_smul_smul φ h1 m x⟩ :
        GradedModuleCatB.restrictCarrier (juxt Q ν' ν'' :
          KLRAlgebra Q ν' ⊗[k] KLRAlgebra Q ν'' →ₙ+* KLRAlgebra Q (ν' + ν'')) X))
      fun x x' => Subtype.ext (map_add (φ m) x x'))
    fun m m' => AddMonoidHom.ext fun x => Subtype.ext (LinearMap.map_add₂ φ m m' x)

/-- A bilinear map `φ : M × N → X` with `φ (r m) (s x) = ι(r ⊗ s) φ m x` that adds the degrees
induces a morphism from the outer tensor product `M ⊠ N` to the restriction `1_{ν',ν''} X`. -/
noncomputable def restrictionOuterHom (φ : Base M₀ →ₗ[k] Base N₀ →ₗ[k] Base X)
    (h1 : ∀ (r : KLRAlgebra Q ν') (s : KLRAlgebra Q ν'') (m : M₀) (x : N₀),
      φ (r • m) (s • x) = juxt Q ν' ν'' (r ⊗ₜ[k] s) • φ m x)
    (h2 : ∀ (d d' : ℤ) (m : M₀) (x : N₀), m ∈ M₀.deg d → x ∈ N₀.deg d' →
      (φ m x : X) ∈ X.deg (d + d')) :
    outer M₀ N₀ ⟶ (parabolicRes c Q ν' ν'').obj X :=
  outerDesc (restrictionBilinear φ h1)
    (fun r s m x => parabolicResVal_injective c Q (h1 r s m x))
    fun d d' m x hm hx => h2 d d' m x hm hx

/-- The morphism induced by `φ` is the linear map induced by `φ` on the tensor product. -/
theorem parabolicResVal_restrictionOuterHom (φ : Base M₀ →ₗ[k] Base N₀ →ₗ[k] Base X)
    (h1 : ∀ (r : KLRAlgebra Q ν') (s : KLRAlgebra Q ν'') (m : M₀) (x : N₀),
      φ (r • m) (s • x) = juxt Q ν' ν'' (r ⊗ₜ[k] s) • φ m x)
    (h2 : ∀ (d d' : ℤ) (m : M₀) (x : N₀), m ∈ M₀.deg d → x ∈ N₀.deg d' →
      (φ m x : X) ∈ X.deg (d + d')) (t : outer M₀ N₀) :
    parabolicResVal c Q X ((restrictionOuterHom φ h1 h2).1 t) = TensorProduct.lift φ t := by
  refine outer_induction_mk (motive := fun t =>
    parabolicResVal c Q X ((restrictionOuterHom φ h1 h2).1 t) = TensorProduct.lift φ t)
    ?_ (fun m x => ?_) (fun t t' ht ht' => ?_) t
  · rw [map_zero, map_zero]
    exact (map_zero (TensorProduct.lift φ)).symm
  · exact congrArg (parabolicResVal c Q X) (outerDesc_outerMk _ _ _ m x)
  · rw [map_add, map_add, ht, ht']
    exact (map_add (TensorProduct.lift φ) t t').symm

/-- A morphism `h` from an outer tensor product `M ⊠ N` to the restriction `1_{ν',ν''} X` is
linear over the ground field in the first factor. -/
theorem parabolicResVal_apply_outerMk_smul_left
    (h : outer M₀ N₀ ⟶ (parabolicRes c Q ν' ν'').obj X) (r : k) (m : M₀) (x : N₀) :
    parabolicResVal c Q X (h.1 (outerMk M₀ N₀ (algebraMap k (KLRAlgebra Q ν') r • m) x)) =
      algebraMap k (KLRAlgebra Q (ν' + ν'')) r •
        parabolicResVal c Q X (h.1 (outerMk M₀ N₀ m x)) := by
  conv_lhs => rw [← one_smul (KLRAlgebra Q ν'') x, ← outerMk_smul,
    ← Algebra.TensorProduct.algebraMap_apply, map_smul]
  exact parabolicResVal_algebraMap_smul c Q r _

/-- A morphism `h` from an outer tensor product `M ⊠ N` to the restriction `1_{ν',ν''} X`, as a
bilinear map `M × N → X`. -/
noncomputable def outerHomBilinear (h : outer M₀ N₀ ⟶ (parabolicRes c Q ν' ν'').obj X) :
    Base M₀ →ₗ[k] Base N₀ →ₗ[k] Base X :=
  LinearMap.mk₂ k (fun m x => parabolicResVal c Q X (h.1 (outerMk M₀ N₀ m x)))
    (fun m m' x => congrArg (fun f : N₀ →+ X => f x) (map_add ((outerMk M₀ N₀).compr₂
      ((parabolicResVal c Q X).comp h.1.toAddMonoidHom)) m m'))
    (fun r m x => parabolicResVal_apply_outerMk_smul_left h r m x)
    (fun m x x' => map_add (((outerMk M₀ N₀).compr₂
      ((parabolicResVal c Q X).comp h.1.toAddMonoidHom)) m) x x')
    (fun r m x => (congrArg (fun w => parabolicResVal c Q X (h.1 w))
      (outerMk_algebraMap_smul r m x).symm).trans
        (parabolicResVal_apply_outerMk_smul_left h r m x))

/-- The value of the bilinear map of a morphism `h`. -/
theorem outerHomBilinear_apply (h : outer M₀ N₀ ⟶ (parabolicRes c Q ν' ν'').obj X) (m : M₀)
    (x : N₀) :
    outerHomBilinear h m x = parabolicResVal c Q X (h.1 (outerMk M₀ N₀ m x)) :=
  rfl

/-- The linear map induced on the tensor product by the bilinear map of a morphism `h` is
`h`. -/
theorem lift_outerHomBilinear (h : outer M₀ N₀ ⟶ (parabolicRes c Q ν' ν'').obj X)
    (t : outer M₀ N₀) :
    TensorProduct.lift (outerHomBilinear h) t = parabolicResVal c Q X (h.1 t) := by
  refine outer_induction_mk (motive := fun t =>
    TensorProduct.lift (outerHomBilinear h) t = parabolicResVal c Q X (h.1 t))
    ?_ (fun m x => rfl) (fun t t' ht ht' => ?_) t
  · rw [map_zero, map_zero]
    exact map_zero (TensorProduct.lift (outerHomBilinear h))
  · rw [map_add, map_add, ← ht, ← ht']
    exact map_add (TensorProduct.lift (outerHomBilinear h)) t t'

end Hom

section Iso

variable {c Q} {ν' ν'' : Multiset I} {X : GradedModuleCatB (grading c Q (ν' + ν''))} {n : ℕ}
  {M : Fin n → GradedModuleCatB (grading c Q ν')}
  {N : Fin n → GradedModuleCatB (grading c Q ν'')}

/-- Bilinear maps `φ a : M a × N a → X` that make the restriction `1_{ν',ν''} X` the direct sum
of the outer tensor products `M a ⊠ N a` give an isomorphism of graded modules. -/
theorem nonempty_parabolicRes_iso_biproduct_outer
    (φ : ∀ a, Base (M a) →ₗ[k] Base (N a) →ₗ[k] Base X)
    (h1 : ∀ (a : Fin n) (r : KLRAlgebra Q ν') (s : KLRAlgebra Q ν'') (m : M a) (x : N a),
      φ a (r • m) (s • x) = juxt Q ν' ν'' (r ⊗ₜ[k] s) • φ a m x)
    (h2 : ∀ (a : Fin n) (d d' : ℤ) (m : M a) (x : N a), m ∈ (M a).deg d → x ∈ (N a).deg d' →
      (φ a m x : X) ∈ X.deg (d + d'))
    (h3 : Function.Injective
      (DirectSum.toModule k (Fin n) (Base X) fun a => TensorProduct.lift (φ a)))
    (h4 : ∀ x : X, (∃ t, DirectSum.toModule k (Fin n) (Base X)
      (fun a => TensorProduct.lift (φ a)) t = x) ↔ splitIdem Q ν' ν'' • x = x) :
    Nonempty ((parabolicRes c Q ν' ν'').obj X ≅ ⨁ fun a => outer (M a) (N a)) := by
  classical
  let g : ∀ a, outer (M a) (N a) ⟶ (parabolicRes c Q ν' ν'').obj X := fun a =>
    restrictionOuterHom (φ a) (h1 a) (h2 a)
  have key : ∀ t : DirectSum (Fin n) fun a => outer (M a) (N a),
      parabolicResVal c Q X (DirectSum.toAddMonoid (fun a =>
        ((g a).1 : outer (M a) (N a) →+ (parabolicRes c Q ν' ν'').obj X)) t) =
        DirectSum.toModule k (Fin n) (Base X) (fun a => TensorProduct.lift (φ a)) t := by
    intro t
    induction t using DirectSum.induction_on with
    | zero =>
      rw [map_zero, map_zero]
      exact (map_zero (DirectSum.toModule k (Fin n) (Base X)
        fun a => TensorProduct.lift (φ a))).symm
    | of a w =>
      rw [DirectSum.toAddMonoid_of]
      exact (parabolicResVal_restrictionOuterHom (φ a) (h1 a) (h2 a) w).trans
        (DirectSum.toModule_lof k (M := fun a => Base (M a) ⊗[k] Base (N a))
          (φ := fun a => TensorProduct.lift (φ a)) a w).symm
    | add t t' ht ht' =>
      rw [map_add, map_add, ht, ht']
      exact (map_add (DirectSum.toModule k (Fin n) (Base X)
        fun a => TensorProduct.lift (φ a)) t t').symm
  refine nonempty_iso_biproduct_of_bijective (fun a => outer (M a) (N a)) _ g
    ⟨fun t t' htt' => h3 ?_, fun y => ?_⟩
  · rw [← key t, ← key t']
    exact congrArg (parabolicResVal c Q X) htt'
  · obtain ⟨t, ht⟩ := (h4 (parabolicResVal c Q X y)).2 (splitIdem_smul_parabolicResVal c Q y)
    exact ⟨t, parabolicResVal_injective c Q ((key t).trans ht)⟩

/-- An isomorphism of the restriction `1_{ν',ν''} X` with a direct sum of outer tensor products
`M a ⊠ N a` gives bilinear maps `φ a : M a × N a → X` that make the restriction the direct sum
of the outer tensor products. -/
theorem exists_bilinear_of_parabolicRes_iso
    (E : (parabolicRes c Q ν' ν'').obj X ≅ ⨁ fun a => outer (M a) (N a)) :
    ∃ φ : ∀ a, Base (M a) →ₗ[k] Base (N a) →ₗ[k] Base X,
      (∀ (a : Fin n) (r : KLRAlgebra Q ν') (s : KLRAlgebra Q ν'') (m : M a) (x : N a),
        φ a (r • m) (s • x) = juxt Q ν' ν'' (r ⊗ₜ[k] s) • φ a m x) ∧
      (∀ (a : Fin n) (d d' : ℤ) (m : M a) (x : N a), m ∈ (M a).deg d → x ∈ (N a).deg d' →
        (φ a m x : X) ∈ X.deg (d + d')) ∧
      Function.Injective
        (DirectSum.toModule k (Fin n) (Base X) fun a => TensorProduct.lift (φ a)) ∧
      ∀ x : X, (∃ t, DirectSum.toModule k (Fin n) (Base X)
        (fun a => TensorProduct.lift (φ a)) t = x) ↔ splitIdem Q ν' ν'' • x = x := by
  classical
  let h : ∀ a, outer (M a) (N a) ⟶ (parabolicRes c Q ν' ν'').obj X := fun a =>
    biproduct.ι (fun a => outer (M a) (N a)) a ≫ E.inv
  have hbij := bijective_toAddMonoid_of_iso (fun a => outer (M a) (N a)) _ E
  have key : ∀ t : DirectSum (Fin n) fun a => outer (M a) (N a),
      DirectSum.toModule k (Fin n) (Base X) (fun a => TensorProduct.lift (outerHomBilinear (h a)))
        t = parabolicResVal c Q X (DirectSum.toAddMonoid (fun a =>
          ((h a).1 : outer (M a) (N a) →+ (parabolicRes c Q ν' ν'').obj X)) t) := by
    intro t
    induction t using DirectSum.induction_on with
    | zero =>
      rw [map_zero, map_zero]
      exact map_zero (DirectSum.toModule k (Fin n) (Base X)
        fun a => TensorProduct.lift (outerHomBilinear (h a)))
    | of a w =>
      rw [DirectSum.toAddMonoid_of]
      exact (DirectSum.toModule_lof k (M := fun a => Base (M a) ⊗[k] Base (N a))
        (φ := fun a => TensorProduct.lift (outerHomBilinear (h a))) a w).trans
          (lift_outerHomBilinear (h a) w)
    | add t t' ht ht' =>
      rw [map_add, map_add, ← ht, ← ht']
      exact map_add (DirectSum.toModule k (Fin n) (Base X)
        fun a => TensorProduct.lift (outerHomBilinear (h a))) t t'
  refine ⟨fun a => outerHomBilinear (h a), fun a r s m x => ?_, fun a d d' m x hm hx => ?_,
    fun t t' htt' => hbij.1 (parabolicResVal_injective c Q ?_), fun x => ⟨?_, fun hx => ?_⟩⟩
  · rw [outerHomBilinear_apply, outerHomBilinear_apply, ← outerMk_smul, map_smul,
      parabolicResVal_smul]
    rfl
  · exact (parabolicResVal_mem_deg c Q).2 ((h a).2 _ _ (outerMk_mem_deg hm hx))
  · rw [← key t, ← key t']
    exact htt'
  · rintro ⟨t, rfl⟩
    rw [key t]
    exact splitIdem_smul_parabolicResVal c Q _
  · obtain ⟨y, rfl⟩ := exists_parabolicResVal_eq c Q hx
    obtain ⟨t, ht⟩ := hbij.2 y
    exact ⟨t, (key t).trans (congrArg (parabolicResVal c Q X) ht)⟩

end Iso

/-- A restriction decomposition is an isomorphism of the restricted module with a direct sum
of outer tensor products: the restriction `1_{ν',ν''} X` of a graded `R(ν' + ν'')`-module is the
direct sum of the outer tensor products `M a ⊠ N a` through bilinear maps `M a × N a → X`
exactly when it is isomorphic, as a graded module over `R(ν') ⊗ R(ν'')`, to the biproduct of
the graded modules `M a ⊠ N a`. -/
theorem isRestrictionDecomposition_iff_nonempty_iso {ν' ν'' : Multiset I}
    (X : GradedModuleCatB (grading c Q (ν' + ν''))) {n : ℕ}
    (M : Fin n → GradedModuleCatB (grading c Q ν'))
    (N : Fin n → GradedModuleCatB (grading c Q ν'')) :
    IsRestrictionDecomposition c Q X M N ↔
      Nonempty ((parabolicRes c Q ν' ν'').obj X ≅ ⨁ fun a => outer (M a) (N a)) :=
  ⟨fun ⟨φ, h1, h2, h3, h4⟩ => nonempty_parabolicRes_iso_biproduct_outer φ h1 h2 h3 h4,
    fun ⟨E⟩ => exists_bilinear_of_parabolicRes_iso E⟩

end KLRAlgebra
