import Canon.Lemmas.FoamCategories.Webster.ScalarTensor

/-!
# Tensoring with the bimodule of a full corner

Let the first algebra have nothing but scalars, let `e` be an idempotent of degree `0` of the
second one, fixed by the reflection, with scalar corner and full, and let the bimodule be
generated over the second algebra by one vector of degree `0` that `e` fixes. Then tensoring with
the bimodule is an equivalence of graded modules, with inverse `N ↦ e N`.

## Main definitions

* `KhovanovStudies.WebsterNegativeCrossing.CornerData`: the data above.
* `KhovanovStudies.WebsterNegativeCrossing.CornerData.restriction`: the functor `N ↦ e N`.
* `KhovanovStudies.WebsterNegativeCrossing.CornerData.unitIso`,
  `KhovanovStudies.WebsterNegativeCrossing.CornerData.counitIso`: it is inverse to the tensor product.
-/

universe u v

open CategoryTheory MulOpposite

namespace KhovanovStudies.WebsterNegativeCrossing

open FoamCat.Webster
open RightGradedModuleCat.GradedBimodule (balanced_ext rightAct rightAct_tmul)

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]

/-- A bijective map of graded modules is an isomorphism. -/
noncomputable def gradedIsoOfBijective {M N : GradedModuleCatB 𝒜} (f : M ⟶ N)
    (hf : Function.Bijective f.1) : M ≅ N where
  hom := f
  inv := ⟨(LinearEquiv.ofBijective f.1 hf).symm.toLinearMap, fun n y hy => by
    let g := LinearEquiv.ofBijective f.1 hf
    have h : GradedModule.component M.isInternal n (g.symm y) = g.symm y := hf.1 (by
      rw [GradedModuleCatB.map_component f, show f.1 (g.symm y) = y from g.apply_symm_apply y,
        GradedModule.component_of_mem N.isInternal hy])
    show g.symm y ∈ M.deg n
    rw [← h]
    exact GradedModule.component_mem M.isInternal n _⟩
  hom_inv_id := Subtype.ext (LinearMap.ext fun x =>
    (LinearEquiv.ofBijective f.1 hf).symm_apply_apply x)
  inv_hom_id := Subtype.ext (LinearMap.ext fun y =>
    (LinearEquiv.ofBijective f.1 hf).apply_symm_apply y)

/-- A vector of degree `0` of a bimodule, with scalars on the left, and an idempotent on the right
that fixes it, such that the vector generates and the idempotent has scalar corner and is full. -/
structure CornerData (ψ : B →ₐ[k] Bᵐᵒᵖ) (P : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ) where
  /-- The first algebra has nothing but scalars. -/
  scalars : Function.Bijective (algebraMap k A)
  /-- The reflection is an involution. -/
  involutive : ∀ b, unop (ψ (unop (ψ b))) = b
  /-- The idempotent. -/
  e : B
  /-- It is idempotent. -/
  idem : e * e = e
  /-- It has degree `0`. -/
  e_mem : e ∈ ℬ 0
  /-- The reflection fixes it. -/
  reflect : ψ e = op e
  /-- The vector. -/
  p : P.carrier
  /-- It has degree `0`. -/
  p_mem : p ∈ P.deg 0
  /-- It is not zero. -/
  p_ne : p ≠ 0
  /-- The idempotent fixes it. -/
  fixed : op e • p = p
  /-- It generates over the second algebra. -/
  generates : ∀ x : P.carrier, ∃ b : B, op b • p = x
  /-- The corner has nothing but scalars. -/
  corner : ∀ z : B, ∃ r : k, e * z * e = algebraMap k B r * e
  /-- The idempotent is full. -/
  full : ∃ l : List (B × B), (l.map fun q => q.1 * e * q.2).sum = 1

namespace CornerData

variable {φ : A →ₐ[k] Aᵐᵒᵖ} {hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n}
  {ψ : B →ₐ[k] Bᵐᵒᵖ} {hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n}
  {P : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ} (c : CornerData ψ P)

omit [GradedAlgebra 𝒜] [GradedAlgebra ℬ] in
/-- The scalar of an element of the first algebra. -/
noncomputable def scalar : A ≃+* k :=
  (RingEquiv.ofBijective (algebraMap k A) c.scalars).symm

omit [GradedAlgebra 𝒜] [GradedAlgebra ℬ] in
/-- The scalar of a scalar. -/
theorem scalar_algebraMap (r : k) : c.scalar (algebraMap k A r) = r :=
  (RingEquiv.ofBijective (algebraMap k A) c.scalars).symm_apply_apply r

/-- The first algebra goes to the corner of the idempotent. -/
noncomputable def cornerMap : A →ₙ+* B where
  toFun a := algebraMap k B (c.scalar a) * c.e
  map_mul' a b := by
    rw [map_mul, map_mul, mul_assoc, mul_assoc, ← mul_assoc c.e,
      ← Algebra.commutes (c.scalar b) c.e, mul_assoc, c.idem]
  map_zero' := by rw [map_zero, map_zero, zero_mul]
  map_add' a b := by rw [map_add, map_add, add_mul]

omit [GradedAlgebra 𝒜] [GradedAlgebra ℬ] in
/-- The unit goes to the idempotent. -/
theorem cornerMap_one : c.cornerMap 1 = c.e := by
  show algebraMap k B (c.scalar 1) * c.e = c.e
  rw [map_one, map_one, one_mul]

omit [GradedAlgebra 𝒜] [GradedAlgebra ℬ] in
/-- A scalar goes to the multiple of the idempotent. -/
theorem cornerMap_algebraMap (r : k) :
    c.cornerMap (algebraMap k A r) = algebraMap k B r * c.e := by
  show algebraMap k B (c.scalar (algebraMap k A r)) * c.e = _
  rw [c.scalar_algebraMap]

omit [GradedAlgebra ℬ] in
/-- The map to the corner keeps degrees. -/
theorem cornerMap_mem (n : ℤ) (a : A) (ha : a ∈ 𝒜 n) : c.cornerMap a ∈ ℬ n := by
  obtain ⟨r, rfl⟩ := c.scalars.2 a
  by_cases hn : n = 0
  · subst hn
    rw [c.cornerMap_algebraMap, ← Algebra.smul_def]
    exact (ℬ 0).smul_mem r c.e_mem
  · have h0 : algebraMap k A r = 0 := by
      have h := DirectSum.decompose_of_mem_same 𝒜 ha
      rw [DirectSum.decompose_of_mem_ne 𝒜 (SetLike.algebraMap_mem_graded 𝒜 r) (Ne.symm hn)] at h
      exact h.symm
    rw [h0, map_zero]
    exact (ℬ n).zero_mem

omit [GradedAlgebra 𝒜] [GradedAlgebra ℬ] in
/-- A scalar on the right of the vector is a scalar on the left. -/
theorem op_scalar_smul (r : k) : op (algebraMap k B r * c.e) • c.p = algebraMap k A r • c.p := by
  rw [op_mul, mul_smul, ← P.central, ← smul_comm (algebraMap k A r) (op c.e), c.fixed]

omit [GradedAlgebra 𝒜] [GradedAlgebra ℬ] in
/-- The idempotent may stand in front of what acts on the vector. -/
theorem op_e_mul_smul (b : B) : op (c.e * b) • c.p = op b • c.p := by
  rw [op_mul, mul_smul, c.fixed]

omit [GradedAlgebra 𝒜] [GradedAlgebra ℬ] in
/-- The vector of the corner is not torsion. -/
theorem eq_zero_of_scalar_smul {r : k} (h : algebraMap k A r • c.p = 0) : r = 0 := by
  by_contra hr
  refine c.p_ne ?_
  rw [← one_smul A c.p, ← map_one (algebraMap k A), ← inv_mul_cancel₀ hr, map_mul, mul_smul, h,
    smul_zero]

omit [GradedAlgebra 𝒜] [GradedAlgebra ℬ] in
/-- What kills the vector kills the idempotent. -/
theorem e_mul_eq_zero {b : B} (h : op b • c.p = 0) : c.e * b = 0 := by
  obtain ⟨l, hl⟩ := c.full
  rw [← mul_one (c.e * b), ← hl, ← List.sum_map_mul_left]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨r, hr⟩ := c.corner (b * q.1)
  have h0 : r = 0 := c.eq_zero_of_scalar_smul (by
    rw [← c.op_scalar_smul, ← hr, mul_assoc c.e, c.op_e_mul_smul, op_mul, op_mul, mul_smul,
      mul_smul, h, smul_zero, smul_zero])
  have e1 : c.e * b * (q.1 * c.e * q.2) = c.e * (b * q.1) * c.e * q.2 := by
    simp only [mul_assoc]
  rw [e1, hr, h0, map_zero, zero_mul, zero_mul]

/-- The element of the right ideal of the idempotent that gives a vector of the bimodule. -/
noncomputable def coef (x : P.carrier) : B :=
  c.e * (c.generates x).choose

omit [GradedAlgebra 𝒜] [GradedAlgebra ℬ] in
/-- It does not depend on the choice. -/
theorem coef_op_smul (b : B) : c.coef (op b • c.p) = c.e * b := by
  rw [coef, ← sub_eq_zero, ← mul_sub]
  refine c.e_mul_eq_zero ?_
  rw [MulOpposite.op_sub, sub_smul, (c.generates (op b • c.p)).choose_spec, sub_self]

omit [GradedAlgebra 𝒜] [GradedAlgebra ℬ] in
/-- It is additive. -/
theorem coef_add (x y : P.carrier) : c.coef (x + y) = c.coef x + c.coef y := by
  obtain ⟨b, rfl⟩ := c.generates x
  obtain ⟨b', rfl⟩ := c.generates y
  rw [← add_smul, ← MulOpposite.op_add, c.coef_op_smul, c.coef_op_smul, c.coef_op_smul, mul_add]

omit [GradedAlgebra 𝒜] [GradedAlgebra ℬ] in
/-- It commutes with the second algebra. -/
theorem coef_op_smul_mul (d : B) (x : P.carrier) : c.coef (op d • x) = c.coef x * d := by
  obtain ⟨b, rfl⟩ := c.generates x
  rw [← mul_smul, ← op_mul, c.coef_op_smul, c.coef_op_smul, mul_assoc]

omit [GradedAlgebra 𝒜] [GradedAlgebra ℬ] in
/-- The idempotent gives the vector. -/
theorem coef_p : c.coef c.p = c.e := by
  conv_lhs => rw [← c.fixed]
  rw [c.coef_op_smul, c.idem]

omit [GradedAlgebra 𝒜] in
/-- It keeps the degree. -/
theorem coef_mem {z : ℤ} {x : P.carrier} (hx : x ∈ P.deg z) : c.coef x ∈ ℬ z := by
  obtain ⟨b, rfl⟩ := c.generates x
  have hb : ∀ b : B, GradedModule.component P.isInternal z (op b • c.p) =
      op (GradedRing.proj ℬ z b) • c.p := by
    intro b
    induction b using DirectSum.Decomposition.inductionOn ℬ with
    | zero => simp
    | add b b' h h' =>
      rw [MulOpposite.op_add, add_smul, map_add, h, h', map_add, MulOpposite.op_add, add_smul]
    | @homogeneous n b =>
      have hm : op (b : B) • c.p ∈ P.deg n := by
        have h := P.op_smul_mem b.2 c.p_mem
        rwa [zero_add, Int.cast_id] at h
      rw [GradedRing.proj_apply]
      by_cases hn : n = z
      · subst hn
        rw [GradedModule.component_of_mem P.isInternal hm, DirectSum.decompose_of_mem_same ℬ b.2]
      · rw [GradedModule.component_of_mem_ne P.isInternal hm hn,
          DirectSum.decompose_of_mem_ne ℬ b.2 hn, MulOpposite.op_zero, zero_smul]
  rw [← GradedModule.component_of_mem P.isInternal hx, hb, c.coef_op_smul]
  have h := SetLike.mul_mem_graded c.e_mem
    (show GradedRing.proj ℬ z b ∈ ℬ z by rw [GradedRing.proj_apply]; exact SetLike.coe_mem _)
  rwa [zero_add] at h

/-- The functor `N ↦ e N`. -/
noncomputable abbrev restriction : GradedModuleCatB ℬ ⥤ GradedModuleCatB 𝒜 :=
  GradedModuleCatB.restrict c.cornerMap c.cornerMap_mem

/-- An element of `e N` as an element of `N`. -/
noncomputable def val (N : GradedModuleCatB ℬ) : c.restriction.obj N →+ N :=
  (GradedModuleCatB.restrictCarrier c.cornerMap N).subtype

/-- The inclusion of `e N` is injective. -/
theorem val_injective (N : GradedModuleCatB ℬ) : Function.Injective (c.val N) :=
  Subtype.val_injective

/-- The idempotent fixes `e N`. -/
theorem e_smul_val (N : GradedModuleCatB ℬ) (n : c.restriction.obj N) :
    c.e • c.val N n = c.val N n :=
  c.cornerMap_one ▸ (n : GradedModuleCatB.restrictCarrier c.cornerMap N).2

/-- An element fixed by the idempotent lies in `e N`. -/
theorem exists_val_eq (N : GradedModuleCatB ℬ) (x : N) (hx : c.e • x = x) :
    ∃ n, c.val N n = x :=
  ⟨(⟨x, (c.cornerMap_one.symm ▸ hx : c.cornerMap 1 • x = x)⟩ :
    GradedModuleCatB.restrictCarrier c.cornerMap N), rfl⟩

omit [GradedAlgebra 𝒜] [GradedAlgebra ℬ] in
/-- The idempotent takes the bimodule to the line of the vector. -/
theorem exists_scalar_e_smul (x : P.carrier) :
    ∃ r : k, op c.e • x = algebraMap k A r • c.p := by
  obtain ⟨b, rfl⟩ := c.generates x
  obtain ⟨r, hr⟩ := c.corner b
  exact ⟨r, by rw [← c.op_scalar_smul, ← hr, mul_assoc, c.op_e_mul_smul, op_mul, mul_smul]⟩

variable (φ hφ hψ)

/-- The idempotent on an elementary tensor. -/
theorem e_smul_tensorOf (M : GradedModuleCatB 𝒜) (m : M) (x : P.carrier) :
    c.e • tensorOf φ hφ ψ hψ P M m x = tensorOf φ hφ ψ hψ P M m (op c.e • x) := by
  show rightAct (A := A) (ψ c.e) (tensorOf φ hφ ψ hψ P M m x) = _
  rw [c.reflect]
  exact rightAct_tmul _ _ _

/-- The element `m ⊗ p` of `e (M ⊗ P)`. -/
noncomputable def unitMap (M : GradedModuleCatB 𝒜) :
    M ⟶ c.restriction.obj ((bimoduleFunctor φ hφ ψ hψ P).obj M) :=
  ⟨{ toFun := fun m =>
      (⟨tensorOf φ hφ ψ hψ P M m c.p, by
        show c.cornerMap 1 • _ = _
        rw [c.cornerMap_one, c.e_smul_tensorOf φ hφ hψ, c.fixed]⟩ :
        GradedModuleCatB.restrictCarrier c.cornerMap ((bimoduleFunctor φ hφ ψ hψ P).obj M))
     map_add' := fun m m' => Subtype.ext (tensorOf_add φ hφ ψ hψ P M m m' c.p)
     map_smul' := fun a m => by
      obtain ⟨r, rfl⟩ := c.scalars.2 a
      refine Subtype.ext ?_
      show tensorOf φ hφ ψ hψ P M (algebraMap k A r • m) c.p =
        c.cornerMap (algebraMap k A r) • tensorOf φ hφ ψ hψ P M m c.p
      rw [c.cornerMap_algebraMap, mul_smul, c.e_smul_tensorOf φ hφ hψ, c.fixed]
      exact (tensorOf_scalar φ hφ ψ hψ P M r m c.p).1.trans
        (tensorOf_scalar φ hφ ψ hψ P M r m c.p).2.symm },
    fun n m hm => by
      have h : tensorOf φ hφ ψ hψ P M m c.p ∈
          ((bimoduleFunctor φ hφ ψ hψ P).obj M).deg (n + 0) :=
        AddSubgroup.subset_closure ⟨n, 0, m, hm, c.p, c.p_mem, rfl, rfl⟩
      rwa [add_zero] at h⟩

/-- The map `m ↦ m ⊗ p` is bijective onto `e (M ⊗ P)`. -/
theorem unitMap_bijective (M : GradedModuleCatB 𝒜) :
    Function.Bijective (c.unitMap φ hφ hψ M).1 := by
  let _ : Module k P.carrier := Module.compHom P.carrier (algebraMap k A)
  constructor
  · obtain ⟨θ, hθ⟩ := LinearMap.exists_leftInverse_of_injective
      (LinearMap.toSpanSingleton k P.carrier c.p) (LinearMap.ker_eq_bot'.2 fun r hr =>
        c.eq_zero_of_scalar_smul hr)
    have hθp : θ c.p = 1 := by
      have h := LinearMap.congr_fun hθ 1
      simpa using h
    let θ' : RestrictScalars k A P.carrier →ₗ[k] k :=
      { toFun := fun x => θ (show P.carrier from x)
        map_add' := fun x y => map_add θ _ _
        map_smul' := fun r x => map_smul θ r (show P.carrier from x) }
    have hv : ∀ m : M, tensorFormMap φ hφ ψ hψ P c.scalars.2 θ' M
        (tensorOf φ hφ ψ hψ P M m c.p) = m := fun m => by
      rw [tensorFormMap_tensorOf]
      show algebraMap k A (θ c.p) • m = m
      rw [hθp, map_one, one_smul]
    intro m m' h
    exact (hv m).symm.trans ((congrArg (tensorFormMap φ hφ ψ hψ P c.scalars.2 θ' M)
      (congrArg (c.val _) h)).trans (hv m'))
  · intro t
    have key : ∀ z : (bimoduleFunctor φ hφ ψ hψ P).obj M,
        ∃ m, tensorOf φ hφ ψ hψ P M m c.p = rightAct (A := A) (op c.e) z := by
      intro z
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
      induction y using TensorProduct.induction_on with
      | zero => exact ⟨0, (DFunLike.congr_fun (map_zero (tensorOf φ hφ ψ hψ P M)) c.p).trans
          ((congrArg (rightAct (A := A) (op c.e)) (map_zero _)).trans (map_zero _)).symm⟩
      | tmul m x =>
        obtain ⟨r, hr⟩ := c.exists_scalar_e_smul x
        refine ⟨algebraMap k A r • (show M from m), ?_⟩
        rw [(tensorOf_scalar φ hφ ψ hψ P M r (show M from m) c.p).1, ← hr]
        rfl
      | add a b ha hb =>
        obtain ⟨ma, hma⟩ := ha
        obtain ⟨mb, hmb⟩ := hb
        exact ⟨ma + mb, by rw [tensorOf_add, hma, hmb, map_add]; exact (map_add _ _ _).symm⟩
    obtain ⟨m, hm⟩ := key (c.val _ t)
    refine ⟨m, c.val_injective _ (hm.trans ?_)⟩
    have h : rightAct (A := A) (ψ c.e) (c.val _ t) = c.val _ t := c.e_smul_val _ t
    rwa [c.reflect] at h

/-- The pairing `(n, x) ↦ n • x` for the element of `e B` of the vector `x`. -/
noncomputable def pairing (N : GradedModuleCatB ℬ) : c.restriction.obj N →+ P.carrier →+ N :=
  AddMonoidHom.mk' (fun n => AddMonoidHom.mk' (fun x => unop (ψ (c.coef x)) • c.val N n)
      fun x y => by rw [c.coef_add, map_add ψ, MulOpposite.unop_add, add_smul])
    fun n n' => AddMonoidHom.ext fun x =>
      (congrArg (unop (ψ (c.coef x)) • ·) (map_add (c.val N) n n')).trans
        (smul_add (A := N.carrier) _ _ _)

/-- The pairing is balanced. -/
theorem pairing_smul (N : GradedModuleCatB ℬ) (n : c.restriction.obj N) (a : A)
    (x : P.carrier) :
    c.pairing N ((AlgHom.opComm φ) (op a) • n) x = c.pairing N n (a • x) := by
  obtain ⟨r, rfl⟩ := c.scalars.2 a
  rw [← MulOpposite.algebraMap_apply, AlgHom.commutes]
  show unop (ψ (c.coef x)) • c.cornerMap (algebraMap k A r) • c.val N n =
    unop (ψ (c.coef (algebraMap k A r • x))) • c.val N n
  rw [c.cornerMap_algebraMap, P.central, c.coef_op_smul_mul, map_mul, unop_mul, AlgHom.commutes,
    MulOpposite.algebraMap_apply, unop_op, mul_smul, mul_smul, c.e_smul_val]
  exact N.smul_algebraMap_smul r _ _

/-- The map `n ⊗ x ↦ n • x` of the pairing. -/
noncomputable def counitFun (N : GradedModuleCatB ℬ) :
    (bimoduleFunctor φ hφ ψ hψ P).obj (c.restriction.obj N) →+ N :=
  BalancedTensorProduct.lift (R := A)
    (M := ((toRight φ hφ).obj (c.restriction.obj N) : Type u)) (N := P.carrier)
    (c.pairing N) fun n a x => c.pairing_smul φ N n a x

/-- That map is a map of graded modules. -/
noncomputable def counitMap (N : GradedModuleCatB ℬ) :
    (bimoduleFunctor φ hφ ψ hψ P).obj (c.restriction.obj N) ⟶ N :=
  ⟨{ toFun := c.counitFun φ hφ hψ N
     map_add' := map_add (c.counitFun φ hφ hψ N)
     map_smul' := fun b t => by
      refine DFunLike.congr_fun (balanced_ext
        (f := (c.counitFun φ hφ hψ N).comp (rightAct (A := A) (ψ b)))
        (g := (DistribSMul.toAddMonoidHom N b).comp (c.counitFun φ hφ hψ N))
        fun n x => ?_) t
      show unop (ψ (c.coef (ψ b • x))) • c.val N n = b • unop (ψ (c.coef x)) • c.val N n
      rw [← op_unop (ψ b), c.coef_op_smul_mul, map_mul, unop_mul, c.involutive, mul_smul] },
    fun z t ht => by
      induction ht using AddSubgroup.closure_induction with
      | mem t h =>
        obtain ⟨i, j, n, hn, x, hx, rfl, rfl⟩ := h
        show unop (ψ (c.coef x)) • c.val N n ∈ N.deg (i + j)
        rw [add_comm]
        exact N.smul_mem (hψ j _ (c.coef_mem hx)) hn
      | zero => exact (map_zero (c.counitFun φ hφ hψ N)).symm ▸ (N.deg z).zero_mem
      | add x y _ _ hx hy =>
        exact (map_add (c.counitFun φ hφ hψ N) x y).symm ▸ (N.deg z).add_mem hx hy
      | neg x _ hx => exact (map_neg (c.counitFun φ hφ hψ N) x).symm ▸ (N.deg z).neg_mem hx⟩

/-- The counit undoes the unit. -/
theorem counitMap_unitMap (N : GradedModuleCatB ℬ) (n : c.restriction.obj N) :
    (c.counitMap φ hφ hψ N).1
        (c.val _ ((c.unitMap φ hφ hψ (c.restriction.obj N)).1 n)) = c.val N n := by
  show unop (ψ (c.coef c.p)) • c.val N n = _
  rw [c.coef_p, c.reflect, unop_op, c.e_smul_val]

/-- The counit is bijective. -/
theorem counitMap_bijective (N : GradedModuleCatB ℬ) :
    Function.Bijective (c.counitMap φ hφ hψ N).1 := by
  obtain ⟨l, hl⟩ := c.full
  let F := (bimoduleFunctor φ hφ ψ hψ P).obj (c.restriction.obj N)
  let f := (c.counitMap φ hφ hψ N).1
  constructor
  · refine (injective_iff_map_eq_zero f).2 fun t ht => ?_
    have h0 : ∀ b : B, c.e • b • t = 0 := fun b => by
      obtain ⟨n', hn'⟩ := c.exists_val_eq F (c.e • b • t) (by rw [← mul_smul, c.idem])
      obtain ⟨n, rfl⟩ := (c.unitMap_bijective φ hφ hψ (c.restriction.obj N)).2 n'
      have h1 : f (c.e • b • t) = 0 := by rw [map_smul, map_smul, ht, smul_zero, smul_zero]
      have h2 : n = 0 := c.val_injective N (((c.counitMap_unitMap φ hφ hψ N n).symm.trans
        ((congrArg f hn').trans h1)).trans (map_zero (c.val N)).symm)
      rw [← hn', h2, map_zero, map_zero]
    have hsum : ∀ l : List (B × B), (l.map fun q => q.1 * c.e * q.2).sum • t = 0 := fun l => by
      induction l with
      | nil => exact zero_smul B t
      | cons q l ih =>
        rw [List.map_cons, List.sum_cons, add_smul, ih, add_zero, mul_smul, mul_smul, h0, smul_zero]
    simpa [hl] using hsum l
  · intro n
    have h1 : ∀ x : N, ∃ t, f t = c.e • x := fun x => by
      obtain ⟨n', hn'⟩ := c.exists_val_eq N (c.e • x) (by rw [← mul_smul, c.idem])
      exact ⟨_, (c.counitMap_unitMap φ hφ hψ N n').trans hn'⟩
    have hsum : ∀ l : List (B × B), ∃ t, f t = (l.map fun q => q.1 * c.e * q.2).sum • n :=
      fun l => by
        induction l with
        | nil => exact ⟨0, (map_zero f).trans (zero_smul B n).symm⟩
        | cons q l ih =>
          obtain ⟨t, ht⟩ := ih
          obtain ⟨t', ht'⟩ := h1 (q.2 • n)
          exact ⟨q.1 • t' + t, by
            rw [List.map_cons, List.sum_cons, add_smul, map_add, map_smul, ht, ht', mul_smul,
              mul_smul]⟩
    simpa [hl] using hsum l

/-- The inclusion of `e N` is linear over the scalars. -/
noncomputable def valLinear (N : GradedModuleCatB ℬ) :
    RestrictScalars k A (c.restriction.obj N) →ₗ[k] RestrictScalars k B N where
  toFun n := c.val N n
  map_add' n n' := map_add (c.val N) _ _
  map_smul' r (n : c.restriction.obj N) := by
    show c.cornerMap (algebraMap k A r) • c.val N n = algebraMap k B r • c.val N n
    rw [c.cornerMap_algebraMap, mul_smul, c.e_smul_val]

/-- The projection of `N` to `e N`. -/
noncomputable def proj (N : GradedModuleCatB ℬ) (x : N) : c.restriction.obj N :=
  (⟨c.e • x, by
    show c.cornerMap 1 • c.e • x = c.e • x
    rw [c.cornerMap_one, ← mul_smul, c.idem]⟩ : GradedModuleCatB.restrictCarrier c.cornerMap N)

/-- The projection to `e N` is linear over the scalars. -/
noncomputable def projLinear (N : GradedModuleCatB ℬ) :
    RestrictScalars k B N →ₗ[k] RestrictScalars k A (c.restriction.obj N) where
  toFun x := c.proj N x
  map_add' x y := Subtype.ext (smul_add (A := N.carrier) c.e _ _)
  map_smul' r x := Subtype.ext (by
    show c.e • algebraMap k B r • (show N from x) =
      c.cornerMap (algebraMap k A r) • c.e • (show N from x)
    rw [c.cornerMap_algebraMap, mul_smul, ← mul_smul c.e c.e, c.idem, ← mul_smul, ← mul_smul,
      Algebra.commutes])

/-- The projection keeps the elements of `e N`. -/
theorem proj_val (N : GradedModuleCatB ℬ) (n : c.restriction.obj N) : c.proj N (c.val N n) = n :=
  c.val_injective N (c.e_smul_val N n)

/-- The restriction keeps finite dimension. -/
theorem isFiniteDimensional_restriction (N : GradedModuleCatB ℬ)
    (hN : GradedModuleCatB.isFiniteDimensional k ℬ N) :
    GradedModuleCatB.isFiniteDimensional k 𝒜 (c.restriction.obj N) :=
  letI : Module k N := Module.compHom N (algebraMap k B)
  letI : Module k (c.restriction.obj N) := Module.compHom (c.restriction.obj N) (algebraMap k A)
  have : Module.Finite k N := hN
  let g : c.restriction.obj N →ₗ[k] N :=
    { toFun := c.val N
      map_add' := map_add (c.val N)
      map_smul' := fun r n => (c.valLinear N).map_smul' r n }
  (Module.Finite.of_injective g (c.val_injective N) :
    Module.Finite k (c.restriction.obj N))

/-- A degree of `e N` vanishes with that of `N`. -/
theorem deg_restriction_eq_bot (N : GradedModuleCatB ℬ) (j : ℤ) (h : N.deg j = ⊥) :
    (c.restriction.obj N).deg j = ⊥ :=
  (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => c.val_injective N <| by
    have h' : c.val N x ∈ N.deg j := hx
    rw [h, AddSubgroup.mem_bot] at h'
    rw [h', map_zero]

/-- The functor `N ↦ e N` of finite-dimensional modules. -/
noncomputable def finiteRestriction :
    (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory ⥤
      (GradedModuleCatB.isFiniteDimensional k 𝒜).FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ c.restriction)
    fun N => c.isFiniteDimensional_restriction N.obj N.property

instance finiteRestriction_additive : c.finiteRestriction.Additive where
  map_add := rfl

variable [Module.Finite k (RestrictScalars k A P.carrier)]

/-- Tensoring and restricting is the identity. -/
noncomputable def finiteUnitIso :
    𝟭 _ ≅ finiteBimoduleFunctor φ hφ ψ hψ P ⋙ c.finiteRestriction :=
  NatIso.ofComponents
    (fun M => ObjectProperty.isoMk _
      (gradedIsoOfBijective _ (c.unitMap_bijective φ hφ hψ M.obj)))
    fun _ => ObjectProperty.hom_ext _ (Subtype.ext (LinearMap.ext fun _ => c.val_injective _ rfl))

/-- Restricting and tensoring is the identity. -/
noncomputable def finiteCounitIso :
    c.finiteRestriction ⋙ finiteBimoduleFunctor φ hφ ψ hψ P ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun N => ObjectProperty.isoMk _
      (gradedIsoOfBijective _ (c.counitMap_bijective φ hφ hψ N.obj)))
    fun {N N'} f => ObjectProperty.hom_ext _ (Subtype.ext (LinearMap.ext fun t =>
      DFunLike.congr_fun (balanced_ext
        (f := (c.counitFun φ hφ hψ N'.obj).comp (LinearMap.toAddMonoidHom
          ((bimoduleFunctor φ hφ ψ hψ P).map (c.restriction.map f.hom)).1))
        (g := (LinearMap.toAddMonoidHom f.hom.1).comp (c.counitFun φ hφ hψ N.obj))
        fun _ _ => (map_smul f.hom.1 _ _).symm) t))

end CornerData

end KhovanovStudies.WebsterNegativeCrossing
