import Canon.Lemmas.KLR.GrothendieckRing
import Canon.Lemmas.KTheory.GradedSum

/-!
# Restriction of `R(ν)` to `R(ν) ⊗ R(0)` and to `R(0) ⊗ R(ν)`

Over a field `k`, a finitely generated graded projective module `X` over `R(ν)` that is the
direct sum of tensor products `M a ⊗ N a` over `k` of graded projective modules `M a` over
`R(ν)` and graded modules `N a` over `R(0) = k` is the direct sum of the shifts `M a {δ}`, one
for each vector of degree `δ` of a basis of homogeneous elements of `N a`; its class is
therefore `∑ₐ gdim (N a) [M a]` (`KLRAlgebra.K0.of_eq_sum_gdim_smul`).

Hence the restriction along `R(ν) ⊗ R(0) → R(ν + 0) = R(ν)` induces the map `x ↦ x ⊗ [R(0)]`
on the Grothendieck groups (`KLRAlgebra.K0.resRight`): every decomposition of a module into
outer tensor products `M a ⊠ N a` gives the class `∑ₐ [M a] ⊗ [N a]` of its image
(`KLRAlgebra.K0.resRight_of`), because `[N a] = gdim (N a) [R(0)]`. Likewise the restriction
along `R(0) ⊗ R(ν) → R(0 + ν)` induces `x ↦ [R(0)] ⊗ x` (`KLRAlgebra.K0.resLeft`,
`KLRAlgebra.K0.resLeft_of`).
-/

universe u v

namespace KLRAlgebra

open scoped DirectSum TensorProduct

open GradedModuleCatB KTheory KTheory.GradedK0 LaurentPolynomial Module

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

attribute [local instance] moduleBase isScalarTower_base

/-- If a finitely generated graded projective module `X` over `R(ν)` is the direct sum of the
tensor products over `k` of finitely generated graded projective modules `M a` over `R(ν)` and
finitely generated graded modules `N a` over `R(0) = k`, through bilinear maps that add degrees
and are linear over `R(ν)` in the first variable, then `[X] = ∑ₐ gdim (N a) [M a]`. -/
theorem K0.of_eq_sum_gdim_smul {ν : Multiset I} {n : ℕ}
    (X : GradedModuleCatB (grading c Q ν)) (hX : isFGProjective (grading c Q ν) X)
    (M : Fin n → GradedModuleCatB (grading c Q ν))
    (N : Fin n → GradedModuleCatB (grading c Q (0 : Multiset I)))
    (hM : ∀ a, isFGProjective (grading c Q ν) (M a))
    (hN : ∀ a, isFGProjective (grading c Q 0) (N a))
    (φ : ∀ a, M a →ₗ[k] N a →ₗ[k] X)
    (hlin : ∀ (a : Fin n) (r : KLRAlgebra Q ν) (m : M a) (x : N a),
      φ a (r • m) x = r • φ a m x)
    (hdeg : ∀ (a : Fin n) (d d' : ℤ) (m : M a) (x : N a), m ∈ (M a).deg d → x ∈ (N a).deg d' →
      φ a m x ∈ X.deg (d + d'))
    (hbij : Function.Bijective
      (DirectSum.toModule k (Fin n) X fun a => TensorProduct.lift (φ a))) :
    (GradedK0.of X hX : K₀ c Q ν) =
      ∑ a, KLRAlgebra.gdim c Q (N a) (hN a) • (GradedK0.of (M a) (hM a) : K₀ c Q ν) := by
  classical
  have hfN := fun a => finite_base_of_isFGProjective c Q (hN a)
  choose JN instN bN δN hbN using fun a => exists_homogeneous_basis c Q (N a)
  let P : (Σ a, JN a) → (isFGProjective (grading c Q ν)).FullSubcategory :=
    fun j => fgShift (δN j.1 j.2) ⟨M j.1, hM j.1⟩
  let lin : ∀ j : Σ a, JN a, M j.1 →ₗ[KLRAlgebra Q ν] X := fun j =>
    { toFun := fun m => φ j.1 m (bN j.1 j.2)
      map_add' := fun m m' => by rw [map_add, LinearMap.add_apply]
      map_smul' := fun r m => hlin j.1 r m _ }
  let g : ∀ j : Σ a, JN a, (P j).obj ⟶ X := fun j =>
    ofLinearMap (M := (M j.1).shift (δN j.1 j.2)) (N := X) (lin j)
      (fun d m hm => by
        have h := hdeg j.1 (d - δN j.1 j.2) (δN j.1 j.2) m (bN j.1 j.2) hm (hbN j.1 j.2)
        rwa [sub_add_cancel] at h)
  -- the element of the direct sum with the coordinates `p`
  let τ : (∀ j : Σ a, JN a, M j.1) → ⨁ a, M a ⊗[k] N a := fun p =>
    (DirectSum.linearEquivFunOnFintype k (Fin n) fun a => M a ⊗[k] N a).symm
      fun a => ∑ i, p ⟨a, i⟩ ⊗ₜ[k] bN a i
  have hτ : ∀ p : ∀ j : Σ a, JN a, M j.1,
      DirectSum.toModule k (Fin n) X (fun a => TensorProduct.lift (φ a)) (τ p) =
        ∑ j : Σ a, JN a, φ j.1 (p j) (bN j.1 j.2) := fun p => by
    have hy : (fun a => ∑ i, p ⟨a, i⟩ ⊗ₜ[k] bN a i : ∀ a, M a ⊗[k] N a) =
        ∑ a, Pi.single a (∑ i, p ⟨a, i⟩ ⊗ₜ[k] bN a i) := (Finset.univ_sum_single _).symm
    change DirectSum.toModule k (Fin n) X (fun a => TensorProduct.lift (φ a))
      ((DirectSum.linearEquivFunOnFintype k (Fin n) fun a => M a ⊗[k] N a).symm
        (fun a => ∑ i, p ⟨a, i⟩ ⊗ₜ[k] bN a i : ∀ a, M a ⊗[k] N a)) = _
    rw [hy, map_sum, map_sum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [DirectSum.linearEquivFunOnFintype_symm_single, DirectSum.toModule_lof, map_sum]
    exact Finset.sum_congr rfl fun i _ => TensorProduct.lift.tmul _ _
  have key := of_eq_sum_of_bijective (𝒜 := grading c Q ν) ⟨X, hX⟩ P g (fun p hp j => ?_)
    (fun x => ?_)
  · rw [show (GradedK0.of X hX : K₀ c Q ν) = SplitK0.of ⟨X, hX⟩ from rfl, key, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [gdim_eq_sum_T c Q (hN a) (bN a) (hbN a), Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => (T_smul_of (δN a i) ⟨M a, hM a⟩).symm
  · have h0 : τ p = 0 := hbij.1 ((hτ p).trans (hp.trans (map_zero _).symm))
    have h1 : (fun a => ∑ i, p ⟨a, i⟩ ⊗ₜ[k] bN a i) = 0 :=
      (DirectSum.linearEquivFunOnFintype k (Fin n) fun a => M a ⊗[k] N a).symm.injective
        (h0.trans (map_zero _).symm)
    have h2 : (Finsupp.equivFunOnFinite.symm fun i => p ⟨j.1, i⟩ : JN j.1 →₀ M j.1) = 0 := by
      refine TensorProduct.sum_tmul_basis_right_eq_zero (bN j.1) _ ?_
      rw [Finsupp.sum_fintype _ (fun i m => m ⊗ₜ[k] bN j.1 i)
        fun i => TensorProduct.zero_tmul _ _]
      exact congrFun h1 j.1
    exact DFunLike.congr_fun h2 j.2
  · obtain ⟨t, rfl⟩ := hbij.2 x
    choose b hb using fun a => TensorProduct.eq_repr_basis_right (bN a)
      ((DirectSum.linearEquivFunOnFintype k (Fin n) fun a => M a ⊗[k] N a) t a)
    refine ⟨fun j => b j.1 j.2, (hτ _).symm.trans (congrArg _ ?_)⟩
    refine (LinearEquiv.symm_apply_eq _).2 (funext fun a => ?_)
    rw [← hb a, Finsupp.sum_fintype _ (fun i m => m ⊗ₜ[k] bN a i)
      fun i => TensorProduct.zero_tmul _ _]

/-- The transport of classes along an equality of indices, linear over `ℤ[q, q⁻¹]`. -/
noncomputable def K0.castₗ {μ ν : Multiset I} (h : μ = ν) :
    K₀ c Q μ →ₗ[ℤ[T;T⁻¹]] K₀ c Q ν :=
  h ▸ LinearMap.id

theorem K0.castₗ_apply {μ ν : Multiset I} (h : μ = ν) (x : K₀ c Q μ) :
    K0.castₗ c Q h x = castHom (fun ν : Multiset I => grading c Q ν) h x := by
  subst h
  rfl

/-- The class of a module over `R(μ)`, transported to `K₀(R(ν))` for `μ = ν`, is
`∑ₐ gdim (N a) [M a]` when the module is the direct sum of the tensor products over `k` of
modules `M a` over `R(ν)` and `N a` over `R(0) = k`, through bilinear maps that add degrees and
are linear over `R(ν) = R(μ)` in the first variable. -/
theorem K0.castHom_of_eq_sum_gdim_smul {μ ν : Multiset I} (h : μ = ν) {n : ℕ}
    (X : GradedModuleCatB (grading c Q μ)) (hX : isFGProjective (grading c Q μ) X)
    (M : Fin n → GradedModuleCatB (grading c Q ν))
    (N : Fin n → GradedModuleCatB (grading c Q (0 : Multiset I)))
    (hM : ∀ a, isFGProjective (grading c Q ν) (M a))
    (hN : ∀ a, isFGProjective (grading c Q 0) (N a))
    (φ : ∀ a, M a →ₗ[k] N a →ₗ[k] X)
    (hlin : ∀ (a : Fin n) (r : KLRAlgebra Q ν) (m : M a) (x : N a),
      φ a (r • m) x = (congr Q h).symm r • φ a m x)
    (hdeg : ∀ (a : Fin n) (d d' : ℤ) (m : M a) (x : N a), m ∈ (M a).deg d → x ∈ (N a).deg d' →
      φ a m x ∈ X.deg (d + d'))
    (hbij : Function.Bijective
      (DirectSum.toModule k (Fin n) X fun a => TensorProduct.lift (φ a))) :
    castHom (fun ν : Multiset I => grading c Q ν) h (GradedK0.of X hX) =
      ∑ a, KLRAlgebra.gdim c Q (N a) (hN a) • (GradedK0.of (M a) (hM a) : K₀ c Q ν) := by
  subst h
  exact K0.of_eq_sum_gdim_smul c Q X hX M N hM hN φ hlin hdeg hbij

/-- Exchanging the two factors of the tensor products does not change whether the map
`⊕ₐ M a ⊗ N a → X` of a family of bilinear maps is bijective. -/
theorem bijective_toModule_lift_flip {n : ℕ} {X : Type*} [AddCommGroup X] [Module k X]
    {M N : Fin n → Type*} [∀ a, AddCommGroup (M a)] [∀ a, Module k (M a)]
    [∀ a, AddCommGroup (N a)] [∀ a, Module k (N a)] (φ : ∀ a, M a →ₗ[k] N a →ₗ[k] X)
    (hbij : Function.Bijective
      (DirectSum.toModule k (Fin n) X fun a => TensorProduct.lift (φ a))) :
    Function.Bijective
      (DirectSum.toModule k (Fin n) X fun a => TensorProduct.lift (φ a).flip) := by
  classical
  let E : (⨁ a, N a ⊗[k] M a) ≃ₗ[k] ⨁ a, M a ⊗[k] N a :=
    DFinsupp.mapRange.linearEquiv fun a => TensorProduct.comm k (N a) (M a)
  have h : DirectSum.toModule k (Fin n) X (fun a => TensorProduct.lift (φ a).flip) =
      (DirectSum.toModule k (Fin n) X fun a => TensorProduct.lift (φ a)).comp E.toLinearMap := by
    refine DirectSum.linearMap_ext k fun a => TensorProduct.ext' fun x y => ?_
    simp only [LinearMap.comp_apply, DirectSum.toModule_lof, TensorProduct.lift.tmul,
      LinearMap.flip_apply, LinearEquiv.coe_coe]
    have hE : E (DirectSum.lof k (Fin n) (fun a => N a ⊗[k] M a) a (x ⊗ₜ[k] y)) =
        DirectSum.lof k (Fin n) (fun a => M a ⊗[k] N a) a (y ⊗ₜ[k] x) :=
      DFinsupp.mapRange_single (hf := fun a => map_zero _)
    rw [hE, DirectSum.toModule_lof, TensorProduct.lift.tmul]
  rw [h]
  exact hbij.comp E.bijective

namespace K0

/-- The map `x ↦ x ⊗ [R(0)]` from `K₀(R(ν + 0))`, where `R(ν + 0) = R(ν)`; it is the map induced
by the restriction `Res_{ν,0}`. -/
noncomputable def resRight (ν : Multiset I) :
    K₀ c Q (ν + 0) →ₗ[ℤ[T;T⁻¹]] K₀ c Q ν ⊗[ℤ[T;T⁻¹]] K₀ c Q (0 : Multiset I) :=
  ((TensorProduct.mk ℤ[T;T⁻¹] (K₀ c Q ν) (K₀ c Q (0 : Multiset I))).flip (one c Q)).comp
    (castₗ c Q (add_zero ν))

theorem resRight_apply (ν : Multiset I) (x : K₀ c Q (ν + 0)) :
    resRight c Q ν x =
      castHom (fun ν : Multiset I => grading c Q ν) (add_zero ν) x ⊗ₜ[ℤ[T;T⁻¹]] one c Q :=
  congrArg (· ⊗ₜ[ℤ[T;T⁻¹]] one c Q) (castₗ_apply c Q (add_zero ν) x)

/-- The map `x ↦ [R(0)] ⊗ x` from `K₀(R(0 + ν))`, where `R(0 + ν) = R(ν)`; it is the map induced
by the restriction `Res_{0,ν}`. -/
noncomputable def resLeft (ν : Multiset I) :
    K₀ c Q (0 + ν) →ₗ[ℤ[T;T⁻¹]] K₀ c Q (0 : Multiset I) ⊗[ℤ[T;T⁻¹]] K₀ c Q ν :=
  (TensorProduct.mk ℤ[T;T⁻¹] (K₀ c Q (0 : Multiset I)) (K₀ c Q ν) (one c Q)).comp
    (castₗ c Q (zero_add ν))

theorem resLeft_apply (ν : Multiset I) (x : K₀ c Q (0 + ν)) :
    resLeft c Q ν x =
      one c Q ⊗ₜ[ℤ[T;T⁻¹]] castHom (fun ν : Multiset I => grading c Q ν) (zero_add ν) x :=
  congrArg (one c Q ⊗ₜ[ℤ[T;T⁻¹]] ·) (castₗ_apply c Q (zero_add ν) x)

/-- If the restriction of a finitely generated graded projective module `X` over `R(ν + 0)` is
the direct sum of the outer tensor products of finitely generated graded projective modules
`M a` over `R(ν)` and `N a` over `R(0)`, through bilinear maps that add degrees, then
`K0.resRight` sends the class of `X` to `∑ₐ [M a] ⊗ [N a]`. -/
theorem resRight_of {ν : Multiset I} {n : ℕ} (X : GradedModuleCatB (grading c Q (ν + 0)))
    (hX : isFGProjective (grading c Q (ν + 0)) X)
    (M : Fin n → GradedModuleCatB (grading c Q ν))
    (N : Fin n → GradedModuleCatB (grading c Q (0 : Multiset I)))
    (hM : ∀ a, isFGProjective (grading c Q ν) (M a))
    (hN : ∀ a, isFGProjective (grading c Q 0) (N a)) (φ : ∀ a, M a →ₗ[k] N a →ₗ[k] X)
    (hsmul : ∀ (a : Fin n) (r : KLRAlgebra Q ν) (s : KLRAlgebra Q (0 : Multiset I)) (m : M a)
      (x : N a), φ a (r • m) (s • x) = juxt Q ν 0 (r ⊗ₜ[k] s) • φ a m x)
    (hdeg : ∀ (a : Fin n) (d d' : ℤ) (m : M a) (x : N a), m ∈ (M a).deg d → x ∈ (N a).deg d' →
      φ a m x ∈ X.deg (d + d'))
    (hinj : Function.Injective
      (DirectSum.toModule k (Fin n) X fun a => TensorProduct.lift (φ a)))
    (hsurj : ∀ x : X, (∃ t, DirectSum.toModule k (Fin n) X
      (fun a => TensorProduct.lift (φ a)) t = x) ↔ splitIdem Q ν 0 • x = x) :
    resRight c Q ν (GradedK0.of X hX) =
      ∑ a, (GradedK0.of (M a) (hM a) : K₀ c Q ν) ⊗ₜ[ℤ[T;T⁻¹]]
        (GradedK0.of (N a) (hN a) : K₀ c Q 0) := by
  have hbij : Function.Bijective
      (DirectSum.toModule k (Fin n) X fun a => TensorProduct.lift (φ a)) :=
    ⟨hinj, fun x => (hsurj x).2 (by rw [splitIdem_add_zero, one_smul])⟩
  have hlin : ∀ (a : Fin n) (r : KLRAlgebra Q ν) (m : M a) (x : N a),
      φ a (r • m) x = (congr Q (add_zero ν)).symm r • φ a m x := fun a r m x => by
    have h := hsmul a r 1 m x
    rw [one_smul] at h
    rw [h, ← juxt_tmul_one Q r, AlgEquiv.symm_apply_apply, juxt_tmul_one]
  rw [resRight_apply, castHom_of_eq_sum_gdim_smul c Q (add_zero ν) X hX M N hM hN φ hlin hdeg
    hbij, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [TensorProduct.smul_tmul, ← gdim_of, gdim_smul_one]

/-- If the restriction of a finitely generated graded projective module `X` over `R(0 + ν)` is
the direct sum of the outer tensor products of finitely generated graded projective modules
`M a` over `R(0)` and `N a` over `R(ν)`, through bilinear maps that add degrees, then
`K0.resLeft` sends the class of `X` to `∑ₐ [M a] ⊗ [N a]`. -/
theorem resLeft_of {ν : Multiset I} {n : ℕ} (X : GradedModuleCatB (grading c Q (0 + ν)))
    (hX : isFGProjective (grading c Q (0 + ν)) X)
    (M : Fin n → GradedModuleCatB (grading c Q (0 : Multiset I)))
    (N : Fin n → GradedModuleCatB (grading c Q ν))
    (hM : ∀ a, isFGProjective (grading c Q 0) (M a))
    (hN : ∀ a, isFGProjective (grading c Q ν) (N a)) (φ : ∀ a, M a →ₗ[k] N a →ₗ[k] X)
    (hsmul : ∀ (a : Fin n) (r : KLRAlgebra Q (0 : Multiset I)) (s : KLRAlgebra Q ν) (m : M a)
      (x : N a), φ a (r • m) (s • x) = juxt Q 0 ν (r ⊗ₜ[k] s) • φ a m x)
    (hdeg : ∀ (a : Fin n) (d d' : ℤ) (m : M a) (x : N a), m ∈ (M a).deg d → x ∈ (N a).deg d' →
      φ a m x ∈ X.deg (d + d'))
    (hinj : Function.Injective
      (DirectSum.toModule k (Fin n) X fun a => TensorProduct.lift (φ a)))
    (hsurj : ∀ x : X, (∃ t, DirectSum.toModule k (Fin n) X
      (fun a => TensorProduct.lift (φ a)) t = x) ↔ splitIdem Q 0 ν • x = x) :
    resLeft c Q ν (GradedK0.of X hX) =
      ∑ a, (GradedK0.of (M a) (hM a) : K₀ c Q 0) ⊗ₜ[ℤ[T;T⁻¹]]
        (GradedK0.of (N a) (hN a) : K₀ c Q ν) := by
  have hbij : Function.Bijective
      (DirectSum.toModule k (Fin n) X fun a => TensorProduct.lift (φ a).flip) :=
    bijective_toModule_lift_flip φ
      ⟨hinj, fun x => (hsurj x).2 (by rw [splitIdem_zero_add, one_smul])⟩
  have hlin : ∀ (a : Fin n) (s : KLRAlgebra Q ν) (x : N a) (m : M a),
      (φ a).flip (s • x) m = (congr Q (zero_add ν)).symm s • (φ a).flip x m := fun a s x m => by
    have h := hsmul a 1 s m x
    rw [one_smul] at h
    rw [LinearMap.flip_apply, LinearMap.flip_apply, h, ← juxt_one_tmul Q s,
      AlgEquiv.symm_apply_apply, juxt_one_tmul]
  have hdeg' : ∀ (a : Fin n) (d d' : ℤ) (x : N a) (m : M a), x ∈ (N a).deg d →
      m ∈ (M a).deg d' → (φ a).flip x m ∈ X.deg (d + d') := fun a d d' x m hx hm => by
    have h := hdeg a d' d m x hm hx
    rwa [add_comm d' d] at h
  rw [resLeft_apply, castHom_of_eq_sum_gdim_smul c Q (zero_add ν) X hX N M hN hM
    (fun a => (φ a).flip) hlin hdeg' hbij, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← gdim_of, gdim_smul_one]

end K0

end KLRAlgebra
