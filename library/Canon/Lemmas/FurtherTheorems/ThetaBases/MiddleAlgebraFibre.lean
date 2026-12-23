/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.MiddleProduct.Fibre
import Canon.Lemmas.FurtherTheorems.ThetaBases.MiddleAlgebra

/-!
# The middle cluster algebra of `A_t` is a tensor product

The characters of the torus `T_M` are theta functions of `A_prin`, so that the middle cluster
algebra of `A_prin` is an algebra over the ring `k[N]` of Laurent polynomials. Gross, Hacking, Keel
and Kontsevich define the middle cluster algebra of the fibre `A_t` as its tensor product over
`k[N]` with the field `k`, to which `k[N]` maps by the values at `t`.

## Main results

* `FurtherTheorems.ThetaBases.existsUnique_characterHom`: the characters in `mid(A_prin)`.
* `FurtherTheorems.ThetaBases.isMiddleAlgebraA_iff_tensorProduct`: `mid(A_t)` is the tensor product.
* `FurtherTheorems.ThetaBases.exists_isMiddleAlgebraA`: it exists for every seed.
* `FurtherTheorems.ThetaBases.IsMiddleAlgebraA.existsUnique_algEquiv`: it is unique.
-/

noncomputable section

open scoped TensorProduct

namespace FurtherTheorems.ThetaBases

section TensorProduct

variable {k R M M' : Type*} [CommRing k] [CommRing R] [CommRing M] [Algebra k R] [Algebra R M]
  [Algebra k M] [IsScalarTower k R M] [Algebra R k] [IsScalarTower k R k]

theorem tmul_eq_smul_tmul_one (x : M) (c : k) : (x ⊗ₜ[R] c : M ⊗[R] k) = (c • x) ⊗ₜ 1 := by
  rw [← IsScalarTower.algebraMap_smul R c x, TensorProduct.smul_tmul, algebraMap_smul,
    smul_eq_mul, mul_one]

/-- A homomorphism from `M` to a `k`-algebra through which `R` acts by its map to `k` is the
projection to `M ⊗ k`, if it has a section that is inverse to it in the tensor product. -/
theorem exists_algEquiv_tensorProduct [CommRing M'] [Algebra k M'] (f : M →ₐ[k] M')
    (hf : ∀ r : R, f (algebraMap R M r) = algebraMap k M' (algebraMap R k r)) (s : M' → M)
    (hs : ∀ y, f (s y) = y) (hs' : ∀ x, (s (f x) ⊗ₜ[R] (1 : k) : M ⊗[R] k) = x ⊗ₜ 1) :
    ∃ e : M ⊗[R] k ≃ₐ[k] M', ∀ x, e (x ⊗ₜ 1) = f x := by
  let _ : Algebra R M' := ((algebraMap k M').comp (algebraMap R k)).toAlgebra
  have : IsScalarTower R k M' := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k R M' := .of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply R k M', ← IsScalarTower.algebraMap_apply k R k]
    rfl
  let g : M ⊗[R] k →ₐ[R] M' := Algebra.TensorProduct.lift (S := R)
    { (f : M →+* M') with commutes' := hf } (IsScalarTower.toAlgHom R k M')
    fun _ _ => Commute.all _ _
  have hg (x : M) : g (x ⊗ₜ 1) = f x :=
    (congrArg (f x * ·) (map_one (algebraMap k M'))).trans (mul_one _)
  have h1 (x : M ⊗[R] k) : ∃ y : M, x = y ⊗ₜ 1 := by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, (TensorProduct.zero_tmul _ _).symm⟩
    | tmul x c => exact ⟨_, tmul_eq_smul_tmul_one x c⟩
    | add x y hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, (TensorProduct.add_tmul _ _ _).symm⟩
  refine ⟨AlgEquiv.ofBijective (g.restrictScalars k) ⟨fun x y e => ?_, fun y => ⟨s y ⊗ₜ 1, ?_⟩⟩,
    hg⟩
  · obtain ⟨x, rfl⟩ := h1 x
    obtain ⟨y, rfl⟩ := h1 y
    rw [← hs' x, ← hs' y]
    exact congrArg (s · ⊗ₜ 1) ((hg x).symm.trans (e.trans (hg y)))
  · exact (hg _).trans (hs y)

end TensorProduct

open Cluster Cluster.ScatteringDiagram FurtherTheory.MiddleProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
  {k : Type*} [Field k] [CharZero k] {d : ι → ℕ+}
  {𝔇 𝔇' : ScatteringDiagram (principalCoefficientMatrix B d) k}
  {h : 𝔇.IsClusterDiagram (Sum.elim d d)} {h' : 𝔇'.IsClusterDiagram (Sum.elim d d)}
  {M M' : Type*} [CommRing M] [Algebra k M] [CommRing M'] [Algebra k M']

omit [CharZero k] in
theorem coordinateProduct_repr {Θ : Type*} (ϑ : Module.Basis Θ k M) (x y : M) :
    coordinateProduct ϑ (ϑ.repr x) (ϑ.repr y) = ϑ.repr (x * y) := by
  simp [coordinateProduct]

/-- The set `Θ` is invariant under the translations by `N`. -/
theorem setOf_exists_eq_fibreSet : {p : ι → ℤ | ∃ n : ι → ℤ,
    dualBasisPoint (Sum.elim d d) (Sum.elim p n) ∈ 𝔇.thetaIndexSet h} = fibreSet h :=
  Set.ext fun p => ⟨fun ⟨n, hn⟩ => (mem_thetaIndexSet_translate_iff h p n).1 hn, fun hp => ⟨0, hp⟩⟩

/-- The theta function of the point `(p, n)` in the middle cluster algebra of `A_prin`. -/
def prinTheta (ϑ : Module.Basis (prinSet h) k M) (p : fibreSet h) (n : ι → ℤ) : M :=
  ϑ ⟨Sum.elim p n, (mem_thetaIndexSet_translate_iff h p n).2 p.2⟩

theorem repr_prinTheta (ϑ : Module.Basis (prinSet h) k M) (p : fibreSet h) (n : ι → ℤ) :
    ϑ.repr (prinTheta ϑ p n) = liftTheta p n :=
  ϑ.repr_self _

/-- Linear maps on `mid(A_prin)` that agree on the theta functions are equal. -/
theorem prinTheta_hom_ext (ϑ : Module.Basis (prinSet h) k M) {V : Type*} [AddCommGroup V]
    [Module k V] {f g : M →ₗ[k] V} (H : ∀ p n, f (prinTheta ϑ p n) = g (prinTheta ϑ p n)) :
    f = g := by
  have e : f ∘ₗ ϑ.repr.symm.toLinearMap = g ∘ₗ ϑ.repr.symm.toLinearMap := hom_ext fun p n => by
    rw [← repr_prinTheta ϑ]
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using H p n
  exact LinearMap.ext fun x => by
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using
      LinearMap.congr_fun e (ϑ.repr x)

section Prin

variable {ϑ : Module.Basis (prinSet h) k M} (hϑ : IsMiddleAlgebraPrin 𝔇 h ϑ)

include hϑ

/-- The product with a character moves the index of a theta function by its exponent. -/
theorem prinTheta_mul (h₀ : 0 ∈ fibreSet h) (p : fibreSet h) (n l : ι → ℤ) :
    prinTheta ϑ ⟨0, h₀⟩ n * prinTheta ϑ p l = prinTheta ϑ p (n + l) := by
  apply ϑ.repr.injective
  rw [← coordinateProduct_repr, repr_prinTheta, repr_prinTheta, repr_prinTheta,
    prin_translate hϑ.2]

/-- The theta function of `0` is the unit. -/
theorem prinTheta_one : ∃ h₀ : 0 ∈ fibreSet h, prinTheta ϑ ⟨0, h₀⟩ 0 = 1 := by
  obtain ⟨h₀, -, -, hu⟩ := prin_laws hϑ.2
  refine ⟨h₀, ϑ.repr.injective ?_⟩
  rw [← mul_one (prinTheta ϑ _ 0), ← coordinateProduct_repr, repr_prinTheta, hu]

variable [Algebra (MonoidAlgebra k (Multiplicative (ι → ℤ))) M]
  [IsScalarTower k (MonoidAlgebra k (Multiplicative (ι → ℤ))) M]
  [Algebra (MonoidAlgebra k (Multiplicative (ι → ℤ))) k]
  [IsScalarTower k (MonoidAlgebra k (Multiplicative (ι → ℤ))) k]
  {t : Representation k (Multiplicative (ι → ℤ)) k} (h₀ : 0 ∈ fibreSet h)
  (hχ : ∀ n, algebraMap (MonoidAlgebra k (Multiplicative (ι → ℤ))) M (.single (.ofAdd n) 1) =
    prinTheta ϑ ⟨0, h₀⟩ n)
  (ht : ∀ n, algebraMap (MonoidAlgebra k (Multiplicative (ι → ℤ))) k (.single n 1) = t n 1)
  (σ : (ι → ℤ) → ι → ℤ)

include hχ ht

/-- In the tensor product the characters are their values at `t`. -/
theorem prinTheta_tmul_one (p : fibreSet h) (n : ι → ℤ) :
    (prinTheta ϑ p n ⊗ₜ 1 : M ⊗[MonoidAlgebra k (Multiplicative (ι → ℤ))] k) =
      (t (.ofAdd (n - σ p)) 1 • prinTheta ϑ p (σ p)) ⊗ₜ 1 := by
  rw [← tmul_eq_smul_tmul_one, ← ht, ← mul_one (algebraMap _ k _), ← Algebra.smul_def,
    ← TensorProduct.smul_tmul, Algebra.smul_def, hχ, prinTheta_mul hϑ, sub_add_cancel]

/-- The product of `mid(A_t)` is that of the tensor product. -/
theorem isMiddleProductA_iff_algEquiv (ϑ' : Module.Basis (fibreSet h) k M') :
    𝔇.IsMiddleProductA h (coordinateProduct ϑ') t σ ↔
      ∃ e : M ⊗[MonoidAlgebra k (Multiplicative (ι → ℤ))] k ≃ₐ[k] M',
        ∀ p, e (prinTheta ϑ p (σ p) ⊗ₜ 1) = ϑ' p := by
  set f : M →ₗ[k] M' := ϑ'.repr.symm.toLinearMap ∘ₗ fibreMap t σ ∘ₗ ϑ.repr.toLinearMap with hf
  have hfθ (p : fibreSet h) (n : ι → ℤ) :
      f (prinTheta ϑ p n) = t (.ofAdd (n - σ p)) 1 • ϑ' p := by
    rw [hf, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      repr_prinTheta, fibreMap_liftTheta, ← Finsupp.smul_single_one, map_smul,
      ϑ'.repr_symm_single_one]
  have hrepr (x : M) : ϑ'.repr (f x) = fibreMap t σ (ϑ.repr x) := ϑ'.repr.apply_symm_apply _
  let j : M →ₐ[k] M ⊗[MonoidAlgebra k (Multiplicative (ι → ℤ))] k :=
    Algebra.TensorProduct.includeLeft
  have hj (p : fibreSet h) (n : ι → ℤ) :
      j (prinTheta ϑ p n) = t (.ofAdd (n - σ p)) 1 • j (prinTheta ϑ p (σ p)) := by
    rw [← map_smul]
    exact prinTheta_tmul_one hϑ h₀ hχ ht σ p n
  rw [isMiddleProductA_iff_fibreMap t σ hϑ.2]
  constructor
  · intro hmul
    have hmul' (x y : M) : f (x * y) = f x * f y := ϑ'.repr.injective (by
      rw [hrepr, ← coordinateProduct_repr, ← coordinateProduct_repr, ← hmul, hrepr, hrepr])
    let s : M' →ₗ[k] M := ϑ'.constr k fun p => prinTheta ϑ p (σ p)
    have hs : f ∘ₗ s = LinearMap.id := ϑ'.ext fun p => by
      rw [LinearMap.comp_apply, Module.Basis.constr_basis, hfθ]
      simp
    have hone : f 1 = 1 := by
      have h1 := hmul' 1 (s 1)
      rwa [one_mul, ← LinearMap.comp_apply, hs, LinearMap.id_apply, mul_one, eq_comm] at h1
    have h1 : prinTheta ϑ ⟨0, h₀⟩ 0 = 1 := (prinTheta_one hϑ).choose_spec
    have hchar (r : MonoidAlgebra k (Multiplicative (ι → ℤ))) :
        f (algebraMap _ M r) = algebraMap k M' (algebraMap _ k r) := by
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp only [map_zero]
      | add r r' hr hr' => simp only [map_add, hr, hr']
      | single n a =>
        have h2 : f (prinTheta ϑ ⟨0, h₀⟩ n.toAdd) = t n 1 • f (prinTheta ϑ ⟨0, h₀⟩ 0) := by
          have h3 := fibreMap_translate t σ hϑ.2 h₀ n.toAdd (ϑ.repr (prinTheta ϑ ⟨0, h₀⟩ 0))
          rw [← repr_prinTheta ϑ, coordinateProduct_repr, prinTheta_mul hϑ, add_zero, ← hrepr,
            ← hrepr, ← map_smul] at h3
          exact ϑ'.repr.injective h3
        have h4 : (MonoidAlgebra.single n a : MonoidAlgebra k (Multiplicative (ι → ℤ))) =
            a • .single n 1 := by rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [h4]
        refine (congrArg f (map_smul (IsScalarTower.toAlgHom k _ M) a _)).trans (Eq.trans ?_
          (congrArg (algebraMap k M') (map_smul (IsScalarTower.toAlgHom k _ k) a _)).symm)
        rw [map_smul, IsScalarTower.coe_toAlgHom', IsScalarTower.coe_toAlgHom', ht,
          ← ofAdd_toAdd n, hχ, ofAdd_toAdd, h2, h1, hone, smul_eq_mul, map_mul,
          Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_smul_comm,
          mul_one, smul_smul]
    have hsec : j.toLinearMap ∘ₗ s ∘ₗ f = j.toLinearMap := prinTheta_hom_ext ϑ fun p n => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hfθ, map_smul, map_smul,
        Module.Basis.constr_basis]
      exact (hj p n).symm
    obtain ⟨e, he⟩ := exists_algEquiv_tensorProduct
      (R := MonoidAlgebra k (Multiplicative (ι → ℤ))) (AlgHom.ofLinearMap f hone hmul') hchar s
      (LinearMap.congr_fun hs) (LinearMap.congr_fun hsec)
    exact ⟨e, fun p => (he _).trans (by
      rw [AlgHom.ofLinearMap_apply, hfθ, sub_self, ofAdd_zero, map_one t, Module.End.one_apply,
        one_smul])⟩
  · rintro ⟨e, he⟩ x y
    have hef : e.toLinearMap ∘ₗ j.toLinearMap = f := prinTheta_hom_ext ϑ fun p n => by
      rw [hfθ, ← he, ← map_smul]
      exact congrArg e (hj p n)
    have hmul' (x y : M) : f (x * y) = f x * f y := by
      rw [← hef]
      exact (congrArg e (map_mul j x y)).trans (map_mul e _ _)
    rw [← ϑ.repr.apply_symm_apply x, ← ϑ.repr.apply_symm_apply y, coordinateProduct_repr,
      ← hrepr, ← hrepr, ← hrepr, coordinateProduct_repr, hmul']

end Prin

/-- The characters of `T_M` are theta functions: there is exactly one homomorphism from `k[N]` to
the middle cluster algebra of `A_prin` that maps each `z ^ n` to the theta function of `(0, n)`. -/
theorem existsUnique_characterHom {Θ : Set (ι ⊕ ι → ℤ)} {ϑ : Module.Basis Θ k M}
    (hϑ : IsMiddleAlgebraPrin 𝔇 h ϑ) :
    ∃! χ : MonoidAlgebra k (Multiplicative (ι → ℤ)) →ₐ[k] M,
      ∀ n : ι → ℤ, ∃ p : Θ, p.1 = Sum.elim (0 : ι → ℤ) n ∧ χ (.single (.ofAdd n) 1) = ϑ p := by
  obtain rfl : Θ = prinSet h := hϑ.1
  obtain ⟨h₀, h1⟩ := prinTheta_one hϑ
  refine ⟨MonoidAlgebra.lift k M (Multiplicative (ι → ℤ))
    { toFun n := prinTheta ϑ ⟨0, h₀⟩ n.toAdd
      map_one' := h1
      map_mul' m n := (prinTheta_mul hϑ h₀ _ _ _).symm },
    fun n => ⟨_, rfl, by
      rw [MonoidAlgebra.lift_single, one_smul]
      rfl⟩, fun χ hχ => MonoidAlgebra.algHom_ext (fun n => ?_) (Subsingleton.elim _ _)⟩
  obtain ⟨p, hp, e⟩ := hχ n.toAdd
  rw [MonoidAlgebra.lift_single, one_smul]
  exact e.trans (congrArg ϑ (Subtype.ext hp))

/-- **`mid(A_t)` is `mid(A_prin) ⊗_{k[N]} k`.**  Let `k[N]` act on `mid(A_prin)` by the theta
functions of the points `(0, n)`, the characters `z ^ n`, and on `k` by their values at the point
`t`. An algebra with a basis is the middle cluster algebra of `A_t` for the section `σ` exactly when
the basis is labelled by the projection of the set `Θ` of `A_prin` and the algebra is the tensor
product, in which the basis vector of `q` is the theta function of `(q, σ q)`. -/
theorem isMiddleAlgebraA_iff_tensorProduct [Algebra (MonoidAlgebra k (Multiplicative (ι → ℤ))) M]
    [IsScalarTower k (MonoidAlgebra k (Multiplicative (ι → ℤ))) M]
    [Algebra (MonoidAlgebra k (Multiplicative (ι → ℤ))) k]
    [IsScalarTower k (MonoidAlgebra k (Multiplicative (ι → ℤ))) k]
    {t : Representation k (Multiplicative (ι → ℤ)) k} {Θ : Set (ι ⊕ ι → ℤ)}
    {ϑ : Module.Basis Θ k M} (hϑ : IsMiddleAlgebraPrin 𝔇 h ϑ)
    (hχ : ∀ n : ι → ℤ, ∃ p : Θ, p.1 = Sum.elim (0 : ι → ℤ) n ∧
      algebraMap (MonoidAlgebra k (Multiplicative (ι → ℤ))) M (.single (.ofAdd n) 1) = ϑ p)
    (ht : ∀ n, algebraMap (MonoidAlgebra k (Multiplicative (ι → ℤ))) k (.single n 1) = t n 1)
    (σ : (ι → ℤ) → ι → ℤ) {Θ' : Set (ι → ℤ)} (ϑ' : Module.Basis Θ' k M') :
    IsMiddleAlgebraA 𝔇 h ϑ' t σ ↔ Θ' = {p | ∃ n : ι → ℤ, Sum.elim p n ∈ Θ} ∧
      ∃ e : M ⊗[MonoidAlgebra k (Multiplicative (ι → ℤ))] k ≃ₐ[k] M',
        ∀ q : Θ', ∃ p : Θ, p.1 = Sum.elim q.1 (σ q.1) ∧ e (ϑ p ⊗ₜ 1) = ϑ' q := by
  obtain rfl : Θ = prinSet h := hϑ.1
  refine and_congr_right fun hΘ => ?_
  obtain rfl := hΘ.trans setOf_exists_eq_fibreSet
  refine (isMiddleProductA_iff_algEquiv hϑ (prinTheta_one hϑ).choose (fun n => ?_) ht σ ϑ').trans
    (exists_congr fun e => forall_congr' fun q => ?_)
  · obtain ⟨p, hp, e⟩ := hχ n
    exact e.trans (congrArg ϑ (Subtype.ext hp))
  · refine ⟨fun he => ⟨_, rfl, he⟩, ?_⟩
    rintro ⟨p, hp, he⟩
    obtain rfl : p = ⟨_, (mem_thetaIndexSet_translate_iff h q (σ q)).2 q.2⟩ := Subtype.ext hp
    exact he

/-- The middle cluster algebra of `A_t` exists for every seed, every point `t` and every section of
the projection of `M° ⊕ N` to `M°`. -/
theorem exists_isMiddleAlgebraA.{u, v} {ι : Type v} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
    {B : Matrix ι ex ℤ} {k : Type u} [Field k] [CharZero k] {d : ι → ℕ+}
    {𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k}
    (h : 𝔇.IsClusterDiagram (Sum.elim d d)) (t : Representation k (Multiplicative (ι → ℤ)) k)
    (σ : (ι → ℤ) → ι → ℤ) :
    ∃ (M : Type (max u v)) (_ : CommRing M) (_ : Algebra k M) (Θ : Set (ι → ℤ))
      (ϑ : Module.Basis Θ k M), IsMiddleAlgebraA 𝔇 h ϑ t σ := by
  obtain ⟨-, m, hm, -⟩ := exists_isMiddleProductPrin h rfl
  obtain ⟨h₀, hassoc, hcomm, hone⟩ := prin_laws hm
  obtain ⟨mul, hmul, -⟩ := existsUnique_isMiddleProductA h t σ
  have hf := (isMiddleProductA_iff_fibreMap t σ hm mul).1 hmul
  have hsurj : Function.Surjective (fibreMap (h := h) t σ) := fun u => by
    induction u using Finsupp.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add u v hu hv =>
      obtain ⟨x, rfl⟩ := hu
      obtain ⟨y, rfl⟩ := hv
      exact ⟨x + y, map_add _ _ _⟩
    | single p c => exact ⟨c • liftTheta p (σ p), by
        rw [map_smul, fibreMap_section, Finsupp.smul_single_one]⟩
  obtain ⟨M, _, _, ϑ, -, hϑ⟩ := exists_algebra_basis mul (fibreMap t σ (liftTheta ⟨0, h₀⟩ 0))
    (fun u v w => by
      obtain ⟨u, rfl⟩ := hsurj u
      obtain ⟨v, rfl⟩ := hsurj v
      obtain ⟨w, rfl⟩ := hsurj w
      rw [hf, hf, hf, hf, hassoc])
    (fun u v => by
      obtain ⟨u, rfl⟩ := hsurj u
      obtain ⟨v, rfl⟩ := hsurj v
      rw [hf, hf, hcomm])
    (fun u => by
      obtain ⟨u, rfl⟩ := hsurj u
      rw [hf, hone])
  exact ⟨M, inferInstance, inferInstance, _, ϑ, setOf_exists_eq_fibreSet.symm,
    (LinearMap.ext₂ hϑ : coordinateProduct ϑ = mul) ▸ hmul⟩

/-- The middle cluster algebra of `A_t` is unique: exactly one isomorphism of algebras between two
of them preserves the theta functions, also when two diagrams represent the cluster diagram. -/
theorem IsMiddleAlgebraA.existsUnique_algEquiv {t : Representation k (Multiplicative (ι → ℤ)) k}
    {σ : (ι → ℤ) → ι → ℤ} {Θ : Set (ι → ℤ)} {ϑ : Module.Basis Θ k M} {ϑ' : Module.Basis Θ k M'}
    (hϑ : IsMiddleAlgebraA 𝔇 h ϑ t σ) (hϑ' : IsMiddleAlgebraA 𝔇' h' ϑ' t σ) :
    ∃! e : M ≃ₐ[k] M', ∀ p, e (ϑ p) = ϑ' p :=
  existsUnique_algEquiv_of_repr_mul fun p q r => by
    have h1 := hϑ.2.2.2 p q r
    have h2 := hϑ'.2.2.2 p q r
    rw [coordinateProduct_single_one] at h1 h2
    obtain ⟨β, hβ, e⟩ := (hasAStructureConstant_iff_sum_lifts h t σ p q r _).1 h1
    obtain ⟨β', hβ', e'⟩ := (hasAStructureConstant_iff_sum_lifts h' t σ p q r _).1 h2
    have hβ'' : β = β' := Finsupp.ext fun n => ((hasStructureConstant_iff_of_isClusterDiagram h h'
      (wallExponent_principal_injective B d) (isMultiplierExponent_dualBasisPoint _ _)
      (isMultiplierExponent_dualBasisPoint _ _)).1 (hβ n)).unique (hβ' n)
    rw [← e, ← e', hβ'']

end FurtherTheorems.ThetaBases

end
