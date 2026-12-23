/-
Total complexes of families of modules and their products.
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Total complexes and their products

A family of modules with maps to the next member gives a square-zero map of the direct sum,
anticommuting with the sign of the index.  A family of products with the Leibniz rule gives a map
out of the tensor product.  Such a map is bijective when, on generators in pieces over a base
ring, it is made of bijective products.

## Main results

* `KhovanovStudies.LasagnaKuenneth.totalMap_comp_lift_familyMul`: products with the Leibniz rule
  commute with the differential of the tensor product.
* `KhovanovStudies.LasagnaKuenneth.bijective_lift_of_generators`: **the criterion for bijectivity.**
-/

open scoped TensorProduct DirectSum

namespace KhovanovStudies.LasagnaKuenneth

section Family

variable {k : Type*} [CommRing k] {C C' C'' : ℤ → Type*}
  [∀ i, AddCommGroup (C i)] [∀ i, Module k (C i)]
  [∀ i, AddCommGroup (C' i)] [∀ i, Module k (C' i)]
  [∀ i, AddCommGroup (C'' i)] [∀ i, Module k (C'' i)]

/-- The map of the sum of a family of maps to the next member. -/
noncomputable def totalMap (d : ∀ i, C i →ₗ[k] C (i + 1)) : (⨁ i, C i) →ₗ[k] ⨁ i, C i :=
  DirectSum.toModule k ℤ _ fun i => DirectSum.lof k ℤ C (i + 1) ∘ₗ d i

/-- The map of the sum on one member. -/
theorem totalMap_lof (d : ∀ i, C i →ₗ[k] C (i + 1)) (i : ℤ) (x : C i) :
    totalMap d (DirectSum.lof k ℤ C i x) = DirectSum.lof k ℤ C (i + 1) (d i x) := by
  simp [totalMap]

/-- The sign of the index on the sum of a family. -/
noncomputable def indexSign (k : Type*) [CommRing k] (C : ℤ → Type*) [∀ i, AddCommGroup (C i)]
    [∀ i, Module k (C i)] : (⨁ i, C i) →ₗ[k] ⨁ i, C i :=
  DirectSum.toModule k ℤ _ fun i => (i.negOnePow : ℤ) • DirectSum.lof k ℤ C i

/-- The sign on one member. -/
theorem indexSign_lof (i : ℤ) (x : C i) :
    indexSign k C (DirectSum.lof k ℤ C i x) = (i.negOnePow : ℤ) • DirectSum.lof k ℤ C i x := by
  simp [indexSign]

/-- Maps that compose to zero give a map of the sum that squares to zero. -/
theorem totalMap_comp_totalMap {d : ∀ i, C i →ₗ[k] C (i + 1)}
    (hd : ∀ i x, d (i + 1) (d i x) = 0) : totalMap d ∘ₗ totalMap d = 0 :=
  DirectSum.linearMap_ext k fun i => LinearMap.ext fun x => by
    simp [totalMap_lof, hd]

/-- The sign is an involution. -/
theorem indexSign_comp_indexSign : indexSign k C ∘ₗ indexSign k C = LinearMap.id :=
  DirectSum.linearMap_ext k fun i => LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [indexSign_lof, map_zsmul, indexSign_lof, smul_smul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul]

/-- The sign anticommutes with maps to the next member. -/
theorem totalMap_comp_indexSign (d : ∀ i, C i →ₗ[k] C (i + 1)) :
    totalMap d ∘ₗ indexSign k C = -(indexSign k C ∘ₗ totalMap d) :=
  DirectSum.linearMap_ext k fun i => LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearMap.neg_apply]
    rw [indexSign_lof, map_zsmul, totalMap_lof, indexSign_lof, Int.negOnePow_succ, Units.val_neg,
      neg_smul, neg_neg]

/-- The product of sums of families given by products of their members. -/
noncomputable def familyMul (m : ∀ i i', C i →ₗ[k] C' i' →ₗ[k] C'' (i + i')) :
    (⨁ i, C i) →ₗ[k] (⨁ i, C' i) →ₗ[k] ⨁ i, C'' i :=
  DirectSum.toModule k ℤ _ fun i => LinearMap.flip <| DirectSum.toModule k ℤ _ fun i' =>
    LinearMap.flip <| (m i i').compr₂ (DirectSum.lof k ℤ C'' (i + i'))

/-- The product of the sums on two members. -/
theorem familyMul_lof (m : ∀ i i', C i →ₗ[k] C' i' →ₗ[k] C'' (i + i')) {i i' : ℤ} (x : C i)
    (y : C' i') :
    familyMul m (DirectSum.lof k ℤ C i x) (DirectSum.lof k ℤ C' i' y) =
      DirectSum.lof k ℤ C'' (i + i') (m i i' x y) := by
  simp [familyMul]

/-- Products with the Leibniz rule commute with the differential of the tensor product. -/
theorem totalMap_comp_lift_familyMul {d : ∀ i, C i →ₗ[k] C (i + 1)}
    {d' : ∀ i, C' i →ₗ[k] C' (i + 1)} {d'' : ∀ i, C'' i →ₗ[k] C'' (i + 1)}
    (m : ∀ i i', C i →ₗ[k] C' i' →ₗ[k] C'' (i + i'))
    (h : ∀ i i' x y, DirectSum.lof k ℤ C'' (i + i' + 1) (d'' (i + i') (m i i' x y)) =
      DirectSum.lof k ℤ C'' (i + 1 + i') (m (i + 1) i' (d i x) y) +
        (i.negOnePow : ℤ) • DirectSum.lof k ℤ C'' (i + (i' + 1)) (m i (i' + 1) x (d' i' y))) :
    totalMap d'' ∘ₗ TensorProduct.lift (familyMul m) =
      TensorProduct.lift (familyMul m) ∘ₗ
        (LinearMap.rTensor (⨁ i, C' i) (totalMap d) +
          TensorProduct.map (indexSign k C) (totalMap d')) := by
  refine TensorProduct.ext (DirectSum.linearMap_ext k fun i => LinearMap.ext fun x =>
    DirectSum.linearMap_ext k fun i' => LinearMap.ext fun y => ?_)
  simp only [LinearMap.compr₂ₛₗ_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
    LinearMap.add_apply, map_add, LinearMap.rTensor_tmul, TensorProduct.map_tmul,
    TensorProduct.lift.tmul, familyMul_lof, totalMap_lof, indexSign_lof, map_zsmul,
    LinearMap.smul_apply, h]

end Family

/-- An additive map killing a submodule extends to the quotient with coefficients. -/
theorem exists_lift_quotient {R k M W : Type*} [CommRing R] [CommRing k] [AddCommGroup M]
    [Module R M] [AddCommGroup W] [Module k W] (P : Submodule R M) (F : M →+ W)
    (h : ∀ z ∈ P, F z = 0) :
    ∃ g : k ⊗[ℤ] (M ⧸ P) →ₗ[k] W, ∀ z, g ((1 : k) ⊗ₜ[ℤ] Submodule.Quotient.mk z) = F z :=
  ⟨LinearMap.liftBaseChange k (QuotientAddGroup.lift P.toAddSubgroup F h).toIntLinearMap,
    fun _ => (LinearMap.liftBaseChange_one_tmul (A := k) _ _).trans rfl⟩

section Generators

variable {R k : Type*} [CommRing R] [CommRing k] (φ : R →+* k)
  {V V' V'' : Type*} [AddCommGroup V] [AddCommGroup V'] [AddCommGroup V''] [Module k V]
  [Module k V'] [Module k V'']
  {S S' T : Type*} (e : S × S' ≃ T) {M : S → Type*} {M' : S' → Type*} {M'' : T → Type*}
  [∀ s, AddCommGroup (M s)] [∀ s, Module R (M s)] [∀ s, AddCommGroup (M' s)]
  [∀ s, Module R (M' s)] [∀ t, AddCommGroup (M'' t)] [∀ t, Module R (M'' t)]

/-- **A product is bijective when it is made of bijective products of generators**: the factors
are spanned by pieces over `R`, the product of two pieces is a bijective product onto a piece of
the target, and the target is universal for maps out of its pieces. -/
theorem bijective_lift_of_generators (μ : V →ₗ[k] V' →ₗ[k] V'')
    (ι : ∀ s, M s →+ V) (ι' : ∀ s, M' s →+ V') (ι'' : ∀ t, M'' t →+ V'')
    (hι : ∀ s (c : R) a, ι s (c • a) = φ c • ι s a)
    (hι' : ∀ s (c : R) a, ι' s (c • a) = φ c • ι' s a)
    (hspan : Submodule.span k {x | ∃ s a, ι s a = x} = ⊤)
    (hspan' : Submodule.span k {x | ∃ s a, ι' s a = x} = ⊤)
    (hspan'' : Submodule.span k {x | ∃ t a, ι'' t a = x} = ⊤)
    (huniv : ∀ f : ∀ t, M'' t →+ V ⊗[k] V', (∀ t (c : R) a, f t (c • a) = φ c • f t a) →
      ∃ g : V'' →ₗ[k] V ⊗[k] V', ∀ t a, g (ι'' t a) = f t a)
    (j : ∀ p : S × S', M p.1 →ₗ[R] M' p.2 →ₗ[R] M'' (e p))
    (hj : ∀ p, Function.Bijective (TensorProduct.lift (j p)))
    (hμ : ∀ p a b, μ (ι p.1 a) (ι' p.2 b) = ι'' (e p) (j p a b)) :
    Function.Bijective (TensorProduct.lift μ) := by
  let E : ∀ p, M p.1 ⊗[R] M' p.2 ≃ₗ[R] M'' (e p) := fun p => LinearEquiv.ofBijective _ (hj p)
  let τ : ∀ p : S × S', M p.1 ⊗[R] M' p.2 →+ V ⊗[k] V' := fun p =>
    TensorProduct.liftAddHom
      (AddMonoidHom.mk' (fun a => (TensorProduct.mk k V V' (ι p.1 a)).toAddMonoidHom.comp (ι' p.2))
        fun a a' => AddMonoidHom.ext fun b => by simp)
      fun c a b => by
        show ι p.1 (c • a) ⊗ₜ[k] ι' p.2 b = ι p.1 a ⊗ₜ[k] ι' p.2 (c • b)
        rw [hι, hι', TensorProduct.smul_tmul]
  have hτ : ∀ p (c : R) w, τ p (c • w) = φ c • τ p w := fun p c w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
    | tmul a b =>
      rw [TensorProduct.smul_tmul']
      show ι p.1 (c • a) ⊗ₜ[k] ι' p.2 b = φ c • (ι p.1 a ⊗ₜ[k] ι' p.2 b)
      rw [hι, TensorProduct.smul_tmul']
  -- the cut at one piece of the target
  have key : ∀ t, ∃ f : M'' t →+ V ⊗[k] V', (∀ (c : R) a, f (c • a) = φ c • f a) ∧
      (∀ a, TensorProduct.lift μ (f a) = ι'' t a) ∧
      ∀ p (h : e p = t) x y, f (h ▸ j p x y) = ι p.1 x ⊗ₜ[k] ι' p.2 y := fun t => by
    obtain ⟨p, rfl⟩ := e.surjective t
    refine ⟨(τ p).comp (E p).symm.toLinearMap.toAddMonoidHom, fun c a => ?_, fun a => ?_,
      fun q h x y => ?_⟩
    · show τ p ((E p).symm (c • a)) = φ c • τ p ((E p).symm a)
      rw [map_smul, hτ]
    · obtain ⟨w, rfl⟩ := (E p).surjective a
      show TensorProduct.lift μ (τ p ((E p).symm (E p w))) = _
      rw [LinearEquiv.symm_apply_apply]
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a b =>
        show μ (ι p.1 a) (ι' p.2 b) = ι'' (e p) (j p a b)
        exact hμ p a b
    · obtain rfl := e.injective h
      show τ q ((E q).symm (E q (x ⊗ₜ y))) = _
      rw [LinearEquiv.symm_apply_apply]
      rfl
  choose f hf hfr hfl using key
  obtain ⟨g, hg⟩ := huniv f hf
  have hl : g ∘ₗ TensorProduct.lift μ = LinearMap.id := by
    refine TensorProduct.ext (LinearMap.ext_on hspan ?_)
    rintro _ ⟨s, a, rfl⟩
    refine LinearMap.ext_on hspan' ?_
    rintro _ ⟨s', b, rfl⟩
    show g (μ (ι s a) (ι' s' b)) = ι s a ⊗ₜ[k] ι' s' b
    rw [hμ (s, s') a b, hg]
    exact hfl _ (s, s') rfl a b
  have hr : TensorProduct.lift μ ∘ₗ g = LinearMap.id := by
    refine LinearMap.ext_on hspan'' ?_
    rintro _ ⟨t, a, rfl⟩
    show TensorProduct.lift μ (g (ι'' t a)) = ι'' t a
    rw [hg]
    exact hfr t a
  exact Function.bijective_iff_has_inverse.2 ⟨g, LinearMap.congr_fun hl, LinearMap.congr_fun hr⟩

end Generators

end KhovanovStudies.LasagnaKuenneth
