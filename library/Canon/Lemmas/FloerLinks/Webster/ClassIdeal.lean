/-
An idempotent lies in the ideal of another one when their classes are proportional.
-/
import Canon.Lemmas.KTheory.GradedK0
import Canon.Lemmas.KTheory.IdemSingle
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Ideals of idempotents and classes of projective modules

For a finite-dimensional graded algebra `A` and idempotents `e` and `f` of degree `0`, a relation
`a [A f] = b [A e]` in the graded Grothendieck group with `a(1) ≠ 0` puts `f` in the ideal of
`e`: the dimension of the maps to `A ⧸ A e A` is a homomorphism on the group that is blind to
shifts and vanishes on `[A e]`.

## Main results

* `FloerLinks.Webster.mem_span_of_class_eq`: the criterion.
-/

universe u v

namespace FloerLinks.Webster

open CategoryTheory GradedModuleCatB KTheory

variable {k : Type v} {A : Type u} [Field k] [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] (L : Type u) [AddCommGroup L] [Module A L]
  [Module k L] [SMulCommClass A k L] [Module.Finite k L]

omit [Algebra k A] in
/-- The maps from a finitely generated module to a finite-dimensional one form a
finite-dimensional space. -/
theorem finite_linearMap (P : Type*) [AddCommGroup P] [Module A P] [Module.Finite A P] :
    Module.Finite k (P →ₗ[A] L) := by
  obtain ⟨r, g, hg⟩ := Module.Finite.exists_fin' A P
  exact Module.Finite.of_injective
    ({ toFun := fun f i => f (g (Pi.single i 1))
       map_add' := fun f f' => rfl
       map_smul' := fun c f => rfl } : (P →ₗ[A] L) →ₗ[k] Fin r → L)
    fun f f' h => LinearMap.ext fun x => by
      obtain ⟨y, rfl⟩ := hg x
      refine LinearMap.congr_fun (LinearMap.pi_ext' (f := f ∘ₗ g) (g := f' ∘ₗ g) fun i => ?_) y
      refine LinearMap.ext_ring ?_
      exact congrFun h i

/-- The dimension of the maps to a finite-dimensional module, as a homomorphism on the graded
Grothendieck group. -/
theorem exists_dimHom : ∃ φ : GradedK0 𝒜 →+ ℤ,
    (∀ P : (isFGProjective 𝒜).FullSubcategory,
      φ (SplitK0.of P) = (Module.finrank k (P.obj →ₗ[A] L) : ℤ)) ∧
    ∀ (p : LaurentPolynomial ℤ) (x : GradedK0 𝒜),
      φ (p • x) = LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 p * φ x := by
  refine ⟨GradedK0.lift (fun P => (Module.finrank k (P.obj →ₗ[A] L) : ℤ)) ?_ ?_,
    GradedK0.lift_of _ _ _, fun p x => ?_⟩
  · rintro P Q ⟨i⟩
    exact congrArg Nat.cast (LinearEquiv.finrank_eq
      ({ toFun := fun f => f ∘ₗ i.inv.1
         invFun := fun f => f ∘ₗ i.hom.1
         map_add' := fun f f' => rfl
         map_smul' := fun c f => rfl
         left_inv := fun f => LinearMap.ext fun y => by
           show f (i.inv.1 (i.hom.1 y)) = f y
           exact congrArg f (congrArg (fun h : P.obj ⟶ P.obj => h.1 y) i.hom_inv_id)
         right_inv := fun f => LinearMap.ext fun y => by
           show f (i.hom.1 (i.inv.1 y)) = f y
           exact congrArg f (congrArg (fun h : Q.obj ⟶ Q.obj => h.1 y) i.inv_hom_id) } :
        (P.obj →ₗ[A] L) ≃ₗ[k] (Q.obj →ₗ[A] L)))
  · intro P Q
    have : Module.Finite A P.obj := P.property.1
    have : Module.Finite A Q.obj := Q.property.1
    have : Module.Finite k (P.obj →ₗ[A] L) := finite_linearMap L P.obj
    have : Module.Finite k (Q.obj →ₗ[A] L) := finite_linearMap L Q.obj
    rw [← Nat.cast_add, ← Module.finrank_prod]
    exact congrArg Nat.cast (LinearEquiv.finrank_eq
      (LinearMap.coprodEquiv k : ((P.obj →ₗ[A] L) × (Q.obj →ₗ[A] L)) ≃ₗ[k] _)).symm
  · set φ := GradedK0.lift (𝒜 := 𝒜) (fun P => (Module.finrank k (P.obj →ₗ[A] L) : ℤ)) _ _ with hφ
    have hT : ∀ (m : ℤ) (y : GradedK0 𝒜), φ ((LaurentPolynomial.T m : LaurentPolynomial ℤ) • y) =
        φ y := by
      intro m y
      induction y using SplitK0.induction_on with
      | h0 => rw [smul_zero]
      | hof P => rw [GradedK0.T_smul_of, hφ, GradedK0.lift_of, GradedK0.lift_of]; rfl
      | hneg y hy => rw [smul_neg, map_neg, map_neg, hy]
      | hadd y z hy hz => rw [smul_add, map_add, map_add, hy, hz]
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, add_mul]
    | C_mul_T m c =>
      rw [mul_smul, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, one_zpow,
        Units.val_one, mul_one, show (LaurentPolynomial.C c : LaurentPolynomial ℤ) = (c : _) from
          map_intCast LaurentPolynomial.C c, Int.cast_smul_eq_zsmul, map_zsmul, hT]
      rfl

variable {L}

open IdemModule in
/-- If `a [A f] = b [A e]` with `a(1) ≠ 0`, then `f` lies in the ideal of `e`. -/
theorem mem_span_of_class_eq [Module.Finite k A] {e f : A} (he : e * e = e) (hde : e ∈ 𝒜 0)
    (hf : f * f = f) (hdf : f ∈ 𝒜 0) {a b : LaurentPolynomial ℤ}
    (ha : LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 a ≠ 0)
    (h : a • (SplitK0.of (Datum.single f hf hdf 0).obj : GradedK0 𝒜) =
      b • (SplitK0.of (Datum.single e he hde 0).obj : GradedK0 𝒜)) :
    f ∈ TwoSidedIdeal.span {e} := by
  set J : Submodule A A := (TwoSidedIdeal.span {e}).asIdeal with hJ
  obtain ⟨φ, hof, hsmul⟩ := exists_dimHom (k := k) (𝒜 := 𝒜) (A ⧸ J)
  have hzero : φ (SplitK0.of (Datum.single e he hde 0).obj) = 0 := by
    rw [hof, Nat.cast_eq_zero]
    have : Subsingleton ((Datum.single e he hde 0).obj.obj →ₗ[A] A ⧸ J) := by
      refine ⟨fun g g' => ?_⟩
      suffices h0 : ∀ g : (Datum.single e he hde 0).obj.obj →ₗ[A] A ⧸ J, g = 0 by
        rw [h0 g, h0 g']
      intro g
      refine LinearMap.ext fun x => ?_
      let r : carrier (Datum.single e he hde 0).matrix :=
        row (Datum.single e he hde 0).idem ()
      obtain ⟨x', rfl⟩ : ∃ x' : carrier (Datum.single e he hde 0).matrix, x' = x := ⟨x, rfl⟩
      have hx : x' = (x' : Unit → A) () • r := by
        refine Subtype.ext (funext fun j => ?_)
        have hxv := congrFun (mem_carrier.1 x'.2) j
        rw [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
        show _ = _ * (row (Datum.single e he hde 0).idem () : Unit → A) j
        rw [coe_row]
        simpa [Matrix.vecMul, dotProduct, Datum.single] using hxv.symm
      have hr : g r = 0 := by
        have h1 : r = e • r := Subtype.ext (funext fun j => by
          rw [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
          show (row (Datum.single e he hde 0).idem () : Unit → A) j =
            e * (row (Datum.single e he hde 0).idem () : Unit → A) j
          rw [coe_row]
          exact he.symm)
        rw [h1]
        refine (g.map_smul e r).trans ?_
        obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective J (g r)
        rw [← hz, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
        exact TwoSidedIdeal.mem_asIdeal.2
          (TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span rfl))
      rw [hx]
      exact (g.map_smul _ r).trans ((congrArg _ hr).trans (smul_zero _))
    exact Module.finrank_zero_of_subsingleton
  have hf0 : φ (SplitK0.of (Datum.single f hf hdf 0).obj) = 0 := by
    have h2 := congrArg φ h
    rw [hsmul, hsmul, hzero, mul_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left ha
  by_contra hmem
  rw [hof, Nat.cast_eq_zero] at hf0
  have : Module.Finite A (Datum.single f hf hdf 0).obj.obj :=
    (Datum.single f hf hdf 0).obj.property.1
  have : Module.Finite k ((Datum.single f hf hdf 0).obj.obj →ₗ[A] A ⧸ J) :=
    finite_linearMap (A ⧸ J) (Datum.single f hf hdf 0).obj.obj
  have hsub := Module.finrank_zero_iff.1 hf0
  let g : (Datum.single f hf hdf 0).obj.obj →ₗ[A] A ⧸ J :=
    J.mkQ ∘ₗ (LinearMap.proj () : (Unit → A) →ₗ[A] A) ∘ₗ
      (carrier (Datum.single f hf hdf 0).matrix).subtype
  have hg := LinearMap.congr_fun (Subsingleton.elim g 0)
    (row (Datum.single f hf hdf 0).idem ())
  change J.mkQ ((row (Datum.single f hf hdf 0).idem () : Unit → A) ()) = 0 at hg
  rw [coe_row, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hg
  exact hmem (TwoSidedIdeal.mem_asIdeal.1 hg)

end FloerLinks.Webster
