/-
Induction of finite-dimensional representations is induction of modules.
-/
import Canon.Hopf.FDRep.Induce
import Canon.RingTheory.Frobenius.Form

/-!
# Induced representations are induced modules

For a morphism `φ : A → B` of algebras over a field and a finite-dimensional representation `X`
of `A`, the space `B ⊗_A X` of `Hopf.FDRep.induce`, cut out of `B ⊗ X` over the field, is the
induced module `Module.Induced A B X` cut out of `B ⊗ X` over the integers, which is defined for
arbitrary rings and modules.

## Main results

* `Hopf.FDRep.exists_linearEquiv_moduleInduced`: the isomorphism of `B`-modules, by
  `b ⊗ x ↦ b ⊗ x`.
-/

open TensorProduct

namespace Hopf.FDRep

universe u v

variable {k : Type u} {A : Type v} {B : Type u} [Field k] [Ring A] [Algebra k A] [Ring B]
  [Algebra k B] [FiniteDimensional k B] (φ : A →ₐ[k] B)

omit [FiniteDimensional k B] in
/-- `A` acts on `B` through `φ` by left multiplication, compatibly with right multiplication. -/
theorem isScalarTower_compHom_algHom :
    letI : Module A B := Module.compHom B φ.toRingHom
    IsScalarTower A B B :=
  letI : Module A B := Module.compHom B φ.toRingHom
  ⟨fun a b c => mul_assoc (φ a) b c⟩

/-- The induced representation is the induced module, by `b ⊗ x ↦ b ⊗ x`, equivariantly. -/
theorem exists_linearEquiv_moduleInduced (X : FDRep k A) :
    letI : Module A B := Module.compHom B φ.toRingHom
    haveI := isScalarTower_compHom_algHom φ
    letI : Module A X.V := Module.compHom X.V X.ρ.toRingHom
    letI : Module B (InducedSpace φ X) :=
      Module.compHom (InducedSpace φ X) (inducedObj φ X).ρ.toRingHom
    ∃ e : Module.Induced A B X.V ≃ₗ[B] InducedSpace φ X,
      ∀ b x, e (Submodule.Quotient.mk (b ⊗ₜ[ℤ] x)) = inducedMk φ X b x := by
  let : Module A B := Module.compHom B φ.toRingHom
  have := isScalarTower_compHom_algHom φ
  let : Module A X.V := Module.compHom X.V X.ρ.toRingHom
  let : Module B (InducedSpace φ X) :=
    Module.compHom (InducedSpace φ X) (inducedObj φ X).ρ.toRingHom
  let Q := Module.Induced A B X.V
  let m : B → X.V → Q := fun b x => Submodule.Quotient.mk (b ⊗ₜ[ℤ] x)
  have rel : ∀ (b : B) (a : A) (x : X.V), m (b * φ a) x = m b (X.ρ a x) := fun b a x => by
    refine (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨(b, a, x), ?_⟩)
    change (b * (φ a * 1)) ⊗ₜ[ℤ] x - b ⊗ₜ[ℤ] X.ρ a x = _
    rw [mul_one]
  let f : X.V →ₗ[ℤ] InducedSpace φ X := (inducedMk φ X 1).toAddMonoidHom.toIntLinearMap
  let F : Q →ₗ[B] InducedSpace φ X := Submodule.liftQ _
    (AlgebraTensorModule.lift (LinearMap.toSpanSingleton B (X.V →ₗ[ℤ] InducedSpace φ X) f)) (by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨b, a, x⟩, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
      change (inducedObj φ X).ρ (b * (φ a * 1)) (inducedMk φ X 1 x) =
        (inducedObj φ X).ρ b (inducedMk φ X 1 (X.ρ a x))
      rw [inducedObj_ρ_inducedMk, inducedObj_ρ_inducedMk, mul_one, mul_one, mul_one]
      exact (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨(b, a, x), rfl⟩))
  have hF : ∀ b x, F (m b x) = inducedMk φ X b x := fun b x => by
    change (inducedObj φ X).ρ b (inducedMk φ X 1 x) = _
    rw [inducedObj_ρ_inducedMk, mul_one]
  let : Module k Q := Module.compHom Q (algebraMap k B)
  have hm : ∀ (c : B) b x, c • m b x = m (c * b) x := fun c b x => by
    change c • (Submodule.Quotient.mk (b ⊗ₜ[ℤ] x) : Q) = _
    rw [← Submodule.Quotient.mk_smul, smul_tmul', smul_eq_mul]
  let G : B ⊗[k] X.V →ₗ[k] Q := TensorProduct.lift (LinearMap.mk₂ k m
    (fun b c x => by simp [m, add_tmul])
    (fun r b x => by
      change _ = algebraMap k B r • m b x
      rw [hm, ← Algebra.smul_def])
    (fun b x y => by simp [m, tmul_add])
    (fun r b x => by
      change _ = algebraMap k B r • m b x
      rw [hm, Algebra.commutes, ← φ.commutes, rel]
      congr 1
      rw [AlgHom.commutes]
      rfl))
  have hG : inducedRelations φ X ≤ LinearMap.ker G := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨b, a, x⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact rel b a x
  let G' := (inducedRelations φ X).liftQ G hG
  have left : ∀ z, G' (F z) = z := fun z => by
    induction z using Submodule.Quotient.induction_on with | _ w => ?_
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul b x => exact (congrArg G' (hF b x)).trans rfl
    | add v w hv hw => rw [Submodule.Quotient.mk_add, map_add, map_add, hv, hw]
  refine ⟨LinearEquiv.ofBijective F ⟨fun z w h => by rw [← left z, ← left w, h], fun z => ?_⟩,
    hF⟩
  induction z using Submodule.Quotient.induction_on with | _ w => ?_
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul b x => exact ⟨m b x, hF b x⟩
  | add v w hv hw =>
    obtain ⟨v', hv⟩ := hv
    obtain ⟨w', hw⟩ := hw
    exact ⟨v' + w', by rw [map_add, hv, hw]; rfl⟩

end Hopf.FDRep
