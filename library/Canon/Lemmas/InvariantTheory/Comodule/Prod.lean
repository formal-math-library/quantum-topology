import Canon.Lemmas.InvariantTheory.Comodule.Algebra

/-!
# Products of comodules

The product of two comodules is a comodule, and the product of two comodule algebras is a comodule
algebra: geometrically, the disjoint union of two schemes with actions of a group.

## Main definitions

* `RightComodule.prod`: the product comodule.

## Main results

* `RightComodule.IsAlgebraCoaction.prod`: the product of comodule algebras.
* `RightComodule.isEquivariant_prod_fst`, `RightComodule.isEquivariant_prod_snd`.
-/

noncomputable section

open Coalgebra TensorProduct

namespace RightComodule

section

variable {k C M N : Type*} [CommSemiring k] [AddCommMonoid C] [Module k C] [Coalgebra k C]
  [AddCommMonoid M] [Module k M] [AddCommMonoid N] [Module k N]

omit [Coalgebra k C] in
/-- Re-association is natural in the first leg. -/
theorem assoc_rTensor_rTensor {L : Type*} [AddCommMonoid L] [Module k L] (g : M →ₗ[k] L)
    (z : (M ⊗[k] C) ⊗[k] C) :
    TensorProduct.assoc k L C C ((g.rTensor C).rTensor C z) =
      g.rTensor (C ⊗[k] C) (TensorProduct.assoc k M C C z) := by
  induction z with
  | zero => simp
  | tmul x c =>
    induction x with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

variable (P : RightComodule k C M) (Q : RightComodule k C N)

/-- The coaction on a product. -/
def prodCoact : M × N →ₗ[k] (M × N) ⊗[k] C :=
  ((LinearMap.inl k M N).rTensor C ∘ₗ P.coact).coprod ((LinearMap.inr k M N).rTensor C ∘ₗ Q.coact)

/-- The product comodule. -/
def prod : RightComodule k C (M × N) where
  coact := prodCoact P Q
  coassoc := by
    refine LinearMap.prod_ext (LinearMap.ext fun m => ?_) (LinearMap.ext fun n => ?_)
    · have h : prodCoact P Q ∘ₗ LinearMap.inl k M N = (LinearMap.inl k M N).rTensor C ∘ₗ P.coact :=
        LinearMap.coprod_inl _ _
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [show prodCoact P Q (LinearMap.inl k M N m) = _ from LinearMap.congr_fun h m,
        LinearMap.comp_apply, ← LinearMap.rTensor_comp_apply, h, LinearMap.rTensor_comp_apply,
        assoc_rTensor_rTensor, P.assoc_rTensor_coact, ← LinearMap.comp_apply,
        LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply]
    · have h : prodCoact P Q ∘ₗ LinearMap.inr k M N = (LinearMap.inr k M N).rTensor C ∘ₗ Q.coact :=
        LinearMap.coprod_inr _ _
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [show prodCoact P Q (LinearMap.inr k M N n) = _ from LinearMap.congr_fun h n,
        LinearMap.comp_apply, ← LinearMap.rTensor_comp_apply, h, LinearMap.rTensor_comp_apply,
        assoc_rTensor_rTensor, Q.assoc_rTensor_coact, ← LinearMap.comp_apply,
        LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply]
  coact_counit := by
    refine LinearMap.prod_ext (LinearMap.ext fun m => ?_) (LinearMap.ext fun n => ?_)
    · simp [prodCoact, rid_lTensor_rTensor, rid_lTensor_counit_coact]
    · simp [prodCoact, rid_lTensor_rTensor, rid_lTensor_counit_coact]

/-- The first projection is equivariant. -/
theorem isEquivariant_prod_fst : (P.prod Q).IsEquivariant P (LinearMap.fst k M N) := by
  refine LinearMap.prod_ext (LinearMap.ext fun m => ?_) (LinearMap.ext fun n => ?_)
  · simp [prod, prodCoact, ← LinearMap.rTensor_comp_apply]
  · simp [prod, prodCoact, ← LinearMap.rTensor_comp_apply]

/-- The second projection is equivariant. -/
theorem isEquivariant_prod_snd : (P.prod Q).IsEquivariant Q (LinearMap.snd k M N) := by
  refine LinearMap.prod_ext (LinearMap.ext fun m => ?_) (LinearMap.ext fun n => ?_)
  · simp [prod, prodCoact, ← LinearMap.rTensor_comp_apply]
  · simp [prod, prodCoact, ← LinearMap.rTensor_comp_apply]

end

variable {k H A B : Type*} [CommRing k] [CommRing H] [Bialgebra k H] [CommRing A] [Algebra k A]
  [CommRing B] [Algebra k B]

/-- The product of comodule algebras is a comodule algebra. -/
theorem IsAlgebraCoaction.prod {P : RightComodule k H A} {Q : RightComodule k H B}
    (hP : P.IsAlgebraCoaction) (hQ : Q.IsAlgebraCoaction) :
    (P.prod Q).IsAlgebraCoaction := by
  let p₁ := Algebra.TensorProduct.map (AlgHom.fst k A B) (AlgHom.id k H)
  let p₂ := Algebra.TensorProduct.map (AlgHom.snd k A B) (AlgHom.id k H)
  have hinj : ∀ x y : (A × B) ⊗[k] H, p₁ x = p₁ y → p₂ x = p₂ y → x = y := by
    have hid : ∀ x : (A × B) ⊗[k] H, (LinearMap.inl k A B).rTensor H (p₁ x) +
        (LinearMap.inr k A B).rTensor H (p₂ x) = x := fun x => by
      induction x with
      | zero => simp
      | add x y hx hy => simp only [map_add]; rw [add_add_add_comm, hx, hy]
      | tmul a h => simp [p₁, p₂, ← add_tmul]
    intro x y h₁ h₂
    rw [← hid x, h₁, h₂, hid]
  have h1 : ∀ x, p₁ ((P.prod Q).coact x) = P.coact x.1 := fun x =>
    (isEquivariant_prod_fst P Q).apply x
  have h2 : ∀ x, p₂ ((P.prod Q).coact x) = Q.coact x.2 := fun x =>
    (isEquivariant_prod_snd P Q).apply x
  refine ⟨hinj _ _ ?_ ?_, fun a b => hinj _ _ ?_ ?_⟩
  · rw [h1, map_one, ← hP.coact_one]; rfl
  · rw [h2, map_one, ← hQ.coact_one]; rfl
  · rw [h1, map_mul p₁, h1, h1, Prod.fst_mul, hP.coact_mul]
  · rw [h2, map_mul p₂, h2, h2, Prod.snd_mul, hQ.coact_mul]

end RightComodule
