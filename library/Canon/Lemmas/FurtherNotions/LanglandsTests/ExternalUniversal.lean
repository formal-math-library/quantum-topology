import Canon.Lemmas.ClassicalLanglands.Exponential.Action

/-!
# The universal property of the external product of D-modules

A map of D-modules from `M ⊠ N` is a biadditive map that follows the differential operators of each
factor. In particular the external product of the rings of differential operators of two affine
spaces is the ring of differential operators of the product.

## Main results

* `FurtherNotions.LanglandsTests.existsUnique_externalProduct_hom`: the universal property.
* `FurtherNotions.LanglandsTests.bijective_smul_one_externalProduct`: the external product of the rings
  of differential operators.
-/

noncomputable section

open CategoryTheory AffineDModule TensorProduct

universe u

namespace FurtherNotions.LanglandsTests

variable {k : Type u} [CommRing k] {σ τ ι : Type}

/-- The differential operators in some of the coordinates. -/
def operatorInclusion (φ : σ ↪ ι) : WeylAlgebra k σ →ₐ[k] WeylAlgebra k ι :=
  WeylAlgebra.lift (fun i => WeylAlgebra.X (φ i)) (fun i => WeylAlgebra.D (φ i))
    (fun _ _ => WeylAlgebra.X_mul_comm _ _) (fun _ _ => WeylAlgebra.D_mul_comm _ _)
    (fun _ _ h => WeylAlgebra.D_mul_X_of_ne (φ.injective.ne h))
    fun _ => WeylAlgebra.D_mul_X_self_eq _

theorem operatorInclusion_X (φ : σ ↪ ι) (i : σ) :
    operatorInclusion φ (WeylAlgebra.X i : WeylAlgebra k σ) = WeylAlgebra.X (φ i) := by
  simp [operatorInclusion, WeylAlgebra.lift, WeylAlgebra.X]

theorem operatorInclusion_D (φ : σ ↪ ι) (i : σ) :
    operatorInclusion φ (WeylAlgebra.D i : WeylAlgebra k σ) = WeylAlgebra.D (φ i) := by
  simp [operatorInclusion, WeylAlgebra.lift, WeylAlgebra.D]

/-- A statement on differential operators that holds for the constants, the coordinates and the
vector fields, and is kept by sums and products, holds for all. -/
theorem operator_induction {P : WeylAlgebra k σ → Prop} (a : WeylAlgebra k σ)
    (const : ∀ c, P (algebraMap k _ c)) (X : ∀ i, P (WeylAlgebra.X i)) (D : ∀ i, P (WeylAlgebra.D i))
    (mul : ∀ a b, P a → P b → P (a * b)) (add : ∀ a b, P a → P b → P (a + b)) : P a := by
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective k (WeylAlgebra.Rel k σ) a
  induction b using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact const r
  | grade1 x =>
    rcases x with i | i
    · exact X i
    · exact D i
  | mul x y hx hy => rw [map_mul]; exact mul _ _ hx hy
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy

variable (M : ModuleCat.{u} (WeylAlgebra k σ)) (N : ModuleCat.{u} (WeylAlgebra k τ))

/-- The sections of an external product are sums of sections `m ⊠ n`. -/
theorem external_induction {P : externalProduct M N → Prop} (x : externalProduct M N) (zero : P 0)
    (section_ : ∀ m n, P (externalProductSection M N m n)) (add : ∀ x y, P x → P y → P (x + y)) :
    P x :=
  letI : Module k M := Module.compHom M (algebraMap k (WeylAlgebra k σ))
  letI : Module k N := Module.compHom N (algebraMap k (WeylAlgebra k τ))
  TensorProduct.induction_on x zero section_ fun x y hx hy => add x y hx hy

/-- The section `m ⊠ n`, additively in both. -/
def externalSectionHom : M →+ N →+ externalProduct M N :=
  letI : Module k M := Module.compHom M (algebraMap k (WeylAlgebra k σ))
  letI : Module k N := Module.compHom N (algebraMap k (WeylAlgebra k τ))
  AddMonoidHom.mk' (fun m => AddMonoidHom.mk' (externalProductSection M N m)
      (TensorProduct.tmul_add m)) fun m m' => AddMonoidHom.ext (TensorProduct.add_tmul m m')

/-- The constants pass from one factor of an external product to the other. -/
theorem externalSectionHom_const (c : k) (m : M) (n : N) :
    externalSectionHom M N (algebraMap k (WeylAlgebra k σ) c • m) n =
      externalSectionHom M N m (algebraMap k (WeylAlgebra k τ) c • n) := by
  let : Module k M := Module.compHom M (algebraMap k (WeylAlgebra k σ))
  let : Module k N := Module.compHom N (algebraMap k (WeylAlgebra k τ))
  exact TensorProduct.smul_tmul c m n

/-- The differential operators of the first factor act on that factor. -/
theorem inl_smul_section (a : WeylAlgebra k σ) (m : M) (n : N) :
    operatorInclusion (Function.Embedding.inl : σ ↪ σ ⊕ τ) a • externalSectionHom M N m n =
      externalSectionHom M N (a • m) n := by
  induction a using operator_induction generalizing m with
  | const c =>
    let : Module k M := Module.compHom M (algebraMap k (WeylAlgebra k σ))
    let : Module k N := Module.compHom N (algebraMap k (WeylAlgebra k τ))
    have : IsScalarTower k (WeylAlgebra k σ) M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    have : IsScalarTower k (WeylAlgebra k τ) N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    rw [AlgHom.commutes]
    show externalAction M N _ (m ⊗ₜ[k] n) = _
    rw [AlgHom.commutes]
    rfl
  | X i => rw [operatorInclusion_X]; exact X_inl_smul_section i m n
  | D i => rw [operatorInclusion_D]; exact D_inl_smul_section i m n
  | mul a b ha hb => rw [map_mul, mul_smul, hb, ha, mul_smul]
  | add a b ha hb => rw [map_add, add_smul, ha, hb, add_smul, map_add, AddMonoidHom.add_apply]

/-- The differential operators of the second factor act on that factor. -/
theorem inr_smul_section (b : WeylAlgebra k τ) (m : M) (n : N) :
    operatorInclusion (Function.Embedding.inr : τ ↪ σ ⊕ τ) b • externalSectionHom M N m n =
      externalSectionHom M N m (b • n) := by
  induction b using operator_induction generalizing n with
  | const c =>
    rw [AlgHom.commutes, ← externalSectionHom_const, ← inl_smul_section, AlgHom.commutes]
  | X i => rw [operatorInclusion_X]; exact X_inr_smul_section i m n
  | D i => rw [operatorInclusion_D]; exact D_inr_smul_section i m n
  | mul a b ha hb => rw [map_mul, mul_smul, hb, ha, mul_smul]
  | add a b ha hb => rw [map_add, add_smul, ha, hb, add_smul, map_add]

variable {M N} in
/-- **The universal property of the external product**: a biadditive map from `M` and `N` to a
D-module on the product which commutes with the differential operators of each factor comes from
exactly one map of D-modules from `M ⊠ N`. -/
theorem existsUnique_externalProduct_hom {Q : ModuleCat.{u} (WeylAlgebra k (σ ⊕ τ))}
    (f : M →+ N →+ Q)
    (hM : ∀ (a : WeylAlgebra k σ) m n,
      f (a • m) n = (operatorInclusion .inl a : WeylAlgebra k (σ ⊕ τ)) • f m n)
    (hN : ∀ (b : WeylAlgebra k τ) m n,
      f m (b • n) = (operatorInclusion .inr b : WeylAlgebra k (σ ⊕ τ)) • f m n) :
    ∃! g : externalProduct M N ⟶ Q,
      ∀ m n, g.hom (externalProductSection M N m n) = f m n := by
  let : Module k M := Module.compHom M (algebraMap k (WeylAlgebra k σ))
  let : Module k N := Module.compHom N (algebraMap k (WeylAlgebra k τ))
  let h : externalProduct M N →+ Q := TensorProduct.liftAddHom f fun c m n => by
    show f (algebraMap k (WeylAlgebra k σ) c • m) n = f m (algebraMap k (WeylAlgebra k τ) c • n)
    rw [hM, hN, AlgHom.commutes, AlgHom.commutes]
  have h1 : ∀ m n, h (externalSectionHom M N m n) = f m n := fun _ _ => rfl
  have key : ∀ c : WeylAlgebra k (σ ⊕ τ), (∀ m n, h (c • externalSectionHom M N m n) =
      c • h (externalSectionHom M N m n)) → ∀ x, h (c • x) = c • h x := fun c hc x => by
    induction x using external_induction with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | section_ m n => exact hc m n
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  have hl : ∀ (a : WeylAlgebra k σ) x, h ((operatorInclusion .inl a : WeylAlgebra k (σ ⊕ τ)) • x) =
      (operatorInclusion .inl a : WeylAlgebra k (σ ⊕ τ)) • h x := fun a =>
    key _ fun m n => by rw [inl_smul_section, h1, h1, hM]
  have hr : ∀ (b : WeylAlgebra k τ) x, h ((operatorInclusion .inr b : WeylAlgebra k (σ ⊕ τ)) • x) =
      (operatorInclusion .inr b : WeylAlgebra k (σ ⊕ τ)) • h x := fun b =>
    key _ fun m n => by rw [inr_smul_section, h1, h1, hN]
  have hlin : ∀ (c : WeylAlgebra k (σ ⊕ τ)) x, h (c • x) = c • h x := fun c => by
    induction c using operator_induction with
    | const c =>
      have e := hl (algebraMap k _ c)
      rwa [AlgHom.commutes] at e
    | X i =>
      rcases i with i | i
      · have e := hl (WeylAlgebra.X i)
        rwa [operatorInclusion_X] at e
      · have e := hr (WeylAlgebra.X i)
        rwa [operatorInclusion_X] at e
    | D i =>
      rcases i with i | i
      · have e := hl (WeylAlgebra.D i)
        rwa [operatorInclusion_D] at e
      · have e := hr (WeylAlgebra.D i)
        rwa [operatorInclusion_D] at e
    | mul a b ha hb => exact fun x => by rw [mul_smul, ha, hb, mul_smul]
    | add a b ha hb => exact fun x => by rw [add_smul, map_add, ha, hb, add_smul]
  refine ⟨ModuleCat.ofHom (X := externalProduct M N) (Y := Q)
    { toFun := h
      map_add' := h.map_add
      map_smul' := hlin }, h1, fun g hg => ?_⟩
  ext x
  induction x using external_induction with
  | zero => rw [map_zero, map_zero]
  | section_ m n => exact (hg m n).trans (h1 m n).symm
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The differential operators of the two factors of a product commute. -/
theorem operatorInclusion_commute (a : WeylAlgebra k σ) (b : WeylAlgebra k τ) :
    Commute (operatorInclusion .inl a : WeylAlgebra k (σ ⊕ τ)) (operatorInclusion .inr b) := by
  have h : ∀ (c : WeylAlgebra k (σ ⊕ τ)), (∀ j, Commute c (WeylAlgebra.X (.inr j))) →
      (∀ j, Commute c (WeylAlgebra.D (.inr j))) → Commute c (operatorInclusion .inr b) :=
    fun c hX hD => by
      induction b using operator_induction with
      | const c => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right c _
      | X j => rw [operatorInclusion_X]; exact hX j
      | D j => rw [operatorInclusion_D]; exact hD j
      | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
      | add a b ha hb => rw [map_add]; exact ha.add_right hb
  induction a using operator_induction with
  | const c => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left c _
  | X i =>
    rw [operatorInclusion_X]
    exact h _ (fun j => WeylAlgebra.X_mul_comm _ _) fun j => (WeylAlgebra.D_mul_X_of_ne (by simp)).symm
  | D i =>
    rw [operatorInclusion_D]
    exact h _ (fun j => WeylAlgebra.D_mul_X_of_ne (by simp)) fun j => WeylAlgebra.D_mul_comm _ _
  | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb
  | add a b ha hb => rw [map_add]; exact ha.add_left hb

/-- The external product of the rings of differential operators of two affine spaces is the ring
of differential operators of their product: it is free of rank one on `1 ⊠ 1`. -/
theorem bijective_smul_one_externalProduct : Function.Bijective fun c : WeylAlgebra k (σ ⊕ τ) =>
    c • externalProductSection (ModuleCat.of (WeylAlgebra k σ) (WeylAlgebra k σ))
      (ModuleCat.of (WeylAlgebra k τ) (WeylAlgebra k τ)) (1 : WeylAlgebra k σ)
      (1 : WeylAlgebra k τ) := by
  let L := ModuleCat.of (WeylAlgebra k σ) (WeylAlgebra k σ)
  let R := ModuleCat.of (WeylAlgebra k τ) (WeylAlgebra k τ)
  let l : L := (1 : WeylAlgebra k σ)
  let r : R := (1 : WeylAlgebra k τ)
  let Q := ModuleCat.of (WeylAlgebra k (σ ⊕ τ)) (WeylAlgebra k (σ ⊕ τ))
  let f : L →+ R →+ Q :=
    (AddMonoidHom.mul.comp (operatorInclusion (.inl : σ ↪ σ ⊕ τ)).toAddMonoidHom).compl₂
      (operatorInclusion (.inr : τ ↪ σ ⊕ τ)).toAddMonoidHom
  obtain ⟨g, hg, -⟩ := existsUnique_externalProduct_hom (Q := Q) f (fun a m n => by
    show operatorInclusion .inl (a * m) * operatorInclusion .inr n =
      operatorInclusion .inl a * (operatorInclusion .inl m * operatorInclusion .inr n)
    rw [map_mul, mul_assoc]) fun b m n => by
    show operatorInclusion .inl m * operatorInclusion .inr (b * n) =
      operatorInclusion .inr b * (operatorInclusion .inl m * operatorInclusion .inr n)
    rw [map_mul, ← mul_assoc, (operatorInclusion_commute _ _).eq, mul_assoc]
  have hg1 : ∀ c : WeylAlgebra k (σ ⊕ τ), g.hom (c • externalSectionHom L R l r) = c := fun c => by
    rw [map_smul]
    refine (congrArg (c • ·) (hg l r)).trans ?_
    show c * (operatorInclusion .inl 1 * operatorInclusion .inr 1) = c
    rw [map_one, map_one, mul_one, mul_one]
  refine ⟨fun c c' h => (hg1 c).symm.trans ((congrArg g.hom h).trans (hg1 c')), fun x => ?_⟩
  induction x using external_induction with
  | zero => exact ⟨0, zero_smul _ _⟩
  | section_ m n =>
    refine ⟨operatorInclusion .inl m * operatorInclusion .inr n, ?_⟩
    show (operatorInclusion .inl m * operatorInclusion .inr n) • externalSectionHom L R l r = _
    rw [mul_smul, inr_smul_section, inl_smul_section]
    exact congrArg₂ (externalProductSection L R) (mul_one (M := WeylAlgebra k σ) m)
      (mul_one (M := WeylAlgebra k τ) n)
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, add_smul _ _ _⟩

end FurtherNotions.LanglandsTests
