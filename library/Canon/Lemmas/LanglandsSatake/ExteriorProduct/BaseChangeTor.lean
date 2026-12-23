import Canon.Lemmas.ClassicalLanglands.PerfectComplex.Resolution
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Modules without higher Tor against modules flat over a base

Let `A` be an algebra over `R` and `N` an `A`-module such that tensoring with `N` keeps the
injections of `A`-modules flat over `R` with flat cokernel, for instance the tensor product of a
flat `A`-module with a base change from `R`. If `A` is flat over `R`, a resolution of `N` by flat
`A`-modules then stays exact after tensoring with any `A`-module flat over `R`.

## Main definitions

* `LanglandsSatake.IsBaseChangeAcyclic`

## Main results

* `LanglandsSatake.IsBaseChangeAcyclic.tensor_baseChange`
* `LanglandsSatake.IsBaseChangeAcyclic.exact_lTensor`
-/

noncomputable section

open TensorProduct Module

universe u

namespace LanglandsSatake

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

variable (R A) in
/-- Tensoring with `N` keeps injections of `A`-modules flat over `R` with flat cokernel. -/
def IsBaseChangeAcyclic (N : Type u) [AddCommGroup N] [Module A N] : Prop :=
  ∀ (L F C : Type u) [AddCommGroup L] [Module A L] [Module R L] [IsScalarTower R A L]
    [AddCommGroup F] [Module A F] [Module R F] [IsScalarTower R A F] [AddCommGroup C] [Module A C]
    [Module R C] [IsScalarTower R A C] [Flat R L] [Flat R C] (f : L →ₗ[A] F) (g : F →ₗ[A] C),
    Function.Injective f → Function.Exact f g → Function.Surjective g →
      Function.Injective (f.rTensor N)

variable {K P N : Type u} [AddCommGroup K] [Module A K] [AddCommGroup P] [Module A P]
  [AddCommGroup N] [Module A N]

/-- It passes along isomorphisms. -/
theorem IsBaseChangeAcyclic.of_linearEquiv (hN : IsBaseChangeAcyclic R A N) (e : P ≃ₗ[A] N) :
    IsBaseChangeAcyclic R A P := by
  intro L F C _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g hf hfg hg
  have h : e.toLinearMap.lTensor F ∘ₗ f.rTensor P = f.rTensor N ∘ₗ e.toLinearMap.lTensor L := by
    rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
  have hi : Function.Injective (e.toLinearMap.lTensor F ∘ₗ f.rTensor P) := by
    rw [h]
    exact (hN L F C f g hf hfg hg).comp (e.lTensor L).injective
  exact Function.Injective.of_comp (f := e.toLinearMap.lTensor F) hi

/-- **A flat module tensored with a base change is one.** -/
theorem IsBaseChangeAcyclic.tensor_baseChange (Q B : Type u) [AddCommGroup Q] [Module A Q]
    [Flat A Q] [AddCommGroup B] [Module R B] :
    IsBaseChangeAcyclic R A (Q ⊗[A] (A ⊗[R] B)) := by
  intro L F C _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g hf hfg hg
  have hB : Function.Injective ((f.restrictScalars R).rTensor B) := by
    have h := LinearMap.lTensor_injective_of_exact_of_flat (R := R) (g.restrictScalars R) hg
      (f.restrictScalars R) hf hfg B
    intro a b hab
    refine (TensorProduct.comm R L B).injective (h ?_)
    have e : ∀ t, (f.restrictScalars R).lTensor B (TensorProduct.comm R L B t) =
        TensorProduct.comm R F B ((f.restrictScalars R).rTensor B t) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y => simp
    rw [e, e, hab]
  have hA : Function.Injective (f.rTensor (A ⊗[R] B)) := by
    intro a b hab
    refine (AlgebraTensorModule.cancelBaseChange R A A L B).injective (hB ?_)
    have e : ∀ t, (f.restrictScalars R).rTensor B (AlgebraTensorModule.cancelBaseChange R A A L B t)
        = AlgebraTensorModule.cancelBaseChange R A A F B (f.rTensor (A ⊗[R] B) t) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add x' y' hx hy => simp only [tmul_add, map_add, hx, hy]
        | tmul s y => simp
    rw [e, e, hab]
  intro a b hab
  refine (TensorProduct.leftComm A L Q (A ⊗[R] B)).injective
    (Flat.lTensor_preserves_injective_linearMap (M := Q) _ hA ?_)
  have e : ∀ t, (f.rTensor (A ⊗[R] B)).lTensor Q (TensorProduct.leftComm A L Q (A ⊗[R] B) t) =
      TensorProduct.leftComm A F Q (A ⊗[R] B) (f.rTensor (Q ⊗[A] (A ⊗[R] B)) t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add x' y' hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul s y => simp
  rw [e, e, hab]

variable {i : K →ₗ[A] P} {p : P →ₗ[A] N}

/-- Tensoring with a module flat over `R` keeps the kernel of a surjection onto such a module. -/
theorem IsBaseChangeAcyclic.injective_lTensor [Flat R A] (hN : IsBaseChangeAcyclic R A N)
    (hi : Function.Injective i) (hip : Function.Exact i p) (hp : Function.Surjective p)
    (C : Type u) [AddCommGroup C] [Module A C] [Module R C] [IsScalarTower R A C] [Flat R C] :
    Function.Injective (i.lTensor C) := by
  let ψ : (C →₀ A) →ₗ[A] C := Finsupp.linearCombination A id
  classical
  have : Flat R (C →₀ A) := Flat.of_linearEquiv (finsuppLequivDFinsupp R)
  have hψ : Function.Surjective ψ := Finsupp.linearCombination_id_surjective A C
  let f : LinearMap.ker ψ →ₗ[A] C →₀ A := (LinearMap.ker ψ).subtype
  have hfψ : Function.Exact f ψ := LinearMap.exact_subtype_ker_map ψ
  have : Flat R (LinearMap.ker (ψ.restrictScalars R)) := Flat.ker_of_surjective _ hψ
  have : Flat R (LinearMap.ker ψ) := Flat.of_linearEquiv (M := LinearMap.ker (ψ.restrictScalars R))
    { toFun := fun x => ⟨x, x.2⟩
      invFun := fun x => ⟨x, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj := hN (LinearMap.ker ψ) (C →₀ A) C f ψ Subtype.val_injective hfψ hψ
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective K hψ x
  have h₁ : ψ.rTensor P (i.lTensor (C →₀ A) y) = 0 := by
    rwa [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply]
  obtain ⟨z, hz⟩ :=
    (_root_.rTensor_exact (M := LinearMap.ker ψ) (N := C →₀ A) (f := f) (g := ψ) P hfψ hψ _).1 h₁
  have h₂ : p.lTensor (LinearMap.ker ψ) z = 0 := by
    refine hinj ?_
    rw [map_zero, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, hz, ← LinearMap.comp_apply,
      ← LinearMap.lTensor_comp, hip.linearMap_comp_eq_zero, LinearMap.lTensor_zero,
      LinearMap.zero_apply]
  obtain ⟨w, rfl⟩ := (lTensor_exact (LinearMap.ker ψ) hip hp z).1 h₂
  have h₃ : y = f.rTensor K w := Flat.lTensor_preserves_injective_linearMap (M := C →₀ A) i hi (by
    rw [← hz, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply])
  rw [h₃, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  simp [f, LinearMap.comp_ker_subtype]

/-- The kernel of a surjection from a flat module onto such a module is one. -/
theorem IsBaseChangeAcyclic.ker [Flat R A] [Flat A P] (hN : IsBaseChangeAcyclic R A N)
    (hi : Function.Injective i) (hip : Function.Exact i p) (hp : Function.Surjective p) :
    IsBaseChangeAcyclic R A K := by
  intro L F C _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g hf _ _
  refine Function.Injective.of_comp (f := i.lTensor F) ?_
  rw [← LinearMap.coe_comp, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
    LinearMap.coe_comp]
  exact (Flat.rTensor_preserves_injective_linearMap (M := P) f hf).comp
    (hN.injective_lTensor hi hip hp L)

/-- **No higher Tor.** An exact sequence ending in a surjection onto such a module, of flat
modules before it, stays exact after tensoring with a module flat over `R`. -/
theorem IsBaseChangeAcyclic.exact_lTensor [Flat R A] (C : Type u) [AddCommGroup C] [Module A C]
    [Module R C] [IsScalarTower R A C] [Flat R C] (M : ℕ → Type u) [∀ i, AddCommGroup (M i)]
    [∀ i, Module A (M i)] (hM : IsBaseChangeAcyclic R A (M 0)) [∀ i, Flat A (M (i + 1))]
    (d : ∀ i, M (i + 1) →ₗ[A] M i) (h0 : Function.Surjective (d 0))
    (h : ∀ i, Function.Exact (d (i + 1)) (d i)) (i : ℕ) :
    Function.Exact ((d (i + 1)).lTensor C) ((d i).lTensor C) := by
  have hex : ∀ j, Function.Exact (d (j + 1)) (d j).rangeRestrict := fun j x => by
    rw [← h j x, ← Subtype.coe_inj]
    rfl
  have hker : ∀ j, Function.Exact (LinearMap.range (d (j + 1))).subtype (d j).rangeRestrict :=
    fun j x => by rw [hex j x]; simp
  have hgood : ∀ j, IsBaseChangeAcyclic R A (LinearMap.range (d j)) := by
    intro j
    induction j with
    | zero => exact hM.of_linearEquiv ((LinearEquiv.ofEq _ _ (LinearMap.range_eq_top.2 h0)).trans
        Submodule.topEquiv)
    | succ j ih => exact ih.ker Subtype.val_injective (hker j) (d j).surjective_rangeRestrict
  have hsub : Function.Injective ((LinearMap.range (d i)).subtype.lTensor C) := by
    cases i with
    | zero =>
      exact (LinearEquiv.lTensor C ((LinearEquiv.ofEq _ _ (LinearMap.range_eq_top.2 h0)).trans
        Submodule.topEquiv)).injective
    | succ i =>
      exact (hgood i).injective_lTensor Subtype.val_injective (hker i)
        (d i).surjective_rangeRestrict C
  rw [show d i = (LinearMap.range (d i)).subtype ∘ₗ (d i).rangeRestrict from rfl,
    LinearMap.lTensor_comp, LinearMap.coe_comp]
  exact (_root_.lTensor_exact C (hex i) (d i).surjective_rangeRestrict).comp_injective _ hsub
    (map_zero _)

end LanglandsSatake

end
