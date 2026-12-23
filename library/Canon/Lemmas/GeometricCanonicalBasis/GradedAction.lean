import Mathlib.Algebra.Algebra.Hom
import Mathlib.CategoryTheory.Shift.ShiftedHom
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Morphisms of an object that act as elements of an algebra

Let `M` be a representation of an algebra `R` and let the elements of `M` give morphisms from an
object `E` to the shifts of an object `L`. A morphism from `L` to a shift of `L` acts as an element
of `R` if the composition with it is the action of this element on `M`.

## Main results

* `ActsAs`: the definition, with its compatibility with sums and products.
* `ActsAs.eq_zero`: if there are at most as many morphisms of some degree as elements in a subspace
  of `R` that acts faithfully and by morphisms, then the morphisms are determined by their action.
-/

open CategoryTheory

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {K R M C : Type*} [Field K] [Ring R] [Algebra K R] [AddCommGroup M] [Module K M]
  (ρ : R →ₐ[K] Module.End K M) [Category* C] [Preadditive C] [Linear K C] [HasShift C ℤ] {E L : C}
  (φ : M →ₗ[K] ∀ n : ℤ, ShiftedHom E L n)

/-- A morphism `h : L ⟶ L⟦N⟧` acts as the element `r` of an algebra if the composition with `h` of
the morphism given by an element `m` is the one given by `r m`. -/
def ActsAs {N : ℤ} (h : ShiftedHom L L N) (r : R) : Prop :=
  ∀ (m : M) (n n' : ℤ) (e : N + n = n'), (φ m n).comp h e = φ (ρ r m) n'

variable {ρ φ}

/-- The identity acts as `1`. -/
theorem ActsAs.one : ActsAs ρ φ (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 L)) 1 := fun m n n' e => by
  obtain rfl : n = n' := by rw [← e, zero_add]
  rw [ShiftedHom.comp_mk₀_id, map_one, Module.End.one_apply]

/-- A composition acts as the product. -/
theorem ActsAs.mul {N N' N'' : ℤ} {h : ShiftedHom L L N} {h' : ShiftedHom L L N'} {r r' : R}
    (H : ActsAs ρ φ h r) (H' : ActsAs ρ φ h' r') (e : N' + N = N'') :
    ActsAs ρ φ (h.comp h' e) (r' * r) := fun m n n' e' => by
  rw [← ShiftedHom.comp_assoc _ _ _ rfl e (by lia), H, H', map_mul, Module.End.mul_apply]

/-- A multiple of a morphism acts as the multiple of the element. -/
theorem ActsAs.smul [∀ n : ℤ, (shiftFunctor C n).Linear K] {N : ℤ} {h : ShiftedHom L L N} {r : R}
    (H : ActsAs ρ φ h r) (a : K) : ActsAs ρ φ (a • h) (a • r) := fun m n n' e => by
  rw [ShiftedHom.comp_smul, H, map_smul, LinearMap.smul_apply, map_smul, Pi.smul_apply]

variable [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- A sum acts as the sum. -/
theorem ActsAs.add {N : ℤ} {h h' : ShiftedHom L L N} {r r' : R} (H : ActsAs ρ φ h r)
    (H' : ActsAs ρ φ h' r') : ActsAs ρ φ (h + h') (r + r') := fun m n n' e => by
  rw [ShiftedHom.comp_add, H, H', map_add, LinearMap.add_apply, map_add, Pi.add_apply]

/-- The negative of a morphism acts as the negative of the element. -/
theorem ActsAs.neg {N : ℤ} {h : ShiftedHom L L N} {r : R} (H : ActsAs ρ φ h r) :
    ActsAs ρ φ (-h) (-r) := fun m n n' e => by
  rw [ShiftedHom.comp_neg, H, map_neg, LinearMap.neg_apply, map_neg, Pi.neg_apply]

/-- The morphism `0` acts as `0`. -/
theorem ActsAs.zero (N : ℤ) : ActsAs ρ φ (0 : ShiftedHom L L N) 0 := fun m n n' e => by
  rw [ShiftedHom.comp_zero, map_zero, LinearMap.zero_apply, map_zero, Pi.zero_apply]

/-- A finite sum acts as the sum. -/
theorem ActsAs.sum {J : Type*} {N : ℤ} {h : J → ShiftedHom L L N} {r : J → R} (t : Finset J)
    (H : ∀ j, ActsAs ρ φ (h j) (r j)) : ActsAs ρ φ (∑ j ∈ t, h j) (∑ j ∈ t, r j) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ActsAs.zero N
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (H j).add ih

/-- If there are at most as many morphisms `L ⟶ L⟦N⟧` as elements in a subspace `V` of `R` whose
elements act by morphisms, and no element of `V` except `0` acts as `0`, then `0` is the only
morphism that acts as `0`. -/
theorem ActsAs.eq_zero [∀ n : ℤ, (shiftFunctor C n).Linear K] {N : ℤ} {V : Submodule K R}
    [Module.Finite K V] [Module.Finite K (ShiftedHom L L N)]
    (hle : Module.finrank K (ShiftedHom L L N) ≤ Module.finrank K V)
    (hex : ∀ r ∈ V, ∃ h : ShiftedHom L L N, ActsAs ρ φ h r)
    (hinj : ∀ r ∈ V, (∀ m, φ (ρ r m) = 0) → r = 0) {h : ShiftedHom L L N} (H : ActsAs ρ φ h 0) :
    h = 0 := by
  let b := Module.finBasis K V
  choose f hf using fun i => hex (b i) (b i).2
  let σ : V →ₗ[K] ShiftedHom L L N := b.constr K f
  have hσ (v : V) : ActsAs ρ φ (σ v) v := by
    have hv : v ∈ Submodule.span K (Set.range b) := b.span_eq ▸ Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      rw [b.constr_basis]
      exact hf i
    | zero => exact (map_zero σ).symm ▸ ActsAs.zero N
    | add v w _ _ hv hw => exact (map_add σ v w).symm ▸ hv.add hw
    | smul a v _ hv => exact (map_smul σ a v).symm ▸ hv.smul a
  have h0 {v : V} (hv : ActsAs ρ φ (σ v) 0) : v = 0 :=
    Subtype.ext (hinj v v.2 fun m => funext fun n => by
      rw [← hσ v m (n - N) n (add_sub_cancel N n), hv, map_zero, LinearMap.zero_apply, map_zero])
  have hσ0 : Function.Injective σ := (injective_iff_map_eq_zero σ).2 fun v hv =>
    h0 (hv ▸ ActsAs.zero N)
  obtain ⟨v, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((LinearMap.finrank_le_finrank_of_injective hσ0).antisymm hle)).1 hσ0 h
  rw [h0 H, map_zero]

end ComparisonTheorems.GeometricCanonicalBasis
