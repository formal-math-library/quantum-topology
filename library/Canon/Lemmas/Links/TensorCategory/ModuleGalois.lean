/-
Actions of a group on a commutative algebra in the category of modules.
-/
import Canon.Lemmas.Monoidal.ModuleMonObj
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Group actions on an algebra object of the category of modules

A commutative algebra `S` over a commutative ring `R` is a commutative algebra object of the
category of `R`-modules, and a linear action of a group on `S` is an action on this object.  This
file says in terms of elements when the group acts by homomorphisms of algebras, when the unit
object is the object of invariants, and when the morphisms `s ⊗ t ↦ s σ(t)` make `S ⊗ S` a product
of copies of `S`.
-/

namespace Published.TensorCategory.ModuleGalois

open CategoryTheory MonoidalCategory Limits
open scoped MonObj TensorProduct

universe u

variable {R S G : Type u} [CommRing R] [CommRing S] [Algebra R S] [Group G]

attribute [local instance] moduleMonObj

/-- A commutative algebra is a commutative algebra object. -/
theorem isCommMonObj : IsCommMonObj (ModuleCat.of R S) where
  mul_comm := ModuleCat.hom_ext (TensorProduct.ext' fun s t => mul_comm t s)

/-- A linear action of a group on `S`, as an action on an object of the category of modules. -/
noncomputable def action (ρ : G →* Module.End R S) : G →* End (ModuleCat.of R S) :=
  (ModuleCat.of R S).endRingEquiv.symm.toMonoidHom.comp ρ

/-- The map `S ⊗ S → ∏ S`, `s ⊗ t ↦ (s σ(t))_σ`. -/
noncomputable def canonicalMap (ρ : G →* Module.End R S) : S ⊗[R] S →ₗ[R] (G → S) :=
  LinearMap.pi fun g => LinearMap.mul' R S ∘ₗ (ρ g).lTensor S

theorem canonicalMap_tmul (ρ : G →* Module.End R S) (s t : S) (g : G) :
    canonicalMap ρ (s ⊗ₜ t) g = s * ρ g t :=
  rfl

/-- An element of the group acts by a homomorphism of algebra objects exactly when it acts by a
homomorphism of rings. -/
theorem isMonHom_iff (ρ : G →* Module.End R S) (g : G) :
    IsMonHom (action ρ g : ModuleCat.of R S ⟶ ModuleCat.of R S) ↔
      ρ g 1 = 1 ∧ ∀ s t, ρ g (s * t) = ρ g s * ρ g t := by
  constructor
  · intro h
    refine ⟨?_, fun s t => ?_⟩
    · have h1 := congrArg (fun f => f.hom (1 : R)) h.one_hom
      have h2 : ρ g (algebraMap R S 1) = algebraMap R S 1 := h1
      rwa [map_one] at h2
    · exact congrArg (fun f => f.hom (s ⊗ₜ[R] t)) h.mul_hom
  · rintro ⟨h1, h2⟩
    refine ⟨ModuleCat.hom_ext (LinearMap.ext_ring ?_), ModuleCat.hom_ext (TensorProduct.ext' h2)⟩
    have h3 : ρ g (algebraMap R S 1) = algebraMap R S 1 := by rwa [map_one]
    exact h3

/-- The unit object is the object of invariants exactly when every invariant element comes from
exactly one element of `R`. -/
theorem invariants_iff (ρ : G →* Module.End R S) :
    (∀ {X : ModuleCat.{u} R} (f : X ⟶ ModuleCat.of R S), (∀ g, f ≫ action ρ g = f) →
      ∃! k : X ⟶ 𝟙_ (ModuleCat.{u} R), k ≫ η[ModuleCat.of R S] = f) ↔
      ∀ s, (∀ g, ρ g s = s) → ∃! r, algebraMap R S r = s := by
  constructor
  · intro h s hs
    obtain ⟨k, hk, hu⟩ := h (ModuleCat.ofHom (LinearMap.toSpanSingleton R S s)) fun g =>
      ModuleCat.hom_ext (LinearMap.ext_ring
        ((congrArg (ρ g) (one_smul R s)).trans ((hs g).trans (one_smul R s).symm)))
    refine ⟨k.hom (1 : R), (congrArg (fun f => f.hom (1 : R)) hk).trans (one_smul R s),
      fun r hr => ?_⟩
    have h1 : ModuleCat.ofHom (LinearMap.toSpanSingleton R R r) = k :=
      hu _ (ModuleCat.hom_ext (LinearMap.ext_ring ?_))
    · rw [← h1]
      exact (one_smul R r).symm
    · exact (congrArg (algebraMap R S) (one_smul R r)).trans (hr.trans (one_smul R s).symm)
  · intro h X f hf
    choose k hk hu using fun x => h (f.hom x) fun g => congrArg (fun f => f.hom x) (hf g)
    refine ⟨ModuleCat.ofHom
      { toFun := k
        map_add' := fun x y => ?_
        map_smul' := fun r x => ?_ }, ModuleCat.hom_ext (LinearMap.ext hk), fun l hl =>
        ModuleCat.hom_ext (LinearMap.ext fun x => hu x _ (congrArg (fun f => f.hom x) hl))⟩
    · refine (hu (x + y) _ ?_).symm
      simp only [map_add, hk]
    · refine (hu (r • x) _ ?_).symm
      simp only [smul_eq_mul, map_mul, hk, map_smul, Algebra.smul_def, RingHom.id_apply]

/-- The morphisms `s ⊗ t ↦ s σ(t)` make `S ⊗ S` the product of copies of `S` exactly when the map
`s ⊗ t ↦ (s σ(t))_σ` is an isomorphism. -/
theorem nonempty_isLimit_iff (ρ : G →* Module.End R S) :
    Nonempty (IsLimit (Fan.mk (ModuleCat.of R S ⊗ ModuleCat.of R S) fun g =>
      ModuleCat.of R S ◁ action ρ g ≫ μ[ModuleCat.of R S])) ↔
      Function.Bijective (canonicalMap ρ) := by
  rw [(ModuleCat.productConeIsLimit fun _ : G => ModuleCat.of R S).nonempty_isLimit_iff_isIso_lift,
    ConcreteCategory.isIso_iff_bijective]
  rfl

variable {ρ : G →* Module.End R S}

/-- If the map `s ⊗ t ↦ (s σ(t))_σ` is surjective, then there are elements `x i` and `y i` with
`∑ i, x i * y i = 1` and `∑ i, x i * σ (y i) = 0` for all other `σ`. -/
theorem exists_elements (h : Function.Surjective (canonicalMap ρ)) :
    ∃ (n : ℕ) (x y : Fin n → S),
      ∑ i, x i * y i = 1 ∧ ∀ g ≠ 1, ∑ i, x i * ρ g (y i) = 0 := by
  classical
  obtain ⟨z, hz⟩ := h (Pi.single 1 1)
  obtain ⟨n, x, y, rfl⟩ := TensorProduct.exists_sum_tmul_eq z
  have h1 : ∀ g, ∑ i, x i * ρ g (y i) = (Pi.single 1 1 : G → S) g := fun g => by
    rw [← hz, map_sum, Finset.sum_apply]
    rfl
  refine ⟨n, x, y, ?_, fun g hg => (h1 g).trans (Pi.single_eq_of_ne hg _)⟩
  simpa using h1 1

/-- If a finite group acts on `S` by homomorphisms of rings with invariants in `R`, then elements as
in `exists_elements` make the map `s ⊗ t ↦ (s σ(t))_σ` an isomorphism. -/
theorem bijective_of_elements [Finite G] (h1 : ∀ g, ρ g 1 = 1)
    (hρ : ∀ g s t, ρ g (s * t) = ρ g s * ρ g t)
    (hi : ∀ s, (∀ g, ρ g s = s) → ∃ r, algebraMap R S r = s) {ι : Type*} [Fintype ι] {x y : ι → S}
    (hxy : ∑ i, x i * y i = 1) (h0 : ∀ g ≠ 1, ∑ i, x i * ρ g (y i) = 0) :
    Function.Bijective (canonicalMap ρ) := by
  classical
  cases nonempty_fintype G
  have hm : ∀ g h s, ρ g (ρ h s) = ρ (g * h) s := fun g h s => by rw [map_mul]; rfl
  have h2 : ∀ g, ∑ i, x i * ρ g (y i) = (Pi.single 1 1 : G → S) g := fun g => by
    by_cases hg : g = 1
    · subst hg
      simpa using hxy
    · rw [h0 g hg, Pi.single_eq_of_ne hg]
  have h3 : ∀ g h, ∑ i, ρ g (x i) * ρ h (y i) = (Pi.single g 1 : G → S) h := fun g h => by
    have h4 := congrArg (ρ g) (h2 (g⁻¹ * h))
    simp only [map_sum, hρ, hm, mul_inv_cancel_left] at h4
    rw [h4]
    by_cases hg : h = g
    · subst hg
      simp [h1]
    · rw [Pi.single_eq_of_ne hg, Pi.single_eq_of_ne, map_zero]
      exact fun h5 => hg (eq_of_inv_mul_eq_one h5).symm
  -- the trace of an element comes from `R`
  have h5 : ∀ s, ∃ r, algebraMap R S r = ∑ g, ρ g s := fun s => hi _ fun g => by
    rw [map_sum]
    simp only [hm]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl
  choose r hr using h5
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun f =>
    ⟨∑ g, ∑ i, (f g * ρ g (x i)) ⊗ₜ y i, funext fun h => ?_⟩⟩
  · have h6 : ∀ z : S ⊗[R] S, ∑ g, ∑ i, (canonicalMap ρ z g * ρ g (x i)) ⊗ₜ[R] y i = z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z w hz hw =>
        simp only [map_add, Pi.add_apply, add_mul, TensorProduct.add_tmul, Finset.sum_add_distrib,
          hz, hw]
      | tmul s t =>
        have h7 : ∀ i, ∑ g, (s * ρ g t * ρ g (x i)) ⊗ₜ[R] y i = s ⊗ₜ ∑ g, ρ g t * ρ g (x i) * y i :=
          fun i => by
            rw [← TensorProduct.sum_tmul, ← Finset.sum_mul]
            simp only [mul_assoc, ← hρ, ← Finset.mul_sum, ← hr]
            rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def]
        simp only [canonicalMap_tmul]
        rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => h7 i, ← TensorProduct.tmul_sum,
          Finset.sum_comm]
        have h8 : ∀ g, ∑ i, ρ g t * ρ g (x i) * y i = ρ g t * (Pi.single g 1 : G → S) 1 :=
          fun g => by
            rw [← h3, Finset.mul_sum]
            simp [mul_assoc]
        simp only [h8, Pi.single_apply]
        simp
    rw [← h6 z, hz]
    simp
  · simp only [map_sum, Finset.sum_apply, canonicalMap_tmul, mul_assoc, ← Finset.mul_sum, h3]
    simp [Pi.single_apply]

end Published.TensorCategory.ModuleGalois
