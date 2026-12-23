/-
The Grothendieck ring of the category of all modules over a commutative ring is the zero ring.
-/
import Canon.TensorCat.Grothendieck
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# The Grothendieck ring of a category of all modules

Without a finiteness condition the Grothendieck ring carries no information: in the category of
all modules over a commutative ring `k` a free module `V` of countable rank sits in a short
exact sequence `0 ⟶ k ⟶ V ⟶ V ⟶ 0`, so the class of the unit object is zero.

* `TensorCat.GrothendieckRing.subsingleton_moduleCat`: the Grothendieck ring of `ModuleCat k`
  is the zero ring.
* `TensorCat.GrothendieckRing.simpleClasses_moduleCat_punit`: over the zero ring there are no
  simple modules, so the set of classes of simple objects is empty.
* `TensorCat.GrothendieckRing.mk_mem_simpleClasses_moduleCat_self`: over a field the class of
  the module `k` is the class of a simple object.
-/

universe u

namespace TensorCat

namespace GrothendieckRing

open CategoryTheory MonoidalCategory

/-- The Grothendieck ring of the category of all modules over a commutative ring is the zero
ring: a free module `V` of countable rank is the middle term of a short exact sequence
`0 ⟶ k ⟶ V ⟶ V ⟶ 0`, so the class of the unit object vanishes. -/
theorem subsingleton_moduleCat (k : Type u) [CommRing k] :
    Subsingleton (GrothendieckRing (ModuleCat.{u} k)) := by
  let f : k →ₗ[k] (ℕ →₀ k) := Finsupp.lsingle 0
  let g : (ℕ →₀ k) →ₗ[k] (ℕ →₀ k) := Finsupp.lcomapDomain Nat.succ Nat.succ_injective
  have hgf : g ∘ₗ f = 0 := by
    ext c
    simp [f, g, Finsupp.lcomapDomain]
  let S : ShortComplex (ModuleCat.{u} k) :=
    ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (ModuleCat.hom_ext hgf)
  have hexact : S.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro v hv
    refine ⟨(v : ℕ →₀ k) 0, ?_⟩
    change Finsupp.single 0 ((v : ℕ →₀ k) 0) = v
    ext n
    cases n with
    | zero => simp
    | succ m =>
      have h1 : (g v) m = 0 := by
        have : g v = 0 := hv
        rw [this]
        rfl
      have h2 : (g v) m = (v : ℕ →₀ k) (m + 1) := rfl
      rw [Finsupp.single_apply, if_neg (Nat.succ_ne_zero m).symm, ← h2, h1]
  have hmono : Mono S.f := (ModuleCat.mono_iff_injective _).2 (Finsupp.single_injective 0)
  have hepi : Epi S.g := by
    refine (ModuleCat.epi_iff_surjective _).2 fun w => ⟨Finsupp.mapDomain Nat.succ w, ?_⟩
    exact Finsupp.comapDomain_mapDomain Nat.succ Nat.succ_injective w
  have hS : S.ShortExact := { exact := hexact, mono_f := hmono, epi_g := hepi }
  have h : mk S.X₂ = mk S.X₁ + mk S.X₂ := mk_shortExact hS
  have h1 : mk (𝟙_ (ModuleCat.{u} k)) = (0 : GrothendieckRing (ModuleCat.{u} k)) := by
    have h' : mk S.X₁ = (0 : GrothendieckRing (ModuleCat.{u} k)) := by
      have := h
      rwa [eq_comm, add_eq_right] at this
    exact h'
  rw [mk_unit] at h1
  exact subsingleton_of_zero_eq_one h1.symm

/-- Over the zero ring every module is zero, so no module is simple and the set of classes of
simple objects of the category of modules is empty. -/
theorem simpleClasses_moduleCat_punit :
    simpleClasses (ModuleCat.{u} PUnit.{u + 1}) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨X, hX, -⟩
  have : Subsingleton X := Module.subsingleton PUnit.{u + 1} X
  exact Simple.not_isZero X (ModuleCat.isZero_of_subsingleton X)

/-- Over a field `k` the module `k` is simple, so its class belongs to the set of classes of
simple objects of the category of all modules. -/
theorem mk_mem_simpleClasses_moduleCat_self (k : Type u) [Field k] :
    mk (ModuleCat.of k k) ∈ simpleClasses (ModuleCat.{u} k) :=
  ⟨ModuleCat.of k k, inferInstance, rfl⟩

end GrothendieckRing

end TensorCat
