/-
Simple Lie algebras as normed spaces, and the adjoint for the Killing form.
-/
import Canon.Lemmas.Lie.AutomorphismFixedVector
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Derivation.Killing
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Simple complex Lie algebras for the spectral Yang–Baxter equation

A finite dimensional simple complex Lie algebra is given the norm of a basis, so that maps to it
can be differentiated, and continuous endomorphisms get their adjoint for the Killing form.

## Main definitions

* `LieAlgebra.basisNormedAddCommGroup`, `LieAlgebra.basisNormedSpace`: the norm of a basis, to be
  used as local instances.
* `LieAlgebra.killingAdjoint`: the adjoint for the Killing form.
* `LieAlgebra.adCLM`: the bracket, continuous and bilinear.

## Main results

* `LieAlgebra.exists_eq_smul_id_of_commute_ad`: Schur's lemma for the adjoint module.
* `LieAlgebra.bijective_of_map_bracket`: nonzero endomorphisms are automorphisms.
* `LieAlgebra.exists_apply_eq_self_of_isSimple`: automorphisms fix a nonzero vector.
* `LieAlgebra.not_injective_derivation`: derivations are singular.
-/

noncomputable section

open Module

namespace LieAlgebra

variable (g : Type*) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]

/-- The norm of a basis on a finite dimensional simple complex Lie algebra. -/
@[reducible]
def basisNormedAddCommGroup : NormedAddCommGroup g :=
  NormedAddCommGroup.induced g (Fin (finrank ℂ g) → ℂ) (finBasis ℂ g).equivFun
    (finBasis ℂ g).equivFun.injective

attribute [local instance] basisNormedAddCommGroup

/-- The norm of a basis is one of a complex normed space. -/
@[reducible]
def basisNormedSpace : NormedSpace ℂ g :=
  NormedSpace.induced ℂ g (Fin (finrank ℂ g) → ℂ) (finBasis ℂ g).equivFun

attribute [local instance] basisNormedSpace

variable {g}

/-- The bracket as a continuous bilinear map. -/
def adCLM : g →L[ℂ] g →L[ℂ] g :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (g →ₗ[ℂ] g) ≃ₗ[ℂ] (g →L[ℂ] g)).toLinearMap ∘ₗ
      (ad ℂ g : g →ₗ[ℂ] Module.End ℂ g))

omit [IsSimple ℂ g] in
@[simp]
theorem adCLM_apply (x y : g) : adCLM x y = ⁅x, y⁆ := rfl

theorem killingForm_nondegenerate' : LinearMap.BilinForm.Nondegenerate (killingForm ℂ g) :=
  IsKilling.killingForm_nondegenerate ℂ g

/-- The adjoint of a continuous endomorphism for the Killing form. -/
def killingAdjoint : (g →L[ℂ] g) →L[ℂ] (g →L[ℂ] g) :=
  let e := LinearMap.BilinForm.toDual (killingForm ℂ g) killingForm_nondegenerate'
  LinearMap.toContinuousLinearMap
    { toFun := fun f => LinearMap.toContinuousLinearMap
        (e.symm.toLinearMap ∘ₗ (f : g →ₗ[ℂ] g).dualMap ∘ₗ e.toLinearMap)
      map_add' := fun f f' => by ext x; simp [← map_add]; ext; simp
      map_smul' := fun c f => by
        ext x
        change e.symm _ = c • e.symm _
        rw [← map_smul]
        congr 1
        ext; simp }

theorem killingForm_killingAdjoint_left (f : g →L[ℂ] g) (x y : g) :
    (killingForm ℂ g) (killingAdjoint f x) y = (killingForm ℂ g) x (f y) := by
  simp [killingAdjoint, LinearMap.BilinForm.apply_toDual_symm_apply]
  rfl

theorem killingForm_killingAdjoint_right (f : g →L[ℂ] g) (x y : g) :
    (killingForm ℂ g) x (killingAdjoint f y) = (killingForm ℂ g) (f x) y := by
  rw [LieModule.traceForm_comm, killingForm_killingAdjoint_left, LieModule.traceForm_comm]

/-- Two vectors with equal Killing products are equal. -/
theorem killingForm_ext {x y : g} (h : ∀ z, killingForm ℂ g x z = killingForm ℂ g y z) : x = y :=
  sub_eq_zero.1 <| killingForm_nondegenerate'.1 _ fun z => by simp [h z]

theorem killingAdjoint_id :
    killingAdjoint (ContinuousLinearMap.id ℂ g) = ContinuousLinearMap.id ℂ g :=
  ContinuousLinearMap.ext fun x => killingForm_ext fun y => by
    simp [killingForm_killingAdjoint_left]

theorem killingAdjoint_killingAdjoint (f : g →L[ℂ] g) : killingAdjoint (killingAdjoint f) = f :=
  ContinuousLinearMap.ext fun x => killingForm_ext fun y => by
    rw [killingForm_killingAdjoint_left, killingForm_killingAdjoint_right]

omit [IsSimple ℂ g] in
/-- Invariance of the Killing form. -/
theorem killingForm_lie_left (x y z : g) : killingForm ℂ g ⁅x, y⁆ z = killingForm ℂ g x ⁅y, z⁆ :=
  LieModule.traceForm_apply_lie_apply ℂ g g x y z

/-- The brackets span. -/
theorem span_lie_eq_top : Submodule.span ℂ {z : g | ∃ x y : g, ⁅x, y⁆ = z} = ⊤ := by
  have h : (⁅(⊤ : LieIdeal ℂ g), (⊤ : LieIdeal ℂ g)⁆ : LieIdeal ℂ g) = ⊤ := by
    rcases IsSimple.eq_bot_or_eq_top (⁅(⊤ : LieIdeal ℂ g), (⊤ : LieIdeal ℂ g)⁆) with h | h
    · refine absurd ⟨fun x y => ?_⟩ (IsSimple.non_abelian ℂ (L := g))
      have : ⁅x, y⁆ ∈ (⁅(⊤ : LieIdeal ℂ g), (⊤ : LieIdeal ℂ g)⁆ : LieIdeal ℂ g) :=
        LieSubmodule.lie_mem_lie (by trivial) (by trivial)
      rwa [h, LieSubmodule.mem_bot] at this
    · exact h
  have h' := congrArg LieSubmodule.toSubmodule h
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span', LieSubmodule.top_toSubmodule] at h'
  rw [← h']
  congr 1
  ext z
  exact ⟨fun ⟨x, y, hz⟩ => ⟨x, trivial, y, trivial, hz⟩, fun ⟨x, _, y, _, hz⟩ => ⟨x, y, hz⟩⟩

/-- Linear maps that agree on brackets are equal. -/
theorem linearMap_ext_lie {E : Type*} [AddCommGroup E] [Module ℂ E] {f f' : g →ₗ[ℂ] E}
    (h : ∀ x y : g, f ⁅x, y⁆ = f' ⁅x, y⁆) : f = f' :=
  LinearMap.ext_on span_lie_eq_top (by rintro _ ⟨x, y, rfl⟩; exact h x y)

/-- A subspace stable under brackets is trivial. -/
theorem submodule_eq_bot_or_top (p : Submodule ℂ g) (hp : ∀ x : g, ∀ y ∈ p, ⁅x, y⁆ ∈ p) :
    p = ⊥ ∨ p = ⊤ := by
  rcases IsSimple.eq_bot_or_eq_top ({ p with lie_mem := fun {x y} => hp x y } : LieIdeal ℂ g)
    with h | h
  · exact Or.inl (congrArg LieSubmodule.toSubmodule h)
  · exact Or.inr (congrArg LieSubmodule.toSubmodule h)

/-- An element that commutes with everything is zero. -/
theorem eq_zero_of_forall_lie {x : g} (h : ∀ y : g, ⁅x, y⁆ = 0) : x = 0 := by
  refine killingForm_nondegenerate'.1 x fun z => ?_
  have : (killingForm ℂ g) x = 0 := linearMap_ext_lie fun y w => by
    rw [← killingForm_lie_left, h]; simp
  exact DFunLike.congr_fun this z

/-- **Schur's lemma**: a linear map that commutes with the adjoint action is a scalar. -/
theorem exists_eq_smul_id_of_commute_ad (f : g →ₗ[ℂ] g) (h : ∀ x y : g, f ⁅x, y⁆ = ⁅x, f y⁆) :
    ∃ c : ℂ, f = c • LinearMap.id := by
  have : Nontrivial g := LieAlgebra.IsSimple.nontrivial ℂ g
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  refine ⟨c, ?_⟩
  have key := submodule_eq_bot_or_top (Module.End.eigenspace f c) fun x y hy => by
    rw [Module.End.mem_eigenspace_iff] at hy ⊢
    rw [h, hy, lie_smul]
  rcases key with h' | h'
  · exact absurd h' hc
  · ext y
    exact Module.End.mem_eigenspace_iff.1 (h' ▸ Submodule.mem_top : y ∈ Module.End.eigenspace f c)

/-- A nonzero endomorphism of a simple algebra is an automorphism. -/
theorem bijective_of_map_bracket (f : g →ₗ[ℂ] g) (hf : f ≠ 0)
    (h : ∀ x y : g, f ⁅x, y⁆ = ⁅f x, f y⁆) : Function.Bijective f := by
  have hker : LinearMap.ker f = ⊥ := by
    refine (submodule_eq_bot_or_top _ fun x y hy => ?_).resolve_right
      fun h' => hf (LinearMap.ker_eq_top.1 h')
    rw [LinearMap.mem_ker] at hy ⊢
    rw [h, hy, lie_zero]
  exact ⟨LinearMap.ker_eq_bot.1 hker,
    LinearMap.injective_iff_surjective.1 (LinearMap.ker_eq_bot.1 hker)⟩

/-- An injective endomorphism of a simple algebra fixes a nonzero vector. -/
theorem exists_apply_eq_self_of_isSimple (f : g →ₗ[ℂ] g)
    (h : ∀ x y : g, f ⁅x, y⁆ = ⁅f x, f y⁆) (hf : Function.Injective f) : ∃ x, x ≠ 0 ∧ f x = x := by
  have : Nontrivial g := LieAlgebra.IsSimple.nontrivial ℂ g
  refine LieHom.exists_apply_eq_self ({ f with map_lie' := fun {x y} => h x y } : g →ₗ⁅ℂ⁆ g)
    hf ?_
  rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.lieIdeal_oper_eq_linear_span',
    LieSubmodule.top_toSubmodule]
  refine Eq.trans ?_ span_lie_eq_top
  congr 1
  ext z
  exact ⟨fun ⟨x, _, y, _, hz⟩ => ⟨x, y, hz⟩, fun ⟨x, y, hz⟩ => ⟨x, trivial, y, trivial, hz⟩⟩

/-- A derivation of a simple algebra is an inner derivation. -/
theorem exists_eq_ad (D : g →ₗ[ℂ] g) (h : ∀ x y : g, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆) :
    ∃ a : g, D = ad ℂ g a := by
  let D' : LieDerivation ℂ g g :=
    { D with leibniz' := fun x y => by rw [h, ← lie_skew y (D x)]; abel }
  obtain ⟨a, ha⟩ := (LieHom.range_eq_top _).1 (LieDerivation.IsKilling.range_ad_eq_top ℂ g) D'
  refine ⟨a, LinearMap.ext fun x => ?_⟩
  have hx : LieDerivation.ad ℂ g a x = D x := DFunLike.congr_fun ha x
  simpa using hx.symm

/-- A derivation of a simple algebra is singular. -/
theorem not_injective_derivation (D : g →ₗ[ℂ] g) (h : ∀ x y : g, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆) :
    ¬ Function.Injective D := by
  intro hD
  have : Nontrivial g := LieAlgebra.IsSimple.nontrivial ℂ g
  obtain ⟨a, rfl⟩ := exists_eq_ad D h
  obtain ⟨x, hx⟩ := exists_ne (0 : g)
  have ha : a = 0 := hD (by simp)
  subst ha
  exact hx (hD (by simp))

end LieAlgebra
