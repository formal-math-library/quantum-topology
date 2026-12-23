/-
Modules over two commuting algebras, and corner blocks over a subalgebra.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Triangular
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic

/-!
# Modules over two commuting algebras

Over an algebraically closed field, let two algebras of endomorphisms of a finite-dimensional space
`W` commute.  Then there are a nonzero module over the first and one over the second, the product
of whose dimensions is at most the dimension of `W`: a minimal submodule `S` for the first algebra,
and the space of its maps to `W`.

A matrix over a finite-dimensional algebra has invertible corner blocks if it has them over a
larger algebra.
-/

noncomputable section

universe u

namespace FurtherTheory.QuiverAzumaya

open Module

section Simple

variable {k : Type*} [Field k] [IsAlgClosed k] {E S W : Type*} [Ring E] [Algebra k E]
  [AddCommGroup S] [Module k S] [Module E S] [IsScalarTower k E S] [FiniteDimensional k S]
  [IsSimpleModule E S] [AddCommGroup W] [Module k W] [Module E W] [IsScalarTower k E W]

/-- Linearly independent maps of a simple module give an injective map of its power. -/
theorem injective_sum_of_linearIndependent {ι : Type*} [Fintype ι] {f : ι → S →ₗ[E] W}
    (hf : LinearIndependent k f) :
    Function.Injective (∑ i, f i ∘ₗ LinearMap.proj i : (ι → S) →ₗ[E] W) := by
  rw [← LinearMap.ker_eq_bot]
  by_contra h
  obtain ⟨T, hT, hTΦ⟩ := (eq_bot_or_exists_atom_le _).resolve_left h
  have := isSimpleModule_iff_isAtom.2 hT
  obtain ⟨t, ht, ht₀⟩ := T.ne_bot_iff.1 hT.1
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ht₀
  let p (j : ι) : T →ₗ[E] S := LinearMap.proj j ∘ₗ T.subtype
  have hp : Function.Bijective (p i) :=
    LinearMap.bijective_of_ne_zero fun h => hi (LinearMap.congr_fun h ⟨t, ht⟩)
  let e := LinearEquiv.ofBijective (p i) hp
  choose c hc using fun j => (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed
    (A := E) (V := S) k).2 (p j ∘ₗ e.symm.toLinearMap)
  have h₀ : ∑ j, c j • f j = 0 := LinearMap.ext fun s => by
    have h₁ := hTΦ (e.symm s).2
    rw [LinearMap.mem_ker, LinearMap.sum_apply] at h₁
    rw [LinearMap.sum_apply, LinearMap.zero_apply, ← h₁]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h₂ : c j • s = (e.symm s).1 j := LinearMap.congr_fun (hc j) s
    rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, ← h₂]
    exact ((f j).map_smul_of_tower (c j) s).symm
  have h₁ := Fintype.linearIndependent_iff.1 hf c h₀ i
  refine hi ?_
  have h₂ : c i • t i = (e.symm (t i)).1 i := LinearMap.congr_fun (hc i) (t i)
  rw [h₁, zero_smul] at h₂
  exact (e.apply_symm_apply (t i)).symm.trans h₂.symm

variable [FiniteDimensional k W]

omit [IsAlgClosed k] [IsSimpleModule E S] in
variable (k E S W) in
/-- The maps between finite-dimensional modules form a finite-dimensional space. -/
theorem finiteDimensional_hom : FiniteDimensional k (S →ₗ[E] W) :=
  .of_injective (LinearMap.restrictScalarsₗ k E S W k) (LinearMap.restrictScalars_injective _)

/-- The dimension of a simple module times that of its space of maps to `W` is at most that
of `W`. -/
theorem finrank_mul_finrank_hom_le :
    finrank k S * finrank k (S →ₗ[E] W) ≤ finrank k W := by
  have := finiteDimensional_hom k E S W
  let b := finBasis k (S →ₗ[E] W)
  have h₀ := injective_sum_of_linearIndependent (f := b) b.linearIndependent
  have h := LinearMap.finrank_le_finrank_of_injective (f := LinearMap.restrictScalars k _) h₀
  rwa [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_comm] at h

end Simple

variable {k : Type*} [Field k]

section Commuting

variable {W : Type u} [AddCommGroup W] [Module k W] {E₁ E₂ : Subalgebra k (Module.End k W)}

/-- The action of the second algebra on the maps from a module over the first. -/
def homAction (h : ∀ a ∈ E₁, ∀ b ∈ E₂, Commute a b) (S : Submodule E₁ W) :
    E₂ →ₐ[k] Module.End k (S →ₗ[E₁] W) where
  toFun b :=
    { toFun f :=
        { toFun s := b.1 (f s)
          map_add' s t := by rw [map_add, map_add]
          map_smul' a s := by
            rw [map_smul]
            exact (LinearMap.congr_fun (h a.1 a.2 b.1 b.2).eq (f s)).symm }
      map_add' f g := LinearMap.ext fun s => map_add b.1 (f s) (g s)
      map_smul' c f := LinearMap.ext fun s => map_smul b.1 c (f s) }
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- **Modules over commuting algebras.** -/
theorem exists_algHom_of_commute [IsAlgClosed k] [FiniteDimensional k W] [Nontrivial W]
    (h : ∀ a ∈ E₁, ∀ b ∈ E₂, Commute a b) :
    ∃ (S X : Type u) (_ : AddCommGroup S) (_ : Module k S) (_ : AddCommGroup X) (_ : Module k X)
      (_ : FiniteDimensional k S) (_ : FiniteDimensional k X) (_ : Nontrivial S) (_ : Nontrivial X)
      (_ : E₁ →ₐ[k] Module.End k S) (_ : E₂ →ₐ[k] Module.End k X),
      finrank k S * finrank k X ≤ finrank k W := by
  have : IsArtinian E₁ W := isArtinian_of_tower k inferInstance
  obtain ⟨S, hS, -⟩ := (eq_bot_or_exists_atom_le (⊤ : Submodule E₁ W)).resolve_left top_ne_bot
  have := isSimpleModule_iff_isAtom.2 hS
  have : FiniteDimensional k S := .of_injective (S.subtype.restrictScalars k) S.subtype_injective
  have := finiteDimensional_hom k E₁ S W
  have := IsSimpleModule.nontrivial E₁ S
  have : Nontrivial (S →ₗ[E₁] W) := by
    obtain ⟨s, hs⟩ := exists_ne (0 : S)
    exact ⟨S.subtype, 0, fun e => hs (Subtype.ext (LinearMap.congr_fun e s))⟩
  exact ⟨S, S →ₗ[E₁] W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, Algebra.lsmul k k S, homAction h S,
    finrank_mul_finrank_hom_le⟩

end Commuting

section Corners

variable {B C : Type*} [Ring B] [Algebra k B] [Ring C] [Algebra k C]

/-- An element of a finite-dimensional algebra that has an inverse in a larger algebra is
invertible. -/
theorem isUnit_of_isUnit_map [FiniteDimensional k B] {f : B →ₐ[k] C}
    (hf : Function.Injective f) {b : B} (h : IsUnit (f b)) : IsUnit b := by
  have hb : Function.Injective (LinearMap.mulLeft k b) := fun x y e =>
    hf (h.mul_left_cancel (by rw [← map_mul, ← map_mul]; exact congrArg f e))
  obtain ⟨c, hc : b * c = 1⟩ := (LinearMap.injective_iff_surjective.1 hb) 1
  refine ⟨⟨b, c, hc, hf (h.mul_left_cancel ?_)⟩, rfl⟩
  rw [← map_mul, ← map_mul, ← mul_assoc, hc, one_mul, mul_one]

/-- A matrix over a finite-dimensional algebra has invertible corner blocks if it has them over a
larger algebra. -/
theorem hasCorners_of_map [FiniteDimensional k B] {f : B →ₐ[k] C} (hf : Function.Injective f) :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) B}, HasCorners (A.map f) → HasCorners A
  | 0, _, _ => trivial
  | _ + 1, _, h => ⟨isUnit_of_isUnit_map (f := f.mapMatrix) (Matrix.map_injective hf) h.1,
      hasCorners_of_map hf h.2⟩

end Corners

end FurtherTheory.QuiverAzumaya

end
