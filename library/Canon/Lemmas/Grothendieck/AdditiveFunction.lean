import Canon.Lemmas.TensorCat.FiniteModules.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Additive functions on finitely generated modules

A function `c` on the finitely generated modules over a Noetherian ring `R`, with values in an
abelian group, is additive when `c X₂ = c X₁ + c X₃` for every short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of the category of finitely generated modules.

* `FGModuleCat.exists_shortExact_of_exact`: an exact sequence of linear maps between finitely
  generated modules is a short exact sequence of the category.
* `FGModuleCat.additive_of_exact`: the value of an additive function on the middle term of an
  exact sequence.
* `FGModuleCat.additive_of_free`: on a free module of rank `n` over a principal ideal domain
  an additive function takes `n` times its value on `R`.
* `FGModuleCat.additive_eq_finrank_zsmul`: over a principal ideal domain an additive function is
  the rank times its value on `R`.
-/

open CategoryTheory CategoryTheory.Limits Module

universe u

namespace FGModuleCat

open TensorCat

section Noetherian

variable {R : Type u} [Ring R] [IsNoetherianRing R]

/-- An exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of linear maps between finitely generated modules
over a Noetherian ring is a short exact sequence of the category of finitely generated
modules. -/
theorem exists_shortExact_of_exact {X₁ X₂ X₃ : FGModuleCat.{u} R} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃)
    (hf : Function.Injective f.hom.hom) (hg : Function.Surjective g.hom.hom)
    (h : LinearMap.range f.hom.hom = LinearMap.ker g.hom.hom) :
    ∃ w : f ≫ g = 0, (ShortComplex.mk f g w).ShortExact := by
  have w : f ≫ g = 0 := by
    ext x
    have hx : f.hom.hom x ∈ LinearMap.ker g.hom.hom := h ▸ LinearMap.mem_range_self _ x
    exact LinearMap.mem_ker.1 hx
  refine ⟨w, ?_⟩
  have hS : (ShortComplex.mk f g w).Exact := by
    rw [← ShortComplex.exact_map_iff_of_faithful (ShortComplex.mk f g w)
      (forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)),
      ShortComplex.moduleCat_exact_iff_range_eq_ker]
    exact h
  have := FiniteModules.mono_of_injective f hf
  have := FiniteModules.epi_of_surjective g hg
  exact ShortComplex.ShortExact.mk' hS ‹_› ‹_›

variable {A : Type*} [AddCommGroup A] {c : FGModuleCat.{u} R → A}

/-- An additive function takes on the middle term of an exact sequence of linear maps the sum
of its values on the two ends. -/
theorem additive_of_exact
    (hc : ∀ S : ShortComplex (FGModuleCat.{u} R), S.ShortExact → c S.X₂ = c S.X₁ + c S.X₃)
    {X₁ X₂ X₃ : FGModuleCat.{u} R} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃)
    (hf : Function.Injective f.hom.hom) (hg : Function.Surjective g.hom.hom)
    (h : LinearMap.range f.hom.hom = LinearMap.ker g.hom.hom) : c X₂ = c X₁ + c X₃ := by
  obtain ⟨w, hS⟩ := exists_shortExact_of_exact f g hf hg h
  exact hc _ hS

/-- An additive function vanishes on a module with one element. -/
theorem additive_of_subsingleton
    (hc : ∀ S : ShortComplex (FGModuleCat.{u} R), S.ShortExact → c S.X₂ = c S.X₁ + c S.X₃)
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] [Subsingleton M] :
    c (FGModuleCat.of R M) = 0 := by
  have h := additive_of_exact hc (FGModuleCat.ofHom (LinearMap.id : M →ₗ[R] M))
    (FGModuleCat.ofHom (LinearMap.id : M →ₗ[R] M)) Function.injective_id
    Function.surjective_id (by
      ext x
      simp [Subsingleton.elim x 0])
  exact (add_eq_left.1 h.symm)

end Noetherian

section PrincipalIdealDomain

variable {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  {A : Type*} [AddCommGroup A] {c : FGModuleCat.{u} R → A}

/-- Over a principal ideal domain an additive function takes on a free module of rank `n` the
value `n` times its value on the ring. -/
theorem additive_of_free
    (hc : ∀ S : ShortComplex (FGModuleCat.{u} R), S.ShortExact → c S.X₂ = c S.X₁ + c S.X₃)
    (n : ℕ) : ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
      [Module.Free R M], finrank R M = n →
      c (FGModuleCat.of R M) = n • c (FGModuleCat.of R R) := by
  induction n with
  | zero =>
    intro M _ _ _ _ h
    have hM : Subsingleton M := Module.finrank_zero_iff.1 h
    rw [additive_of_subsingleton hc M, zero_smul]
  | succ n ih =>
    intro M _ _ _ _ h
    let b := Module.Free.chooseBasis R M
    have hne : Nonempty (Module.Free.ChooseBasisIndex R M) := by
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      rw [Module.finrank_eq_card_chooseBasisIndex, Fintype.card_eq_zero] at h
      exact Nat.succ_ne_zero n h.symm
    obtain ⟨i⟩ := hne
    let φ : M →ₗ[R] R := b.coord i
    have hφ : Function.Surjective φ := fun r => ⟨r • b i, by simp [φ]⟩
    have hker : finrank R (LinearMap.ker φ) = n := by
      have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker φ)
      have h2 : finrank R (M ⧸ LinearMap.ker φ) = 1 := by
        rw [(φ.quotKerEquivOfSurjective hφ).finrank_eq, Module.finrank_self]
      omega
    have h3 := additive_of_exact hc (FGModuleCat.ofHom (LinearMap.ker φ).subtype)
      (FGModuleCat.ofHom φ) (Submodule.injective_subtype _) hφ (Submodule.range_subtype _)
    rw [h3, ih _ hker, succ_nsmul]

/-- Over a principal ideal domain an additive function on the finitely generated modules is
the rank times the value on the ring: a module with `n` generators is the quotient of a free
module of rank `n` by a free submodule. -/
theorem additive_eq_finrank_zsmul
    (hc : ∀ S : ShortComplex (FGModuleCat.{u} R), S.ShortExact → c S.X₂ = c S.X₁ + c S.X₃)
    (X : FGModuleCat.{u} R) : c X = (finrank R X : ℤ) • c (FGModuleCat.of R R) := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R X
  have h := additive_of_exact hc (X₃ := X) (FGModuleCat.ofHom (LinearMap.ker π).subtype)
    (FGModuleCat.ofHom π) (Submodule.injective_subtype _) hπ (Submodule.range_subtype _)
  rw [additive_of_free hc _ _ (Module.finrank_fin_fun R),
    additive_of_free hc _ (LinearMap.ker π) rfl] at h
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker π)
  rw [(π.quotKerEquivOfSurjective hπ).finrank_eq, Module.finrank_fin_fun] at h1
  have h2 : (finrank R X : ℤ) = (n : ℤ) - (finrank R (LinearMap.ker π) : ℤ) := by omega
  rw [h2, sub_smul, natCast_zsmul, natCast_zsmul, h, add_sub_cancel_left]

end PrincipalIdealDomain

end FGModuleCat
