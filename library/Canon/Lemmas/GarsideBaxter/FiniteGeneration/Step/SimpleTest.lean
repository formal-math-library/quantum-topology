/-
A finite-dimensional module that tests the vanishing of extensions.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Step.InjectiveModule
import Mathlib.RingTheory.Artinian.Module

/-!
# Testing the vanishing of extensions on one module

Over a finite-dimensional algebra `A` every simple module is a direct summand of `A/J`, `J` the
Jacobson radical, so classes of a given degree vanish on all finite-dimensional modules when they
vanish on `A/J`.

## Main results

* `GarsideBaxter.FiniteGeneration.exists_test_module`.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits
open scoped ModuleCat

namespace GarsideBaxter.FiniteGeneration

variable {k A : Type u} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

variable (k A) in
/-- **One finite-dimensional module tests all.** -/
theorem exists_test_module : ∃ X₀ : ModuleCat.{u} A, FiniteDimensional k X₀ ∧
    ∀ (M : ModuleCat.{u} A) (n : ℕ), (∀ x : Ext.{u} X₀ M n, x = 0) →
      ∀ X : ModuleCat.{u} A, FiniteDimensional k X → ∀ x : Ext.{u} X M n, x = 0 := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  let J := Module.jacobson A A
  have hss : IsSemisimpleModule A (A ⧸ J) :=
    (IsArtinian.isSemisimpleModule_iff_jacobson A (A ⧸ J)).2 (Module.jacobson_quotient_jacobson A A)
  have : Module.Finite A (ModuleCat.of A (A ⧸ J)) := inferInstanceAs (Module.Finite A (A ⧸ J))
  refine ⟨ModuleCat.of A (A ⧸ J), finiteDimensional_of_finite k _, fun M n h₀ => ?_⟩
  have hsimple : ∀ (S : ModuleCat.{u} A), IsSimpleModule A S → ∀ x : Ext.{u} S M n, x = 0 := by
    intro S hS x
    have := IsSimpleModule.nontrivial A S
    obtain ⟨s, hs⟩ := exists_ne (0 : S)
    let p := LinearMap.toSpanSingleton A S s
    have hp : Function.Surjective p := IsSimpleModule.toSpanSingleton_surjective A hs
    let π : A ⧸ J →ₗ[A] S := J.liftQ p (IsSemisimpleModule.jacobson_le_ker A A A S p)
    have hπ : Function.Surjective π := fun y => by
      obtain ⟨a, rfl⟩ := hp y
      exact ⟨Submodule.Quotient.mk a, rfl⟩
    obtain ⟨σ, hσ⟩ := IsSemisimpleModule.lifting_property π hπ LinearMap.id
    have hid : ModuleCat.ofHom (Y := ModuleCat.of A (A ⧸ J)) σ ≫ ModuleCat.ofHom π = 𝟙 S :=
      ModuleCat.hom_ext hσ
    rw [← Ext.mk₀_id_comp x, ← hid, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
      h₀ ((Ext.mk₀ (ModuleCat.ofHom π)).comp x (zero_add n)), Ext.comp_zero]
  suffices ∀ (d : ℕ) (X : ModuleCat.{u} A), FiniteDimensional k X → Module.finrank k X ≤ d →
      ∀ x : Ext.{u} X M n, x = 0 from fun X hX => this _ X hX le_rfl
  intro d
  induction d with
  | zero =>
    intro X hX hd x
    have : Subsingleton X := Module.finrank_zero_iff.1 (Nat.le_zero.1 hd)
    rw [← Ext.mk₀_id_comp x, show 𝟙 X = 0 from
      ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _), Ext.mk₀_zero, Ext.zero_comp]
  | succ d ih =>
    intro X hX hd x
    rcases subsingleton_or_nontrivial X with hsub | hnon
    · rw [← Ext.mk₀_id_comp x, show 𝟙 X = 0 from
        ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _), Ext.mk₀_zero,
        Ext.zero_comp]
    have : Module.Finite A X := Module.Finite.of_restrictScalars_finite k A X
    obtain ⟨m, hm, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule A X)).resolve_left bot_ne_top
    let S : ShortComplex (ModuleCat.{u} A) := ShortComplex.mk
      (ModuleCat.ofHom (X := m) (Y := X) m.subtype) (ModuleCat.ofHom (X := X) m.mkQ)
      (ModuleCat.hom_ext (LinearMap.ext fun y => (Submodule.Quotient.mk_eq_zero m).2 y.2))
    have hS : S.ShortExact := ShortComplex.ShortExact.mk'
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).2
        (LinearMap.exact_subtype_mkQ m))
      ((ModuleCat.mono_iff_injective _).2 m.subtype_injective)
      ((ModuleCat.epi_iff_surjective _).2 m.mkQ_surjective)
    have hfin : FiniteDimensional k S.X₁ :=
      Module.Finite.of_injective (S.f.hom.restrictScalars k) m.subtype_injective
    have hlt : Module.finrank k S.X₁ < Module.finrank k X := by
      let f := S.f.hom.restrictScalars k
      have hinj : Function.Injective f := m.subtype_injective
      rw [← LinearMap.finrank_range_of_inj hinj]
      refine Submodule.finrank_lt fun htop => hm.1 (eq_top_iff.2 fun y _ => ?_)
      obtain ⟨z, rfl⟩ := LinearMap.range_eq_top.1 htop y
      exact z.2
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₂ hS M x
      (ih S.X₁ hfin (by lia) _)
    rw [← hy, hsimple _ (isSimpleModule_iff_isCoatom.2 hm) y, Ext.comp_zero]

end GarsideBaxter.FiniteGeneration
