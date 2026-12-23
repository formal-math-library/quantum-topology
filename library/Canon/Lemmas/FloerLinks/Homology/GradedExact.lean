/-
Exact sequences of graded modules and exact functors between them.
-/
import Canon.Lemmas.GradedModule.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Exactness of graded modules on elements

A sequence of graded modules is short exact when it is so on the underlying modules, and a functor
between categories of graded modules that keeps this is exact.

## Main results

* `FloerLinks.shortExact_gradedModule_iff`
* `FloerLinks.preservesFinite_gradedModule`
-/

universe u v w w'

open CategoryTheory Limits

namespace FloerLinks

open GradedModuleCatB

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- A short complex of graded modules is short exact when the underlying modules form a short
exact sequence. -/
theorem shortExact_gradedModule_iff (S : ShortComplex (GradedModuleCatB 𝒜)) :
    S.ShortExact ↔ Function.Injective S.f.1 ∧ (∀ y, S.g.1 y = 0 → ∃ x, S.f.1 x = y) ∧
      Function.Surjective S.g.1 := by
  constructor
  · intro hS
    have := hS.mono_f
    have := hS.epi_g
    refine ⟨injective_of_mono S.f, fun y hy => ?_, surjective_of_epi_hom S.g⟩
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' hS.exact.fIsKernel (kernelι S.g) (kernelι_comp S.g)
    exact ⟨l.1 ⟨y, hy⟩, congrArg (fun t : kernelObj S.g ⟶ S.X₂ => t.1 ⟨y, hy⟩) hl⟩
  · rintro ⟨hf, hex, hg⟩
    have : Mono S.f := ⟨fun g h hgh => hom_ext_apply fun z => hf
      (congrArg (fun t : _ ⟶ S.X₂ => t.1 z) hgh)⟩
    have : Epi S.g := ⟨fun g h hgh => hom_ext_apply fun y => by
      obtain ⟨x, rfl⟩ := hg y
      exact congrArg (fun t : S.X₂ ⟶ _ => t.1 x) hgh⟩
    have hlift : ∀ {W : GradedModuleCatB 𝒜} (x : W ⟶ S.X₂) (hx : x ≫ S.g = 0),
        ∃ l : W ⟶ S.X₁, l ≫ S.f = x := fun x hx => exists_lift_of_mono S.f x fun z =>
      hex _ (congrArg (fun t : _ ⟶ S.X₃ => t.1 z) hx)
    exact { exact := S.exact_of_f_is_kernel (KernelFork.IsLimit.ofι' S.f S.zero
      fun {W} x hx => ⟨(hlift x hx).choose, (hlift x hx).choose_spec⟩) }

variable {B : Type u} [Ring B] {τ : Type w'} [SetLike τ B] [AddSubgroupClass τ B]
  {ℬ : ℤ → τ} [GradedRing ℬ]

/-- A functor that takes short exact sequences to sequences that are short exact on elements is
exact. -/
theorem preservesFinite_gradedModule (F : GradedModuleCatB 𝒜 ⥤ GradedModuleCatB ℬ) [F.Additive]
    (hF : ∀ {X Y Z : GradedModuleCatB 𝒜} (f : X ⟶ Y) (g : Y ⟶ Z), Function.Injective f.1 →
      (∀ y, g.1 y = 0 ↔ ∃ x, f.1 x = y) → Function.Surjective g.1 →
      Function.Injective (F.map f).1 ∧ (∀ y, (F.map g).1 y = 0 → ∃ x, (F.map f).1 x = y) ∧
        Function.Surjective (F.map g).1) :
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F :=
  ((Functor.exact_tfae F).out 0 3).1 fun S hS => by
    obtain ⟨hf, hex, hg⟩ := (shortExact_gradedModule_iff S).1 hS
    exact (shortExact_gradedModule_iff (S.map F)).2 (hF S.f S.g hf
      (fun y => ⟨hex y, fun ⟨x, hx⟩ => hx ▸
        congrArg (fun t : S.X₁ ⟶ S.X₃ => t.1 x) S.zero⟩) hg)

end FloerLinks
