import Canon.CategoryTheory.Monoidal.FibreFunctor
import Canon.Lemmas.LanglandsSatake.Fibre.Derivation
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Derivations from the classes on windows

Let classes on windows act compatibly with the bottom classes and the pairing, and on a product by
the Leibniz rule. If the natural endomorphism `c` of `F` they induce
kills the element of the unit, as one raising the degree does, then it is a derivation of the
monoidal structure of the pairs.

## Main results

* `LanglandsSatake.app_unit_eq_zero_of_degree`: an endomorphism of non-zero degree kills the unit.
* `LanglandsSatake.isMonoidalDerivation_of_windows`: the derivation.
-/

noncomputable section

universe u w v v' t

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace LanglandsSatake

variable {k : Type u} [CommRing k] {C : Type v'} [Category.{v} C] [MonoidalCategory C]
  {F : C ⥤ ModuleCat.{u} k}

/-- An endomorphism that moves degree zero to a non-zero degree kills the unit. -/
theorem app_unit_eq_zero_of_degree [F.Monoidal] {ι : Type t} [AddMonoid ι] {g : F.Grading ι}
    (hg : g.IsMonoidal) (c : F ⟶ F) {a : ι} (ha : a ≠ 0)
    (hc : ∀ x ∈ g.part (𝟙_ C) 0, (c.app (𝟙_ C)).hom x ∈ g.part (𝟙_ C) a) :
    (c.app (𝟙_ C)).hom ((Functor.LaxMonoidal.ε F).hom (1 : k)) = 0 := by
  obtain ⟨r, hr⟩ := (Functor.Monoidal.εIso F).toLinearEquiv.surjective
    ((c.app (𝟙_ C)).hom ((Functor.LaxMonoidal.ε F).hom (1 : k)))
  have h₀ : (c.app (𝟙_ C)).hom ((Functor.LaxMonoidal.ε F).hom (1 : k)) ∈ g.part (𝟙_ C) 0 := by
    rw [← hr, show r = r • (1 : k) from (mul_one r).symm]
    rw [map_smul]
    exact Submodule.smul_mem _ r hg.ε_mem
  exact Submodule.disjoint_def.1 ((g.independent (𝟙_ C)).pairwiseDisjoint ha) _
    (hc _ hg.ε_mem) h₀

/-- **The derivation.** Classes `cl` on windows and `cl₂` on pairs, with a pairing, products,
bottom classes and the lifts they define, give `μ`.  Endomorphisms `act` and `act₂` that agree with
`cup` on bottom classes, commute with the pairing and act on products by the Leibniz rule make
`cup` a derivation, when it kills the unit. -/
theorem isMonoidalDerivation_of_windows {cl : C → ℕ → ℕ → ModuleCat.{w} k}
    {cl₂ : C → C → ℕ → ℕ → ℕ → ModuleCat.{w} k}
    (box : ∀ A B a b c, cl A b c →ₗ[k] cl B a b →ₗ[k] cl₂ A B a b c)
    (pair : ∀ A B a b c, cl (A ⊗ B) a c →ₗ[k] cl₂ A B a b c)
    (bottom : ∀ A b, F.obj A →ₗ[k] cl A 0 b) (lift : ∀ A b c, F.obj A →ₗ[k] cl A b c)
    (unit : F.obj (𝟙_ C))
    (hspec : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
      pair A (𝟙_ C) 0 b c (bottom (A ⊗ 𝟙_ C) c ((F.map (ρ_ A).inv).hom x)) =
        box A (𝟙_ C) 0 b c (lift A b c x) (bottom (𝟙_ C) b unit))
    (hcancel : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective fun x => box A (𝟙_ C) 0 b c x (bottom (𝟙_ C) b unit))
    (hinj : ∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective (pair A B 0 b c ∘ₗ bottom (A ⊗ B) c))
    (M : F.Monoidal) (hε : M.toLaxMonoidal.ε.hom (1 : k) = unit)
    (hμ : ∀ A B : C, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ (x : F.obj A) (y : F.obj B),
      pair A B 0 b c (bottom (A ⊗ B) c ((M.toLaxMonoidal.μ A B).hom (x ⊗ₜ y))) =
        box A B 0 b c (lift A b c x) (bottom B b y))
    (cup : F ⟶ F) (act : ∀ A a b, cl A a b →ₗ[k] cl A a b)
    (act₂ : ∀ A B a b c, cl₂ A B a b c →ₗ[k] cl₂ A B a b c)
    (hbottom : ∀ A : C, ∃ n, ∀ b, n ≤ b → ∀ x,
      bottom A b ((cup.app A).hom x) = act A 0 b (bottom A b x))
    (hpair : ∀ A B : C, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ z,
      pair A B 0 b c (act (A ⊗ B) 0 c z) = act₂ A B 0 b c (pair A B 0 b c z))
    (hbox : ∀ A B : C, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x y,
      act₂ A B 0 b c (box A B 0 b c x y) =
        box A B 0 b c (act A b c x) y + box A B 0 b c x (act B 0 b y))
    (hunit : (cup.app (𝟙_ C)).hom unit = 0) :
    letI := M
    F.IsMonoidalDerivation cup := by
  let := M
  refine ⟨?_, fun A B x y => ?_⟩
  · rw [hε, hunit]
  -- the lifts of `A` commute with the action, by the unit
  have hlift : ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
      act A b c (lift A b c x) = lift A b c ((cup.app A).hom x) := by
    obtain ⟨n₁, h₁⟩ := hspec A
    obtain ⟨n₂, h₂⟩ := hcancel A
    obtain ⟨n₃, h₃⟩ := hbottom (A ⊗ 𝟙_ C)
    obtain ⟨n₄, h₄⟩ := hbottom (𝟙_ C)
    obtain ⟨n₅, h₅⟩ := hpair A (𝟙_ C)
    obtain ⟨n₆, h₆⟩ := hbox A (𝟙_ C)
    refine ⟨n₁ + n₂ + n₃ + n₄ + n₅ + n₆, fun b c hb hc x => h₂ b c (by omega) (by omega) ?_⟩
    have e := h₁ b c (by omega) (by omega) ((cup.app A).hom x)
    rw [← ModuleCat.comp_apply, ← cup.naturality, ModuleCat.comp_apply, h₃ c (by omega), h₅ b c (by omega) (by omega),
      h₁ b c (by omega) (by omega), h₆ b c (by omega) (by omega), ← h₄ b (by omega), hunit,
      map_zero, map_zero, add_zero] at e
    exact e
  obtain ⟨n₀, h₀⟩ := hlift
  obtain ⟨n₁, h₁⟩ := hμ A B
  obtain ⟨n₂, h₂⟩ := hinj A B
  obtain ⟨n₃, h₃⟩ := hbottom (A ⊗ B)
  obtain ⟨n₄, h₄⟩ := hbottom B
  obtain ⟨n₅, h₅⟩ := hpair A B
  obtain ⟨n₆, h₆⟩ := hbox A B
  let n := n₀ + n₁ + n₂ + n₃ + n₄ + n₅ + n₆
  refine h₂ n (n + n) (by omega) (by omega) ?_
  simp only [map_add, LinearMap.comp_apply]
  rw [h₃ (n + n) (by omega), h₅ n (n + n) (by omega) (by omega)]
  rw [h₁ n (n + n) (by omega) (by omega), h₆ n (n + n) (by omega) (by omega),
    h₀ n (n + n) (by omega) (by omega), ← h₄ n (by omega)]
  exact congrArg₂ (· + ·) (h₁ n (n + n) (by omega) (by omega) _ y).symm
    (h₁ n (n + n) (by omega) (by omega) x _).symm

end LanglandsSatake

end
