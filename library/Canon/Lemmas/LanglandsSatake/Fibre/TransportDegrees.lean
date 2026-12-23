/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.CategoryTheory.Monoidal.FibreFunctor
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.LinearAlgebra.DFinsupp

/-!
# Degrees of the products from pairs of windows

A class lies in a piece as soon as an injective map to independent pieces says so.  For classes
on windows with pieces and independent ones on pairs, which the bottom classes and the pairing
keep, products add and products with the element of the unit reflect, the products `μ` with the
formula of `PairClasses.exists_monoidal` therefore add degrees.

## Main results

* `LanglandsSatake.mem_part_of_map_mem`: the piece of a class read after an injective map.
* `LanglandsSatake.lift_mem_part`: lifts keep degrees.
* `LanglandsSatake.isMonoidal_of_parts`: the products add degrees.
-/

noncomputable section

universe u w v v' t

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace LanglandsSatake

section Linear

variable {K U P : Type*} [CommRing K] [AddCommGroup U] [Module K U] [AddCommGroup P] [Module K P]
  {ι : Type*} {S : ι → Submodule K U}

/-- **The piece of a class can be read after an injective map** to independent pieces. -/
theorem mem_part_of_map_mem {T : ι → Submodule K P} {j : U →ₗ[K] P} (hj : Function.Injective j)
    (hS : ⨆ i, S i = ⊤) (hT : iSupIndep T) (hmap : ∀ i, ∀ u ∈ S i, j u ∈ T i) {i : ι} {u : U}
    (hu : j u ∈ T i) : u ∈ S i := by
  obtain ⟨v, hv, w, hw, rfl⟩ : ∃ v ∈ S i, ∃ w ∈ ⨆ (l) (_ : l ≠ i), S l, v + w = u :=
    Submodule.mem_sup.1 (iSup_split_single S i ▸ hS ▸ Submodule.mem_top)
  suffices w = 0 by simpa [this] using hv
  refine (map_eq_zero_iff j hj).1 (Submodule.disjoint_def.1 (hT i) _ ?_ ?_)
  · simpa using sub_mem hu (hmap i v hv)
  · have h := Submodule.mem_map_of_mem (f := j) hw
    simp only [Submodule.map_iSup] at h
    exact iSup₂_mono (fun l _ => Submodule.map_le_iff_le_comap.2 (hmap l)) h

end Linear

section Pairs

variable {k : Type u} [CommRing k] {C : Type v'} [Category.{v} C] [MonoidalCategory C]
  {F : C ⥤ ModuleCat.{u} k} {ι : Type t} [AddMonoid ι] (g : F.Grading ι)
  {cl : C → ℕ → ℕ → Type w} [∀ A a b, AddCommGroup (cl A a b)] [∀ A a b, Module k (cl A a b)]
  {cl₂ : C → C → ℕ → ℕ → ℕ → Type w} [∀ A B a b c, AddCommGroup (cl₂ A B a b c)]
  [∀ A B a b c, Module k (cl₂ A B a b c)]
  (box : ∀ A B b c, cl A b c → cl B 0 b → cl₂ A B 0 b c)
  (pair : ∀ A B b c, cl (A ⊗ B) 0 c →ₗ[k] cl₂ A B 0 b c)
  (bottom : ∀ A b, F.obj A →ₗ[k] cl A 0 b) (lift : ∀ A b c, F.obj A → cl A b c)
  (unit : F.obj (𝟙_ C)) (hspec : ∀ A : C, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
    pair A (𝟙_ C) b c (bottom (A ⊗ 𝟙_ C) c ((F.map (ρ_ A).inv).hom x)) =
      box A (𝟙_ C) b c (lift A b c x) (bottom (𝟙_ C) b unit))
  (hinj : ∀ A B : C, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
    Function.Injective (pair A B b c ∘ₗ bottom (A ⊗ B) c))
  (P : ∀ A a b, ι → Submodule k (cl A a b))
  (P₂ : ∀ A B a b c, ι → Submodule k (cl₂ A B a b c))
  (hind : ∀ A B a b c, iSupIndep (P₂ A B a b c))
  (hbottom : ∀ A : C, ∃ n, ∀ b, n ≤ b → ∀ i, ∀ x ∈ g.part A i, bottom A b x ∈ P A 0 b i)
  (hpair : ∀ A B : C, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
    ∀ i, ∀ z ∈ P (A ⊗ B) 0 c i, pair A B b c z ∈ P₂ A B 0 b c i)
  (hbox : ∀ A B : C, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ i j, ∀ x ∈ P A b c i, ∀ y ∈ P B 0 b j,
    box A B b c x y ∈ P₂ A B 0 b c (i + j))
  (hcancel : ∀ A : C, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ i x,
    box A (𝟙_ C) b c x (bottom (𝟙_ C) b unit) ∈ P₂ A (𝟙_ C) 0 b c i → x ∈ P A b c i)
  (hunit : unit ∈ g.part (𝟙_ C) 0)

include hspec hbottom hpair hcancel

omit [AddMonoid ι] in
/-- **Lifts keep degrees**, the product with the element of the unit reflecting them. -/
theorem lift_mem_part (A : C) :
    ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ i, ∀ x ∈ g.part A i, lift A b c x ∈ P A b c i := by
  obtain ⟨n₁, h₁⟩ := hspec A
  obtain ⟨n₂, h₂⟩ := hcancel A
  obtain ⟨n₃, h₃⟩ := hbottom (A ⊗ 𝟙_ C)
  obtain ⟨n₄, h₄⟩ := hpair A (𝟙_ C)
  refine ⟨n₁ + n₂ + n₃ + n₄, fun b c hb hc i x hx => h₂ b c (by omega) (by omega) i _ ?_⟩
  rw [← h₁ b c (by omega) (by omega)]
  exact h₄ b c (by omega) (by omega) i _ (h₃ c (by omega) i _ (g.map_mem _ hx))

include hinj hind hbox hunit

/-- **The products add degrees.** -/
theorem isMonoidal_of_parts (M : F.Monoidal) (hε : M.toLaxMonoidal.ε.hom (1 : k) = unit)
    (hμ : ∀ A B : C, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ (x : F.obj A) (y : F.obj B),
      pair A B b c (bottom (A ⊗ B) c ((M.toLaxMonoidal.μ A B).hom (x ⊗ₜ y))) =
        box A B b c (lift A b c x) (bottom B b y)) :
    letI := M
    g.IsMonoidal := by
  let := M
  refine ⟨hε ▸ hunit, fun {A B i j x y} hx hy => ?_⟩
  obtain ⟨n₀, h₀⟩ :=
    lift_mem_part g box pair bottom lift unit hspec P P₂ hbottom hpair hcancel A
  obtain ⟨n₁, h₁⟩ := hμ A B
  obtain ⟨n₂, h₂⟩ := hinj A B
  obtain ⟨n₃, h₃⟩ := hbottom (A ⊗ B)
  obtain ⟨n₄, h₄⟩ := hbottom B
  obtain ⟨n₅, h₅⟩ := hpair A B
  obtain ⟨n₆, h₆⟩ := hbox A B
  let n := n₀ + n₁ + n₂ + n₃ + n₄ + n₅ + n₆
  refine mem_part_of_map_mem (j := pair A B n (n + n) ∘ₗ bottom (A ⊗ B) (n + n))
    (h₂ n (n + n) (by omega) (by omega)) (g.iSup_eq_top _) (hind A B 0 n (n + n))
    (fun l u hu => h₅ n (n + n) (by omega) (by omega) l _ (h₃ (n + n) (by omega) l u hu)) ?_
  rw [LinearMap.comp_apply, h₁ n (n + n) (by omega) (by omega)]
  exact h₆ n (n + n) (by omega) (by omega) i j _ (h₀ n (n + n) (by omega) (by omega) i x hx) _
    (h₄ n (by omega) j y hy)

end Pairs

end LanglandsSatake

end
