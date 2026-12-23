/-
Pairs of linear maps over the morphisms of a monoidal category.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Pairs.Unit
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Systems of pairs

Two field theories may be given by maps that belong to the bordisms of a class with further data
inside, such as graphs, and at the ends, such as triangulations.  For each class of bordisms and
data at the ends there is a set of pairs of a map of the first and a map of the second theory.  The
laws that such sets satisfy make a **system of pairs**: pairs compose, every pair can be cut along
a surface with a given triangulation, a sum of pairs of the cylinder is an identity, and a part of a
bordism can be replaced while the rest is kept.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.PairSystem`: systems of pairs.
* `FurtherTheorems.GeneralisedOrbifolds.PairSystem.hull`: the span of the pairs of a morphism.
* `FurtherTheorems.GeneralisedOrbifolds.PairSystem.IsFaithfulOn`: the second map determines the first.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe w v u u₁

namespace FurtherTheorems.GeneralisedOrbifolds

/-- A **system of pairs** of linear maps over the morphisms of the monoidal category `B`. -/
structure PairSystem (k : Type v) [Field k] (B : Type u) [Category.{w} B] [MonoidalCategory B] where
  /-- The triangulations of an object. -/
  Tri : B → Type u₁
  /-- The objects with data: a triangulation and more. -/
  Ob : B → Type u₁
  /-- The triangulation. -/
  tri : ∀ {M : B}, Ob M → Tri M
  /-- The space of the first theory. -/
  fst : ∀ {M : B}, Ob M → ModuleCat.{v} k
  /-- The space of the second theory. -/
  snd : ∀ {M : B}, Ob M → ModuleCat.{v} k
  /-- The pairs of a morphism. -/
  pairs : ∀ {M N : B}, (M ⟶ N) → ∀ (a : Ob M) (b : Ob N), Set ((fst a ⟶ fst b) × (snd a ⟶ snd b))
  /-- Pairs compose. -/
  comp_mem : ∀ {M N P : B} {f : M ⟶ N} {g : N ⟶ P} {a : Ob M} {b : Ob N} {c : Ob P},
    ∀ p ∈ pairs f a b, ∀ q ∈ pairs g b c, (p.1 ≫ q.1, p.2 ≫ q.2) ∈ pairs (f ≫ g) a c
  /-- Pairs can be cut over every triangulation of the middle object. -/
  exists_cut : ∀ {M N P : B} {f : M ⟶ N} {g : N ⟶ P} {a : Ob M} {c : Ob P} (τ : Tri N),
    ∀ p ∈ pairs (f ≫ g) a c, ∃ b : Ob N, tri b = τ ∧ ∃ p₁ ∈ pairs f a b, ∃ p₂ ∈ pairs g b c,
      p = (p₁.1 ≫ p₂.1, p₁.2 ≫ p₂.2)
  /-- A sum of pairs of the identity that is an identity before all pairs. -/
  collar : ∀ {M : B} (a : Ob M), fst a ⟶ fst a
  collar_mem : ∀ {M : B} (a : Ob M),
    (collar a, 𝟙 (snd a)) ∈ Submodule.span k (pairs (𝟙 M) a a)
  collar_comp : ∀ {M N : B} {f : M ⟶ N} {a : Ob M} {b : Ob N}, ∀ p ∈ pairs f a b,
    collar a ≫ p.1 = p.1
  /-- A part `h` can be replaced: the rest gives linear maps. -/
  exists_replace : ∀ {M N A A' X : B} (w : M ⟶ A ⊗ X) (h : A ⟶ A') (w' : A' ⊗ X ⟶ N) {a : Ob M}
    {b : Ob N} (τ : Tri A) (τ' : Tri A'), ∀ p ∈ pairs (w ≫ h ▷ X ≫ w') a b,
    ∃ (c : Ob A) (c' : Ob A'), tri c = τ ∧ tri c' = τ' ∧
      ∃ (l : (fst c ⟶ fst c') →ₗ[k] (fst a ⟶ fst b)) (l' : (snd c ⟶ snd c') →ₗ[k] (snd a ⟶ snd b)),
        (∃ q ∈ pairs h c c', p = (l q.1, l' q.2)) ∧
        ∀ h' : A ⟶ A', ∀ q ∈ pairs h' c c', (l q.1, l' q.2) ∈ pairs (w ≫ h' ▷ X ≫ w') a b

namespace PairSystem

variable {k : Type v} [Field k] {B : Type u} [Category.{w} B] [MonoidalCategory B]
  (𝒮 : PairSystem.{w, v, u, u₁} k B) {M N P : B}

/-- The span of the pairs of a morphism. -/
def hull (f : M ⟶ N) (a : 𝒮.Ob M) (b : 𝒮.Ob N) :
    Submodule k ((𝒮.fst a ⟶ 𝒮.fst b) × (𝒮.snd a ⟶ 𝒮.snd b)) :=
  Submodule.span k (𝒮.pairs f a b)

/-- In the pairs of the morphism `f` the second map determines the first. -/
def IsFaithfulOn (f : M ⟶ N) (a : 𝒮.Ob M) (b : 𝒮.Ob N) : Prop :=
  ∀ y, (y, 0) ∈ 𝒮.hull f a b → y = 0

variable {𝒮} {f : M ⟶ N} {g : N ⟶ P} {a : 𝒮.Ob M} {b : 𝒮.Ob N} {c : 𝒮.Ob P}

theorem IsFaithfulOn.eq (h : 𝒮.IsFaithfulOn f a b) {y y' : 𝒮.fst a ⟶ 𝒮.fst b}
    {z : 𝒮.snd a ⟶ 𝒮.snd b} (hy : (y, z) ∈ 𝒮.hull f a b) (hy' : (y', z) ∈ 𝒮.hull f a b) : y = y' :=
  sub_eq_zero.1 (h _ (by simpa using Submodule.sub_mem _ hy hy'))

/-- The maps of pairs compose, also in the spans. -/
theorem hull_comp {x : (𝒮.fst a ⟶ 𝒮.fst b) × (𝒮.snd a ⟶ 𝒮.snd b)} (hx : x ∈ 𝒮.hull f a b)
    {y : (𝒮.fst b ⟶ 𝒮.fst c) × (𝒮.snd b ⟶ 𝒮.snd c)} (hy : y ∈ 𝒮.hull g b c) :
    (x.1 ≫ y.1, x.2 ≫ y.2) ∈ 𝒮.hull (f ≫ g) a c :=
  comp_mem_span 𝒮.comp_mem hx hy

theorem collar_comp_hull {y : 𝒮.fst a ⟶ 𝒮.fst b} {z : 𝒮.snd a ⟶ 𝒮.snd b}
    (h : (y, z) ∈ 𝒮.hull f a b) : 𝒮.collar a ≫ y = y := by
  suffices ∀ x ∈ 𝒮.hull f a b, 𝒮.collar a ≫ x.1 = x.1 from this _ h
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact 𝒮.collar_comp x hx
  | zero => simp
  | add x x' _ _ h h' => simp [Preadditive.comp_add, h, h']
  | smul r x _ h => simp [h]

/-- If the second maps determine the first ones for one triangulation of the source, they do so for
all. -/
theorem IsFaithfulOn.of_source (τ : 𝒮.Tri M)
    (h : ∀ a, 𝒮.tri a = τ → 𝒮.IsFaithfulOn f a b) (a : 𝒮.Ob M) : 𝒮.IsFaithfulOn f a b := by
  intro y hy
  suffices ∀ x ∈ 𝒮.hull (𝟙 M) a a, x.1 ≫ y = 0 by
    rw [← collar_comp_hull hy]
    exact this _ (𝒮.collar_mem a)
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a₀, ha₀, p₁, -, p₂, hp₂, rfl⟩ := 𝒮.exists_cut (f := 𝟙 M) (g := 𝟙 M) τ x
      (by rwa [Category.comp_id])
    have h0 : p₂.1 ≫ y = 0 := h a₀ ha₀ _ (by
      simpa using hull_comp (Submodule.subset_span hp₂ : p₂ ∈ 𝒮.hull (𝟙 M) a₀ a) hy)
    rw [Category.assoc, h0, Limits.comp_zero]
  | zero => simp
  | add x x' _ _ h h' => simp [Preadditive.add_comp, h, h']
  | smul r x _ h => simp [h]

/-- Replacing a part by one with more pairs gives more pairs. -/
theorem hull_replace_le {A A' X : B} (τ : 𝒮.Tri A) (τ' : 𝒮.Tri A') {h h' : A ⟶ A'}
    (H : ∀ c c', 𝒮.tri c = τ → 𝒮.tri c' = τ' → 𝒮.hull h c c' ≤ 𝒮.hull h' c c') (w : M ⟶ A ⊗ X)
    (w' : A' ⊗ X ⟶ N) : 𝒮.hull (w ≫ h ▷ X ≫ w') a b ≤ 𝒮.hull (w ≫ h' ▷ X ≫ w') a b := by
  refine Submodule.span_le.2 fun p hp => ?_
  obtain ⟨c, c', hc, hc', l, l', ⟨q, hq, rfl⟩, hl⟩ := 𝒮.exists_replace w h w' τ τ' p hp
  have hq' := H c c' hc hc' (Submodule.subset_span hq)
  have : ∀ x ∈ 𝒮.hull h' c c', (l x.1, l' x.2) ∈ 𝒮.hull (w ≫ h' ▷ X ≫ w') a b := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (hl h' x hx)
    | zero =>
      rw [Prod.fst_zero, Prod.snd_zero, map_zero, map_zero]
      exact Submodule.zero_mem _
    | add x x' _ _ h h' => simpa using Submodule.add_mem _ h h'
    | smul r x _ h => simpa using Submodule.smul_mem _ r h
  exact this q hq'

end PairSystem

end FurtherTheorems.GeneralisedOrbifolds

end
