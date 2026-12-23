/-
Sequences of parameters and sequences of composable morphisms for homotopy coherent diagrams.
-/
import Canon.HomotopyCoherent.Diagram
import Canon.Lemmas.Burnside.ChainLength
import Mathlib.CategoryTheory.Category.Preorder

/-!
# Lemmas on homotopy coherent diagrams

Values of the operations `skip` and `merge` on sequences of parameters, the homotopy coherent
diagram of constant maps on a partially ordered set, and the fact that a diagram is determined
by its maps on the sequences of non-identity morphisms.

## Main definitions

* `HomotopyCoherentDiagram.constant X base`: on a partially ordered set, the diagram whose maps
  between different elements are constant at the base point.

## Main results

* `HomotopyCoherentDiagram.map_eq_of_noIdentity`: two homotopy coherent diagrams that agree on
  the sequences of non-identity morphisms are equal on all sequences (Lawson, Lipshitz, Sarkar,
  *Khovanov homotopy type, Burnside category, and products*, Observation 4.12).
-/

universe v u w

open CategoryTheory

namespace HomotopyCoherentDiagram

/-- Below the removed index, the sequence is unchanged. -/
theorem skip_of_lt {i j : ℕ} (t : ℕ → unitInterval) (h : j < i) : skip i t j = t j :=
  if_pos h

/-- From the removed index on, the sequence is shifted. -/
theorem skip_of_le {i j : ℕ} (t : ℕ → unitInterval) (h : i ≤ j) : skip i t j = t (j + 1) :=
  if_neg (not_lt.2 h)

/-- Below the merged indices, the sequence is unchanged. -/
theorem merge_of_lt {i j : ℕ} (t : ℕ → unitInterval) (h : j < i) : merge i t j = t j :=
  if_pos h

/-- At the merged index, the value is the product of the two merged terms. -/
theorem merge_self (i : ℕ) (t : ℕ → unitInterval) : merge i t i = t i * t (i + 1) := by
  rw [merge, if_neg (lt_irrefl i), if_pos rfl]

/-- Above the merged indices, the sequence is shifted. -/
theorem merge_of_gt {i j : ℕ} (t : ℕ → unitInterval) (h : i < j) : merge i t j = t (j + 1) := by
  rw [merge, if_neg (not_lt.2 h.le), if_neg h.ne']

/-- A sequence of composable morphisms of a preordered set goes from an element to a larger
one. -/
theorem le_of_path {P : Type u} [Preorder P] {x y : P} (p : Quiver.Path x y) : x ≤ y := by
  induction p with
  | nil => exact le_rfl
  | cons _ f ih => exact ih.trans (leOfHom f)

section Constant

variable {P : Type u} (X : P → Type w) (base : ∀ c, X c)

open Classical in
/-- The identity of `X x` if `x = y`, and the constant map to the base point of `X y`
otherwise. -/
noncomputable def constantMap (x y : P) (a : X x) : X y :=
  if h : x = y then h ▸ a else base y

theorem constantMap_self (x : P) (a : X x) : constantMap X base x x a = a :=
  dif_pos rfl

theorem constantMap_of_ne {x y : P} (h : x ≠ y) (a : X x) : constantMap X base x y a = base y :=
  dif_neg h

theorem constantMap_base (x y : P) : constantMap X base x y (base x) = base y := by
  by_cases h : x = y
  · subst h
    exact constantMap_self X base x _
  · exact constantMap_of_ne X base h _

theorem constantMap_comp [PartialOrder P] {x y z : P} (hxy : x ≤ y) (hyz : y ≤ z) (a : X x) :
    constantMap X base x z a = constantMap X base y z (constantMap X base x y a) := by
  by_cases h1 : x = y
  · subst h1
    rw [constantMap_self]
  · by_cases h2 : y = z
    · subst h2
      rw [constantMap_self]
    · have h3 : x ≠ z := fun h => h1 (le_antisymm hxy (h ▸ hyz))
      rw [constantMap_of_ne X base h3, constantMap_of_ne X base h1, constantMap_base]

variable [∀ c, TopologicalSpace (X c)]

theorem continuous_constantMap (x y : P) : Continuous (constantMap X base x y) := by
  by_cases h : x = y
  · subst h
    exact continuous_id.congr fun a => (constantMap_self X base x a).symm
  · exact continuous_const.congr fun a => (constantMap_of_ne X base h a).symm

variable [PartialOrder P]

/-- On a partially ordered set, the homotopy coherent diagram of constant maps: the map of a
sequence of morphisms from `x` to `y` is the identity if `x = y`, and the constant map to the
base point otherwise. -/
noncomputable def constant : HomotopyCoherentDiagram X base where
  map {x y} _ := ⟨fun q => constantMap X base x y q.2,
    (continuous_constantMap X base x y).comp continuous_snd⟩
  map_base {x y} _ _ := constantMap_base X base x y
  map_nil x _ a := constantMap_self X base x a
  map_zero p q _ a _ := constantMap_comp X base (le_of_path p) (le_of_path q) a
  map_one _ _ _ _ _ _ _ := rfl
  map_id_first _ _ _ := rfl
  map_id_middle _ _ _ _ _ _ := rfl
  map_id_last _ _ _ := rfl

/-- The maps of the diagram of constant maps between different elements are constant. -/
theorem constant_map_of_ne {x y : P} (h : x ≠ y) (p : Quiver.Path x y)
    (t : Fin (p.length - 1) → unitInterval) (a : X x) :
    (constant X base).map p (t, a) = base y :=
  constantMap_of_ne X base h a

end Constant

section NoIdentity

variable {C : Type u} [Category.{v} C]

/-- A sequence of composable morphisms that contains an identity is a sequence, followed by
an identity, followed by a sequence. -/
theorem exists_eq_comp_id_comp {x z : C} (p : Quiver.Path x z) (hp : ¬ Burnside.NoIdentity p) :
    ∃ (y : C) (p₁ : Quiver.Path x y) (q₁ : Quiver.Path y z),
      p = p₁.comp ((𝟙 y : y ⟶ y).toPath.comp q₁) := by
  induction p with
  | nil => exact absurd (Burnside.noIdentity_nil _) hp
  | cons p f ih =>
    rw [Burnside.noIdentity_cons] at hp
    by_cases hp' : Burnside.NoIdentity p
    · have hf : ∃ h, f = eqToHom h := by
        by_contra hcon
        exact hp ⟨hp', fun h hh => hcon ⟨h, hh⟩⟩
      obtain ⟨h, rfl⟩ := hf
      subst h
      exact ⟨_, p, Quiver.Path.nil, rfl⟩
    · obtain ⟨y, p₁, q₁, rfl⟩ := ih hp'
      exact ⟨y, p₁, q₁.cons f, rfl⟩

/-- Every family of parameters is the beginning of a sequence of parameters. -/
theorem exists_eq_restrict {n : ℕ} (t : Fin n → unitInterval) :
    ∃ t' : ℕ → unitInterval, t = fun j : Fin n => t' j :=
  ⟨fun i => if h : i < n then t ⟨i, h⟩ else 0, funext fun j => by simp⟩

variable {X : C → Type w} [∀ c, TopologicalSpace (X c)] {base : ∀ c, X c}

/-- A homotopy coherent diagram is determined by its maps on the sequences of non-identity
morphisms: the laws for identities give the other maps. -/
theorem map_eq_of_noIdentity (G G' : HomotopyCoherentDiagram X base)
    (h : ∀ {x y : C} (p : Quiver.Path x y), Burnside.NoIdentity p → G.map p = G'.map p)
    {x y : C} (p : Quiver.Path x y) : G.map p = G'.map p := by
  suffices key : ∀ (n : ℕ) {x y : C} (p : Quiver.Path x y), p.length = n → G.map p = G'.map p from
    key _ p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y p hn
    by_cases hp : Burnside.NoIdentity p
    · exact h p hp
    · obtain ⟨w, p₁, q₁, rfl⟩ := exists_eq_comp_id_comp p hp
      have hlen : (p₁.comp ((𝟙 w : w ⟶ w).toPath.comp q₁)).length =
          p₁.length + (1 + q₁.length) := by
        rw [Quiver.Path.length_comp, Quiver.Path.length_comp]
        rfl
      ext ⟨t, a⟩
      obtain ⟨t', rfl⟩ := exists_eq_restrict t
      by_cases h1 : p₁.length = 0
      · obtain rfl := Quiver.Path.eq_of_length_zero p₁ h1
        obtain rfl := Quiver.Path.eq_nil_of_length_zero p₁ h1
        rw [Quiver.Path.nil_comp, G.map_id_first, G'.map_id_first,
          ih q₁.length (by omega) q₁ rfl]
      · by_cases h2 : q₁.length = 0
        · obtain rfl := Quiver.Path.eq_of_length_zero q₁ h2
          obtain rfl := Quiver.Path.eq_nil_of_length_zero q₁ h2
          have h3 := ih p₁.length (by omega) p₁ rfl
          exact (G.map_id_last p₁ t' a).trans
            ((congrArg (fun φ : C(_, _) => φ (_, a)) h3).trans (G'.map_id_last p₁ t' a).symm)
        · rw [G.map_id_middle p₁ q₁ t' a h1 h2, G'.map_id_middle p₁ q₁ t' a h1 h2,
            ih (p₁.comp q₁).length (by rw [Quiver.Path.length_comp]; omega) (p₁.comp q₁) rfl]

end NoIdentity

end HomotopyCoherentDiagram
