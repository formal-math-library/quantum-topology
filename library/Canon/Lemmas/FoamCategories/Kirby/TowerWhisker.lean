/-
Maps between pieces of a tower of complexes, extended to the tower.
-/
import Canon.FoamCategories.Kirby.TangleComplex
import Canon.Lemmas.FoamCategories.Kirby.StackAssociator

/-!
# Extending a map of a block of stages to a tower

A chain map between the complexes of two blocks of stages with the same numbers of strands below
and above extends, by identities on the stages below it, one stage at a time; the brackets are
moved with the associator of stacking.

## Main definitions

* `FoamCat.stackHom`: chain maps in both factors of a stack.
* `FoamCat.whiskerBelow`: the extension of a map of the upper part of a tower.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k]

/-- The number of strands above two towers, one on top of the other. -/
theorem towerAfter_append : ∀ (n : ℕ) (S T : List TowerStage),
    towerAfter n (S ++ T) = towerAfter (towerAfter n S) T
  | _, [], _ => rfl
  | _, [_], [] => rfl
  | _, [_], _ :: _ => rfl
  | n, s :: t :: S, T => towerAfter_append (wordAfter n s.word) (t :: S) T

/-- A complex with its number of points on top renamed along an equality. -/
def castTop {a b b' : ℕ} (h : b = b') (X : TangleKom k (a + b)) : TangleKom k (a + b') := h ▸ X

/-- A complex renamed along a reflexive equality is the complex. -/
theorem castTop_rfl {a b : ℕ} (X : TangleKom k (a + b)) : castTop rfl X = X := rfl

/-- Chain maps in both factors give a chain map of the stacked complexes. Between two summands its
entry is the entry of the upper map on top of that of the lower one: `FoamCat.stackHom_summand`.
Stacking respects identities, composites and homotopies: `FoamCat.stackHom_id`,
`FoamCat.stackHom_comp`, `FoamCat.nonempty_homotopy_stackHom`.

See more: bar-natan-tangles-cobordisms p.24
See more: bar-natan-tangles-cobordisms p.51
See more: bar-natan-tangles-cobordisms p.26
See more: bar-natan-tangles-cobordisms p.23
Convention: p.24's `D(Ψ, Φ)` for two boxes one above the other, the upper one first, in `Kob` over p.51's dotted `Cob³•/l`, in which the source repeats its theorems, graded as on p.26: formal shifts, maps of degree 0. -/
def stackHom {a b c : ℕ} {X X' : TangleKom k (b + c)} {Y Y' : TangleKom k (a + b)}
    (f : X.1 ⟶ X'.1) (g : Y.1 ⟶ Y'.1) : (X.stack Y).1 ⟶ (X'.stack Y').1 :=
  boundedAboveMap isSlotAdditive_stackOp (Or.inl rfl) (boundedAbove_stackFamily X.2 Y.2)
    (boundedAbove_stackFamily X'.2 Y'.2) fun
      | ⟨0, _⟩ => f
      | ⟨1, _⟩ => g

/-- The strands above a tower with one more stage at the bottom. -/
theorem towerAfter_cons (n : ℕ) (s : TowerStage) {S : List TowerStage} (hS : S ≠ []) :
    towerAfter n (s :: S) = towerAfter (wordAfter n s.word) S := by
  cases S with
  | nil => exact absurd rfl hS
  | cons t S => rfl

/-- The complex of a tower with one more stage at the bottom is the stack on that stage. -/
def towerConsIso (n : ℕ) (s : TowerStage) : ∀ {S : List TowerStage} (hS : S ≠ []),
    (towerComplex k n (s :: S)).1 ≅ (castTop (towerAfter_cons n s hS).symm
      ((towerComplex k (wordAfter n s.word) S).stack (s.toKom k n))).1
  | [], h => absurd rfl h
  | _ :: _, _ => Iso.refl _

/-- A map between two complexes renamed along equalities, carried to isomorphic complexes. -/
def transportHom {a b₁ b₂ c₁ c₂ : ℕ} (e : b₁ = c₁) (e' : b₂ = c₂) (q : b₂ = b₁) (p : c₂ = c₁)
    {A : TangleKom k (a + c₁)} {A' : TangleKom k (a + c₂)} {X : TangleKom k (a + b₁)}
    {X' : TangleKom k (a + b₂)} (α : A.1 ≅ (castTop e X).1) (α' : A'.1 ≅ (castTop e' X').1)
    (f : X.1 ⟶ (castTop q X').1) : A.1 ⟶ (castTop p A').1 := by
  subst e e' q
  exact α.hom ≫ f ≫ α'.inv

/-- A map of the lower factor, carried to the stack with a family of upper factors. -/
def stackBelowHom {a b b' : ℕ} {c : ℕ → ℕ} (P : ∀ b, TangleKom k (b + c b)) (h : b' = b)
    {X : TangleKom k (a + b)} {X' : TangleKom k (a + b')} (g : X.1 ⟶ (castTop h X').1) :
    ((P b).stack X).1 ⟶ (castTop (congrArg c h) ((P b').stack X')).1 := by
  subst h
  exact stackHom (𝟙 _) g

/-- A map of the upper factor, carried to the stack. -/
def stackAboveHom {a b c c' : ℕ} (Y : TangleKom k (a + b)) (h : c' = c)
    {X : TangleKom k (b + c)} {X' : TangleKom k (b + c')} (g : X.1 ⟶ (castTop h X').1) :
    (X.stack Y).1 ⟶ (castTop h (X'.stack Y)).1 := by
  subst h
  exact stackHom g (𝟙 _)

/-- A map of the upper part of a tower, extended by identities on the stages below it, one stage
at a time. Up to homotopy it is the map whiskered with the complex of the stages below:
`FoamCat.blockClass_whiskerBelow`.

See more: bar-natan-tangles-cobordisms p.24
See more: bar-natan-tangles-cobordisms p.23
Convention: p.24's `D(I, …, Ψ, …, I)` for stages one above another, `Ψ` on the stages above the first `pre.length`. -/
def whiskerBelow : ∀ {n : ℕ} (pre : List TowerStage) {M M' : List TowerStage}, M ≠ [] → M' ≠ [] →
    ∀ (h : towerAfter (towerAfter n pre) M' = towerAfter (towerAfter n pre) M)
      (p : towerAfter n (pre ++ M') = towerAfter n (pre ++ M)),
      ((towerComplex k (towerAfter n pre) M).1 ⟶
        (castTop h (towerComplex k (towerAfter n pre) M')).1) →
      ((towerComplex k n (pre ++ M)).1 ⟶ (castTop p (towerComplex k n (pre ++ M'))).1)
  | _, [], _, _, _, _, _, _, g => g
  | n, [s], _, _, hM, hM', h, p, g =>
    transportHom _ _ h p (towerConsIso n s hM) (towerConsIso n s hM') (stackAboveHom _ h g)
  | n, s :: t :: pre, _, _, hM, hM', h, p, g =>
    transportHom _ _ (by simp only [towerAfter_append]; exact h) p
      (towerConsIso n s (S := t :: pre ++ _) (List.cons_ne_nil _ _))
      (towerConsIso n s (S := t :: pre ++ _) (List.cons_ne_nil _ _))
      (stackAboveHom _ _ (whiskerBelow (t :: pre) hM hM' h
        (by simp only [towerAfter_append]; exact h) g))

end FoamCat

end
