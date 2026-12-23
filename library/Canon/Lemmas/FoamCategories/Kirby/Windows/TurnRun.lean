/-
The maps of a turn that runs around its component.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.PointDots
import Canon.Lemmas.FoamCategories.Kirby.Windows.TurnTower
import Canon.Lemmas.FoamCategories.Kirby.Windows.UnitMultiple

/-!
# Runs of turns

A turn runs around its component through a sequence of pairs of turns: born in the first segment,
carried from each segment to the next, and it may die in the first again.  The data are a birth,
a death and a slide for every shift; the laws are that these are local moves, that slides are
isomorphisms and that all of them commute exactly with the dots at points outside their windows.
A birth and the slides make the first half of a cup, the slides back and a death the last half of
a cap.

## Main definitions

* `FoamCat.IsOutside`: points outside the window of a layer.
* `FoamCat.TangleMarking.TurnRun`, `FoamCat.TangleMarking.TurnRun.IsRun`: runs and their laws.
* `FoamCat.TangleMarking.TurnRun.carry`, `FoamCat.TangleMarking.TurnRun.cupPart`,
  `FoamCat.TangleMarking.TurnRun.capPart`: the composites.

## Main results

* `FoamCat.seqComp_comm`: a composite along a sequence commutes with maps across it.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

/-- **Across a sequence.** -/
theorem seqComp_comm {C : Type*} [Category C] {X Y : ℕ → C} {f : ∀ n, X n ⟶ X (n + 1)}
    {g : ∀ n, Y n ⟶ Y (n + 1)} (D : ∀ n, X n ⟶ Y n) :
    ∀ N, (∀ n < N, D n ≫ g n = f n ≫ D (n + 1)) → D 0 ≫ seqComp g N = seqComp f N ≫ D N
  | 0, _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | N + 1, h => by
    simp only [seqComp]
    rw [← Category.assoc, seqComp_comm D N fun n hn => h n (hn.trans N.lt_succ_self),
      Category.assoc, h N N.lt_succ_self, Category.assoc]

/-- A composite of isomorphisms along a sequence is one. -/
theorem isIso_seqComp {C : Type*} [Category C] {X : ℕ → C} {f : ∀ n, X n ⟶ X (n + 1)} :
    ∀ N, (∀ n < N, IsIso (f n)) → IsIso (seqComp f N)
  | 0, _ => inferInstanceAs (IsIso (𝟙 (X 0)))
  | N + 1, h => by
    have := h N N.lt_succ_self
    have := isIso_seqComp N fun n hn => h n (hn.trans N.lt_succ_self)
    exact inferInstanceAs (IsIso (seqComp f N ≫ f N))

/-- The point `P` of the stage at the place `pos` is outside the window of the layer above the
level `j`, or on its boundary. -/
def IsOutside (j pos : ℕ) (P : ℕ ⊕ ℕ) : Prop :=
  pos ≠ 2 * j + 1 ∧ (pos = 2 * j → P.isLeft) ∧ (pos = 2 * j + 2 → P.isRight)

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) (k : Type)
  [Field k]

/-- The segment number `n` on the way around the component `i` lies above this level. -/
def stepLevel (i : Fin r) (n : ℕ) : ℕ := ((M.path i).getD n (0, 0)).1

/-- A turn on its way, its cap at `a` and its cup at `b`. -/
def runTurn (i : Fin r) (a b n : ℕ) : Turn r := ⟨i, a, b, min n (M.path i).length⟩

/-- The pairs through which the left turn runs beside `β`. -/
def leftPairs (i : Fin r) (a b : ℕ) (β : Turn r) (n : ℕ) : Turn r × Turn r :=
  (M.runTurn i a b n, β)

/-- The pairs through which the right turn runs beside `α`. -/
def rightPairs (i : Fin r) (a b : ℕ) (α : Turn r) (n : ℕ) : Turn r × Turn r :=
  (α, M.runTurn i a b n)

omit [Field k] in
theorem isTurnOn_runTurn {m : Fin r → ℕ} {i : Fin r} {a b : ℕ} (ha : a ≤ m i) (hb : b ≤ m i)
    (n : ℕ) : M.IsTurnOn m (M.runTurn i a b n) :=
  ⟨ha, hb, min_le_right _ _⟩

omit [Field k] in
theorem isTurnOn_leftPairs {m : Fin r → ℕ} {i : Fin r} {a b : ℕ} {β : Turn r} (ha : a ≤ m i)
    (hb : b ≤ m i) (hβ : M.IsTurnOn m β) (n : ℕ) :
    M.IsTurnOn m (M.leftPairs i a b β n).1 ∧ M.IsTurnOn m (M.leftPairs i a b β n).2 :=
  ⟨M.isTurnOn_runTurn ha hb n, hβ⟩

omit [Field k] in
theorem isTurnOn_rightPairs {m : Fin r → ℕ} {i : Fin r} {a b : ℕ} {α : Turn r} (ha : a ≤ m i)
    (hb : b ≤ m i) (hα : M.IsTurnOn m α) (n : ℕ) :
    M.IsTurnOn m (M.rightPairs i a b α n).1 ∧ M.IsTurnOn m (M.rightPairs i a b α n).2 :=
  ⟨hα, M.isTurnOn_runTurn ha hb n⟩

/-- **A run** of a turn of the component `i` through the pairs `pr`: maps at every shift. -/
structure TurnRun (m : Fin r → ℕ) (i : Fin r) (pr : ℕ → Turn r × Turn r)
    (hp : ∀ n, M.IsTurnOn m (pr n).1 ∧ M.IsTurnOn m (pr n).2) where
  /-- The birth in the first segment. -/
  birth : ∀ τ, M.turnObj k (hp 0).1 (hp 0).2 (τ - Pi.single i 1) ⟶
    M.turnObj k (hp 1).1 (hp 1).2 τ
  /-- The death in the first segment. -/
  death : ∀ τ, M.turnObj k (hp 1).1 (hp 1).2 τ ⟶
    M.turnObj k (hp 0).1 (hp 0).2 (τ + Pi.single i 1)
  /-- The slide from the segment `n` to the next. -/
  slide : ∀ n τ, M.turnObj k (hp (n + 1)).1 (hp (n + 1)).2 τ ⟶
    M.turnObj k (hp (n + 2)).1 (hp (n + 2)).2 τ

namespace TurnRun

variable {M k} {m : Fin r → ℕ} {i : Fin r} {pr : ℕ → Turn r × Turn r}
  {hp : ∀ n, M.IsTurnOn m (pr n).1 ∧ M.IsTurnOn m (pr n).2} (F : M.TurnRun k m i pr hp)

/-- **The laws of a run**: local moves, slides invertible, dots outside pass exactly. -/
structure IsRun : Prop where
  /-- The birth is a local move. -/
  birth_move : ∀ τ, IsStageMove (2 * M.stepLevel i 0) _ _ (M.towerAfter_turnTower (hp 0).1 (hp 0).2
    (τ - Pi.single i 1)) (M.towerAfter_turnTower (hp 1).1 (hp 1).2 τ) (F.birth τ)
  /-- The death is a local move. -/
  death_move : ∀ τ, IsStageMove (2 * M.stepLevel i 0) _ _ (M.towerAfter_turnTower (hp 1).1 (hp 1).2
    τ) (M.towerAfter_turnTower (hp 0).1 (hp 0).2 (τ + Pi.single i 1)) (F.death τ)
  /-- A slide is a local move. -/
  slide_move : ∀ n τ, n + 1 < (M.path i).length → IsStageMove (2 * M.stepLevel i (n + 1)) _ _
    (M.towerAfter_turnTower (hp (n + 1)).1 (hp (n + 1)).2 τ)
    (M.towerAfter_turnTower (hp (n + 2)).1 (hp (n + 2)).2 τ) (F.slide n τ)
  /-- A slide is an isomorphism. -/
  isIso_slide : ∀ n τ, n + 1 < (M.path i).length → IsIso (F.slide n τ)
  /-- A dot outside passes the birth. -/
  birth_dot : ∀ τ τ' pos P, IsOutside (M.stepLevel i 0) pos P → ∀ D D',
    IsPointDot pos P D → IsPointDot pos P D' → D ≫ F.birth τ' = F.birth τ ≫ D'
  /-- A dot outside passes the death. -/
  death_dot : ∀ τ τ' pos P, IsOutside (M.stepLevel i 0) pos P → ∀ D D',
    IsPointDot pos P D → IsPointDot pos P D' → D ≫ F.death τ' = F.death τ ≫ D'
  /-- A dot outside passes a slide. -/
  slide_dot : ∀ n τ τ' pos P, n + 1 < (M.path i).length →
    IsOutside (M.stepLevel i (n + 1)) pos P → ∀ D D',
    IsPointDot pos P D → IsPointDot pos P D' → D ≫ F.slide n τ' = F.slide n τ ≫ D'

/-- The slides from the first segment to the last. -/
def carry (τ : Fin r → ℤ) :
    M.turnObj k (hp 1).1 (hp 1).2 τ ⟶
      M.turnObj k (hp ((M.path i).length - 1 + 1)).1 (hp ((M.path i).length - 1 + 1)).2 τ :=
  seqComp (X := fun n => M.turnObj k (hp (n + 1)).1 (hp (n + 1)).2 τ) (fun n => F.slide n τ)
    ((M.path i).length - 1)

/-- **The first half of a cup**: the birth and the slides. -/
def cupPart (τ : Fin r → ℤ) :
    M.turnObj k (hp 0).1 (hp 0).2 (τ - Pi.single i 1) ⟶
      M.turnObj k (hp ((M.path i).length - 1 + 1)).1 (hp ((M.path i).length - 1 + 1)).2 τ :=
  F.birth τ ≫ F.carry τ

theorem IsRun.isIso_carry {F : M.TurnRun k m i pr hp} (h : F.IsRun) (τ : Fin r → ℤ) :
    IsIso (F.carry τ) :=
  isIso_seqComp _ fun n hn => h.isIso_slide n τ (by omega)

/-- **The last half of a cap**: the slides back and the death. -/
def capPart (h : F.IsRun) (τ : Fin r → ℤ) :
    M.turnObj k (hp ((M.path i).length - 1 + 1)).1 (hp ((M.path i).length - 1 + 1)).2 τ ⟶
      M.turnObj k (hp 0).1 (hp 0).2 (τ + Pi.single i 1) :=
  have := h.isIso_carry τ
  inv (F.carry τ) ≫ F.death τ

variable {F} (h : F.IsRun) {τ τ' : Fin r → ℤ}
  (D : ∀ n, M.turnObj k (hp (n + 1)).1 (hp (n + 1)).2 τ ⟶
    M.turnObj k (hp (n + 1)).1 (hp (n + 1)).2 τ')
  (hD : ∀ n < (M.path i).length - 1, D n ≫ F.slide n τ' = F.slide n τ ≫ D (n + 1))

include hD

/-- Maps that pass the slides pass their composite. -/
theorem comp_carry : D 0 ≫ F.carry τ' = F.carry τ ≫ D ((M.path i).length - 1) :=
  seqComp_comm D _ hD

/-- Maps that pass the birth and the slides pass the first half of a cup. -/
theorem comp_cupPart {D₀ : M.turnObj k (hp 0).1 (hp 0).2 (τ - Pi.single i 1) ⟶
      M.turnObj k (hp 0).1 (hp 0).2 (τ' - Pi.single i 1)}
    (h₀ : D₀ ≫ F.birth τ' = F.birth τ ≫ D 0) :
    D₀ ≫ F.cupPart τ' = F.cupPart τ ≫ D ((M.path i).length - 1) := by
  rw [cupPart, cupPart, ← Category.assoc, h₀, Category.assoc, comp_carry D hD, Category.assoc]

include h

/-- Maps that pass the slides and the death pass the last half of a cap. -/
theorem comp_capPart {D₀ : M.turnObj k (hp 0).1 (hp 0).2 (τ + Pi.single i 1) ⟶
      M.turnObj k (hp 0).1 (hp 0).2 (τ' + Pi.single i 1)}
    (h₀ : D 0 ≫ F.death τ' = F.death τ ≫ D₀) :
    D ((M.path i).length - 1) ≫ F.capPart h τ' = F.capPart h τ ≫ D₀ := by
  have := h.isIso_carry τ
  have := h.isIso_carry τ'
  have e : D ((M.path i).length - 1) ≫ inv (F.carry τ') = inv (F.carry τ) ≫ D 0 := by
    rw [IsIso.comp_inv_eq, Category.assoc, comp_carry D hD, IsIso.inv_hom_id_assoc]
  rw [capPart, capPart, ← Category.assoc, e, Category.assoc, h₀, Category.assoc]

end TurnRun

end TangleMarking

end FoamCat

end
