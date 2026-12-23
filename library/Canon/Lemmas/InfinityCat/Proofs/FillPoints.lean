import Mathlib.Data.Set.Function
import Mathlib.Logic.Equiv.Defs

/-!
# Filling in the free points of a partially given map

A map of pointed sets that forgets a given set of points and has given values at some others is
given by its values at the remaining points.

## Main definitions

* `InfinityCat.FreePoints`
* `InfinityCat.fillEquiv`
-/

namespace InfinityCat

variable {T ι N : Type*}

/-- The points that are neither forgotten nor given a value. -/
def FreePoints (K : T → Prop) (m : ι → T) : Type _ :=
  {p : T // ¬ K p ∧ ∀ i, m i ≠ p}

open Classical in
/-- The map with given values at the free and at the given points. -/
noncomputable def fillPoints (K : T → Prop) (m : ι → T) (ε : ι → N)
    (χ : FreePoints K m → N) (p : T) : Option N :=
  if hp : K p then none
  else if hi : ∃ i, m i = p then some (ε hi.choose)
  else some (χ ⟨p, hp, fun i h ↦ hi ⟨i, h⟩⟩)

variable {K : T → Prop} {m : ι → T} {ε : ι → N} {χ : FreePoints K m → N}

/-- The filled map forgets exactly the given points. -/
theorem fillPoints_eq_none_iff (p : T) : fillPoints K m ε χ p = none ↔ K p := by
  unfold fillPoints
  split_ifs with hp hi <;> simp [hp]

/-- The filled map has the given values. -/
theorem fillPoints_apply (hm : Function.Injective m) (hK : ∀ i, ¬ K (m i)) (i : ι) :
    fillPoints K m ε χ (m i) = some (ε i) := by
  unfold fillPoints
  rw [dif_neg (hK i), dif_pos ⟨i, rfl⟩]
  exact congrArg (fun j ↦ some (ε j)) (hm (⟨i, rfl⟩ : ∃ j, m j = m i).choose_spec)

/-- The filled map has the chosen values at the free points. -/
theorem fillPoints_free (p : FreePoints K m) : fillPoints K m ε χ p.1 = some (χ p) := by
  unfold fillPoints
  rw [dif_neg p.2.1, dif_neg fun ⟨i, h⟩ ↦ p.2.2 i h]
  rfl

/-- Maps forgetting given points, with given values at others, are maps of the free points. -/
noncomputable def fillEquiv (hm : Function.Injective m) (hK : ∀ i, ¬ K (m i)) :
    {r : T → Option N // (∀ p, r p = none ↔ K p) ∧ ∀ i, r (m i) = some (ε i)} ≃
      (FreePoints K m → N) where
  toFun r p := (r.1 p.1).get (Option.isSome_iff_ne_none.2 fun h ↦ p.2.1 ((r.2.1 _).1 h))
  invFun χ := ⟨fillPoints K m ε χ, fillPoints_eq_none_iff, fillPoints_apply hm hK⟩
  left_inv r := by
    refine Subtype.ext (funext fun p ↦ ?_)
    simp only
    by_cases hp : K p
    · rw [(fillPoints_eq_none_iff p).2 hp, (r.2.1 p).2 hp]
    · by_cases hi : ∃ i, m i = p
      · obtain ⟨i, rfl⟩ := hi
        rw [fillPoints_apply hm hK i, r.2.2 i]
      · rw [fillPoints_free ⟨p, hp, fun i h ↦ hi ⟨i, h⟩⟩]
        exact Option.some_get _
  right_inv χ := funext fun p ↦ by
    simp only [fillPoints_free p, Option.get_some]

/-- The values of the equivalence are those of the map. -/
theorem some_fillEquiv (hm : Function.Injective m) (hK : ∀ i, ¬ K (m i))
    (r : {r : T → Option N // (∀ p, r p = none ↔ K p) ∧ ∀ i, r (m i) = some (ε i)})
    (p : FreePoints K m) : some (fillEquiv hm hK r p) = r.1 p.1 :=
  Option.some_get _

end InfinityCat
