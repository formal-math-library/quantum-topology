import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.UnitInterval

/-!
# The cubes of functions on the intervals of a linear order

For elements `i ≤ j` of a linear order `J` the functions `p : [i, j] → [0, 1]` with `p i = p j = 1`
form a cube.  They are extended by zero to `J`, so that the concatenation of functions on `[i, j]`
and on `[j, k]` is their maximum.

* `Cube.map f hf`: the map of cubes of a monotone map `f` with finite fibres,
  `k ↦ sup {p l | f l = k}`.
-/

universe v

namespace Published2.TopologicalThickening

variable {J K : Type v} [LinearOrder J] [LinearOrder K]

/-- The cube of the functions `p : [i, j] → [0, 1]` with `p i = p j = 1`, extended by zero to `J`;
it is empty for `j < i`. -/
def Cube (i j : J) : Type v :=
  {p : J → unitInterval // p i = 1 ∧ p j = 1 ∧ ∀ k, p k ≠ 0 → i ≤ k ∧ k ≤ j}

namespace Cube

instance (i j : J) : TopologicalSpace (Cube i j) := inferInstanceAs (TopologicalSpace (Subtype _))

theorem continuous_apply {i j : J} (k : J) : Continuous fun p : Cube i j => p.1 k :=
  (_root_.continuous_apply k).comp continuous_subtype_val

theorem le {i j : J} (p : Cube i j) : i ≤ j :=
  (p.2.2.2 i (by simp [p.2.1])).2

/-- The identity of `i`: the function that is `1` at `i`. -/
def id (i : J) : Cube i i :=
  ⟨Pi.single i 1, Pi.single_eq_same i 1, Pi.single_eq_same i 1, fun k h => by
    obtain rfl : k = i := by_contra fun hk => h (Pi.single_eq_of_ne hk 1)
    exact ⟨le_rfl, le_rfl⟩⟩

theorem eq_id {i : J} (p : Cube i i) : p = id i := by
  refine Subtype.ext (funext fun k => ?_)
  by_cases hk : k = i
  · subst hk
    exact p.2.1.trans (id k).2.1.symm
  · exact (by_contra fun h => hk (le_antisymm (p.2.2.2 k h).2 (p.2.2.2 k h).1)).trans
      (Pi.single_eq_of_ne (M := fun _ => unitInterval) hk 1).symm

/-- The concatenation of two functions: their maximum. -/
def comp {i j k : J} (p : Cube i j) (q : Cube j k) : Cube i k :=
  ⟨p.1 ⊔ q.1, by simp [p.2.1, unitInterval.le_one'], by simp [q.2.2.1, unitInterval.le_one'],
    fun l h => by
      by_cases hp : p.1 l = 0
      · have hq : q.1 l ≠ 0 := fun hq => h (by simp [hp, hq])
        exact ⟨p.le.trans (q.2.2.2 l hq).1, (q.2.2.2 l hq).2⟩
      · exact ⟨(p.2.2.2 l hp).1, (p.2.2.2 l hp).2.trans q.le⟩⟩

theorem id_comp {i j : J} (p : Cube i j) : (id i).comp p = p := by
  refine Subtype.ext (funext fun k => ?_)
  by_cases hk : k = i
  · subst hk
    simp [comp, id, p.2.1]
  · simp [comp, id, hk]

theorem comp_id {i j : J} (p : Cube i j) : p.comp (id j) = p := by
  refine Subtype.ext (funext fun k => ?_)
  by_cases hk : k = j
  · subst hk
    simp [comp, id, p.2.2.1]
  · simp [comp, id, hk]

theorem comp_assoc {i j k l : J} (p : Cube i j) (q : Cube j k) (r : Cube k l) :
    (p.comp q).comp r = p.comp (q.comp r) :=
  Subtype.ext (sup_assoc _ _ _)

theorem continuous_comp (i j k : J) : Continuous fun p : Cube i j × Cube j k => p.1.comp p.2 :=
  Continuous.subtype_mk (continuous_pi fun l =>
    ((continuous_apply l).comp continuous_fst).sup ((continuous_apply l).comp continuous_snd)) _

/-- The map of cubes of a monotone map with finite fibres. -/
noncomputable def map (f : J →o K) (hf : ∀ k, (f ⁻¹' {k}).Finite) {i j : J} (p : Cube i j) :
    Cube (f i) (f j) :=
  ⟨fun k => (hf k).toFinset.sup p.1,
    le_antisymm unitInterval.le_one' (p.2.1.symm.le.trans (Finset.le_sup (f := p.1) (by simp))),
    le_antisymm unitInterval.le_one' (p.2.2.1.symm.le.trans (Finset.le_sup (f := p.1) (by simp))), fun k h => by
      obtain ⟨l, hl, hpl⟩ : ∃ l ∈ (hf k).toFinset, p.1 l ≠ 0 := by
        by_contra! hc
        exact h (Finset.sup_eq_bot_iff _ _ |>.2 hc)
      obtain rfl : f l = k := by simpa using hl
      exact ⟨f.monotone (p.2.2.2 l hpl).1, f.monotone (p.2.2.2 l hpl).2⟩⟩

variable (f : J →o K) (hf : ∀ k, (f ⁻¹' {k}).Finite)

theorem map_id (i : J) : map f hf (id i) = id (f i) :=
  eq_id _

theorem map_comp {i j k : J} (p : Cube i j) (q : Cube j k) :
    map f hf (p.comp q) = (map f hf p).comp (map f hf q) :=
  Subtype.ext (funext fun _ => Finset.sup_sup)

theorem continuous_map (i j : J) : Continuous fun p : Cube i j => map f hf p :=
  Continuous.subtype_mk (continuous_pi fun k => by
    exact Continuous.finset_sup_apply fun l _ => continuous_apply l) _

end Cube

end Published2.TopologicalThickening
