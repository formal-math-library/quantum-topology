import Canon.InfinityCat.CorrespondenceFamily
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.UpperLower.Principal

/-!
# The parts of a chain whose levels lie in prescribed sets

A simplex of parts of a chain has a set of levels: the first, intermediate and last levels of its
parts. For a class of sets of levels closed under subsets these simplices form a simplicial
subset; for the sets missing a level other than `k` it is the union of the faces of the horn at
`k`.

## Main definitions

* `LanglandsSpectral.levelsIn σ 𝒮`: the simplices of parts with levels in `𝒮`.
* `LanglandsSpectral.partsIn σ K`: the simplices of parts in a set of parts.
* `LanglandsSpectral.hornLevels k`: the sets missing a level other than `k`.
* `LanglandsSpectral.IsSplitBelow k 𝒮`: a class containing the levels up to `k` and closed under
  adding `k`.
* `LanglandsSpectral.IsSplitAt k 𝒮`: such a class that also contains the levels from `k` on.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat

namespace LanglandsSpectral

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} (σ : ComposableArrows O n)

/-- The levels of the parts of a simplex. -/
def levels {m : ℕ} (z : ComposableArrows (SubOperation π σ) m) : Finset (Fin (n + 1)) :=
  Finset.univ.biUnion fun i => {(z.obj i).first, (z.obj i).level, (z.obj i).last}

variable {σ} in
theorem mem_levels {m : ℕ} {z : ComposableArrows (SubOperation π σ) m} {l : Fin (n + 1)} :
    l ∈ levels σ z ↔
      ∃ i, l = (z.obj i).first ∨ l = (z.obj i).level ∨ l = (z.obj i).last := by
  simp [levels]

/-- The simplices of parts whose levels form a set in `𝒮`. -/
def levelsIn (𝒮 : LowerSet (Finset (Fin (n + 1)))) : (nerve (SubOperation π σ)).Subcomplex where
  obj _ := {z | levels σ z ∈ 𝒮}
  map {_ _} θ z hz := 𝒮.lower (fun l hl => by
    obtain ⟨i, hi⟩ := mem_levels.1 hl
    exact mem_levels.2 ⟨θ.unop.toOrderHom i, hi⟩) hz

theorem mem_levelsIn {𝒮 : LowerSet (Finset (Fin (n + 1)))} {d : SimplexCategoryᵒᵖ}
    {z : (nerve (SubOperation π σ)).obj d} :
    z ∈ (levelsIn σ 𝒮).obj d ↔ levels σ z ∈ 𝒮 :=
  Iff.rfl

/-- The simplices of parts whose parts all lie in a set. -/
def partsIn (K : Set (SubOperation π σ)) : (nerve (SubOperation π σ)).Subcomplex where
  obj _ := {z | ∀ i, z.obj i ∈ K}
  map {_ _} θ _ hz i := hz (θ.unop.toOrderHom i)

/-- The sets of levels missing a level other than `k`. -/
def hornLevels (k : Fin (n + 1)) : LowerSet (Finset (Fin (n + 1))) :=
  ⟨{S | ∃ i, i ≠ k ∧ i ∉ S}, fun _ _ h ⟨i, hi, hiS⟩ => ⟨i, hi, fun hm => hiS (h hm)⟩⟩

theorem mem_hornLevels {k : Fin (n + 1)} {S : Finset (Fin (n + 1))} :
    S ∈ hornLevels k ↔ ∃ i, i ≠ k ∧ i ∉ S :=
  Iff.rfl

/-- A class of sets of levels split at `k` from below: it contains the levels up to `k` and is
closed under adding `k`. -/
structure IsSplitBelow (k : Fin (n + 1)) (𝒮 : LowerSet (Finset (Fin (n + 1)))) : Prop where
  /-- The levels up to `k`. -/
  iic : Finset.Iic k ∈ 𝒮
  /-- Adding `k` stays in the class. -/
  insert_mem : ∀ S ∈ 𝒮, insert k S ∈ 𝒮

/-- A class of sets of levels split at `k`: it contains the levels up to `k` and those from `k` on,
and is closed under adding `k`. -/
structure IsSplitAt (k : Fin (n + 1)) (𝒮 : LowerSet (Finset (Fin (n + 1)))) : Prop
    extends IsSplitBelow k 𝒮 where
  /-- The levels from `k` on. -/
  ici : Finset.Ici k ∈ 𝒮

/-- The horn at an inner level is split at it. -/
theorem isSplitAt_hornLevels {k : Fin (n + 1)} (h₀ : 0 < k) (hn : k < Fin.last n) :
    IsSplitAt k (hornLevels k) where
  iic := ⟨Fin.last n, hn.ne', fun h => (Finset.mem_Iic.1 h).not_gt hn⟩
  ici := ⟨0, h₀.ne, fun h => (Finset.mem_Ici.1 h).not_gt h₀⟩
  insert_mem _ := fun ⟨i, hi, hiS⟩ => ⟨i, hi, fun h => (Finset.mem_insert.1 h).elim hi hiS⟩

end LanglandsSpectral
