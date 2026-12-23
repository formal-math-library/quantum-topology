/-
The hooks of a knot complex against the knot filtration of the column `i = 0`.
-/
import Canon.FloerAnalysis.HatSurgeryComplex
import Canon.KnotFloer.MappingCone

/-!
# The two invariants `τ` and `ν` of a knot complex

A set of levels reaches the column `i = 0` when a cycle of its subquotient projects to a cycle
of the column that is not a boundary there.  For a set of the knot filtration of the column this
is what defines `τ`, for the hook `max (i, j - s) = 0` what defines `ν` (`v̂ₛ` is non-zero on
homology).

## Main results

* `KnotFloer.HatCone.ReachesColumn.trans`: reaching passes along projections that are chain maps.
* `KnotFloer.HatCone.reachesColumn_hook_mono`: `v̂ₛ ≠ 0` passes to larger `s`.
* `KnotFloer.HatCone.le_and_le_add_one`: `τ ≤ ν ≤ τ + 1`.
-/

noncomputable section

open Finsupp

namespace KnotFloer.HatCone

variable {G : Type*} (C : KnotComplex G)

/-- The column `i = 0`. -/
def column : Set (ℤ × ℤ) := {p | p.1 = 0}

/-- The level `m` of the knot filtration of the column: `i = 0` and `j ≤ m`. -/
def columnPart (m : ℤ) : Set (ℤ × ℤ) := {p | p.1 = 0 ∧ p.2 ≤ m}

/-- The differential of the subquotient on a set of levels. -/
abbrev regionDifferential (S : Set (ℤ × ℤ)) :
    (regionBasis C.alexander S →₀ ZMod 2) →ₗ[ZMod 2] (regionBasis C.alexander S →₀ ZMod 2) :=
  projection (infinityDifferential C.differential) _ _

/-- A cycle on the levels `S` projects to a cycle of the column which is not a boundary. -/
def ReachesColumn (S : Set (ℤ × ℤ)) : Prop :=
  ∃ z, regionDifferential C S z = 0 ∧
    projection LinearMap.id (regionBasis C.alexander S) (regionBasis C.alexander column) z ∉
      LinearMap.range (regionDifferential C column)

variable {C}

/-- The projection between two sets of levels is a chain map if an arrow from the first to the
second starts in the second and ends in the first. -/
theorem projection_id_comm {S T : Set (ℤ × ℤ)}
    (h : ∀ p ∈ S, ∀ r ∈ T, r ≤ p → r ∈ S ∧ p ∈ T) :
    projection LinearMap.id (regionBasis C.alexander S) (regionBasis C.alexander T) ∘ₗ
        regionDifferential C S =
      regionDifferential C T ∘ₗ
        projection LinearMap.id (regionBasis C.alexander S) (regionBasis C.alexander T) := by
  have key : ∀ p ∈ regionBasis C.alexander S, ∀ r ∈ regionBasis C.alexander T,
      infinityDifferential C.differential (single p 1) r ≠ 0 →
        r ∈ regionBasis C.alexander S ∧ p ∈ regionBasis C.alexander T := fun p hp r hr hne =>
    h _ hp _ hr (C.mem_support_infinityDifferential (mem_support_iff.2 hne)).1
  rw [regionDifferential, regionDifferential, projection_comp, projection_comp]
  · rfl
  · intro p hp q hq r hr
    rcases eq_or_ne q p with rfl | hne
    · exact Or.inr (by_contra fun h' => hq (key _ hp _ hr h').2)
    · exact Or.inl (single_eq_of_ne hne)
  · intro p hp q hq r hr
    rcases eq_or_ne r q with rfl | hne
    · exact Or.inl (by_contra fun h' => hq (key _ hp _ hr h').1)
    · exact Or.inr (single_eq_of_ne hne)

/-- If a set of levels reaches the column and projects by a chain map to a second, which contains
all its levels on the column, then the second reaches it. -/
theorem ReachesColumn.trans {S T : Set (ℤ × ℤ)} (hS : ReachesColumn C S)
    (h : ∀ p ∈ S, ∀ r ∈ T, r ≤ p → r ∈ S ∧ p ∈ T) (hcol : ∀ p ∈ S, p.1 = 0 → p ∈ T) :
    ReachesColumn C T := by
  obtain ⟨z, hz, hnb⟩ := hS
  have hc := LinearMap.congr_fun (projection_id_comm (C := C) h) z
  simp only [LinearMap.comp_apply, hz, map_zero] at hc
  refine ⟨_, hc.symm, ?_⟩
  rw [← LinearMap.comp_apply, projection_comp, LinearMap.id_comp]
  · exact hnb
  · intro p hp q hq r hr
    rcases eq_or_ne q p with rfl | hne
    · refine Or.inr (single_eq_of_ne ?_)
      rintro rfl
      exact hq (hcol _ hp hr)
    · exact Or.inl (single_eq_of_ne hne)

/-- The hook of `s` reaching the column, its part `j ≤ s` does: `τ ≤ ν`. -/
theorem reachesColumn_columnPart_of_hook {s : ℤ}
    (h : ReachesColumn C (FloerAnalysis.hookRegion s)) : ReachesColumn C (columnPart s) :=
  h.trans (fun p hp r hr hle => by
    simp only [FloerAnalysis.hookRegion, columnPart, Set.mem_ofPred_eq] at hp hr ⊢
    have := Prod.le_def.1 hle
    omega)
    fun p hp h0 => by
      simp only [FloerAnalysis.hookRegion, columnPart, Set.mem_ofPred_eq] at hp ⊢
      omega

/-- The part `j ≤ m` of the column reaching it, the hook of `m + 1` does: `ν ≤ τ + 1`. -/
theorem reachesColumn_hook_of_columnPart {m : ℤ} (h : ReachesColumn C (columnPart m)) :
    ReachesColumn C (FloerAnalysis.hookRegion (m + 1)) :=
  h.trans (fun p hp r hr hle => by
    simp only [FloerAnalysis.hookRegion, columnPart, Set.mem_ofPred_eq] at hp hr ⊢
    have := Prod.le_def.1 hle
    omega)
    fun p hp _ => by
      simp only [FloerAnalysis.hookRegion, columnPart, Set.mem_ofPred_eq] at hp ⊢
      omega

/-- `v̂ₛ` being non-zero on homology passes to `s + 1`. -/
theorem reachesColumn_hook_succ {s : ℤ} (h : ReachesColumn C (FloerAnalysis.hookRegion s)) :
    ReachesColumn C (FloerAnalysis.hookRegion (s + 1)) :=
  h.trans (fun p hp r hr hle => by
    simp only [FloerAnalysis.hookRegion, Set.mem_ofPred_eq] at hp hr ⊢
    have := Prod.le_def.1 hle
    omega)
    fun p hp h0 => by
      simp only [FloerAnalysis.hookRegion, Set.mem_ofPred_eq] at hp ⊢
      omega

/-- `v̂ₛ` being non-zero on homology passes to every larger label. -/
theorem reachesColumn_hook_mono {s t : ℤ} (hst : s ≤ t)
    (h : ReachesColumn C (FloerAnalysis.hookRegion s)) :
    ReachesColumn C (FloerAnalysis.hookRegion t) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = s + n := ⟨(t - s).toNat, by omega⟩
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact reachesColumn_hook_succ (ih (by omega))

/-- **`τ ≤ ν ≤ τ + 1`**, for the least level of the column that reaches it and the least label
whose hook does. -/
theorem le_and_le_add_one {τ ν : ℤ} (hτ : IsLeast {m | ReachesColumn C (columnPart m)} τ)
    (hν : IsLeast {s | ReachesColumn C (FloerAnalysis.hookRegion s)} ν) :
    τ ≤ ν ∧ ν ≤ τ + 1 :=
  ⟨hτ.2 (reachesColumn_columnPart_of_hook hν.1), hν.2 (reachesColumn_hook_of_columnPart hτ.1)⟩

end KnotFloer.HatCone
