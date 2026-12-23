/-
The homology of a cube of resolutions is that of its highest vertex.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Total
import Mathlib.Data.Fintype.Pi

/-!
# The homology of a cube and that of a vertex

Let groups `M v` be given for the points `v` of `{0, 1, 2}^N`, and maps that go down.  If all the
lines `{0, 1, 2}` have no homology, then the cube `{0, 1}^N` has the homology of the vertex
`(2, …, 2)`.  For this one coordinate after the other is brought from `2` to `{0, 1}`.

## Main definitions

* `FurtherProofs.SingularCube.corner N k`: the product of `k` factors `{0, 1}` and factors `{2}`.
* `FurtherProofs.SingularCube.line k v`: the line through `v` in the direction `k`.

## Main result

* `FurtherProofs.SingularCube.nonempty_homology_corner_equiv`
-/

open Finset

namespace FurtherProofs.SingularCube

variable {N : ℕ}

/-- The points whose coordinates before `k` are `0` or `1` and whose other coordinates are `2`. -/
def corner (N k : ℕ) : Finset (Fin N → Fin 3) := univ.filter fun v => ∀ i, v i = 2 ↔ k ≤ i

/-- The points that differ from `v` at most in the coordinate `k`. -/
def line (k : Fin N) (v : Fin N → Fin 3) : Finset (Fin N → Fin 3) :=
  univ.filter fun w => ∀ i ≠ k, w i = v i

theorem disjoint_corner (k : Fin N) : Disjoint (corner N k) (corner N (k + 1)) := by
  refine disjoint_left.2 fun v hv hv' => ?_
  have h := (mem_filter.1 hv).2 k
  have h' := (mem_filter.1 hv').2 k
  omega

theorem mem_corner_union {k : Fin N} {v : Fin N → Fin 3} :
    v ∈ corner N k ∪ corner N (k + 1) ↔ ∀ i ≠ k, v i = 2 ↔ (k : ℕ) ≤ i := by
  simp only [corner, mem_union, mem_filter, mem_univ, true_and]
  constructor
  · rintro (h | h) i hi
    · exact h i
    · rw [h i]
      have := Fin.val_ne_of_ne hi
      omega
  · intro h
    by_cases hk : v k = 2
    · refine Or.inl fun i => ?_
      rcases eq_or_ne i k with rfl | hi
      · simp [hk]
      · exact h i hi
    · refine Or.inr fun i => ?_
      rcases eq_or_ne i k with rfl | hi
      · simp [hk]
      · rw [h i hi]
        have := Fin.val_ne_of_ne hi
        omega

variable {M : (Fin N → Fin 3) → Type*} [∀ v, AddCommGroup (M v)] {f : ∀ v w, M v →+ M w}

/-- One coordinate is brought from `2` to `{0, 1}`. -/
theorem nonempty_homology_corner_succ_equiv (k : Fin N) (hf : ∀ v w, ¬w ≤ v → f v w = 0)
    (h : IsComplexOn f (corner N k ∪ corner N (k + 1)))
    (hk : ∀ v ∈ corner N k, IsExactOn f (line k v)) :
    Nonempty (Homology f (corner N k) ≃+ Homology f (corner N (k + 1))) := by
  refine nonempty_homology_equiv (disjoint_corner k) (fun v hv w hw => hf v w fun hwv => ?_) h
    (isExactOn_of_fibres (fun v => Function.update v k 2) (fun v _ w _ hvw => hf v w fun hwv =>
      hvw (update_le_update_iff.2 ⟨le_rfl, fun i _ => hwv i⟩)) h fun l => ?_)
  · have h1 := ((mem_filter.1 hw).2 k).2 le_rfl
    have h2 := (mem_filter.1 hv).2 k
    have h3 := hwv k
    rw [h1] at h3
    exact absurd (h2.1 (le_antisymm (Fin.le_last _) h3)) (by omega)
  · by_cases hl : l ∈ corner N k
    · convert hk l hl using 1
      ext v
      have h2 := ((mem_filter.1 hl).2 k).2 le_rfl
      simp only [mem_filter, line, mem_univ, true_and, mem_corner_union]
      constructor
      · rintro ⟨-, rfl⟩ i hi
        rw [Function.update_of_ne hi]
      · refine fun hv => ⟨fun i hi => by rw [hv i hi, (mem_filter.1 hl).2 i], funext fun i => ?_⟩
        rcases eq_or_ne i k with rfl | hi
        · rw [Function.update_self, h2]
        · rw [Function.update_of_ne hi, hv i hi]
    · rw [filter_eq_empty_iff.2]
      · exact fun x _ => ⟨0, fun w hw => absurd hw (notMem_empty _)⟩
      · rintro v hv rfl
        refine hl (mem_filter.2 ⟨mem_univ _, fun i => ?_⟩)
        rcases eq_or_ne i k with rfl | hi
        · simp
        · rw [Function.update_of_ne hi, mem_corner_union.1 hv i hi]

/-- **The homology of the cube is that of the vertex** `(2, …, 2)`. -/
theorem nonempty_homology_corner_equiv (hf : ∀ v w, ¬w ≤ v → f v w = 0)
    (h : ∀ k : Fin N, IsComplexOn f (corner N k ∪ corner N (k + 1)))
    (hk : ∀ k : Fin N, ∀ v ∈ corner N k, IsExactOn f (line k v)) :
    Nonempty (Homology f (corner N 0) ≃+ Homology f (corner N N)) := by
  suffices H : ∀ k ≤ N, Nonempty (Homology f (corner N 0) ≃+ Homology f (corner N k)) from
    H N le_rfl
  intro k
  induction k with
  | zero => exact fun _ => ⟨AddEquiv.refl _⟩
  | succ k ih =>
    intro hkN
    obtain ⟨e⟩ := ih (by omega)
    obtain ⟨e'⟩ := nonempty_homology_corner_succ_equiv ⟨k, hkN⟩ hf (h ⟨k, hkN⟩) (hk ⟨k, hkN⟩)
    exact ⟨e.trans e'⟩

end FurtherProofs.SingularCube
