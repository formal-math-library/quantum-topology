import Canon.Lemmas.JonesRep.Cable.Basic
import Canon.Lemmas.JonesRep.Cable.Segment

/-!
# Locality of the Temperley–Lieb matrices of the path model

A walk of `M = N + k` steps from `1` is glued from a walk `π` of `N` steps from `1` to a vertex
`c` and a walk `t` of `k` steps from `c` (`JonesRep.Path.glue`). A Temperley–Lieb matrix of the
path model changes a walk at one time only, and its entries depend on the three vertices around
this time. Hence it acts on one of the two pieces:

* `JonesRep.Cable.fineTL_eq_segTL`: on the walks from `1` the Temperley–Lieb matrices
  `JonesRep.Cable.segTL` of the walks between two vertices are the matrices of the path model;
* `JonesRep.Cable.glueLeft t h`, `JonesRep.Cable.glueRight π h`: the matrices of the maps
  `π ↦ π.glue t h` and `t ↦ π.glue t h`;
* `JonesRep.Cable.fineTL_mul_glueLeft`: a Temperley–Lieb matrix that changes a walk before the
  time `N` acts on the first piece;
* `JonesRep.Cable.fineTL_mul_glueRight`: a Temperley–Lieb matrix that changes a walk after the
  time `N` acts on the second piece.
-/

namespace JonesRep

/-! ### The vertices of the pieces of a walk -/

section Pieces

variable {r N k M c ℓ : ℕ}

/-- The vertices of the first `N` steps of a walk. -/
theorem Path.vertex_take (p : Path r M ℓ) (h : N + k = M) (c : ℕ) (hc : p.vertex N = c) {i : ℕ}
    (hi : i ≤ N) : (p.take h c hc).vertex i = p.vertex i := by
  have e := Path.vertex_glue_of_le (p.take h c hc) (p.drop h c hc) h hi
  rw [Path.glue_take_drop] at e
  exact e.symm

/-- The vertices of the last `k` steps of a walk. -/
theorem Path.vertex_drop (p : Path r M ℓ) (h : N + k = M) (c : ℕ) (hc : p.vertex N = c) {i : ℕ}
    (hi : i ≤ k) : (p.drop h c hc).vertex i = p.vertex (N + i) := by
  have e := Path.vertex_glue_add (p.take h c hc) (p.drop h c hc) h hi
  rw [Path.glue_take_drop] at e
  exact e.symm

end Pieces

/-- Two walks take the same values away from the time `m` exactly when they visit the same
vertices away from this time. -/
theorem Seg.agree_iff {r a k d : ℕ} (p q : Seg r a k d) (m : ℕ) :
    (∀ j : Fin (k + 1), (j : ℕ) ≠ m → p.1 j = q.1 j) ↔
      ∀ j, j ≤ k → j ≠ m → p.vertex j = q.vertex j := by
  constructor
  · intro h j hj hjm
    rw [p.vertex_eq (by omega), q.vertex_eq (by omega), h ⟨j, by omega⟩ hjm]
  · intro h j hjm
    apply Fin.ext
    have e := h j (by omega) hjm
    rwa [p.vertex_eq j.isLt, q.vertex_eq j.isLt] at e

namespace Cable

open Matrix

variable {r a k d i : ℕ}

/-! ### The Temperley–Lieb matrices of the walks between two vertices -/

/-- An entry of a Temperley–Lieb matrix vanishes unless the two walks visit the same vertices
away from its time. -/
theorem segTL_eq_zero_of_not_agree {p q : Seg r a k d}
    (h : ¬ ∀ j, j ≤ k → j ≠ i + 1 → p.vertex j = q.vertex j) : segTL r a k d i p q = 0 := by
  unfold segTL
  rw [if_neg fun hh => h ((Seg.agree_iff p q (i + 1)).mp hh.2.1)]

/-- Two entries of Temperley–Lieb matrices, possibly for walks of different lengths between
different vertices, are equal when the conditions on the two pairs of walks are equivalent and
the vertices around the two times are the same. -/
theorem segTL_apply_congr {a' k' d' i' : ℕ} {p q : Seg r a k d} {p' q' : Seg r a' k' d'}
    (hk : i + 2 ≤ k ↔ i' + 2 ≤ k')
    (hag : i + 2 ≤ k → ((∀ j, j ≤ k → j ≠ i + 1 → p.vertex j = q.vertex j) ↔
      ∀ j, j ≤ k' → j ≠ i' + 1 → p'.vertex j = q'.vertex j))
    (h0 : i + 2 ≤ k → q.vertex i = q'.vertex i')
    (h1 : i + 2 ≤ k → p.vertex (i + 1) = p'.vertex (i' + 1))
    (h1' : i + 2 ≤ k → q.vertex (i + 1) = q'.vertex (i' + 1))
    (h2 : i + 2 ≤ k → q.vertex (i + 2) = q'.vertex (i' + 2)) :
    segTL r a k d i p q = segTL r a' k' d' i' p' q' := by
  unfold segTL
  by_cases hik : i + 2 ≤ k
  · have hik' := hk.mp hik
    simp only [Seg.agree_iff, hik, hik', true_and, hag hik, h0 hik, h1 hik, h1' hik, h2 hik]
  · rw [if_neg fun hh => hik hh.1, if_neg fun hh => hik (hk.mpr hh.1)]

/-- On the walks from `1` these are the Temperley–Lieb matrices of the path model. -/
theorem fineTL_eq_segTL (r N ℓ i : ℕ) : fineTL r N ℓ i = segTL r 1 N ℓ i := by
  ext p q
  by_cases h : i < N - 1
  · rw [fineTL_of_lt h, Matrix.map_apply]
    by_cases hc : (∀ j : Fin (N + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j) ∧
        q.vertex i = q.vertex (i + 2)
    · have e1 : tl r N ℓ ⟨i, h⟩ p q =
          Real.sqrt (weight r (p.vertex (i + 1)) * weight r (q.vertex (i + 1))) /
            weight r (q.vertex i) := if_pos hc
      have e2 : segTL r 1 N ℓ i p q =
          ((Real.sqrt (weight r (p.vertex (i + 1)) * weight r (q.vertex (i + 1))) /
            weight r (q.vertex i) : ℝ) : ℂ) := if_pos ⟨by omega, hc⟩
      rw [e1, e2]
    · have e1 : tl r N ℓ ⟨i, h⟩ p q = 0 := if_neg hc
      have e2 : segTL r 1 N ℓ i p q = 0 := if_neg fun hh => hc hh.2
      rw [e1, e2, Complex.ofReal_zero]
  · have e2 : segTL r 1 N ℓ i p q = 0 := if_neg fun hh => h (by have := hh.1; omega)
    rw [fineTL_of_le (by omega), e2]
    rfl

/-! ### Gluing -/

variable {N M c ℓ : ℕ}

/-- The matrix of the map that glues the walk `t` to the end of a walk from `1`. -/
def glueLeft (t : Seg r c k ℓ) (h : N + k = M) : Matrix (Path r M ℓ) (Path r N c) ℂ :=
  fun p π => if p = π.glue t h then 1 else 0

/-- The matrix of the map that glues a walk to the end of the walk `π` from `1`. -/
def glueRight (π : Path r N c) (h : N + k = M) : Matrix (Path r M ℓ) (Seg r c k ℓ) ℂ :=
  fun p t => if p = π.glue t h then 1 else 0

/-- A matrix `T` is carried to the matrix `T'` by the matrix `E` of an injective map `f` of the
index types when the entries of `T` at the image of `f` are those of `T'` and `T` has no entries
from the image to its complement. -/
theorem mul_eq_mul_of_injective {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    {f : X → Y} (hf : Function.Injective f) {T : Matrix Y Y ℂ} {T' : Matrix X X ℂ}
    {E : Matrix Y X ℂ} (hE : ∀ y x, E y x = if y = f x then 1 else 0)
    (h1 : ∀ x' x, T (f x') (f x) = T' x' x)
    (h2 : ∀ y x, y ∉ Set.range f → T y (f x) = 0) : T * E = E * T' := by
  ext y x
  simp only [Matrix.mul_apply, hE]
  rw [Finset.sum_eq_single (f x) (fun z _ hz => by rw [if_neg hz, mul_zero])
    (fun hx => absurd (Finset.mem_univ _) hx), if_pos rfl, mul_one]
  by_cases hy : y ∈ Set.range f
  · obtain ⟨x₀, rfl⟩ := hy
    rw [Finset.sum_eq_single x₀
      (fun z _ hz => by rw [if_neg fun e => hz (hf e).symm, zero_mul])
      (fun hx => absurd (Finset.mem_univ _) hx), if_pos rfl, one_mul, h1]
  · rw [h2 y x hy]
    symm
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [if_neg fun e => hy ⟨z, e.symm⟩, zero_mul]

/-- (L) A Temperley–Lieb matrix that changes a walk before the time `N` acts on the first `N`
steps. -/
theorem fineTL_mul_glueLeft (t : Seg r c k ℓ) (h : N + k = M) {i : ℕ} (hi : i + 2 ≤ N) :
    fineTL r M ℓ i * glueLeft t h = glueLeft t h * fineTL r N c i := by
  refine mul_eq_mul_of_injective (f := fun π : Path r N c => π.glue t h)
    (fun π π' e => (Path.glue_injective e).1) (fun _ _ => rfl) (fun π' π => ?_)
    (fun y π hy => ?_)
  · rw [fineTL_eq_segTL, fineTL_eq_segTL]
    refine segTL_apply_congr ⟨fun _ => hi, fun _ => by omega⟩ (fun _ => ⟨fun hag j hj hj' => ?_,
      fun hag j hj hj' => ?_⟩) (fun _ => Path.vertex_glue_of_le π t h (by omega))
      (fun _ => Path.vertex_glue_of_le π' t h (by omega))
      (fun _ => Path.vertex_glue_of_le π t h (by omega))
      (fun _ => Path.vertex_glue_of_le π t h (by omega))
    · exact (Path.vertex_glue_of_le π' t h hj).symm.trans
        ((hag j (by omega) hj').trans (Path.vertex_glue_of_le π t h hj))
    · by_cases hjN : j ≤ N
      · exact (Path.vertex_glue_of_le π' t h hjN).trans
          ((hag j hjN hj').trans (Path.vertex_glue_of_le π t h hjN).symm)
      · exact (Path.vertex_glue_of_ge π' t h (by omega) hj).trans
          (Path.vertex_glue_of_ge π t h (by omega) hj).symm
  · rw [fineTL_eq_segTL]
    refine segTL_eq_zero_of_not_agree fun hag => hy ?_
    have hc : y.vertex N = c :=
      (hag N (by omega) (by omega)).trans (Path.vertex_glue_mid π t h)
    refine ⟨y.take h c hc, Path.ext_vertex fun j hj => ?_⟩
    by_cases hjN : j ≤ N
    · exact (Path.vertex_glue_of_le _ t h hjN).trans (Path.vertex_take y h c hc hjN)
    · exact (Path.vertex_glue_of_ge _ t h (by omega) (by omega)).trans
        ((Path.vertex_glue_of_ge π t h (by omega) (by omega)).symm.trans
          (hag j (by omega) (by omega)).symm)

/-- (R) A Temperley–Lieb matrix that changes a walk after the time `N` acts on the last `k`
steps. -/
theorem fineTL_mul_glueRight (π : Path r N c) (h : N + k = M) (i : ℕ) :
    fineTL r M ℓ (N + i) * glueRight π h = glueRight π h * segTL r c k ℓ i := by
  refine mul_eq_mul_of_injective (f := fun t : Seg r c k ℓ => π.glue t h)
    (fun t t' e => (Path.glue_injective e).2) (fun _ _ => rfl) (fun t' t => ?_)
    (fun y t hy => ?_)
  · rw [fineTL_eq_segTL]
    refine segTL_apply_congr ⟨fun _ => by omega, fun _ => by omega⟩
      (fun hik => ⟨fun hag j hj hj' => ?_, fun hag j hj hj' => ?_⟩)
      (fun hik => Path.vertex_glue_add π t h (by omega))
      (fun hik => Path.vertex_glue_add π t' h (i := i + 1) (by omega))
      (fun hik => Path.vertex_glue_add π t h (i := i + 1) (by omega))
      (fun hik => Path.vertex_glue_add π t h (i := i + 2) (by omega))
    · exact (Path.vertex_glue_add π t' h hj).symm.trans
        ((hag (N + j) (by omega) (by omega)).trans (Path.vertex_glue_add π t h hj))
    · by_cases hjN : j ≤ N
      · exact (Path.vertex_glue_of_le π t' h hjN).trans (Path.vertex_glue_of_le π t h hjN).symm
      · exact (Path.vertex_glue_of_ge π t' h (by omega) hj).trans
          ((hag (j - N) (by omega) (by omega)).trans
            (Path.vertex_glue_of_ge π t h (by omega) hj).symm)
  · rw [fineTL_eq_segTL]
    refine segTL_eq_zero_of_not_agree fun hag => hy ?_
    have hc : y.vertex N = c :=
      (hag N (by omega) (by omega)).trans (Path.vertex_glue_mid π t h)
    refine ⟨y.drop h c hc, Path.ext_vertex fun j hj => ?_⟩
    by_cases hjN : j ≤ N
    · exact (Path.vertex_glue_of_le π _ h hjN).trans
        ((Path.vertex_glue_of_le π t h hjN).symm.trans (hag j (by omega) (by omega)).symm)
    · refine (Path.vertex_glue_of_ge π _ h (by omega) (by omega)).trans
        ((Path.vertex_drop y h c hc (by omega)).trans ?_)
      rw [show N + (j - N) = j by omega]

end Cable

end JonesRep
