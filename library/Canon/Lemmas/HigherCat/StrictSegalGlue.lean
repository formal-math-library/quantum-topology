import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Strict Segal simplicial sets and gluing of simplices

Mathlib's strict Segal condition on a simplicial set `X` says that every simplex is determined by
its spine, and that every path of edges is a spine. This file shows that it is equivalent to the
binary form of the condition: for all `m` and `n`, an `m`-simplex `y` and an `n`-simplex `z` such
that the last vertex of `y` is the first vertex of `z` are the front and the back face of exactly
one `(m + n)`-simplex. In other words, the square of sets

```
X _⦋m + n⦌ ⟶ X _⦋m⦌
    |           |
X _⦋n⦌     ⟶ X _⦋0⦌
```

is a pullback square.

## Main definitions and results

* `HigherCat.pathAppend p q h`: concatenation of two paths in a simplicial set.
* `HigherCat.existsUnique_glue_of_strictSegal`: the binary condition in a strict Segal simplicial
  set.
* `HigherCat.isStrictSegal_of_existsUnique_glue`: the converse, from the pairs `(m, 1)` alone.
* `HigherCat.isStrictSegal_iff_forall_isPullback`: the strict Segal condition as a family of
  pullback squares of sets.
-/

universe u

open CategoryTheory Simplicial Opposite SimplexCategory Limits

namespace HigherCat

variable {X : SSet.{u}} {m n : ℕ}

/-- The vertices of the concatenation of two paths: those of the first path, then those of the
second path after its first vertex. -/
def pathAppendVertex (p : X.Path m) (q : X.Path n) (i : Fin (m + n + 1)) : X _⦋0⦌ :=
  if hi : i.val ≤ m then p.vertex ⟨i.val, by omega⟩ else q.vertex ⟨i.val - m, by omega⟩

/-- The arrows of the concatenation of two paths: those of the first path, then those of the
second. -/
def pathAppendArrow (p : X.Path m) (q : X.Path n) (i : Fin (m + n)) : X _⦋1⦌ :=
  if hi : i.val < m then p.arrow ⟨i.val, hi⟩ else q.arrow ⟨i.val - m, by omega⟩

/-- The sources of the arrows of a concatenation of paths are its vertices. -/
theorem pathAppendArrow_src (p : X.Path m) (q : X.Path n)
    (h : p.vertex (Fin.last m) = q.vertex 0) (i : Fin (m + n)) :
    X.δ 1 (pathAppendArrow p q i) = pathAppendVertex p q i.castSucc := by
  unfold pathAppendArrow pathAppendVertex
  by_cases hi : i.val < m
  · have hi' : (i.castSucc : Fin (m + n + 1)).val ≤ m := by simp; omega
    rw [dif_pos hi, dif_pos hi']
    exact p.arrow_src ⟨i.val, hi⟩
  · rw [dif_neg hi]
    by_cases hi' : (i.castSucc : Fin (m + n + 1)).val ≤ m
    · rw [dif_pos hi']
      have him : i.val = m := by simp at hi'; omega
      refine (q.arrow_src ⟨i.val - m, by omega⟩).trans ?_
      have e1 : (Fin.castSucc ⟨i.val - m, by omega⟩ : Fin (n + 1)) = 0 := by
        ext; simp [him]
      have e2 : (⟨(i.castSucc : Fin (m + n + 1)).val, by omega⟩ : Fin (m + 1)) = Fin.last m := by
        ext; simp [him]
      rw [e1, e2, h]
    · rw [dif_neg hi']
      exact q.arrow_src ⟨i.val - m, by omega⟩

/-- The targets of the arrows of a concatenation of paths are its vertices. -/
theorem pathAppendArrow_tgt (p : X.Path m) (q : X.Path n) (i : Fin (m + n)) :
    X.δ 0 (pathAppendArrow p q i) = pathAppendVertex p q i.succ := by
  unfold pathAppendArrow pathAppendVertex
  by_cases hi : i.val < m
  · have hi' : (i.succ : Fin (m + n + 1)).val ≤ m := by simp; omega
    rw [dif_pos hi, dif_pos hi']
    exact p.arrow_tgt ⟨i.val, hi⟩
  · have hi' : ¬ (i.succ : Fin (m + n + 1)).val ≤ m := by simp; omega
    rw [dif_neg hi, dif_neg hi']
    refine (q.arrow_tgt ⟨i.val - m, by omega⟩).trans ?_
    congr 1
    ext
    simp
    omega

/-- The concatenation of two paths in a simplicial set, the first ending at the vertex where
the second starts. -/
def pathAppend (p : X.Path m) (q : X.Path n) (h : p.vertex (Fin.last m) = q.vertex 0) :
    X.Path (m + n) where
  vertex := pathAppendVertex p q
  arrow := pathAppendArrow p q
  arrow_src := pathAppendArrow_src p q h
  arrow_tgt := pathAppendArrow_tgt p q

/-- Concatenation of paths respects equality of the two paths. -/
theorem pathAppend_congr {p p' : X.Path m} {q q' : X.Path n}
    (h : p.vertex (Fin.last m) = q.vertex 0) (hp : p = p') (hq : q = q') :
    pathAppend p q h = pathAppend p' q' (by rw [← hp, ← hq]; exact h) := by
  subst hp hq
  rfl

/-- The first part of a concatenation of paths. -/
theorem pathAppend_interval_left (p : X.Path m) (q : X.Path n)
    (h : p.vertex (Fin.last m) = q.vertex 0) :
    (pathAppend p q h).interval 0 m (by omega) = p := by
  apply SSet.Path.ext
  · funext i
    change pathAppendVertex p q ⟨0 + i.val, _⟩ = p.vertex i
    have hi : (⟨0 + i.val, by omega⟩ : Fin (m + n + 1)).val ≤ m := by simp; omega
    rw [pathAppendVertex, dif_pos hi]
    congr 1
    ext
    simp
  · funext i
    change pathAppendArrow p q ⟨0 + i.val, _⟩ = p.arrow i
    have hi : (⟨0 + i.val, by omega⟩ : Fin (m + n)).val < m := by simp
    rw [pathAppendArrow, dif_pos hi]
    congr 1
    ext
    simp

/-- The second part of a concatenation of paths. -/
theorem pathAppend_interval_right (p : X.Path m) (q : X.Path n)
    (h : p.vertex (Fin.last m) = q.vertex 0) :
    (pathAppend p q h).interval m n (by omega) = q := by
  apply SSet.Path.ext
  · funext i
    change pathAppendVertex p q ⟨m + i.val, _⟩ = q.vertex i
    rw [pathAppendVertex]
    by_cases hi : (⟨m + i.val, by omega⟩ : Fin (m + n + 1)).val ≤ m
    · rw [dif_pos hi]
      have hi0 : i = 0 := by ext; simp at hi; simpa using hi
      subst hi0
      rw [← h]
      congr 1
    · rw [dif_neg hi]
      congr 1
      ext
      simp
  · funext i
    change pathAppendArrow p q ⟨m + i.val, _⟩ = q.arrow i
    have hi : ¬ (⟨m + i.val, by omega⟩ : Fin (m + n)).val < m := by simp
    rw [pathAppendArrow, dif_neg hi]
    congr 1
    ext
    simp

/-- A path is the concatenation of its two parts. -/
theorem pathAppend_interval (r : X.Path (m + n)) :
    pathAppend (r.interval 0 m (by omega)) (r.interval m n (by omega))
      (by
        change r.vertex ⟨0 + (Fin.last m).val, _⟩ = r.vertex ⟨m + (0 : Fin (n + 1)).val, _⟩
        congr 1
        ext
        simp) = r := by
  apply SSet.Path.ext
  · funext i
    change pathAppendVertex _ _ i = r.vertex i
    rw [pathAppendVertex]
    by_cases hi : i.val ≤ m
    · rw [dif_pos hi]
      change r.vertex ⟨0 + i.val, _⟩ = r.vertex i
      congr 1
      ext
      simp
    · rw [dif_neg hi]
      change r.vertex ⟨m + (i.val - m), _⟩ = r.vertex i
      congr 1
      ext
      simp
      omega
  · funext i
    change pathAppendArrow _ _ i = r.arrow i
    rw [pathAppendArrow]
    by_cases hi : i.val < m
    · rw [dif_pos hi]
      change r.arrow ⟨0 + i.val, _⟩ = r.arrow i
      congr 1
      ext
      simp
    · rw [dif_neg hi]
      change r.arrow ⟨m + (i.val - m), _⟩ = r.arrow i
      congr 1
      ext
      simp
      omega

/-- The last vertex of the front `m`-face of an `(m + n)`-simplex is the first vertex of its
back `n`-face. -/
theorem const_last_subinterval_eq (m n : ℕ) (h₁ : 0 + m ≤ m + n) (h₂ : m + n ≤ m + n) :
    SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m) ≫ subinterval 0 m h₁ =
      SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 ≫ subinterval m n h₂ := by
  rw [const_subinterval_eq, const_subinterval_eq]
  congr 1
  ext
  simp

/-- In a strict Segal simplicial set, an `m`-simplex and an `n`-simplex such that the last
vertex of the first is the first vertex of the second are the front and back faces of exactly
one `(m + n)`-simplex. -/
theorem existsUnique_glue_of_strictSegal (sx : X.StrictSegal) (m n : ℕ) (y : X _⦋m⦌)
    (z : X _⦋n⦌)
    (h : X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op y =
      X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op z) :
    ∃! x : X _⦋m + n⦌, X.map (subinterval 0 m (by omega)).op x = y ∧
      X.map (subinterval m n (le_refl _)).op x = z := by
  have hv : (X.spine m y).vertex (Fin.last m) = (X.spine n z).vertex 0 := h
  refine ⟨sx.spineToSimplex (pathAppend (X.spine m y) (X.spine n z) hv), ⟨?_, ?_⟩, ?_⟩
  · apply sx.spineInjective
    change X.spine m _ = X.spine m y
    rw [SSet.spine_map_subinterval, sx.spine_spineToSimplex_apply, pathAppend_interval_left]
  · apply sx.spineInjective
    change X.spine n _ = X.spine n z
    rw [SSet.spine_map_subinterval, sx.spine_spineToSimplex_apply, pathAppend_interval_right]
  · rintro x ⟨rfl, rfl⟩
    apply sx.spineInjective
    change X.spine (m + n) x = X.spine (m + n) (sx.spineToSimplex _)
    rw [sx.spine_spineToSimplex_apply]
    rw [← pathAppend_interval (X.spine (m + n) x)]
    congr 1
    · exact (SSet.spine_map_subinterval X (m + n) 0 m (by omega) x).symm
    · exact (SSet.spine_map_subinterval X (m + n) m n (le_refl _) x).symm

/-- The spine map is bijective on vertices. -/
theorem spine_zero_bijective (X : SSet.{u}) : Function.Bijective (X.spine 0) := by
  have hv : ∀ x : X _⦋0⦌, (X.spine 0 x).vertex 0 = x := by
    intro x
    rw [SSet.spine_vertex, SimplexCategory.const_eq_id]
    simp
  constructor
  · intro x x' h
    rw [← hv x, ← hv x', h]
  · intro p
    exact ⟨p.vertex 0, SSet.Path.ext₀ (hv _)⟩

/-- The spine map is bijective on edges. -/
theorem spine_one_bijective (X : SSet.{u}) : Function.Bijective (X.spine 1) := by
  have ha : ∀ x : X _⦋1⦌, (X.spine 1 x).arrow 0 = x := by
    intro x
    rw [SSet.spine_arrow, SimplexCategory.mkOfSucc_eq_id]
    simp
  constructor
  · intro x x' h
    rw [← ha x, ← ha x', h]
  · intro p
    refine ⟨p.arrow 0, SSet.Path.ext' (fun i => ?_)⟩
    rw [Fin.fin_one_eq_zero i]
    exact ha _

/-- A simplicial set in which every `m`-simplex and every edge starting at its last vertex are
the front and back faces of exactly one `(m + 1)`-simplex is strict Segal. -/
theorem isStrictSegal_of_existsUnique_glue
    (H : ∀ (m : ℕ) (y : X _⦋m⦌) (z : X _⦋1⦌),
      X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op y =
        X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op z →
      ∃! x : X _⦋m + 1⦌, X.map (subinterval 0 m (by omega)).op x = y ∧
        X.map (subinterval m 1 (le_refl _)).op x = z) :
    X.IsStrictSegal := by
  constructor
  intro n
  induction n with
  | zero => exact spine_zero_bijective X
  | succ n ih =>
    constructor
    · intro x x' h
      have h₁ : X.map (subinterval 0 n (by omega)).op x =
          X.map (subinterval 0 n (by omega)).op x' := by
        apply ih.1
        rw [SSet.spine_map_subinterval, SSet.spine_map_subinterval, h]
      have h₂ : X.map (subinterval n 1 (le_refl _)).op x =
          X.map (subinterval n 1 (le_refl _)).op x' := by
        apply (spine_one_bijective X).1
        rw [SSet.spine_map_subinterval, SSet.spine_map_subinterval, h]
      have hc : X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op
          (X.map (subinterval 0 n (by omega)).op x) =
          X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
            (X.map (subinterval n 1 (le_refl _)).op x) := by
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
          const_last_subinterval_eq]
      exact (H n _ _ hc).unique ⟨rfl, rfl⟩ ⟨h₁.symm, h₂.symm⟩
    · intro p
      obtain ⟨y, hy⟩ := ih.2 (p.interval 0 n (by omega))
      obtain ⟨z, hz⟩ := (spine_one_bijective X).2 (p.interval n 1 (le_refl _))
      have hc : X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op y =
          X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op z := by
        change (X.spine n y).vertex (Fin.last n) = (X.spine 1 z).vertex 0
        rw [hy, hz]
        change p.vertex ⟨0 + (Fin.last n).val, _⟩ = p.vertex ⟨n + (0 : Fin 2).val, _⟩
        congr 1
        ext
        simp
      obtain ⟨x, ⟨hx₁, hx₂⟩, -⟩ := H n y z hc
      refine ⟨x, ?_⟩
      rw [← pathAppend_interval (X.spine (n + 1) x), ← pathAppend_interval p]
      apply pathAppend_congr
      · rw [← SSet.spine_map_subinterval, hx₁, hy]
      · rw [← SSet.spine_map_subinterval, hx₂, hz]

/-- The square of sets formed by the front `m`-face, the back `n`-face and their common vertex
is a pullback square exactly when compatible pairs of an `m`-simplex and an `n`-simplex glue
uniquely to an `(m + n)`-simplex. -/
theorem isPullback_glue_iff (X : SSet.{u}) (m n : ℕ) :
    IsPullback (X.map (subinterval (n := m + n) 0 m (by omega)).op)
        (X.map (subinterval (n := m + n) m n le_rfl).op)
        (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
        (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) ↔
      ∀ (y : X _⦋m⦌) (z : X _⦋n⦌),
        X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op y =
          X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op z →
        ∃! x : X _⦋m + n⦌, X.map (subinterval 0 m (by omega)).op x = y ∧
          X.map (subinterval m n le_rfl).op x = z := by
  rw [Types.isPullback_iff]
  constructor
  · rintro ⟨-, h₁, h₂⟩ y z hyz
    obtain ⟨x, hx⟩ := h₂ y z hyz
    exact ⟨x, hx, fun x' hx' => h₁ x' x ⟨hx'.1.trans hx.1.symm, hx'.2.trans hx.2.symm⟩⟩
  · intro h
    refine ⟨?_, fun x₁ y₁ hxy => ?_, fun y z hyz => ?_⟩
    · rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
        const_last_subinterval_eq]
    · have hc : X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op
          (X.map (subinterval 0 m (by omega)).op x₁) =
          X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
            (X.map (subinterval m n le_rfl).op x₁) := by
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
          const_last_subinterval_eq]
      exact (h _ _ hc).unique ⟨rfl, rfl⟩ ⟨hxy.1.symm, hxy.2.symm⟩
    · obtain ⟨x, hx, -⟩ := h y z hyz
      exact ⟨x, hx⟩

/-- A simplicial set is strict Segal exactly when, for all `m` and `n`, the square of sets
formed by the front `m`-face, the back `n`-face and their common vertex is a pullback square. -/
theorem isStrictSegal_iff_forall_isPullback (X : SSet.{u}) :
    X.IsStrictSegal ↔ ∀ m n : ℕ,
      IsPullback (X.map (subinterval (n := m + n) 0 m (by omega)).op)
        (X.map (subinterval (n := m + n) m n le_rfl).op)
        (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
        (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) := by
  constructor
  · intro hX m n
    rw [isPullback_glue_iff]
    exact existsUnique_glue_of_strictSegal (SSet.StrictSegal.ofIsStrictSegal X) m n
  · intro h
    apply isStrictSegal_of_existsUnique_glue
    intro m
    exact (isPullback_glue_iff X m 1).1 (h m 1)

end HigherCat
