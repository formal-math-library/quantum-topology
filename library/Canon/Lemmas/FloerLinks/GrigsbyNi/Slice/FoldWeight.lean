/-
Weights of cells gathered along maps of the circles, and their behaviour under merging at a block.
-/
import Canon.Lemmas.Dowlin.BlockGridWeights
import Canon.Lemmas.Dowlin.DeletedWeight

/-!
# Gathered weights

Maps `f`, `g` of the vertical and horizontal circles of a grid to those of a smaller one gather
its cells, and the weight of a cell of the smaller grid is the product of the weights over it
(`Grid.foldWeight`).  Gathering keeps the lines over which nothing else lies and commutes with
merging at a block whose lines are the only ones over the merged ones.  The maps used for the
fused grid gather the first `e + 1` columns and all rows from `q - 1` on
(`Grid.colFold`, `Grid.rowFold`).

## Main declarations

* `Grid.foldWeight`, `Grid.foldWeight_mergeWeight`.
* `Grid.colFold`, `Grid.rowFold`.
-/

open Finset Function Dowlin

namespace Grid

variable {A B : Type*} [CommRing A] [CommRing B] {N q : ℕ}

/-- The product of the weights of the cells over a cell. -/
def foldWeight (f g : Fin N → Fin q) (V : Fin N × Fin N → A) (p : Fin q × Fin q) : A :=
  ∏ z ∈ univ.filter (fun z : Fin N × Fin N => f z.1 = p.1 ∧ g z.2 = p.2), V z

variable {f g : Fin N → Fin q}

/-- Gathering multiplies factor by factor. -/
theorem foldWeight_mul (V V' : Fin N × Fin N → A) :
    foldWeight f g (V * V') = foldWeight f g V * foldWeight f g V' :=
  funext fun _ => prod_mul_distrib

/-- Gathering a product. -/
theorem foldWeight_prod {α : Type*} (s : Finset α) (V : α → Fin N × Fin N → A) :
    foldWeight f g (∏ t ∈ s, V t) = ∏ t ∈ s, foldWeight f g (V t) := by
  funext p
  simp only [foldWeight, Finset.prod_apply]
  exact prod_comm

/-- Gathering commutes with a change of rings. -/
theorem map_foldWeight (φ : A →+* B) (V : Fin N × Fin N → A) :
    φ ∘ foldWeight f g V = foldWeight f g (φ ∘ V) :=
  funext fun _ => map_prod φ _ _

/-- Over a single cell the weight is kept. -/
theorem foldWeight_of_unique (V : Fin N × Fin N → A) {x y : Fin N}
    (hx : ∀ x', f x' = f x → x' = x) (hy : ∀ y', g y' = g y → y' = y) :
    foldWeight f g V (f x, g y) = V (x, y) := by
  refine prod_eq_single_of_mem (x, y) (mem_filter.2 ⟨mem_univ _, rfl, rfl⟩) fun z hz hne => ?_
  obtain ⟨h1, h2⟩ := (mem_filter.1 hz).2
  exact absurd (Prod.ext (hx _ h1) (hy _ h2)) hne

/-- A row over which nothing else lies keeps its product. -/
theorem prod_foldWeight_row (V : Fin N × Fin N → A) {y : Fin N}
    (hy : ∀ y', g y' = g y → y' = y) :
    ∏ p, foldWeight f g V (p, g y) = ∏ x, V (x, y) := by
  rw [← prod_fiberwise univ f fun x => V (x, y)]
  refine prod_congr rfl fun p _ => ?_
  refine prod_bij' (fun z _ => z.1) (fun x _ => (x, y)) ?_ ?_ ?_ ?_ ?_
  · exact fun z hz => by simpa using (mem_filter.1 hz).2.1
  · exact fun x hx => by simpa using hx
  · exact fun z hz => Prod.ext rfl (hy _ (mem_filter.1 hz).2.2).symm
  · exact fun x _ => rfl
  · exact fun z hz => congrArg V (Prod.ext rfl (hy _ (mem_filter.1 hz).2.2))

/-- A column over which nothing else lies keeps its product. -/
theorem prod_foldWeight_col (V : Fin N × Fin N → A) {x : Fin N}
    (hx : ∀ x', f x' = f x → x' = x) :
    ∏ p, foldWeight f g V (f x, p) = ∏ y, V (x, y) := by
  rw [← prod_fiberwise univ g fun y => V (x, y)]
  refine prod_congr rfl fun p _ => ?_
  refine prod_bij' (fun z _ => z.2) (fun y _ => (x, y)) ?_ ?_ ?_ ?_ ?_
  · exact fun z hz => by simpa using (mem_filter.1 hz).2.2
  · exact fun y hy => by simpa using hy
  · exact fun z hz => Prod.ext (hx _ (mem_filter.1 hz).2.1).symm rfl
  · exact fun y _ => rfl
  · exact fun z hz => congrArg V (Prod.ext (hx _ (mem_filter.1 hz).2.1) rfl)

/-- The values at a block whose lines lie alone over those of a block. -/
theorem foldWeight_cornerWeight {z : Fin N × Fin N} (v : A × A × A × A) (hq : 2 ≤ q)
    (hx : ∀ x ∈ pointCols z, ∀ x', f x' = f x → x' = x)
    (hy : ∀ y ∈ pointRows z, ∀ y', g y' = g y → y' = y)
    (hf : predCircle (f z.1) = f (predCircle z.1)) (hg : predCircle (g z.2) = g (predCircle z.2)) :
    foldWeight f g (cornerWeight z v) = cornerWeight (f z.1, g z.2) v := by
  funext p
  by_cases hp : p.1 ∈ pointCols (f z.1, g z.2) ∧ p.2 ∈ pointRows (f z.1, g z.2)
  · obtain ⟨p1, p2⟩ := p
    obtain ⟨x, hxm, rfl⟩ : ∃ x ∈ pointCols z, f x = p1 := by
      simp only [pointCols, hf, mem_insert, mem_singleton] at hp ⊢
      rcases hp.1 with rfl | rfl <;> exact ⟨_, by simp, rfl⟩
    obtain ⟨y, hym, rfl⟩ : ∃ y ∈ pointRows z, g y = p2 := by
      simp only [pointRows, hg, mem_insert, mem_singleton] at hp ⊢
      rcases hp.2 with rfl | rfl <;> exact ⟨_, by simp, rfl⟩
    rw [foldWeight_of_unique _ (hx x hxm) (hy y hym)]
    have hN : 2 ≤ N := by
      by_contra hN
      have h := predCircle_ne hq (f z.1)
      have : predCircle z.1 = z.1 := Fin.ext (by
        have := (predCircle z.1).isLt
        have := z.1.isLt
        omega)
      exact h (by rw [hf, this])
    have c1 := predCircle_ne hq (f z.1)
    have c2 := predCircle_ne hq (g z.2)
    have d1 := predCircle_ne hN z.1
    have d2 := predCircle_ne hN z.2
    simp only [pointCols, pointRows, mem_insert, mem_singleton] at hxm hym
    rcases hxm with rfl | rfl <;> rcases hym with rfl | rfl <;>
      simp [cornerWeight, Prod.ext_iff, ← hf, ← hg, c1, c2, d1, d2, c1.symm, c2.symm, d1.symm,
        d2.symm]
  · rw [cornerWeight_eq_one _ (not_and_or.1 hp)]
    refine prod_eq_one fun x hxp => cornerWeight_eq_one _ (not_and_or.1 fun h => hp ?_)
    obtain ⟨h1, h2⟩ := (mem_filter.1 hxp).2
    rw [← h1, ← h2]
    simp only [pointCols, pointRows, mem_insert, mem_singleton, hf, hg] at h ⊢
    exact ⟨h.1.imp (congrArg f) (congrArg f), h.2.imp (congrArg g) (congrArg g)⟩

section Merge

variable {f g : Fin (N + 1) → Fin (q + 1)} {f' g' : Fin N → Fin q} {a b : Fin N} {a' b' : Fin q}

/-- **Gathering commutes with merging at a block.** -/
theorem foldWeight_mergeWeight (V : Fin (N + 1) × Fin (N + 1) → A)
    (hfa : ∀ x, (f x = a'.castSucc ∨ f x = a'.succ) ↔ (x = a.castSucc ∨ x = a.succ))
    (hgb : ∀ y, (g y = b'.castSucc ∨ g y = b'.succ) ↔ (y = b.castSucc ∨ y = b.succ))
    (hf : ∀ x, a'.predAbove (f x) = f' (a.predAbove x))
    (hg : ∀ y, b'.predAbove (g y) = g' (b.predAbove y)) :
    mergeWeight a' b' (foldWeight f g V) = foldWeight f' g' (mergeWeight a b V) := by
  funext p
  simp only [mergeWeight, foldWeight, offBlock_succ_apply]
  set F : Fin (N + 1) × Fin (N + 1) → A := fun z =>
    if (z.1 = a.castSucc ∨ z.1 = a.succ) ∧ (z.2 = b.castSucc ∨ z.2 = b.succ) then 1 else V z
  have hL : ∀ r : Fin (q + 1) × Fin (q + 1),
      (if (r.1 = a'.castSucc ∨ r.1 = a'.succ) ∧ (r.2 = b'.castSucc ∨ r.2 = b'.succ) then 1
        else ∏ z with f z.1 = r.1 ∧ g z.2 = r.2, V z) =
        ∏ z with (f z.1, g z.2) = r, F z := fun r => by
    simp only [Prod.ext_iff]
    split_ifs with hr
    · refine (prod_eq_one fun z hz => if_pos ?_).symm
      obtain ⟨h1, h2⟩ := (mem_filter.1 hz).2
      exact ⟨(hfa _).1 (h1 ▸ hr.1), (hgb _).1 (h2 ▸ hr.2)⟩
    · refine prod_congr rfl fun z hz => (if_neg fun h => hr ?_).symm
      obtain ⟨h1, h2⟩ := (mem_filter.1 hz).2
      exact ⟨h1 ▸ (hfa _).2 h.1, h2 ▸ (hgb _).2 h.2⟩
  rw [prod_congr rfl fun r _ => hL r, prod_fiberwise_eq_prod_filter,
    prod_fiberwise_eq_prod_filter]
  refine prod_congr (filter_congr fun z _ => ?_) fun z _ => rfl
  simp [← hf, ← hg, Prod.ext_iff]

/-- Gathering commutes with giving a value to a cell that lies alone. -/
theorem foldWeight_update {f' g' : Fin N → Fin q} (V : Fin N × Fin N → A) (k : A)
    (ha : ∀ x, f' x = a' ↔ x = a) (hb : ∀ y, g' y = b' ↔ y = b) :
    foldWeight f' g' (update V (a, b) k) = update (foldWeight f' g' V) (a', b') k := by
  funext p
  by_cases hp : p = (a', b')
  · subst hp
    rw [update_self]
    have h := foldWeight_of_unique (f := f') (g := g') (update V (a, b) k) (x := a) (y := b)
      (fun x hx => (ha x).1 (hx.trans ((ha a).2 rfl))) fun y hy => (hb y).1 (hy.trans ((hb b).2 rfl))
    rwa [(ha a).2 rfl, (hb b).2 rfl, update_self] at h
  · rw [update_of_ne hp]
    refine prod_congr rfl fun z hz => update_of_ne (fun e => hp ?_) _ _
    obtain ⟨h1, h2⟩ := (mem_filter.1 hz).2
    subst e
    exact Prod.ext (h1.symm.trans ((ha _).2 rfl)) (h2.symm.trans ((hb _).2 rfl))

end Merge

/-- The column onto which a column is gathered, the first `e + 1` onto the first. -/
def colFold (hq : 0 < q) (e : ℕ) (x : Fin N) : Fin q :=
  ⟨min ((x : ℕ) - e) (q - 1), by omega⟩

/-- The row onto which a row is gathered, all from `q - 1` on onto the last. -/
def rowFold (hq : 0 < q) (y : Fin N) : Fin q :=
  ⟨min (y : ℕ) (q - 1), by omega⟩

/-- The value of `colFold`. -/
@[simp] theorem val_colFold (hq : 0 < q) (e : ℕ) (x : Fin N) :
    (colFold hq e x : ℕ) = min ((x : ℕ) - e) (q - 1) := rfl

/-- The value of `rowFold`. -/
@[simp] theorem val_rowFold (hq : 0 < q) (y : Fin N) :
    (rowFold hq y : ℕ) = min (y : ℕ) (q - 1) := rfl

end Grid
