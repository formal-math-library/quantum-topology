import Canon.HigherCat.NUple
import Canon.Lemmas.HigherCat.StrictSegalGlue
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Order.Fin.Basic

/-!
# The k-fold bar construction of a commutative monoid

For an additive commutative monoid `A` the k-fold bar construction is the k-uple simplicial set
whose multi-simplices of shape `(m_1, …, m_k)` are the ways of labelling the cells of the grid
`m_1 × ⋯ × m_k` by elements of `A`. It is presented here without reference to cells: a
multi-simplex is a function on pairs of grid vertices, thought of as the sum of the labels in the
box between them, which vanishes on degenerate boxes and is additive when a box is cut in two in
any direction. In this form the simplicial operators are substitutions.

## Main definitions

* `HigherCat.barSet k A`: the k-fold bar construction, as a functor from multi-indices to sets.
* `HigherCat.barSet.existsUnique_glue`: two multi-simplices that are adjacent in one direction
  are the two parts of exactly one multi-simplex.
* `HigherCat.barSet_slice_isStrictSegal`: every slice in one direction is strict Segal.
* `HigherCat.barSet.eq_zero_of_len_eq_zero`: a shape with a `0` carries one multi-simplex.
* `HigherCat.barSet.cubeEquiv`: the multi-simplices on the unit cube are the elements of `A`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {k : ℕ}

/-- The vertices of the grid of shape `m`: a vertex in each direction. -/
abbrev GridVertex (m : Fin k → SimplexCategory) : Type :=
  ∀ i : Fin k, Fin ((m i).len + 1)

/-- The image of a grid vertex under a morphism of multi-indices. -/
def GridVertex.map {m m' : Fin k → SimplexCategory} (θ : m ⟶ m') (p : GridVertex m) :
    GridVertex m' :=
  fun i => (θ i).toOrderHom (p i)

/-- Substituting along a morphism of multi-indices commutes with changing one coordinate of a
grid vertex. -/
theorem GridVertex.map_update {m m' : Fin k → SimplexCategory} (θ : m ⟶ m') (p : GridVertex m)
    (i : Fin k) (y : Fin ((m i).len + 1)) :
    GridVertex.map θ (Function.update p i y) =
      Function.update (GridVertex.map θ p) i ((θ i).toOrderHom y) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [GridVertex.map]
  · simp [GridVertex.map, Function.update_of_ne h]

variable (A : Type u) [AddCommMonoid A]

/-- A function of two grid vertices is a box function when it vanishes on every pair `(p, q)`
that does not span a box of positive size (some coordinate of `q` is at most that of `p`), and
is additive under cutting a box in two along any coordinate hyperplane. -/
def IsBoxFunction {m : Fin k → SimplexCategory} (f : GridVertex m → GridVertex m → A) : Prop :=
  (∀ p q : GridVertex m, (∃ i, q i ≤ p i) → f p q = 0) ∧
    ∀ (i : Fin k) (p q : GridVertex m) (y : Fin ((m i).len + 1)), p i ≤ y → y ≤ q i →
      f p q = f p (Function.update q i y) + f (Function.update p i y) q

variable {A}

/-- Box functions pull back to box functions along morphisms of multi-indices. -/
theorem IsBoxFunction.comp_map {m m' : Fin k → SimplexCategory} (θ : m ⟶ m')
    {f : GridVertex m' → GridVertex m' → A} (hf : IsBoxFunction A f) :
    IsBoxFunction A fun p q => f (GridVertex.map θ p) (GridVertex.map θ q) := by
  refine ⟨fun p q ⟨i, hi⟩ => hf.1 _ _ ⟨i, (θ i).toOrderHom.monotone hi⟩, fun i p q y hp hq => ?_⟩
  beta_reduce
  rw [GridVertex.map_update, GridVertex.map_update]
  exact hf.2 i _ _ _ ((θ i).toOrderHom.monotone hp) ((θ i).toOrderHom.monotone hq)

variable (k A)

/-- The k-fold bar construction of an additive commutative monoid `A`, as a k-uple simplicial
set: its multi-simplices of shape `m` are the box functions on the grid of shape `m`, and a
morphism of multi-indices acts by substitution in both vertices. For `k = 0` it is the set `A`,
and for `k = 1` it is the nerve of `A` regarded as a category with one object. -/
def barSet : (Fin k → SimplexCategory)ᵒᵖ ⥤ Type u where
  obj m := {f : GridVertex m.unop → GridVertex m.unop → A // IsBoxFunction A f}
  map θ := TypeCat.ofHom fun f => ⟨_, f.2.comp_map θ.unop⟩

variable {k A}

/-- Subtract `s` from the coordinates of a grid vertex and clamp the result to the grid of
shape `m'`. When `m'` sits in `m` as the box with lowest corner `s`, this is the retraction of
the grid onto that box. -/
def GridVertex.retract {m : Fin k → SimplexCategory} (m' : Fin k → SimplexCategory)
    (s : Fin k → ℕ) (p : GridVertex m) : GridVertex m' :=
  fun j => ⟨min ((p j : ℕ) - s j) (m' j).len, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The retraction is monotone in each coordinate. -/
theorem GridVertex.retract_mono {m : Fin k → SimplexCategory} (m' : Fin k → SimplexCategory)
    (s : Fin k → ℕ) {p q : GridVertex m} {j : Fin k} (h : q j ≤ p j) :
    GridVertex.retract m' s q j ≤ GridVertex.retract m' s p j := by
  have h' : (q j : ℕ) ≤ p j := h
  show min ((q j : ℕ) - s j) (m' j).len ≤ min ((p j : ℕ) - s j) (m' j).len
  omega

/-- The retraction commutes with changing one coordinate of a grid vertex. -/
theorem GridVertex.retract_update {m : Fin k → SimplexCategory} (m' : Fin k → SimplexCategory)
    (s : Fin k → ℕ) (p : GridVertex m) (i : Fin k) (y : Fin ((m i).len + 1)) :
    GridVertex.retract m' s (Function.update p i y) =
      Function.update (GridVertex.retract m' s p) i
        ⟨min ((y : ℕ) - s i) (m' i).len, Nat.lt_succ_of_le (min_le_right _ _)⟩ := by
  funext j
  by_cases h : j = i
  · subst h
    simp [GridVertex.retract]
  · simp [GridVertex.retract, Function.update_of_ne h]

/-- The sum of two box functions on two grids, each read through a retraction of a third grid,
is a box function on the third grid. -/
theorem IsBoxFunction.glue {m m₁ m₂ : Fin k → SimplexCategory} (s₁ s₂ : Fin k → ℕ)
    {f₁ : GridVertex m₁ → GridVertex m₁ → A} {f₂ : GridVertex m₂ → GridVertex m₂ → A}
    (hf₁ : IsBoxFunction A f₁) (hf₂ : IsBoxFunction A f₂) :
    IsBoxFunction A fun p q : GridVertex m =>
      f₁ (GridVertex.retract m₁ s₁ p) (GridVertex.retract m₁ s₁ q) +
        f₂ (GridVertex.retract m₂ s₂ p) (GridVertex.retract m₂ s₂ q) := by
  refine ⟨fun p q ⟨i, hi⟩ => ?_, fun i p q y hp hq => ?_⟩
  · beta_reduce
    rw [hf₁.1 _ _ ⟨i, GridVertex.retract_mono m₁ s₁ hi⟩,
      hf₂.1 _ _ ⟨i, GridVertex.retract_mono m₂ s₂ hi⟩, add_zero]
  · beta_reduce
    have hp' : p i ≤ Function.update p i y i := by simpa using hp
    have hq' : Function.update p i y i ≤ q i := by simpa using hq
    rw [GridVertex.retract_update, GridVertex.retract_update, GridVertex.retract_update,
      GridVertex.retract_update]
    have e₁ := hf₁.2 i (GridVertex.retract m₁ s₁ p) (GridVertex.retract m₁ s₁ q)
      ⟨min ((y : ℕ) - s₁ i) (m₁ i).len, Nat.lt_succ_of_le (min_le_right _ _)⟩
      (by simpa [GridVertex.retract] using GridVertex.retract_mono m₁ s₁ hp')
      (by simpa [GridVertex.retract] using GridVertex.retract_mono m₁ s₁ hq')
    have e₂ := hf₂.2 i (GridVertex.retract m₂ s₂ p) (GridVertex.retract m₂ s₂ q)
      ⟨min ((y : ℕ) - s₂ i) (m₂ i).len, Nat.lt_succ_of_le (min_le_right _ _)⟩
      (by simpa [GridVertex.retract] using GridVertex.retract_mono m₂ s₂ hp')
      (by simpa [GridVertex.retract] using GridVertex.retract_mono m₂ s₂ hq')
    rw [e₁, e₂, add_add_add_comm]

/-- A box function splits along the hyperplane through any vertex `y` in direction `i`: its
value on a box is the sum of the values on the parts of the box below and above `y`. -/
theorem IsBoxFunction.split {m : Fin k → SimplexCategory}
    {f : GridVertex m → GridVertex m → A} (hf : IsBoxFunction A f) (i : Fin k)
    (y : Fin ((m i).len + 1)) (p q : GridVertex m) :
    f p q = f (Function.update p i (min (p i) y)) (Function.update q i (min (q i) y)) +
      f (Function.update p i (max (p i) y)) (Function.update q i (max (q i) y)) := by
  by_cases hqy : q i < y
  · have h2 : f (Function.update p i (max (p i) y)) (Function.update q i (max (q i) y)) = 0 :=
      hf.1 _ _ ⟨i, by simp [max_eq_right hqy.le]⟩
    rw [h2, add_zero, min_eq_left hqy.le, Function.update_eq_self]
    by_cases hpy : p i ≤ y
    · rw [min_eq_left hpy, Function.update_eq_self]
    · rw [hf.1 p q ⟨i, (hqy.trans (not_le.1 hpy)).le⟩]
      exact (hf.1 _ _ ⟨i, by simp [min_eq_right (not_le.1 hpy).le, hqy.le]⟩).symm
  · have hyq : y ≤ q i := not_lt.1 hqy
    rw [max_eq_left hyq, Function.update_eq_self, min_eq_right hyq]
    by_cases hpy : p i ≤ y
    · rw [min_eq_left hpy, Function.update_eq_self, max_eq_right hpy]
      exact hf.2 i p q y hpy hyq
    · have hyp : y ≤ p i := (not_le.1 hpy).le
      rw [min_eq_right hyp, max_eq_left hyp, Function.update_eq_self]
      have h1 : f (Function.update p i y) (Function.update q i y) = 0 :=
        hf.1 _ _ ⟨i, by simp⟩
      rw [h1, zero_add]

/-- A multi-simplex of the bar construction is determined by its two parts. Let `m₁` and `m₂`
be two grids that sit in the grid `m` as the parts below and above the height `a` in direction
`i`. Then the value of a multi-simplex of shape `m` on a box is the sum of the values of its two
restrictions on the retracted boxes. -/
theorem barSet.apply_eq_add {m m₁ m₂ : Fin k → SimplexCategory} (ι₁ : m₁ ⟶ m)
    (ι₂ : m₂ ⟶ m) (i : Fin k) (a : ℕ)
    (h₁ : ∀ (j : Fin k) (x : Fin ((m₁ j).len + 1)), ((ι₁ j).toOrderHom x : ℕ) = x)
    (h₂ : ∀ (j : Fin k) (x : Fin ((m₂ j).len + 1)),
      ((ι₂ j).toOrderHom x : ℕ) = x + if j = i then a else 0)
    (hl₁ : ∀ j : Fin k, (m₁ j).len = if j = i then a else (m j).len)
    (hl₂ : ∀ j : Fin k, (m₂ j).len + (if j = i then a else 0) = (m j).len)
    (x : (barSet k A).obj (op m)) (p q : GridVertex m) :
    x.1 p q =
      ((barSet k A).map ι₁.op x).1 (GridVertex.retract m₁ (fun _ => 0) p)
          (GridVertex.retract m₁ (fun _ => 0) q) +
        ((barSet k A).map ι₂.op x).1
          (GridVertex.retract m₂ (fun j => if j = i then a else 0) p)
          (GridVertex.retract m₂ (fun j => if j = i then a else 0) q) := by
  have hia : (m₁ i).len = a := by simpa using hl₁ i
  have hib : (m₂ i).len + a = (m i).len := by simpa using hl₂ i
  let Y : Fin ((m i).len + 1) := ⟨a, by omega⟩
  have e₁ : ∀ p : GridVertex m,
      GridVertex.map ι₁ (GridVertex.retract m₁ (fun _ => 0) p) =
        Function.update p i (min (p i) Y) := by
    intro p
    funext j
    apply Fin.ext
    have hp := (p j).2
    have hj := hl₁ j
    have := h₁ j (GridVertex.retract m₁ (fun _ => 0) p j)
    by_cases h : j = i
    · subst h
      rw [Function.update_self, Fin.coe_min]
      simp only [GridVertex.retract, GridVertex.map, if_true] at this hj ⊢
      show ((ι₁ j).toOrderHom _ : ℕ) = min (p j : ℕ) a
      omega
    · rw [Function.update_of_ne h]
      simp only [GridVertex.retract, GridVertex.map, if_neg h] at this hj ⊢
      omega
  have e₂ : ∀ p : GridVertex m,
      GridVertex.map ι₂ (GridVertex.retract m₂ (fun j => if j = i then a else 0) p) =
        Function.update p i (max (p i) Y) := by
    intro p
    funext j
    apply Fin.ext
    have hp := (p j).2
    have hj := hl₂ j
    have := h₂ j (GridVertex.retract m₂ (fun j => if j = i then a else 0) p j)
    by_cases h : j = i
    · subst h
      rw [Function.update_self, Fin.coe_max]
      simp only [GridVertex.retract, GridVertex.map, if_true] at this hj ⊢
      show ((ι₂ j).toOrderHom _ : ℕ) = max (p j : ℕ) a
      omega
    · rw [Function.update_of_ne h]
      simp only [GridVertex.retract, GridVertex.map, if_neg h] at this hj ⊢
      omega
  show x.1 p q = x.1 (GridVertex.map ι₁ (GridVertex.retract m₁ _ p))
      (GridVertex.map ι₁ (GridVertex.retract m₁ _ q)) +
    x.1 (GridVertex.map ι₂ (GridVertex.retract m₂ _ p))
      (GridVertex.map ι₂ (GridVertex.retract m₂ _ q))
  rw [e₁, e₁, e₂, e₂]
  exact x.2.split i Y p q

/-- Gluing in the bar construction. Let `m₁` and `m₂` be two grids that sit in the grid `m` as
the parts below and above the height `a` in direction `i`: the first by the inclusion of
coordinates, the second by the shift of the `i`-th coordinate by `a`. Then every pair of
multi-simplices of shapes `m₁` and `m₂` is the pair of restrictions of exactly one
multi-simplex of shape `m`. -/
theorem barSet.existsUnique_glue {m m₁ m₂ : Fin k → SimplexCategory} (ι₁ : m₁ ⟶ m)
    (ι₂ : m₂ ⟶ m) (i : Fin k) (a : ℕ)
    (h₁ : ∀ (j : Fin k) (x : Fin ((m₁ j).len + 1)), ((ι₁ j).toOrderHom x : ℕ) = x)
    (h₂ : ∀ (j : Fin k) (x : Fin ((m₂ j).len + 1)),
      ((ι₂ j).toOrderHom x : ℕ) = x + if j = i then a else 0)
    (hl₁ : ∀ j : Fin k, (m₁ j).len = if j = i then a else (m j).len)
    (hl₂ : ∀ j : Fin k, (m₂ j).len + (if j = i then a else 0) = (m j).len)
    (y : (barSet k A).obj (op m₁)) (z : (barSet k A).obj (op m₂)) :
    ∃! x : (barSet k A).obj (op m),
      (barSet k A).map ι₁.op x = y ∧ (barSet k A).map ι₂.op x = z := by
  have hia : (m₁ i).len = a := by simpa using hl₁ i
  have hib : (m₂ i).len + a = (m i).len := by simpa using hl₂ i
  -- the retractions undo the inclusions
  have r₁ : ∀ p : GridVertex m₁,
      GridVertex.retract m₁ (fun _ => 0) (GridVertex.map ι₁ p) = p := by
    intro p
    funext j
    apply Fin.ext
    have hp := (p j).2
    have := h₁ j (p j)
    simp only [GridVertex.retract, GridVertex.map]
    omega
  have r₂ : ∀ p : GridVertex m₂,
      GridVertex.retract m₂ (fun j => if j = i then a else 0) (GridVertex.map ι₂ p) = p := by
    intro p
    funext j
    apply Fin.ext
    have hp := (p j).2
    have := h₂ j (p j)
    simp only [GridVertex.retract, GridVertex.map]
    omega
  -- the cross terms vanish
  have c₁ : ∀ p q : GridVertex m₁,
      z.1 (GridVertex.retract m₂ (fun j => if j = i then a else 0) (GridVertex.map ι₁ p))
        (GridVertex.retract m₂ (fun j => if j = i then a else 0) (GridVertex.map ι₁ q)) = 0 := by
    intro p q
    refine z.2.1 _ _ ⟨i, ?_⟩
    have hq := (q i).2
    have := h₁ i (q i)
    show (GridVertex.retract m₂ _ (GridVertex.map ι₁ q) i : ℕ) ≤
      (GridVertex.retract m₂ _ (GridVertex.map ι₁ p) i : ℕ)
    simp only [GridVertex.retract, GridVertex.map, if_true]
    omega
  have c₂ : ∀ p q : GridVertex m₂,
      y.1 (GridVertex.retract m₁ (fun _ => 0) (GridVertex.map ι₂ p))
        (GridVertex.retract m₁ (fun _ => 0) (GridVertex.map ι₂ q)) = 0 := by
    intro p q
    refine y.2.1 _ _ ⟨i, ?_⟩
    have h2p := h₂ i (p i)
    have h2q := h₂ i (q i)
    rw [if_pos rfl] at h2p h2q
    show (GridVertex.retract m₁ _ (GridVertex.map ι₂ q) i : ℕ) ≤
      (GridVertex.retract m₁ _ (GridVertex.map ι₂ p) i : ℕ)
    simp only [GridVertex.retract, GridVertex.map]
    omega
  refine ⟨⟨_, IsBoxFunction.glue (m := m) (fun _ => 0) (fun j => if j = i then a else 0)
    y.2 z.2⟩, ⟨?_, ?_⟩, ?_⟩
  · apply Subtype.ext
    funext p q
    show y.1 (GridVertex.retract m₁ _ (GridVertex.map ι₁ p))
        (GridVertex.retract m₁ _ (GridVertex.map ι₁ q)) +
      z.1 (GridVertex.retract m₂ _ (GridVertex.map ι₁ p))
        (GridVertex.retract m₂ _ (GridVertex.map ι₁ q)) = y.1 p q
    rw [r₁, r₁, c₁, add_zero]
  · apply Subtype.ext
    funext p q
    show y.1 (GridVertex.retract m₁ _ (GridVertex.map ι₂ p))
        (GridVertex.retract m₁ _ (GridVertex.map ι₂ q)) +
      z.1 (GridVertex.retract m₂ _ (GridVertex.map ι₂ p))
        (GridVertex.retract m₂ _ (GridVertex.map ι₂ q)) = z.1 p q
    rw [r₂, r₂, c₂, zero_add]
  · rintro x' ⟨rfl, rfl⟩
    apply Subtype.ext
    funext p q
    exact barSet.apply_eq_add ι₁ ι₂ i a h₁ h₂ hl₁ hl₂ x' p q


/-! ### Slices in one direction -/

/-- Equal endofunctors of the simplex category act in the same way on vertices, read as natural
numbers. -/
theorem val_map_congr {H F : SimplexCategory ⥤ SimplexCategory} (e : H = F)
    {x y : SimplexCategory} (g : x ⟶ y) (v : Fin ((H.obj x).len + 1))
    (v' : Fin ((F.obj x).len + 1)) (hv : (v : ℕ) = v') :
    ((H.map g).toOrderHom v : ℕ) = ((F.map g).toOrderHom v' : ℕ) := by
  subst e
  rw [Fin.ext hv]

/-- The entries of the multi-index obtained by inserting `x` at place `i` of `m`. -/
theorem sliceFunctor_len (i : Fin k) (m : Fin k → SimplexCategory) (x : SimplexCategory)
    (j : Fin k) :
    ((sliceFunctor i m).obj x j).len = if j = i then x.len else (m j).len := by
  show ((if j = i then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj (m j)).obj x).len
    = _
  split <;> rfl

/-- Away from place `i` the slice functor sends every morphism to an identity. -/
theorem sliceFunctor_map_val_of_ne (i : Fin k) (m : Fin k → SimplexCategory)
    {x y : SimplexCategory} (g : x ⟶ y) {j : Fin k} (h : j ≠ i)
    (v : Fin (((sliceFunctor i m).obj x j).len + 1)) :
    ((((sliceFunctor i m).map g) j).toOrderHom v : ℕ) = v := by
  have e : (if j = i then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj (m j)) =
      (Functor.const SimplexCategory).obj (m j) := if_neg h
  have hl : ((sliceFunctor i m).obj x j).len = (m j).len := by
    rw [sliceFunctor_len, if_neg h]
  exact val_map_congr e g v ⟨v, hl ▸ v.2⟩ rfl

/-- At place `i` the slice functor sends a morphism to itself. -/
theorem sliceFunctor_map_val_self (i : Fin k) (m : Fin k → SimplexCategory)
    {x y : SimplexCategory} (g : x ⟶ y)
    (v : Fin (((sliceFunctor i m).obj x i).len + 1)) (hv : (v : ℕ) < x.len + 1) :
    ((((sliceFunctor i m).map g) i).toOrderHom v : ℕ) = (g.toOrderHom ⟨v, hv⟩ : ℕ) := by
  have e : (if i = i then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj (m i)) =
      𝟭 SimplexCategory := if_pos rfl
  exact val_map_congr e g v ⟨v, hv⟩ rfl



variable (A)

/-- The inclusion of a subinterval shifts vertices by the start of the subinterval. -/
theorem subinterval_val {n : ℕ} (j l : ℕ) (h : j + l ≤ n) (v : Fin (l + 1)) :
    (((SimplexCategory.subinterval j l h : ⦋l⦌ ⟶ ⦋n⦌).toOrderHom v : Fin (n + 1)) : ℕ) = v + j :=
  rfl

/-- In the slice of multi-indices in direction `i`, the inclusion of the front `a`-face of an
`(a + b)`-simplex does not move the vertices. -/
theorem sliceFunctor_map_front_val (i : Fin k) (m : Fin k → SimplexCategory) (a b : ℕ)
    (j : Fin k) (v : Fin (((sliceFunctor i m).obj ⦋a⦌ j).len + 1)) :
    ((((sliceFunctor i m).map
      (SimplexCategory.subinterval (n := a + b) 0 a (by omega))) j).toOrderHom v : ℕ) = v := by
  by_cases h : j = i
  · subst h
    have hl : ((sliceFunctor j m).obj ⦋a⦌ j).len = a := by
      rw [sliceFunctor_len, if_pos rfl]
    have hv : (v : ℕ) < a + 1 := by
      have := v.2
      omega
    rw [sliceFunctor_map_val_self j m _ v hv, subinterval_val]
    rfl
  · exact sliceFunctor_map_val_of_ne i m _ h v

/-- In the slice of multi-indices in direction `i`, the inclusion of the back `b`-face of an
`(a + b)`-simplex shifts the vertices in direction `i` by `a` and does not move the others. -/
theorem sliceFunctor_map_back_val (i : Fin k) (m : Fin k → SimplexCategory) (a b : ℕ)
    (j : Fin k) (v : Fin (((sliceFunctor i m).obj ⦋b⦌ j).len + 1)) :
    ((((sliceFunctor i m).map
      (SimplexCategory.subinterval (n := a + b) a b le_rfl)) j).toOrderHom v : ℕ) =
        v + if j = i then a else 0 := by
  by_cases h : j = i
  · subst h
    have hl : ((sliceFunctor j m).obj ⦋b⦌ j).len = b := by
      rw [sliceFunctor_len, if_pos rfl]
    have hv : (v : ℕ) < b + 1 := by
      have := v.2
      omega
    rw [sliceFunctor_map_val_self j m _ v hv, subinterval_val, if_pos rfl]
  · rw [sliceFunctor_map_val_of_ne i m _ h v, if_neg h, add_zero]

/-- The shape of the front `a`-face in the slice of multi-indices in direction `i`. -/
theorem sliceFunctor_len_front (i : Fin k) (m : Fin k → SimplexCategory) (a b : ℕ) (j : Fin k) :
    ((sliceFunctor i m).obj ⦋a⦌ j).len =
      if j = i then a else ((sliceFunctor i m).obj ⦋a + b⦌ j).len := by
  rw [sliceFunctor_len, sliceFunctor_len]
  split <;> rfl

/-- The shape of the back `b`-face in the slice of multi-indices in direction `i`. -/
theorem sliceFunctor_len_back (i : Fin k) (m : Fin k → SimplexCategory) (a b : ℕ) (j : Fin k) :
    ((sliceFunctor i m).obj ⦋b⦌ j).len + (if j = i then a else 0) =
      ((sliceFunctor i m).obj ⦋a + b⦌ j).len := by
  rw [sliceFunctor_len, sliceFunctor_len]
  split
  · exact Nat.add_comm _ _
  · rfl

/-- In each direction of the bar construction, with the other indices fixed, an `a`-simplex and
a `b`-simplex are the front and the back face of exactly one `(a + b)`-simplex. -/
theorem barSet_slice_existsUnique_glue (i : Fin k) (m : Fin k → SimplexCategory) (a b : ℕ)
    (y : ((sliceFunctor i m).op ⋙ barSet k A).obj (op ⦋a⦌))
    (z : ((sliceFunctor i m).op ⋙ barSet k A).obj (op ⦋b⦌)) :
    ∃! x : ((sliceFunctor i m).op ⋙ barSet k A).obj (op ⦋a + b⦌),
      ((sliceFunctor i m).op ⋙ barSet k A).map
          (SimplexCategory.subinterval (n := a + b) 0 a (by omega)).op x = y ∧
        ((sliceFunctor i m).op ⋙ barSet k A).map
          (SimplexCategory.subinterval (n := a + b) a b le_rfl).op x = z :=
  barSet.existsUnique_glue
    ((sliceFunctor i m).map (SimplexCategory.subinterval (n := a + b) 0 a (by omega)))
    ((sliceFunctor i m).map (SimplexCategory.subinterval (n := a + b) a b le_rfl)) i a
    (sliceFunctor_map_front_val i m a b) (sliceFunctor_map_back_val i m a b)
    (sliceFunctor_len_front i m a b) (sliceFunctor_len_back i m a b) y z



/-- Each slice of the bar construction in one direction is a strict Segal simplicial set. -/
theorem barSet_slice_isStrictSegal (i : Fin k) (m : Fin k → SimplexCategory) :
    SSet.IsStrictSegal ((sliceFunctor i m).op ⋙ barSet k A : SSet.{u}) := by
  rw [isStrictSegal_iff_forall_isPullback]
  intro a b
  rw [isPullback_glue_iff]
  intro y z _
  exact barSet_slice_existsUnique_glue A i m a b y z

/-! ### Degenerate grids and the unit cube -/

/-- The multi-simplex of any shape all of whose labels are zero. -/
def barSet.zero (m : Fin k → SimplexCategory) : (barSet k A).obj (op m) :=
  ⟨fun _ _ => 0, fun _ _ _ => rfl, fun _ _ _ _ _ _ => (add_zero 0).symm⟩

variable {A}

/-- A grid with no cells in some direction carries only the zero labelling. -/
theorem barSet.eq_zero_of_len_eq_zero {m : Fin k → SimplexCategory} {i : Fin k}
    (h : (m i).len = 0) (f : (barSet k A).obj (op m)) : f = barSet.zero A m := by
  apply Subtype.ext
  funext p q
  refine f.2.1 p q ⟨i, ?_⟩
  have hq : (q i : ℕ) < (m i).len + 1 := (q i).2
  show (q i : ℕ) ≤ (p i : ℕ)
  omega

/-- The freezing functor at place `i` puts `0` at place `i`. -/
theorem freezeFunctor_len_self (i : Fin k) (m : Fin k → SimplexCategory)
    (x : Fin k → SimplexCategory) : ((freezeFunctor i m).obj x i).len = 0 := by
  show ((if i < i then (Functor.const (Fin k → SimplexCategory)).obj (m i)
    else if i = i then (Functor.const (Fin k → SimplexCategory)).obj ⦋0⦌
    else Pi.eval (fun _ : Fin k => SimplexCategory) i).obj x).len = 0
  rw [if_neg (lt_irrefl i), if_pos rfl]
  rfl

variable (A)

/-- The labelling of the unit cube with label `a`. -/
def barSet.ofCube (a : A) : (barSet k A).obj (op fun _ => ⦋1⦌) :=
  ⟨fun p q => if ∀ i, p i < q i then a else 0, by
    refine ⟨fun p q ⟨i, hi⟩ => if_neg fun h => absurd (h i) (not_lt.2 hi), ?_⟩
    intro i p q y hp hq
    have hy : y = p i ∨ y = q i := by
      have h1 : (p i : ℕ) ≤ y := hp
      have h2 : (y : ℕ) ≤ q i := hq
      have h3 : (q i : ℕ) < 1 + 1 := (q i).2
      rcases Nat.lt_or_ge (p i : ℕ) y with h | h
      · right
        apply Fin.ext
        omega
      · left
        apply Fin.ext
        omega
    beta_reduce
    rcases hy with rfl | rfl
    · rw [Function.update_eq_self]
      have : ¬ ∀ j, p j < Function.update q i (p i) j := fun h => by
        have := h i
        simp at this
      rw [if_neg this, zero_add]
    · rw [Function.update_eq_self]
      have : ¬ ∀ j, Function.update p i (q i) j < q j := fun h => by
        have := h i
        simp at this
      rw [if_neg this, add_zero]⟩

/-- The multi-simplices of the bar construction on the unit cube are the elements of `A`: a
labelling of the single cell is its label, the value on the pair of opposite corners. -/
def barSet.cubeEquiv : (barSet k A).obj (op fun _ => ⦋1⦌) ≃ A where
  toFun f := f.1 (fun _ => 0) (fun _ => 1)
  invFun := barSet.ofCube A
  left_inv f := by
    apply Subtype.ext
    funext p q
    show (if ∀ i, p i < q i then f.1 (fun _ => 0) (fun _ => 1) else 0) = f.1 p q
    split
    · rename_i h
      have hp : p = fun _ => 0 := by
        funext i
        apply Fin.ext
        have h1 : (p i : ℕ) < q i := h i
        have h3 : (q i : ℕ) < 1 + 1 := (q i).2
        show (p i : ℕ) = 0
        omega
      have hq : q = fun _ => 1 := by
        funext i
        apply Fin.ext
        have h1 : (p i : ℕ) < q i := h i
        have h3 : (q i : ℕ) < 1 + 1 := (q i).2
        show (q i : ℕ) = 1
        omega
      rw [hp, hq]
    · rename_i h
      simp only [not_forall, not_lt] at h
      obtain ⟨i, hi⟩ := h
      exact (f.2.1 p q ⟨i, hi⟩).symm
  right_inv a := by
    show (if ∀ i : Fin k, (0 : Fin 2) < 1 then a else 0) = a
    rw [if_pos fun _ => by decide]

end HigherCat
