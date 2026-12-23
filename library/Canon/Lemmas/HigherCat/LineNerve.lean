import Canon.Lemmas.HigherCat.OrderedMonoidNerve

/-!
# The double nerve of the lines graded by a monoid

Let `A` be a monoid. The one-dimensional vector spaces over the field with two elements that are
graded by `A`, one line for each degree `a` in `A`, form a monoidal category: the tensor product
multiplies the degrees, and a linear map preserving the grading between the lines of degrees `a`
and `b` is the scalar `0` or, when `a = b`, also the scalar `1`. As a 2-category with one object
it has the elements of `A` as 1-morphisms and these scalars as 2-morphisms. It is not thin:
between any two 1-morphisms there is the zero map, and every 1-morphism has two endomorphisms.

This file builds the double nerve `HigherCat.lineNerve A` of this 2-category, a bisimplicial
space with discrete levels, and computes adjunctions in it. Zero maps never satisfy a triangle
identity, so the line of degree `x` is left adjoint to the line of degree `y` exactly when
`x * y = 1` and `y * x = 1`, although a 2-morphism from the unit to `x * y` and one from `y * x`
to the unit exist for all `x` and `y`. It serves as a test object for notions defined on
bisimplicial spaces in which the triangle identities carry content.

## Main definitions

* `HigherCat.LineCell A k l`: chains of `l` composable morphisms between `k`-tuples of lines.
* `HigherCat.lineNerve A`: the double nerve.
* `HigherCat.lineNerve.coeff u`: the scalar of an arrow of the homotopy category of a row.

## Main results

* `HigherCat.lineNerve.cell_iff`: a 4-simplex of the double nerve presents an adjunction exactly
  when the degrees of its edges are inverse to each other.
* `HigherCat.lineNerve.exists_simplex_edges_iff`: adjoint pairs of the double nerve are the
  pairs of lines with inverse degrees.
* `HigherCat.lineNerve.exists_src_tgt`: there is an arrow, the zero map, between any two points
  of a row.
* `HigherCat.lineNerve.exists_pair`: two maps between lines are the members of a map between pairs
  of lines.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

section LineCell

variable (A : Type u) [Monoid A]

/-- A chain of `l` composable morphisms between `k`-tuples of lines graded by a monoid `A`,
over the field with two elements: the simplices of the nerve of the `k`-fold product of the
category of graded lines.

The `k`-tuple number `i` of the chain is recorded by the degrees `obj p q i` of the tensor
products of its entries number `p + 1, …, q`, which are `1` for `q ≤ p` and multiply along
`p ≤ q ≤ r`. The morphism from the `k`-tuple number `i` to the `k`-tuple number `j` is recorded
by the scalars `coeff p q i j` of its tensor products, with `true` for the scalar `1` and
`false` for the scalar `0`: they are `true` for `q ≤ p` or `j ≤ i`, they multiply under tensor
products and under composition, and a map with scalar `1` joins lines of the same degree. -/
@[ext]
structure LineCell (k l : ℕ) where
  /-- The degree of the tensor product of the entries number `p + 1, …, q` of the `k`-tuple
  number `i`. -/
  obj : Fin (k + 1) → Fin (k + 1) → Fin (l + 1) → A
  /-- The scalar of the map from the `k`-tuple number `i` to the `k`-tuple number `j`, on the
  tensor product of the entries number `p + 1, …, q`: `true` for `1` and `false` for `0`. -/
  coeff : Fin (k + 1) → Fin (k + 1) → Fin (l + 1) → Fin (l + 1) → Bool
  obj_of_le : ∀ p q i, q ≤ p → obj p q i = 1
  obj_mul_obj : ∀ p q r i, p ≤ q → q ≤ r → obj p q i * obj q r i = obj p r i
  coeff_of_le_left : ∀ p q i j, q ≤ p → coeff p q i j = true
  coeff_of_le_right : ∀ p q i j, j ≤ i → coeff p q i j = true
  coeff_and_left : ∀ p q r i j, p ≤ q → q ≤ r → (coeff p q i j && coeff q r i j) = coeff p r i j
  coeff_and_right : ∀ p q i j h, i ≤ j → j ≤ h →
    (coeff p q i j && coeff p q j h) = coeff p q i h
  obj_eq_of_coeff : ∀ p q i j, i ≤ j → coeff p q i j = true → obj p q i = obj p q j

variable {A}

/-- Restriction of a chain of morphisms between tuples of graded lines along monotone maps, of
the places of the tuples and of the members of the chain. -/
def LineCell.reindex {k k' l l' : ℕ} (θ : Fin (k' + 1) →o Fin (k + 1))
    (ψ : Fin (l' + 1) →o Fin (l + 1)) (c : LineCell A k l) : LineCell A k' l' where
  obj p q i := c.obj (θ p) (θ q) (ψ i)
  coeff p q i j := c.coeff (θ p) (θ q) (ψ i) (ψ j)
  obj_of_le _ _ _ h := c.obj_of_le _ _ _ (θ.monotone h)
  obj_mul_obj _ _ _ _ h h' := c.obj_mul_obj _ _ _ _ (θ.monotone h) (θ.monotone h')
  coeff_of_le_left _ _ _ _ h := c.coeff_of_le_left _ _ _ _ (θ.monotone h)
  coeff_of_le_right _ _ _ _ h := c.coeff_of_le_right _ _ _ _ (ψ.monotone h)
  coeff_and_left _ _ _ _ _ h h' := c.coeff_and_left _ _ _ _ _ (θ.monotone h) (θ.monotone h')
  coeff_and_right _ _ _ _ _ h h' := c.coeff_and_right _ _ _ _ _ (ψ.monotone h) (ψ.monotone h')
  obj_eq_of_coeff _ _ _ _ h hc := c.obj_eq_of_coeff _ _ _ _ (ψ.monotone h) hc

variable (A)

/-- The nerve of the category of `k`-tuples of lines graded by a monoid. -/
def lineRow (k : ℕ) : SSet.{u} where
  obj l := LineCell A k l.unop.len
  map ψ := ↾fun c => c.reindex OrderHom.id ψ.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map between the nerves of the categories of tuples of graded lines induced by a
monotone map of places: it tensors adjacent entries, inserts unit lines and omits entries. -/
def lineRow.map {k k' : ℕ} (θ : Fin (k' + 1) →o Fin (k + 1)) : lineRow A k ⟶ lineRow A k' where
  app _ := ↾fun c => c.reindex θ OrderHom.id
  naturality _ _ _ := rfl

/-- The double nerve of the 2-category with one object given by the lines graded by a monoid
`A`, over the field with two elements: its 1-morphisms are the elements of `A`, composed by
multiplication, and its 2-morphisms from `a` to `b` are the scalars `0` and, when `a = b`, `1`.
The level `(k, l)` of this bisimplicial space is the discrete space of chains of `l` composable
morphisms between `k`-tuples of lines. Its first direction composes 1-morphisms and its second
direction composes 2-morphisms. -/
def lineNerve : SimplicialObject (SimplicialObject SSet.{u}) where
  obj k := lineRow A k.unop.len ⋙ discrete
  map θ := Functor.whiskerRight (lineRow.map A θ.unop.toOrderHom) discrete
  map_id _ := rfl
  map_comp _ _ := rfl

end LineCell

section Points

variable {A : Type u} [Monoid A]

/-- The degree of the composite from the vertex `p` to the vertex `q` of a point of the row `k`
of the double nerve of graded lines, a chain of `k` composable 1-morphisms. -/
def lineNerve.entry {k : ℕ} (ω : (((lineNerve A) _⦋k⦌) _⦋0⦌) _⦋0⦌) (p q : Fin (k + 1)) : A :=
  (show LineCell A k 0 from ω).obj p q 0

/-- The degrees of a chain of 1-morphisms are `1` from a vertex to an earlier one. -/
theorem lineNerve.entry_of_le {k : ℕ} (ω : (((lineNerve A) _⦋k⦌) _⦋0⦌) _⦋0⦌) {p q : Fin (k + 1)}
    (h : q ≤ p) : lineNerve.entry ω p q = 1 :=
  (show LineCell A k 0 from ω).obj_of_le p q 0 h

/-- The degrees of a chain of 1-morphisms multiply along the chain. -/
theorem lineNerve.entry_mul_entry {k : ℕ} (ω : (((lineNerve A) _⦋k⦌) _⦋0⦌) _⦋0⦌)
    {p q r : Fin (k + 1)} (h : p ≤ q) (h' : q ≤ r) :
    lineNerve.entry ω p q * lineNerve.entry ω q r = lineNerve.entry ω p r :=
  (show LineCell A k 0 from ω).obj_mul_obj p q r 0 h h'

/-- A point of a row of the double nerve of graded lines is determined by its degrees. -/
theorem lineNerve.ext_point {k : ℕ} {ω ω' : (((lineNerve A) _⦋k⦌) _⦋0⦌) _⦋0⦌}
    (h : ∀ p q, lineNerve.entry ω p q = lineNerve.entry ω' p q) : ω = ω' := by
  refine LineCell.ext (k := k) (l := 0) (x := ω) (y := ω') ?_ ?_
  · funext p q i
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact h p q
  · funext p q i j
    have hji : j ≤ i := ((Fin.fin_one_eq_zero j).trans (Fin.fin_one_eq_zero i).symm).le
    exact ((show LineCell A k 0 from ω).coeff_of_le_right p q i j hji).trans
      ((show LineCell A k 0 from ω').coeff_of_le_right p q i j hji).symm

/-- A 1-morphism of the double nerve of graded lines is determined by its degree. -/
theorem lineNerve.ext_one {f f' : (((lineNerve A) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : lineNerve.entry f 0 1 = lineNerve.entry f' 0 1) : f = f' := by
  apply lineNerve.ext_point
  intro p q
  fin_cases p <;> fin_cases q
  · exact (lineNerve.entry_of_le f (p := 0) (q := 0) le_rfl).trans
      (lineNerve.entry_of_le f' (p := 0) (q := 0) le_rfl).symm
  · exact h
  · exact (lineNerve.entry_of_le f (p := 1) (q := 0) (by decide)).trans
      (lineNerve.entry_of_le f' (p := 1) (q := 0) (by decide)).symm
  · exact (lineNerve.entry_of_le f (p := 1) (q := 1) le_rfl).trans
      (lineNerve.entry_of_le f' (p := 1) (q := 1) le_rfl).symm

/-- A composable pair of 1-morphisms of the double nerve of graded lines is determined by the
degrees of its two members. -/
theorem lineNerve.ext_two {t t' : (((lineNerve A) _⦋2⦌) _⦋0⦌) _⦋0⦌}
    (h1 : lineNerve.entry t 0 1 = lineNerve.entry t' 0 1)
    (h2 : lineNerve.entry t 1 2 = lineNerve.entry t' 1 2) : t = t' := by
  apply lineNerve.ext_point
  intro p q
  by_cases hqp : q ≤ p
  · exact (lineNerve.entry_of_le t hqp).trans (lineNerve.entry_of_le t' hqp).symm
  · fin_cases p <;> fin_cases q
    · exact absurd le_rfl hqp
    · exact h1
    · exact (lineNerve.entry_mul_entry t (p := 0) (q := 1) (r := 2) (by decide)
        (by decide)).symm.trans ((congrArg₂ (· * ·) h1 h2).trans
          (lineNerve.entry_mul_entry t' (p := 0) (q := 1) (r := 2) (by decide) (by decide)))
    · exact absurd (by decide) hqp
    · exact absurd le_rfl hqp
    · exact h2
    · exact absurd (by decide) hqp
    · exact absurd (by decide) hqp
    · exact absurd le_rfl hqp

/-- The point of the row `k` of the double nerve of graded lines given by a chain of `k`
composable elements of the monoid. -/
def lineNerve.point {k : ℕ} (m : MonoidChain A k) : (((lineNerve A) _⦋k⦌) _⦋0⦌) _⦋0⦌ :=
  ({ obj := fun p q _ => m.1 p q
     coeff := fun _ _ _ _ => true
     obj_of_le := fun p q _ h => m.2.1 p q h
     obj_mul_obj := fun p q r _ h h' => m.2.2 p q r h h'
     coeff_of_le_left := fun _ _ _ _ _ => rfl
     coeff_of_le_right := fun _ _ _ _ _ => rfl
     coeff_and_left := fun _ _ _ _ _ _ _ => rfl
     coeff_and_right := fun _ _ _ _ _ _ _ => rfl
     obj_eq_of_coeff := fun _ _ _ _ _ _ => rfl } : LineCell A k 0)

/-- The degrees of the point of a chain are the entries of the chain. -/
theorem lineNerve.entry_point {k : ℕ} (m : MonoidChain A k) (p q : Fin (k + 1)) :
    lineNerve.entry (lineNerve.point m) p q = m.1 p q := rfl

/-- The 1-morphism of the double nerve of graded lines given by an element of the monoid: the
line of that degree. -/
def lineNerve.arrow (x : A) : (((lineNerve A) _⦋1⦌) _⦋0⦌) _⦋0⦌ :=
  lineNerve.point (MonoidChain.ofList [x] 1)

/-- The degree of the 1-morphism given by `x` is `x`. -/
theorem lineNerve.entry_arrow (x : A) : lineNerve.entry (lineNerve.arrow x) 0 1 = x :=
  MonoidChain.ofList_one_entry x

/-- Every 1-morphism of the double nerve of graded lines is given by its degree. -/
theorem lineNerve.arrow_entry (f : (((lineNerve A) _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    lineNerve.arrow (lineNerve.entry f 0 1) = f :=
  lineNerve.ext_one (lineNerve.entry_arrow _)

/-- The degree of the edge from `a` to `b` of a simplex, for `a ≤ b`. -/
theorem lineNerve.entry_edgeOf {n : ℕ} (ω : (((lineNerve A) _⦋n⦌) _⦋0⦌) _⦋0⦌)
    {a b : Fin (n + 1)} (hab : a ≤ b) :
    lineNerve.entry (edgeOf (lineNerve A) ω a b) 0 1 = lineNerve.entry ω a b := by
  change lineNerve.entry ω a (a ⊔ b) = lineNerve.entry ω a b
  rw [sup_eq_right.2 hab]

/-- The first degree of the triangle on `a ≤ b ≤ c` of a simplex. -/
theorem lineNerve.entry_triangleOf_zero_one {n : ℕ} (ω : (((lineNerve A) _⦋n⦌) _⦋0⦌) _⦋0⦌)
    {a b : Fin (n + 1)} (c : Fin (n + 1)) (hab : a ≤ b) :
    lineNerve.entry (triangleOf (lineNerve A) ω a b c) 0 1 = lineNerve.entry ω a b := by
  change lineNerve.entry ω a (a ⊔ b) = lineNerve.entry ω a b
  rw [sup_eq_right.2 hab]

/-- The second degree of the triangle on `a ≤ b ≤ c` of a simplex. -/
theorem lineNerve.entry_triangleOf_one_two {n : ℕ} (ω : (((lineNerve A) _⦋n⦌) _⦋0⦌) _⦋0⦌)
    {a b c : Fin (n + 1)} (hab : a ≤ b) (hbc : b ≤ c) :
    lineNerve.entry (triangleOf (lineNerve A) ω a b c) 1 2 = lineNerve.entry ω b c := by
  change lineNerve.entry ω (a ⊔ b) (a ⊔ b ⊔ c) = lineNerve.entry ω b c
  rw [sup_eq_right.2 hab, sup_eq_right.2 hbc]

/-- The degree of the long edge of the triangle on `a ≤ b ≤ c` of a simplex. -/
theorem lineNerve.entry_triangleOf_zero_two {n : ℕ} (ω : (((lineNerve A) _⦋n⦌) _⦋0⦌) _⦋0⦌)
    {a b c : Fin (n + 1)} (hab : a ≤ b) (hbc : b ≤ c) :
    lineNerve.entry (triangleOf (lineNerve A) ω a b c) 0 2 = lineNerve.entry ω a c := by
  change lineNerve.entry ω a (a ⊔ b ⊔ c) = lineNerve.entry ω a c
  rw [sup_eq_right.2 hab, sup_eq_right.2 hbc]

/-- The face of a composable pair opposite to the vertex `0` is its second member. -/
theorem lineNerve.entry_δ_zero (t : (((lineNerve A) _⦋2⦌) _⦋0⦌) _⦋0⦌) :
    lineNerve.entry ((((lineNerve A).δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) t) 0 1 =
      lineNerve.entry t 1 2 := rfl

/-- The face of a composable pair opposite to the vertex `1` is its composite. -/
theorem lineNerve.entry_δ_one (t : (((lineNerve A) _⦋2⦌) _⦋0⦌) _⦋0⦌) :
    lineNerve.entry ((((lineNerve A).δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) t) 0 1 =
      lineNerve.entry t 0 2 := rfl

/-- The face of a composable pair opposite to the vertex `2` is its first member. -/
theorem lineNerve.entry_δ_two (t : (((lineNerve A) _⦋2⦌) _⦋0⦌) _⦋0⦌) :
    lineNerve.entry ((((lineNerve A).δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) t) 0 1 =
      lineNerve.entry t 0 1 := rfl

/-- The identity 1-morphism of the object has degree `1`. -/
theorem lineNerve.entry_σ (x : (((lineNerve A) _⦋0⦌) _⦋0⦌) _⦋0⦌) :
    lineNerve.entry ((((lineNerve A).σ 0).app (op ⦋0⦌)).app (op ⦋0⦌) x) 0 1 = 1 :=
  lineNerve.entry_of_le x (p := 0) (q := 0) le_rfl

end Points

section Arrows

variable {A : Type u} [Monoid A]

/-- If the tensor product of all components of a map between tuples of graded lines has the
scalar `1`, then so has every tensor product of consecutive components. -/
theorem LineCell.coeff_of_coeff_last {k l : ℕ} (c : LineCell A k l) (i j : Fin (l + 1))
    (h : c.coeff 0 (Fin.last k) i j = true) (p q : Fin (k + 1)) : c.coeff p q i j = true := by
  by_cases hqp : q ≤ p
  · exact c.coeff_of_le_left p q i j hqp
  · have h1 := c.coeff_and_left 0 p (Fin.last k) i j (Fin.zero_le p) (Fin.le_last p)
    have h2 := c.coeff_and_left p q (Fin.last k) i j (le_of_not_ge hqp) (Fin.le_last q)
    rw [h, Bool.and_eq_true] at h1
    rw [h1.2, Bool.and_eq_true] at h2
    exact h2.1

/-- The morphism between tuples of graded lines underlying an arrow of the homotopy category of
a row of the double nerve. -/
noncomputable def lineNerve.edge {k : ℕ} (u : HoArrow ((lineNerve A) _⦋k⦌)) :
    (((lineNerve A) _⦋k⦌) _⦋1⦌) _⦋0⦌ :=
  (HoArrow.discreteEquiv (lineRow A k)).symm u

/-- The morphism underlying the arrow of a morphism is that morphism. -/
theorem lineNerve.edge_ofEdge {k : ℕ} (e : (((lineNerve A) _⦋k⦌) _⦋1⦌) _⦋0⦌) :
    lineNerve.edge (HoArrow.ofEdge e) = e :=
  (HoArrow.discreteEquiv (lineRow A k)).symm_apply_apply e

/-- Every arrow of the homotopy category of a row of the double nerve of graded lines is the
arrow of a morphism between tuples of lines. -/
theorem lineNerve.exists_eq_ofEdge {k : ℕ} (u : HoArrow ((lineNerve A) _⦋k⦌)) :
    ∃ e : (((lineNerve A) _⦋k⦌) _⦋1⦌) _⦋0⦌, u = HoArrow.ofEdge e :=
  ⟨lineNerve.edge u, ((HoArrow.discreteEquiv (lineRow A k)).apply_symm_apply u).symm⟩

/-- The scalar of an arrow of the homotopy category of a row of the double nerve of graded
lines: that of the tensor product of all its components, `true` for `1` and `false` for `0`. -/
noncomputable def lineNerve.coeff {k : ℕ} (u : HoArrow ((lineNerve A) _⦋k⦌)) : Bool :=
  (show LineCell A k 1 from lineNerve.edge u).coeff 0 (Fin.last k) 0 1

/-- The scalar of the arrow of a morphism between tuples of lines. -/
theorem lineNerve.coeff_ofEdge {k : ℕ} (e : (((lineNerve A) _⦋k⦌) _⦋1⦌) _⦋0⦌) :
    lineNerve.coeff (HoArrow.ofEdge e) = (show LineCell A k 1 from e).coeff 0 (Fin.last k) 0 1 := by
  rw [lineNerve.coeff, lineNerve.edge_ofEdge]

/-- The scalar of a composite is the product of the scalars. -/
theorem lineNerve.coeff_of_isComposite {k : ℕ} {u v w : HoArrow ((lineNerve A) _⦋k⦌)}
    (h : HoArrow.IsComposite u v w) :
    lineNerve.coeff w = (lineNerve.coeff u && lineNerve.coeff v) := by
  rw [HoArrow.isComposite_iff_exists_triangle
    (hasConstantPaths_discrete ((lineRow A k).obj (op ⦋0⦌)))] at h
  obtain ⟨t, rfl, rfl, rfl⟩ := h
  rw [lineNerve.coeff_ofEdge, lineNerve.coeff_ofEdge, lineNerve.coeff_ofEdge]
  exact ((show LineCell A k 2 from t).coeff_and_right 0 (Fin.last k) 0 1 2 (by decide)
    (by decide)).symm

/-- Identity arrows have the scalar `1`. -/
theorem lineNerve.coeff_id {k : ℕ} (x : (((lineNerve A) _⦋k⦌) _⦋0⦌) _⦋0⦌) :
    lineNerve.coeff (HoArrow.id x) = true := by
  rw [HoArrow.id_eq_ofEdge, lineNerve.coeff_ofEdge]
  exact (show LineCell A k 0 from x).coeff_of_le_right 0 (Fin.last k) 0 0 le_rfl

/-- The scalar of a horizontal composite of two 2-morphisms is the product of their scalars. -/
theorem lineNerve.coeff_map_δ_one (u : HoArrow ((lineNerve A) _⦋2⦌)) :
    lineNerve.coeff (u.map ((lineNerve A).δ 1)) =
      (lineNerve.coeff (u.map ((lineNerve A).δ 2)) &&
        lineNerve.coeff (u.map ((lineNerve A).δ 0))) := by
  obtain ⟨e, rfl⟩ := lineNerve.exists_eq_ofEdge u
  rw [HoArrow.map_ofEdge, HoArrow.map_ofEdge, HoArrow.map_ofEdge, lineNerve.coeff_ofEdge,
    lineNerve.coeff_ofEdge, lineNerve.coeff_ofEdge]
  exact ((show LineCell A 2 1 from e).coeff_and_left 0 1 2 0 1 (by decide) (by decide)).symm

/-- An arrow with the scalar `1` joins a point of a row to itself: only the zero map joins
tuples of lines of different degrees. -/
theorem lineNerve.src_eq_tgt_of_coeff {k : ℕ} {u : HoArrow ((lineNerve A) _⦋k⦌)}
    (h : lineNerve.coeff u = true) : u.src = u.tgt := by
  obtain ⟨e, rfl⟩ := lineNerve.exists_eq_ofEdge u
  rw [lineNerve.coeff_ofEdge] at h
  apply lineNerve.ext_point
  intro p q
  exact (show LineCell A k 1 from e).obj_eq_of_coeff p q 0 1 (by decide)
    ((show LineCell A k 1 from e).coeff_of_coeff_last 0 1 h p q)

/-- Invertible arrows have the scalar `1`. -/
theorem lineNerve.coeff_of_isIso {k : ℕ} {u : HoArrow ((lineNerve A) _⦋k⦌)} (h : u.IsIso) :
    lineNerve.coeff u = true := by
  obtain ⟨⟨v, hv⟩, -⟩ := h
  have := lineNerve.coeff_of_isComposite hv
  rw [lineNerve.coeff_id, eq_comm, Bool.and_eq_true] at this
  exact this.1

/-- An arrow with the scalar `1` is an identity arrow: between tuples of graded lines the only
map whose tensor product has the scalar `1` is the identity. -/
theorem lineNerve.eq_id_of_coeff {k : ℕ} {u : HoArrow ((lineNerve A) _⦋k⦌)}
    (h : lineNerve.coeff u = true) : u = HoArrow.id u.src := by
  obtain ⟨e, rfl⟩ := lineNerve.exists_eq_ofEdge u
  rw [lineNerve.coeff_ofEdge] at h
  rw [HoArrow.id_eq_ofEdge]
  congr 1
  have hc : ∀ p q, (show LineCell A k 1 from e).coeff p q 0 1 = true := fun p q =>
    (show LineCell A k 1 from e).coeff_of_coeff_last 0 1 h p q
  refine LineCell.ext (k := k) (l := 1) ?_ ?_
  · funext p q i
    fin_cases i
    · rfl
    · exact ((show LineCell A k 1 from e).obj_eq_of_coeff p q 0 1 (by decide) (hc p q)).symm
  · funext p q i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hc p q).trans ((show LineCell A k 1 from e).coeff_of_le_right p q 0 0 le_rfl).symm
    · exact ((show LineCell A k 1 from e).coeff_of_le_right p q 1 0 (by decide)).trans
        ((show LineCell A k 1 from e).coeff_of_le_right p q 0 0 le_rfl).symm
    · exact ((show LineCell A k 1 from e).coeff_of_le_right p q 1 1 le_rfl).trans
        ((show LineCell A k 1 from e).coeff_of_le_right p q 0 0 le_rfl).symm

/-- The image of an arrow with the scalar `1` under a map between rows that comes from a
simplicial operator, or any other map of simplicial spaces, has the scalar `1`. -/
theorem lineNerve.coeff_map_of_coeff {k k' : ℕ} {u : HoArrow ((lineNerve A) _⦋k⦌)}
    (h : lineNerve.coeff u = true) (φ : (lineNerve A) _⦋k⦌ ⟶ (lineNerve A) _⦋k'⦌) :
    lineNerve.coeff (u.map φ) = true := by
  rw [lineNerve.eq_id_of_coeff h, HoArrow.map_id_arrow]
  exact lineNerve.coeff_id _

end Arrows

section Cell

variable {A : Type u} [Monoid A]

/-- In the double nerve of the lines graded by a monoid, a 4-simplex with edges of degrees
`g', f, g, f'` presents an adjunction exactly when `f * g = 1`, `g' * f = 1`, `g' = g` and
`f = f'`: the unit and the counit of the triangle identities have the scalar `1`, so they join
equal 1-morphisms. -/
theorem lineNerve.cell_iff (ω : (((lineNerve A) _⦋4⦌) _⦋0⦌) _⦋0⦌) :
    AdjunctionArrows (lineNerve A)
      (triangleOf (lineNerve A) ω 3 3 4) (triangleOf (lineNerve A) ω 1 3 4)
      (triangleOf (lineNerve A) ω 1 2 4) (triangleOf (lineNerve A) ω 1 2 2)
      (triangleOf (lineNerve A) ω 0 1 1) (triangleOf (lineNerve A) ω 0 1 3)
      (triangleOf (lineNerve A) ω 0 2 3) (triangleOf (lineNerve A) ω 2 2 3)
      (triangleOf (lineNerve A) ω 0 1 2) (triangleOf (lineNerve A) ω 2 3 4)
      (edgeOf (lineNerve A) ω 3 4) (edgeOf (lineNerve A) ω 1 2)
      (edgeOf (lineNerve A) ω 0 1) (edgeOf (lineNerve A) ω 2 3)
      (edgeOf (lineNerve A) ω 1 2) (edgeOf (lineNerve A) ω 0 1) ↔
    lineNerve.entry ω 1 2 * lineNerve.entry ω 2 3 = 1 ∧
      lineNerve.entry ω 0 1 * lineNerve.entry ω 1 2 = 1 ∧
      lineNerve.entry ω 0 1 = lineNerve.entry ω 2 3 ∧
      lineNerve.entry ω 1 2 = lineNerve.entry ω 3 4 := by
  have e13 := lineNerve.entry_mul_entry ω (p := 1) (q := 2) (r := 3) (by decide) (by decide)
  have e02 := lineNerve.entry_mul_entry ω (p := 0) (q := 1) (r := 2) (by decide) (by decide)
  have e24 := lineNerve.entry_mul_entry ω (p := 2) (q := 3) (r := 4) (by decide) (by decide)
  have e14 := lineNerve.entry_mul_entry ω (p := 1) (q := 2) (r := 4) (by decide) (by decide)
  have e03 := lineNerve.entry_mul_entry ω (p := 0) (q := 2) (r := 3) (by decide) (by decide)
  have e11 := lineNerve.entry_of_le ω (p := 1) (q := 1) le_rfl
  have e22 := lineNerve.entry_of_le ω (p := 2) (q := 2) le_rfl
  have e33 := lineNerve.entry_of_le ω (p := 3) (q := 3) le_rfl
  constructor
  · rintro ⟨A', B, C, D, T, T', hAs, hAt, -, -, -, -, hDs, hDt, hTs, hTt, hTT', -, -, -, -, -, -, -,
      ⟨z, hz, hz'⟩, ⟨z', hw, hw'⟩⟩
    have cT : lineNerve.coeff T = true := by
      have := lineNerve.coeff_of_isComposite hTT'
      rw [lineNerve.coeff_id, eq_comm, Bool.and_eq_true] at this
      exact this.1
    have eT := lineNerve.src_eq_tgt_of_coeff cT
    rw [hTs, hTt] at eT
    have h1 : lineNerve.entry ω 0 1 = lineNerve.entry ω 2 3 :=
      (lineNerve.entry_triangleOf_zero_one ω (a := 0) (b := 1) 2 (by decide)).symm.trans
        ((congrArg (fun t => lineNerve.entry t 0 1) eT).trans
          (lineNerve.entry_triangleOf_zero_one ω (a := 2) (b := 3) 4 (by decide)))
    have h2 : lineNerve.entry ω 1 2 = lineNerve.entry ω 3 4 :=
      (lineNerve.entry_triangleOf_one_two ω (a := 0) (b := 1) (c := 2) (by decide)
        (by decide)).symm.trans ((congrArg (fun t => lineNerve.entry t 1 2) eT).trans
          (lineNerve.entry_triangleOf_one_two ω (a := 2) (b := 3) (c := 4) (by decide)
            (by decide)))
    have cz : lineNerve.coeff z = true := by
      have := lineNerve.coeff_of_isComposite hz'
      rw [lineNerve.coeff_id, eq_comm, Bool.and_eq_true] at this
      exact this.2
    have cA2 : lineNerve.coeff (A'.map ((lineNerve A).δ 2)) = true := by
      have h := lineNerve.coeff_of_isComposite hz
      rw [cz, eq_comm, Bool.and_eq_true] at h
      have h' := lineNerve.coeff_map_δ_one A'
      rw [h.1, eq_comm, Bool.and_eq_true] at h'
      exact h'.1
    have eA := lineNerve.src_eq_tgt_of_coeff cA2
    rw [HoArrow.src_map, HoArrow.tgt_map, hAs, hAt] at eA
    have h3 : lineNerve.entry ω 1 3 = 1 := by
      have := congrArg (fun t => lineNerve.entry t 0 1) eA
      simp (disch := decide) only [lineNerve.entry_δ_two,
        lineNerve.entry_triangleOf_zero_one] at this
      exact this.symm.trans e33
    have cz' : lineNerve.coeff z' = true := by
      have := lineNerve.coeff_of_isComposite hw'
      rw [lineNerve.coeff_id, eq_comm, Bool.and_eq_true] at this
      exact this.1
    have cD2 : lineNerve.coeff (D.map ((lineNerve A).δ 2)) = true := by
      have h := lineNerve.coeff_of_isComposite hw
      rw [cz', eq_comm, Bool.and_eq_true] at h
      have h' := lineNerve.coeff_map_δ_one D
      rw [h.2, eq_comm, Bool.and_eq_true] at h'
      exact h'.1
    have eD := lineNerve.src_eq_tgt_of_coeff cD2
    rw [HoArrow.src_map, HoArrow.tgt_map, hDs, hDt] at eD
    have h4 : lineNerve.entry ω 0 2 = 1 := by
      have := congrArg (fun t => lineNerve.entry t 0 1) eD
      simp (disch := decide) only [lineNerve.entry_δ_two,
        lineNerve.entry_triangleOf_zero_one] at this
      exact this.trans e22
    exact ⟨e13.trans h3, e02.trans h4, h1, h2⟩
  · rintro ⟨h13, h02, h1, h2⟩
    have m13 : lineNerve.entry ω 1 3 = 1 := e13.symm.trans h13
    have m02 : lineNerve.entry ω 0 2 = 1 := e02.symm.trans h02
    have m24 : lineNerve.entry ω 2 4 = 1 := by rw [← e24, ← h1, ← h2, h02]
    have m14 : lineNerve.entry ω 1 4 = lineNerve.entry ω 1 2 := by rw [← e14, m24, mul_one]
    have m03 : lineNerve.entry ω 0 3 = lineNerve.entry ω 0 1 := by rw [← e03, m02, one_mul, h1]
    have tA : triangleOf (lineNerve A) ω 1 3 4 = triangleOf (lineNerve A) ω 3 3 4 := by
      apply lineNerve.ext_two <;>
        simp (disch := decide) only [lineNerve.entry_triangleOf_zero_one,
          lineNerve.entry_triangleOf_one_two, m13, e33]
    have tB : triangleOf (lineNerve A) ω 1 2 2 = triangleOf (lineNerve A) ω 1 2 4 := by
      apply lineNerve.ext_two <;>
        simp (disch := decide) only [lineNerve.entry_triangleOf_zero_one,
          lineNerve.entry_triangleOf_one_two, m24, e22]
    have tC : triangleOf (lineNerve A) ω 0 1 3 = triangleOf (lineNerve A) ω 0 1 1 := by
      apply lineNerve.ext_two <;>
        simp (disch := decide) only [lineNerve.entry_triangleOf_zero_one,
          lineNerve.entry_triangleOf_one_two, m13, e11]
    have tD : triangleOf (lineNerve A) ω 2 2 3 = triangleOf (lineNerve A) ω 0 2 3 := by
      apply lineNerve.ext_two <;>
        simp (disch := decide) only [lineNerve.entry_triangleOf_zero_one,
          lineNerve.entry_triangleOf_one_two, m02, e22]
    have tT : triangleOf (lineNerve A) ω 2 3 4 = triangleOf (lineNerve A) ω 0 1 2 := by
      apply lineNerve.ext_two <;>
        simp (disch := decide) only [lineNerve.entry_triangleOf_zero_one,
          lineNerve.entry_triangleOf_one_two, h1, h2]
    rw [tA, tB, tC, tD, tT]
    apply adjunctionArrows_of_faces (lineNerve A) _ _ _ _ _ _ _ _ _ _ _
      ((((lineNerve A).δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) (triangleOf (lineNerve A) ω 3 3 4))
      ((((lineNerve A).δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) (triangleOf (lineNerve A) ω 0 1 2)) <;>
    first
    | rfl
    | (apply lineNerve.ext_one
       simp (disch := decide) only [lineNerve.entry_δ_zero, lineNerve.entry_δ_one,
         lineNerve.entry_δ_two, lineNerve.entry_σ, lineNerve.entry_triangleOf_zero_one,
         lineNerve.entry_triangleOf_one_two, lineNerve.entry_triangleOf_zero_two,
         lineNerve.entry_edgeOf, m02, m24, m14, m03, e11, e33, h2])

/-- In the double nerve of the lines graded by a monoid, a 4-simplex presenting an adjunction
with edges isomorphic to `f` and to `g` exists exactly when the degrees `x` of `f` and `y` of
`g` satisfy `x * y = 1` and `y * x = 1`. -/
theorem lineNerve.exists_simplex_edges_iff {cell : (((lineNerve A) _⦋4⦌) _⦋0⦌) _⦋0⦌ → Prop}
    (hcell : ∀ ω, cell ω ↔ lineNerve.entry ω 1 2 * lineNerve.entry ω 2 3 = 1 ∧
      lineNerve.entry ω 0 1 * lineNerve.entry ω 1 2 = 1 ∧
      lineNerve.entry ω 0 1 = lineNerve.entry ω 2 3 ∧
      lineNerve.entry ω 1 2 = lineNerve.entry ω 3 4)
    (f g : (((lineNerve A) _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    (∃ ω, cell ω ∧
      (∃ e : HoArrow ((lineNerve A) _⦋1⦌), e.IsIso ∧ e.src = f ∧
        e.tgt = edgeOf (lineNerve A) ω 1 2) ∧
      ∃ e : HoArrow ((lineNerve A) _⦋1⦌), e.IsIso ∧ e.src = g ∧
        e.tgt = edgeOf (lineNerve A) ω 2 3) ↔
    lineNerve.entry f 0 1 * lineNerve.entry g 0 1 = 1 ∧
      lineNerve.entry g 0 1 * lineNerve.entry f 0 1 = 1 := by
  constructor
  · rintro ⟨ω, hω, ⟨e, he, rfl, het⟩, ⟨e', he', rfl, het'⟩⟩
    obtain ⟨h13, h02, h1, -⟩ := (hcell ω).1 hω
    rw [(lineNerve.src_eq_tgt_of_coeff (lineNerve.coeff_of_isIso he)).trans het,
      (lineNerve.src_eq_tgt_of_coeff (lineNerve.coeff_of_isIso he')).trans het',
      lineNerve.entry_edgeOf ω (by decide), lineNerve.entry_edgeOf ω (by decide)]
    exact ⟨h13, h1 ▸ h02⟩
  · rintro ⟨h, h'⟩
    obtain ⟨h01, h12, h23, h34⟩ := MonoidChain.ofList_four_entries
      (lineNerve.entry g 0 1) (lineNerve.entry f 0 1) (lineNerve.entry g 0 1)
      (lineNerve.entry f 0 1)
    refine ⟨lineNerve.point (MonoidChain.ofList [lineNerve.entry g 0 1, lineNerve.entry f 0 1,
      lineNerve.entry g 0 1, lineNerve.entry f 0 1] 4), (hcell _).2 ?_,
      ⟨HoArrow.id f, HoArrow.isIso_id f, rfl, ?_⟩, ⟨HoArrow.id g, HoArrow.isIso_id g, rfl, ?_⟩⟩
    · simp only [lineNerve.entry_point, h01, h12, h23, h34]
      exact ⟨h, h', trivial, trivial⟩
    · apply lineNerve.ext_one
      rw [lineNerve.entry_edgeOf _ (by decide), lineNerve.entry_point, h12]
      rfl
    · apply lineNerve.ext_one
      rw [lineNerve.entry_edgeOf _ (by decide), lineNerve.entry_point, h23]
      rfl

/-- Between any two points of a row of the double nerve of graded lines there is an arrow of
the homotopy category: the zero map. -/
theorem lineNerve.exists_src_tgt {k : ℕ} (f g : (((lineNerve A) _⦋k⦌) _⦋0⦌) _⦋0⦌) :
    ∃ u : HoArrow ((lineNerve A) _⦋k⦌), u.src = f ∧ u.tgt = g := by
  let e : LineCell A k 1 :=
    { obj := fun p q i => if i = 0 then lineNerve.entry f p q else lineNerve.entry g p q
      coeff := fun p q i j => decide (q ≤ p) || decide (j ≤ i)
      obj_of_le := fun p q i h => by
        split_ifs
        · exact lineNerve.entry_of_le f h
        · exact lineNerve.entry_of_le g h
      obj_mul_obj := fun p q r i h h' => by
        split_ifs
        · exact lineNerve.entry_mul_entry f h h'
        · exact lineNerve.entry_mul_entry g h h'
      coeff_of_le_left := fun p q i j h => by simp [h]
      coeff_of_le_right := fun p q i j h => by simp [h]
      coeff_and_left := fun p q r i j h h' => by
        have : decide (q ≤ p ∧ r ≤ q) = decide (r ≤ p) :=
          decide_eq_decide.2 ⟨fun hh => hh.2.trans hh.1, fun hh => ⟨h'.trans hh, hh.trans h⟩⟩
        rw [← Bool.or_and_distrib_right, ← Bool.decide_and, this]
      coeff_and_right := fun p q i j h' hij hjh => by
        have : decide (j ≤ i ∧ h' ≤ j) = decide (h' ≤ i) :=
          decide_eq_decide.2
            ⟨fun hh => hh.2.trans hh.1, fun hh => ⟨hjh.trans hh, hh.trans hij⟩⟩
        rw [← Bool.or_and_distrib_left, ← Bool.decide_and, this]
      obj_eq_of_coeff := fun p q i j hij hc => by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
        rcases hc with hc | hc
        · split_ifs
          · rfl
          · exact (lineNerve.entry_of_le f hc).trans (lineNerve.entry_of_le g hc).symm
          · exact (lineNerve.entry_of_le g hc).trans (lineNerve.entry_of_le f hc).symm
          · rfl
        · rw [le_antisymm hij hc] }
  refine ⟨HoArrow.ofEdge (X := (lineNerve A) _⦋k⦌) e, ?_, ?_⟩
  · apply lineNerve.ext_point
    intro p q
    rfl
  · apply lineNerve.ext_point
    intro p q
    rfl

end Cell

section HorizontalComposite

variable {A : Type u} [Monoid A]

/-- A map between two lines graded by a monoid is determined by its ends and its scalar. -/
theorem lineNerve.ext_arrow {u v : HoArrow ((lineNerve A) _⦋1⦌)} (hs : u.src = v.src)
    (ht : u.tgt = v.tgt) (hc : lineNerve.coeff u = lineNerve.coeff v) : u = v := by
  obtain ⟨e, rfl⟩ := lineNerve.exists_eq_ofEdge u
  obtain ⟨e', rfl⟩ := lineNerve.exists_eq_ofEdge v
  rw [lineNerve.coeff_ofEdge, lineNerve.coeff_ofEdge] at hc
  congr 1
  refine LineCell.ext (k := 1) (l := 1) ?_ ?_
  · funext p q i
    fin_cases i
    · exact congrArg (fun x => lineNerve.entry x p q) hs
    · exact congrArg (fun x => lineNerve.entry x p q) ht
  · funext p q i j
    by_cases h : q ≤ p
    · exact ((show LineCell A 1 1 from e).coeff_of_le_left p q i j h).trans
        ((show LineCell A 1 1 from e').coeff_of_le_left p q i j h).symm
    by_cases h' : j ≤ i
    · exact ((show LineCell A 1 1 from e).coeff_of_le_right p q i j h').trans
        ((show LineCell A 1 1 from e').coeff_of_le_right p q i j h').symm
    · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 1 := by revert p q; decide
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by revert i j; decide
      exact hc

/-- Two maps between graded lines, from the members of a pair `s` of lines to those of a pair `t`,
are the members of a map from `s` to `t`. -/
theorem lineNerve.exists_pair (s t : (((lineNerve A) _⦋2⦌) _⦋0⦌) _⦋0⦌)
    {α β : HoArrow ((lineNerve A) _⦋1⦌)}
    (hα : α.src = (((lineNerve A).δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) s)
    (hα' : α.tgt = (((lineNerve A).δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) t)
    (hβ : β.src = (((lineNerve A).δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) s)
    (hβ' : β.tgt = (((lineNerve A).δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) t) :
    ∃ W : HoArrow ((lineNerve A) _⦋2⦌), W.src = s ∧ W.tgt = t ∧
      W.map ((lineNerve A).δ 2) = α ∧ W.map ((lineNerve A).δ 0) = β := by
  have ha (h : lineNerve.coeff α = true) : lineNerve.entry s 0 1 = lineNerve.entry t 0 1 := by
    have := lineNerve.src_eq_tgt_of_coeff h
    rw [hα, hα'] at this
    exact congrArg (fun x => lineNerve.entry (k := 1) x 0 1) this
  have hb (h : lineNerve.coeff β = true) : lineNerve.entry s 1 2 = lineNerve.entry t 1 2 := by
    have := lineNerve.src_eq_tgt_of_coeff h
    rw [hβ, hβ'] at this
    exact congrArg (fun x => lineNerve.entry (k := 1) x 0 1) this
  let c (a b : Bool) (p q : Fin 3) : Bool :=
    (decide (1 ≤ p ∨ q = 0) || a) && (decide (p = 2 ∨ q ≤ 1) || b)
  have hc : ∀ (a b : Bool) (p q r : Fin 3), p ≤ q → q ≤ r →
    (c a b p q && c a b q r) = c a b p r := by decide
  have hc' : ∀ (a b : Bool) (p q : Fin 3), q ≤ p → c a b p q = true := by decide
  have key : ∀ p q, c (lineNerve.coeff α) (lineNerve.coeff β) p q = true →
      lineNerve.entry s p q = lineNerve.entry t p q := by
    intro p q h
    by_cases hqp : q ≤ p
    · exact (lineNerve.entry_of_le s hqp).trans (lineNerve.entry_of_le t hqp).symm
    have h' : (p = 0 → lineNerve.coeff α = true) ∧ (q = 2 → lineNerve.coeff β = true) := by
      generalize lineNerve.coeff α = a at h
      generalize lineNerve.coeff β = b at h
      revert a b p q
      decide
    fin_cases p <;> fin_cases q
    · exact absurd le_rfl hqp
    · exact ha (h'.1 rfl)
    · have hs := lineNerve.entry_mul_entry s (p := 0) (q := 1) (r := 2) (by decide) (by decide)
      rw [ha (h'.1 rfl), hb (h'.2 rfl)] at hs
      exact hs.symm.trans
        (lineNerve.entry_mul_entry t (p := 0) (q := 1) (r := 2) (by decide) (by decide))
    · exact absurd (by decide) hqp
    · exact absurd le_rfl hqp
    · exact hb (h'.2 rfl)
    · exact absurd (by decide) hqp
    · exact absurd (by decide) hqp
    · exact absurd le_rfl hqp
  let e : LineCell A 2 1 :=
    { obj := fun p q i => if i = 0 then lineNerve.entry s p q else lineNerve.entry t p q
      coeff := fun p q i j => decide (j ≤ i) || c (lineNerve.coeff α) (lineNerve.coeff β) p q
      obj_of_le := fun p q i h => by
        split_ifs
        · exact lineNerve.entry_of_le s h
        · exact lineNerve.entry_of_le t h
      obj_mul_obj := fun p q r i h h' => by
        split_ifs
        · exact lineNerve.entry_mul_entry s h h'
        · exact lineNerve.entry_mul_entry t h h'
      coeff_of_le_left := fun p q i j h => by rw [hc' _ _ p q h, Bool.or_true]
      coeff_of_le_right := fun p q i j h => by rw [decide_eq_true h, Bool.true_or]
      coeff_and_left := fun p q r i j h h' => by
        rw [← Bool.or_and_distrib_left, hc _ _ p q r h h']
      coeff_and_right := fun p q i j h' hij hjh => by
        have : decide (j ≤ i ∧ h' ≤ j) = decide (h' ≤ i) :=
          decide_eq_decide.2
            ⟨fun hh => hh.2.trans hh.1, fun hh => ⟨hjh.trans hh, hh.trans hij⟩⟩
        rw [← Bool.or_and_distrib_right, ← Bool.decide_and, this]
      obj_eq_of_coeff := fun p q i j hij h => by
        rcases Bool.or_eq_true_iff.1 h with h | h
        · rw [le_antisymm hij (of_decide_eq_true h)]
        · rw [key p q h, ite_self, ite_self] }
  let W : HoArrow ((lineNerve A) _⦋2⦌) := HoArrow.ofEdge e
  have hs : W.src = s := lineNerve.ext_point fun _ _ => rfl
  have ht : W.tgt = t := lineNerve.ext_point fun _ _ => rfl
  have side {θ : (lineNerve A) _⦋2⦌ ⟶ (lineNerve A) _⦋1⦌} {u : HoArrow ((lineNerve A) _⦋1⦌)}
      (h₁ : u.src = (θ.app (op ⦋0⦌)).app (op ⦋0⦌) s) (h₂ : u.tgt = (θ.app (op ⦋0⦌)).app (op ⦋0⦌) t)
      (h : (show LineCell A 1 1 from (θ.app (op ⦋1⦌)).app (op ⦋0⦌) e).coeff 0 1 0 1 =
        lineNerve.coeff u) : W.map θ = u :=
    lineNerve.ext_arrow ((congrArg _ hs).trans h₁.symm) ((congrArg _ ht).trans h₂.symm)
      ((congrArg lineNerve.coeff (HoArrow.map_ofEdge _ _)).trans
        ((lineNerve.coeff_ofEdge _).trans h))
  refine ⟨_, hs, ht, side hα hα' ?_, side hβ hβ' ?_⟩
  · change (decide ((1 : Fin 2) ≤ 0) || c (lineNerve.coeff α) (lineNerve.coeff β) 0 1) = _
    generalize lineNerve.coeff α = a, lineNerve.coeff β = b
    revert a b
    decide
  · change (decide ((1 : Fin 2) ≤ 0) || c (lineNerve.coeff α) (lineNerve.coeff β) 1 2) = _
    generalize lineNerve.coeff α = a, lineNerve.coeff β = b
    revert a b
    decide

end HorizontalComposite

end HigherCat
