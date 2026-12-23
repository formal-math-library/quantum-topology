import Canon.HigherCat.SegalFunctor
import Canon.Lemmas.HigherCat.HoArrow
import Canon.Lemmas.HigherCat.MonoidNerve
import Canon.Lemmas.HigherCat.OneFold
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Order.GaloisConnection.Defs

/-!
# The double nerve of a preordered monoid

A monoid `M` with a preorder is a 2-category with one object: its 1-morphisms are the elements
of `M`, composed by multiplication, and there is a single 2-morphism from `a` to `b` exactly
when `a ≤ b`. This file builds its double nerve `HigherCat.monoidNerve M`, a bisimplicial space
with discrete levels, and computes in it: the arrows of the homotopy categories of its rows are
the inequalities between chains, an arrow is invertible when the reverse inequality holds, and
composites always exist. It serves as a test object for notions defined on bisimplicial spaces.

## Main definitions

* `HigherCat.orderNerve P`, `HigherCat.orderSpace P`: the nerve of a preorder.
* `HigherCat.leArrow a b h`: the arrow of the homotopy category given by an inequality.
* `HigherCat.MonoidChain M k`: chains of `k` composable elements of a monoid.
* `HigherCat.monoidNerve M`: the double nerve of a preordered monoid.
* `HigherCat.MonoidChain.IsAdjunction`: the inequalities of an adjunction in a preordered monoid.
* `HigherCat.MonotoneEnd P`: the monoid of monotone self-maps of a preorder.
* `HigherCat.MonoidChain.push φ`: the action of a map of pointed sets on chains of a commutative
  monoid, multiplying the steps of each fibre.
* `HigherCat.orderedGamma M`: a preordered commutative monoid as a functor from Segal's category
  to 1-uple simplicial spaces, a symmetric monoidal category with at most one morphism between
  two objects.

## Main results

* `HigherCat.monoidNerve.adjunctionArrows_iff`, `HigherCat.monoidNerve.cell_iff`: a 4-simplex of
  the double nerve presents an adjunction exactly when its chain satisfies the unit and counit
  inequalities.
* `HigherCat.monoidNerve.exists_simplex_edges_iff`: adjoint pairs of the double nerve are the
  pairs `x`, `y` with `1 ≤ x * y` and `y * x ≤ 1`.
* `HigherCat.ofSimplexCompOrderedGammaIso`: restricted along Segal's functor from the simplex
  category, `orderedGamma M` is the double nerve of `M`.
* `HigherCat.isSymmetricMonoidal_orderedGamma`: `orderedGamma M` is a symmetric monoidal 1-fold
  Segal space.
* `HigherCat.orderedGamma.map`: a monotone homomorphism induces a natural transformation.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

section OrderNerve

/-- The nerve of a preorder `P`: the simplicial set whose `l`-simplices are the chains
`p₀ ≤ p₁ ≤ … ≤ p_l` in `P`, that is the monotone maps from `{0, …, l}` to `P`. -/
def orderNerve (P : Type u) [Preorder P] : SSet.{u} where
  obj l := Fin (l.unop.len + 1) →o P
  map f := ↾fun c => c.comp f.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map of nerves induced by a monotone map. -/
def orderNerve.map {P Q : Type u} [Preorder P] [Preorder Q] (f : P →o Q) :
    orderNerve P ⟶ orderNerve Q where
  app _ := ↾fun c => f.comp c
  naturality _ _ _ := rfl

variable (P : Type u) [Preorder P]

/-- The simplicial space with discrete levels given by the nerve of a preorder. -/
abbrev orderSpace : SimplicialObject SSet.{u} := orderNerve P ⋙ discrete

variable {P}

/-- The vertex of the nerve at an element. -/
def orderNerve.vertex (a : P) : (orderNerve P).obj (op ⦋0⦌) := OrderHom.const _ a

/-- The edge of the nerve given by an inequality. -/
def orderNerve.edge (a b : P) (h : a ≤ b) : (orderNerve P).obj (op ⦋1⦌) where
  toFun i := if i = 0 then a else b
  monotone' i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all

/-- The triangle of the nerve given by a chain of three elements. -/
def orderNerve.triangle (a b c : P) (hab : a ≤ b) (hbc : b ≤ c) :
    (orderNerve P).obj (op ⦋2⦌) where
  toFun i := if i = 0 then a else if i = 1 then b else c
  monotone' i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all [le_trans hab hbc]

/-- The element of a preorder underlying a vertex of its nerve. -/
def orderNerve.pt (c : (orderNerve P).obj (op ⦋0⦌)) : P :=
  (show Fin 1 →o P from c) 0

/-- Every vertex of the nerve is the vertex at its underlying element. -/
theorem orderNerve.vertex_pt (c : (orderNerve P).obj (op ⦋0⦌)) :
    orderNerve.vertex (orderNerve.pt c) = c := by
  apply OrderHom.ext
  funext i
  fin_cases i
  rfl

/-- Two vertices of the nerve with the same underlying element are equal. -/
theorem orderNerve.pt_injective : Function.Injective (orderNerve.pt (P := P)) := fun c c' h => by
  rw [← orderNerve.vertex_pt c, ← orderNerve.vertex_pt c', h]

/-- Every edge of the nerve is the edge of the inequality between its two vertices. -/
theorem orderNerve.edge_eta (e : (orderNerve P).obj (op ⦋1⦌)) :
    e = orderNerve.edge ((show Fin 2 →o P from e) 0) ((show Fin 2 →o P from e) 1)
      ((show Fin 2 →o P from e).monotone (by decide)) := by
  apply OrderHom.ext
  funext i
  fin_cases i <;> rfl

end OrderNerve

section OrderSpace

variable {P Q : Type u} [Preorder P] [Preorder Q]

/-- The arrow of the homotopy category of the nerve of a preorder given by an inequality. -/
noncomputable def leArrow (a b : P) (h : a ≤ b) : HoArrow (orderSpace P) :=
  HoArrow.ofEdge (X := orderSpace P) (orderNerve.edge a b h)

/-- The smaller end of an arrow of the homotopy category of the nerve of a preorder. -/
def HoArrow.lo (u : HoArrow (orderSpace P)) : P := orderNerve.pt u.src

/-- The larger end of an arrow of the homotopy category of the nerve of a preorder. -/
def HoArrow.hi (u : HoArrow (orderSpace P)) : P := orderNerve.pt u.tgt

/-- The smaller end of the arrow of an inequality `a ≤ b` is `a`. -/
theorem leArrow_lo (a b : P) (h : a ≤ b) : (leArrow a b h).lo = a := rfl

/-- The larger end of the arrow of an inequality `a ≤ b` is `b`. -/
theorem leArrow_hi (a b : P) (h : a ≤ b) : (leArrow a b h).hi = b := rfl

/-- The source of the arrow of an inequality `a ≤ b` is the vertex at `a`. -/
theorem leArrow_src (a b : P) (h : a ≤ b) : (leArrow a b h).src = orderNerve.vertex a := by
  apply OrderHom.ext
  funext i
  rfl

/-- The target of the arrow of an inequality `a ≤ b` is the vertex at `b`. -/
theorem leArrow_tgt (a b : P) (h : a ≤ b) : (leArrow a b h).tgt = orderNerve.vertex b := by
  apply OrderHom.ext
  funext i
  rfl

/-- Every arrow of the homotopy category of the nerve of a preorder is an inequality between
its end points. -/
theorem HoArrow.eq_leArrow (u : HoArrow (orderSpace P)) :
    ∃ (a b : P) (h : a ≤ b), u = leArrow a b h := by
  obtain ⟨e, rfl⟩ := HoArrow.exists_eq_ofEdge (X := orderSpace P)
    (hasConstantPaths_discrete ((orderNerve P).obj (op ⦋0⦌))) u
  refine ⟨(show Fin 2 →o P from e) 0, (show Fin 2 →o P from e) 1,
    (show Fin 2 →o P from e).monotone (by decide), ?_⟩
  rw [leArrow, ← orderNerve.edge_eta]

/-- The ends of an arrow of the homotopy category of the nerve of a preorder are comparable. -/
theorem HoArrow.lo_le_hi (u : HoArrow (orderSpace P)) : u.lo ≤ u.hi := by
  obtain ⟨a, b, h, rfl⟩ := HoArrow.eq_leArrow u
  exact h

/-- An arrow of the homotopy category of the nerve of a preorder is determined by its end
points. -/
theorem HoArrow.ext_order {u v : HoArrow (orderSpace P)} (hs : u.lo = v.lo)
    (ht : u.hi = v.hi) : u = v := by
  obtain ⟨a, b, h, rfl⟩ := HoArrow.eq_leArrow u
  obtain ⟨a', b', h', rfl⟩ := HoArrow.eq_leArrow v
  rw [leArrow_lo, leArrow_lo] at hs
  rw [leArrow_hi, leArrow_hi] at ht
  subst hs ht
  rfl

/-- An arrow of the homotopy category of the nerve of a preorder with given source and target
exists exactly when the underlying elements are comparable. -/
theorem HoArrow.exists_src_tgt_iff (s t : ((orderSpace P) _⦋0⦌) _⦋0⦌) :
    (∃ u : HoArrow (orderSpace P), u.src = s ∧ u.tgt = t) ↔
      orderNerve.pt s ≤ orderNerve.pt t := by
  constructor
  · rintro ⟨u, rfl, rfl⟩
    exact u.lo_le_hi
  · intro h
    exact ⟨leArrow _ _ h, (leArrow_src _ _ _).trans (orderNerve.vertex_pt _),
      (leArrow_tgt _ _ _).trans (orderNerve.vertex_pt _)⟩

/-- The arrows of inequalities `a ≤ b` and `b ≤ c` compose to the arrow of `a ≤ c`. -/
theorem isComposite_leArrow (a b c : P) (hab : a ≤ b) (hbc : b ≤ c) :
    HoArrow.IsComposite (leArrow a b hab) (leArrow b c hbc) (leArrow a c (hab.trans hbc)) := by
  have h := HoArrow.isComposite_of_triangle (X := orderSpace P)
    (orderNerve.triangle a b c hab hbc)
  have e2 : ((orderSpace P).δ 2).app (op ⦋0⦌) (orderNerve.triangle a b c hab hbc) =
      orderNerve.edge a b hab := by
    apply OrderHom.ext
    funext i
    fin_cases i <;> rfl
  have e0 : ((orderSpace P).δ 0).app (op ⦋0⦌) (orderNerve.triangle a b c hab hbc) =
      orderNerve.edge b c hbc := by
    apply OrderHom.ext
    funext i
    fin_cases i <;> rfl
  have e1 : ((orderSpace P).δ 1).app (op ⦋0⦌) (orderNerve.triangle a b c hab hbc) =
      orderNerve.edge a c (hab.trans hbc) := by
    apply OrderHom.ext
    funext i
    fin_cases i <;> rfl
  rw [e2, e0, e1] at h
  exact h

/-- In the nerve of a preorder, three arrows of the homotopy category with matching end points
are in the composition relation. -/
theorem HoArrow.isComposite_of_lo_hi {u v w : HoArrow (orderSpace P)} (h1 : u.hi = v.lo)
    (h2 : w.lo = u.lo) (h3 : w.hi = v.hi) : HoArrow.IsComposite u v w := by
  obtain ⟨a, b, hab, rfl⟩ := HoArrow.eq_leArrow u
  obtain ⟨b', c, hbc, rfl⟩ := HoArrow.eq_leArrow v
  obtain ⟨a', c', hac, rfl⟩ := HoArrow.eq_leArrow w
  simp only [leArrow_lo, leArrow_hi] at h1 h2 h3
  subst h1 h2 h3
  exact isComposite_leArrow _ _ _ hab hbc

/-- In the nerve of a preorder, the end points of three arrows in the composition relation
match. -/
theorem HoArrow.IsComposite.lo_hi {u v w : HoArrow (orderSpace P)}
    (h : HoArrow.IsComposite u v w) : u.hi = v.lo ∧ w.lo = u.lo ∧ w.hi = v.hi := by
  obtain ⟨h1, h2, h3⟩ := h.endpoints
  exact ⟨congrArg orderNerve.pt h1, congrArg orderNerve.pt h2, congrArg orderNerve.pt h3⟩

/-- In the nerve of a preorder, three arrows of the homotopy category are in the composition
relation exactly when their end points match. -/
theorem HoArrow.isComposite_iff_lo_hi {u v w : HoArrow (orderSpace P)} :
    HoArrow.IsComposite u v w ↔ u.hi = v.lo ∧ w.lo = u.lo ∧ w.hi = v.hi :=
  ⟨fun h => h.lo_hi, fun h => HoArrow.isComposite_of_lo_hi h.1 h.2.1 h.2.2⟩

/-- The smaller end of the identity arrow of a vertex is its underlying element. -/
theorem HoArrow.id_lo (x : ((orderSpace P) _⦋0⦌) _⦋0⦌) :
    (HoArrow.id x : HoArrow (orderSpace P)).lo = orderNerve.pt x := rfl

/-- The larger end of the identity arrow of a vertex is its underlying element. -/
theorem HoArrow.id_hi (x : ((orderSpace P) _⦋0⦌) _⦋0⦌) :
    (HoArrow.id x : HoArrow (orderSpace P)).hi = orderNerve.pt x := rfl

/-- In the nerve of a preorder, an arrow of the homotopy category is invertible exactly when
its end points are related in both directions. -/
theorem HoArrow.isIso_iff_hi_le_lo (u : HoArrow (orderSpace P)) : u.IsIso ↔ u.hi ≤ u.lo := by
  constructor
  · rintro ⟨⟨v, h1⟩, -⟩
    obtain ⟨e1, -, e3⟩ := h1.lo_hi
    have := v.lo_le_hi
    rw [← e1, ← e3] at this
    exact this
  · intro h
    refine ⟨⟨leArrow u.hi u.lo h, ?_⟩, ⟨leArrow u.hi u.lo h, ?_⟩⟩
    · exact HoArrow.isComposite_of_lo_hi (leArrow_lo _ _ _).symm (HoArrow.id_lo _)
        ((HoArrow.id_hi _).trans (leArrow_hi _ _ _).symm)
    · exact HoArrow.isComposite_of_lo_hi (leArrow_hi _ _ _) ((HoArrow.id_lo _).trans
        (leArrow_lo _ _ _).symm) (HoArrow.id_hi _)

/-- The map of simplicial spaces induced by a monotone map. -/
def orderSpace.map (f : P →o Q) : orderSpace P ⟶ orderSpace Q :=
  Functor.whiskerRight (orderNerve.map f) discrete

end OrderSpace

end HigherCat

namespace HigherCat

section MonoidChain

variable (M : Type u) [Monoid M]

/-- Chains of `k` composable 1-morphisms in the 2-category with one object whose 1-morphisms
are the elements of a monoid `M`: a family `m i j` for `i, j ≤ k`, the composite from the
vertex `i` to the vertex `j`, with `m i j = 1` for `j ≤ i` and `m i j * m j l = m i l` for
`i ≤ j ≤ l`. The product `a * b` is `a` followed by `b`. -/
def MonoidChain (k : ℕ) : Type u :=
  {m : Fin (k + 1) → Fin (k + 1) → M //
    (∀ i j, j ≤ i → m i j = 1) ∧ ∀ i j l, i ≤ j → j ≤ l → m i j * m j l = m i l}

instance MonoidChain.instPreorder [Preorder M] (k : ℕ) : Preorder (MonoidChain M k) :=
  Subtype.preorder _

variable {M}

/-- Restriction of a chain along a monotone map of vertices. -/
def MonoidChain.reindex [Preorder M] {k k' : ℕ} (θ : Fin (k' + 1) →o Fin (k + 1)) :
    MonoidChain M k →o MonoidChain M k' where
  toFun m := ⟨fun i j => m.1 (θ i) (θ j), fun _ _ h => m.2.1 _ _ (θ.monotone h),
    fun _ _ _ h h' => m.2.2 _ _ _ (θ.monotone h) (θ.monotone h')⟩
  monotone' _ _ h i j := h (θ i) (θ j)

/-- The entries of a restricted chain are entries of the chain. -/
theorem MonoidChain.reindex_apply [Preorder M] {k k' : ℕ} (θ : Fin (k' + 1) →o Fin (k + 1))
    (m : MonoidChain M k) (i j : Fin (k' + 1)) :
    (MonoidChain.reindex θ m).1 i j = m.1 (θ i) (θ j) := rfl

/-- The chain whose spine is a list: the composite from `i` to `j` is the product of the
entries number `i, …, j - 1` of the list. -/
def MonoidChain.ofList (L : List M) (k : ℕ) : MonoidChain M k :=
  ⟨fun i j => ((L.drop i).take (j - i)).prod,
    fun i j h => by
      have : (j : ℕ) - i = 0 := Nat.sub_eq_zero_of_le h
      simp [this],
    fun i j l h h' => by
      rw [← List.prod_append]
      congr 1
      have e : (l : ℕ) - i = (j - i) + (l - j) := by
        have h1 : (i : ℕ) ≤ j := h
        have h2 : (j : ℕ) ≤ l := h'
        omega
      have e' : (i : ℕ) + (j - i) = j := by
        have h1 : (i : ℕ) ≤ j := h
        omega
      rw [e, List.take_add, List.drop_drop, e']⟩

/-- The entries of the chain of a list are products of consecutive entries of the list. -/
theorem MonoidChain.ofList_apply (L : List M) (k : ℕ) (i j : Fin (k + 1)) :
    (MonoidChain.ofList L k).1 i j = ((L.drop i).take (j - i)).prod := rfl

/-- The only entry of the chain of a list with one entry. -/
theorem MonoidChain.ofList_one_entry (a : M) : (MonoidChain.ofList [a] 1).1 0 1 = a := by
  simp [MonoidChain.ofList_apply]

/-- The four consecutive entries of the chain of a list with four entries. -/
theorem MonoidChain.ofList_four_entries (a b c d : M) :
    (MonoidChain.ofList [a, b, c, d] 4).1 0 1 = a ∧ (MonoidChain.ofList [a, b, c, d] 4).1 1 2 = b ∧
      (MonoidChain.ofList [a, b, c, d] 4).1 2 3 = c ∧
      (MonoidChain.ofList [a, b, c, d] 4).1 3 4 = d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [MonoidChain.ofList_apply]

/-- The diagonal entries of a chain are `1`. -/
theorem MonoidChain.apply_self {n : ℕ} (m : MonoidChain M n) (i : Fin (n + 1)) : m.1 i i = 1 :=
  m.2.1 i i le_rfl

/-- The entries of a chain multiply along the chain. -/
theorem MonoidChain.apply_mul_apply {n : ℕ} (m : MonoidChain M n) {i j l : Fin (n + 1)}
    (h : i ≤ j) (h' : j ≤ l) : m.1 i j * m.1 j l = m.1 i l :=
  m.2.2 i j l h h'

/-- A chain of length one is determined by its only entry. -/
theorem MonoidChain.ext_one {m m' : MonoidChain M 1} (h : m.1 0 1 = m'.1 0 1) : m = m' := by
  apply Subtype.ext
  funext i j
  fin_cases i <;> fin_cases j
  · exact (m.2.1 0 0 le_rfl).trans (m'.2.1 0 0 le_rfl).symm
  · exact h
  · exact (m.2.1 1 0 (by decide)).trans (m'.2.1 1 0 (by decide)).symm
  · exact (m.2.1 1 1 le_rfl).trans (m'.2.1 1 1 le_rfl).symm

variable [Preorder M]

/-- Chains of length one are compared through their only entry. -/
theorem MonoidChain.le_iff_one (m m' : MonoidChain M 1) : m ≤ m' ↔ m.1 0 1 ≤ m'.1 0 1 := by
  constructor
  · intro h
    exact h 0 1
  · intro h i j
    fin_cases i <;> fin_cases j
    · exact le_of_eq ((m.2.1 0 0 le_rfl).trans (m'.2.1 0 0 le_rfl).symm)
    · exact h
    · exact le_of_eq ((m.2.1 1 0 (by decide)).trans (m'.2.1 1 0 (by decide)).symm)
    · exact le_of_eq ((m.2.1 1 1 le_rfl).trans (m'.2.1 1 1 le_rfl).symm)

/-- Chains of length two are compared through their three entries. -/
theorem MonoidChain.le_iff_two (m m' : MonoidChain M 2) :
    m ≤ m' ↔ m.1 0 1 ≤ m'.1 0 1 ∧ m.1 1 2 ≤ m'.1 1 2 ∧ m.1 0 2 ≤ m'.1 0 2 := by
  constructor
  · intro h
    exact ⟨h 0 1, h 1 2, h 0 2⟩
  · rintro ⟨h1, h2, h3⟩ i j
    fin_cases i <;> fin_cases j
    · exact le_of_eq ((m.2.1 0 0 le_rfl).trans (m'.2.1 0 0 le_rfl).symm)
    · exact h1
    · exact h3
    · exact le_of_eq ((m.2.1 1 0 (by decide)).trans (m'.2.1 1 0 (by decide)).symm)
    · exact le_of_eq ((m.2.1 1 1 le_rfl).trans (m'.2.1 1 1 le_rfl).symm)
    · exact h2
    · exact le_of_eq ((m.2.1 2 0 (by decide)).trans (m'.2.1 2 0 (by decide)).symm)
    · exact le_of_eq ((m.2.1 2 1 (by decide)).trans (m'.2.1 2 1 (by decide)).symm)
    · exact le_of_eq ((m.2.1 2 2 le_rfl).trans (m'.2.1 2 2 le_rfl).symm)

/-- The edge of a chain from the vertex `a` to the larger of `a` and `b`, as a chain of length
one. -/
def MonoidChain.edge {n : ℕ} (m : MonoidChain M n) (a b : Fin (n + 1)) : MonoidChain M 1 :=
  MonoidChain.reindex (SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left).toOrderHom m

/-- The triangle of a chain on the vertices `a`, the larger of `a` and `b`, and the largest of
`a`, `b`, `c`, as a chain of length two. -/
def MonoidChain.tri {n : ℕ} (m : MonoidChain M n) (a b c : Fin (n + 1)) : MonoidChain M 2 :=
  MonoidChain.reindex (SimplexCategory.mkOfLeComp a (a ⊔ b) (a ⊔ b ⊔ c) le_sup_left
    le_sup_left).toOrderHom m

/-- The entry of the edge from `a` to `b` of a chain, for `a ≤ b`. -/
theorem MonoidChain.edge_apply {n : ℕ} (m : MonoidChain M n) {a b : Fin (n + 1)} (hab : a ≤ b) :
    (m.edge a b).1 0 1 = m.1 a b := by
  change m.1 a (a ⊔ b) = m.1 a b
  rw [sup_eq_right.2 hab]

/-- The first entry of the triangle on `a ≤ b ≤ c` of a chain. -/
theorem MonoidChain.tri_apply_zero_one {n : ℕ} (m : MonoidChain M n) {a b : Fin (n + 1)}
    (c : Fin (n + 1)) (hab : a ≤ b) : (m.tri a b c).1 0 1 = m.1 a b := by
  change m.1 a (a ⊔ b) = m.1 a b
  rw [sup_eq_right.2 hab]

/-- The second entry of the triangle on `a ≤ b ≤ c` of a chain. -/
theorem MonoidChain.tri_apply_one_two {n : ℕ} (m : MonoidChain M n) {a b c : Fin (n + 1)}
    (hab : a ≤ b) (hbc : b ≤ c) : (m.tri a b c).1 1 2 = m.1 b c := by
  change m.1 (a ⊔ b) (a ⊔ b ⊔ c) = m.1 b c
  rw [sup_eq_right.2 hab, sup_eq_right.2 hbc]

/-- The long entry of the triangle on `a ≤ b ≤ c` of a chain. -/
theorem MonoidChain.tri_apply_zero_two {n : ℕ} (m : MonoidChain M n) {a b c : Fin (n + 1)}
    (hab : a ≤ b) (hbc : b ≤ c) : (m.tri a b c).1 0 2 = m.1 a c := by
  change m.1 a (a ⊔ b ⊔ c) = m.1 a c
  rw [sup_eq_right.2 hab, sup_eq_right.2 hbc]

/-- The face of a chain of length two opposite to the vertex `i`, as a chain of length one. -/
def MonoidChain.face (i : Fin 3) : MonoidChain M 2 →o MonoidChain M 1 :=
  MonoidChain.reindex (SimplexCategory.δ i).toOrderHom

/-- The face opposite to the vertex `0` is the second entry. -/
theorem MonoidChain.face_zero_apply (m : MonoidChain M 2) :
    (MonoidChain.face 0 m).1 0 1 = m.1 1 2 := rfl

/-- The face opposite to the vertex `1` is the long entry. -/
theorem MonoidChain.face_one_apply (m : MonoidChain M 2) :
    (MonoidChain.face 1 m).1 0 1 = m.1 0 2 := rfl

/-- The face opposite to the vertex `2` is the first entry. -/
theorem MonoidChain.face_two_apply (m : MonoidChain M 2) :
    (MonoidChain.face 2 m).1 0 1 = m.1 0 1 := rfl

variable (M)

/-- The double nerve of the 2-category with one object given by a preordered monoid `M`: the
bisimplicial space whose level `(k, l)` is the discrete space of chains `m⁰ ≤ … ≤ m^l` of
chains of `k` composable elements of `M`. Its first direction composes elements of `M` and its
second direction composes inequalities. -/
def monoidNerve : SimplicialObject (SimplicialObject SSet.{u}) where
  obj k := orderSpace (MonoidChain M k.unop.len)
  map θ := orderSpace.map (MonoidChain.reindex θ.unop.toOrderHom)
  map_id _ := rfl
  map_comp _ _ := rfl

variable {M}

/-- The chain of `k` composable elements underlying a point of the row `k` of the double
nerve. -/
def monoidNerve.chain {k : ℕ} (ω : (((monoidNerve M) _⦋k⦌) _⦋0⦌) _⦋0⦌) : MonoidChain M k :=
  orderNerve.pt (P := MonoidChain M k) ω

/-- The point of the row `k` of the double nerve given by a chain of `k` composable elements. -/
def monoidNerve.point {k : ℕ} (m : MonoidChain M k) : (((monoidNerve M) _⦋k⦌) _⦋0⦌) _⦋0⦌ :=
  orderNerve.vertex (P := MonoidChain M k) m

/-- Two points of a row of the double nerve with the same chain are equal. -/
theorem monoidNerve.chain_injective {k : ℕ} :
    Function.Injective (monoidNerve.chain (M := M) (k := k)) :=
  orderNerve.pt_injective (P := MonoidChain M k)

/-- The 1-morphism of the double nerve given by an element of the monoid. -/
def monoidNerve.arrow (x : M) : (((monoidNerve M) _⦋1⦌) _⦋0⦌) _⦋0⦌ :=
  monoidNerve.point (MonoidChain.ofList [x] 1)

/-- The element underlying the 1-morphism given by `x` is `x`. -/
theorem monoidNerve.chain_arrow (x : M) : (monoidNerve.chain (monoidNerve.arrow x)).1 0 1 = x :=
  MonoidChain.ofList_one_entry x

/-- Every 1-morphism of the double nerve is given by an element of the monoid. -/
theorem monoidNerve.arrow_chain (f : (((monoidNerve M) _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    monoidNerve.arrow ((monoidNerve.chain f).1 0 1) = f :=
  monoidNerve.chain_injective (MonoidChain.ext_one (MonoidChain.ofList_one_entry _))

/-- The chain underlying an edge of a simplex of the double nerve. -/
theorem monoidNerve.chain_edgeOf {n : ℕ} (ω : (((monoidNerve M) _⦋n⦌) _⦋0⦌) _⦋0⦌)
    (a b : Fin (n + 1)) :
    monoidNerve.chain (edgeOf (monoidNerve M) ω a b) = (monoidNerve.chain ω).edge a b := rfl

/-- The chain underlying a triangle of a simplex of the double nerve. -/
theorem monoidNerve.chain_triangleOf {n : ℕ} (ω : (((monoidNerve M) _⦋n⦌) _⦋0⦌) _⦋0⦌)
    (a b c : Fin (n + 1)) :
    monoidNerve.chain (triangleOf (monoidNerve M) ω a b c) = (monoidNerve.chain ω).tri a b c :=
  rfl

end MonoidChain

end HigherCat

namespace HigherCat

section Calculus

variable {M : Type u} [Monoid M] [Preorder M]

/-- An edge of a chain is compared with a chain of length one through their entries. -/
theorem MonoidChain.le_edge_iff {n : ℕ} (m : MonoidChain M n) (c : MonoidChain M 1)
    {a b : Fin (n + 1)} (hab : a ≤ b) : c ≤ m.edge a b ↔ c.1 0 1 ≤ m.1 a b := by
  rw [MonoidChain.le_iff_one, MonoidChain.edge_apply m hab]

/-- An edge of a chain is compared with a chain of length one through their entries. -/
theorem MonoidChain.edge_le_iff {n : ℕ} (m : MonoidChain M n) (c : MonoidChain M 1)
    {a b : Fin (n + 1)} (hab : a ≤ b) : m.edge a b ≤ c ↔ m.1 a b ≤ c.1 0 1 := by
  rw [MonoidChain.le_iff_one, MonoidChain.edge_apply m hab]

/-- Two triangles of a chain are compared through their entries. -/
theorem MonoidChain.tri_le_tri_iff {n : ℕ} (m : MonoidChain M n) {a b c a' b' c' : Fin (n + 1)}
    (hab : a ≤ b) (hbc : b ≤ c) (hab' : a' ≤ b') (hbc' : b' ≤ c') :
    m.tri a b c ≤ m.tri a' b' c' ↔
      m.1 a b ≤ m.1 a' b' ∧ m.1 b c ≤ m.1 b' c' ∧ m.1 a c ≤ m.1 a' c' := by
  rw [MonoidChain.le_iff_two, MonoidChain.tri_apply_zero_one m c hab,
    MonoidChain.tri_apply_zero_one m c' hab', MonoidChain.tri_apply_one_two m hab hbc,
    MonoidChain.tri_apply_one_two m hab' hbc', MonoidChain.tri_apply_zero_two m hab hbc,
    MonoidChain.tri_apply_zero_two m hab' hbc']

/-- The face opposite to the first vertex of a triangle of a chain is an edge of the chain. -/
theorem MonoidChain.face_zero_tri {n : ℕ} (m : MonoidChain M n) {a b c : Fin (n + 1)}
    (hab : a ≤ b) (hbc : b ≤ c) : MonoidChain.face 0 (m.tri a b c) = m.edge b c :=
  MonoidChain.ext_one ((MonoidChain.tri_apply_one_two m hab hbc).trans
    (MonoidChain.edge_apply m hbc).symm)

/-- The face opposite to the middle vertex of a triangle of a chain is an edge of the chain. -/
theorem MonoidChain.face_one_tri {n : ℕ} (m : MonoidChain M n) {a b c : Fin (n + 1)}
    (hab : a ≤ b) (hbc : b ≤ c) : MonoidChain.face 1 (m.tri a b c) = m.edge a c :=
  MonoidChain.ext_one ((MonoidChain.tri_apply_zero_two m hab hbc).trans
    (MonoidChain.edge_apply m (hab.trans hbc)).symm)

/-- The face opposite to the last vertex of a triangle of a chain is an edge of the chain. -/
theorem MonoidChain.face_two_tri {n : ℕ} (m : MonoidChain M n) {a b : Fin (n + 1)}
    (c : Fin (n + 1)) (hab : a ≤ b) : MonoidChain.face 2 (m.tri a b c) = m.edge a b :=
  MonoidChain.ext_one ((MonoidChain.tri_apply_zero_one m c hab).trans
    (MonoidChain.edge_apply m hab).symm)

/-- An arrow between two points of a row of the double nerve gives an inequality between their
chains. -/
theorem monoidNerve.le_of_src_tgt {k : ℕ} {u : HoArrow ((monoidNerve M) _⦋k⦌)}
    {s t : (((monoidNerve M) _⦋k⦌) _⦋0⦌) _⦋0⦌} (hs : u.src = s) (ht : u.tgt = t) :
    monoidNerve.chain s ≤ monoidNerve.chain t := by
  subst hs ht
  exact HoArrow.lo_le_hi (P := MonoidChain M k) u

/-- Arrows between two points of a row of the double nerve exist exactly when their chains are
comparable. -/
theorem monoidNerve.exists_src_tgt_iff {k : ℕ} (s t : (((monoidNerve M) _⦋k⦌) _⦋0⦌) _⦋0⦌) :
    (∃ u : HoArrow ((monoidNerve M) _⦋k⦌), u.src = s ∧ u.tgt = t) ↔
      monoidNerve.chain s ≤ monoidNerve.chain t :=
  HoArrow.exists_src_tgt_iff (P := MonoidChain M k) s t

/-- An arrow between two points of a row of the double nerve is invertible exactly when the
reverse inequality between their chains holds. -/
theorem monoidNerve.isIso_iff {k : ℕ} {u : HoArrow ((monoidNerve M) _⦋k⦌)}
    {s t : (((monoidNerve M) _⦋k⦌) _⦋0⦌) _⦋0⦌} (hs : u.src = s) (ht : u.tgt = t) :
    u.IsIso ↔
      monoidNerve.chain t ≤ monoidNerve.chain s := by
  subst hs ht
  exact HoArrow.isIso_iff_hi_le_lo (P := MonoidChain M k) u

end Calculus

end HigherCat

namespace HigherCat

section Cell

variable {M : Type u} [Monoid M] [Preorder M]

/-- The identity chain of length one obtained from a chain of length two by passing to the
first vertex of its last edge. -/
def MonoidChain.unitAt : MonoidChain M 2 →o MonoidChain M 1 :=
  (MonoidChain.reindex (SimplexCategory.σ (0 : Fin 1)).toOrderHom).comp
    ((MonoidChain.reindex (SimplexCategory.δ (1 : Fin 2)).toOrderHom).comp (MonoidChain.face 0))

/-- The entry of the identity chain is `1`. -/
theorem MonoidChain.unitAt_apply (c : MonoidChain M 2) : (MonoidChain.unitAt c).1 0 1 = 1 :=
  c.apply_self _

/-- The chains of the end points of an arrow of a row of the double nerve are comparable. -/
theorem monoidNerve.chain_src_le_chain_tgt {k : ℕ} (u : HoArrow ((monoidNerve M) _⦋k⦌)) :
    monoidNerve.chain u.src ≤ monoidNerve.chain u.tgt :=
  HoArrow.lo_le_hi (P := MonoidChain M k) u

/-- Composition of arrows of a row of the double nerve, in terms of the chains of the end
points. -/
theorem monoidNerve.isComposite_iff {k : ℕ} {u v w : HoArrow ((monoidNerve M) _⦋k⦌)} :
    HoArrow.IsComposite u v w ↔ monoidNerve.chain u.tgt = monoidNerve.chain v.src ∧
      monoidNerve.chain w.src = monoidNerve.chain u.src ∧
      monoidNerve.chain w.tgt = monoidNerve.chain v.tgt :=
  HoArrow.isComposite_iff_lo_hi (P := MonoidChain M k)

/-- An arrow of a row of the double nerve is the identity arrow of a point exactly when the
chains of its end points are the chain of that point. -/
theorem monoidNerve.eq_id_iff {k : ℕ} (u : HoArrow ((monoidNerve M) _⦋k⦌))
    (e : (((monoidNerve M) _⦋k⦌) _⦋0⦌) _⦋0⦌) :
    u = HoArrow.id e ↔ monoidNerve.chain u.src = monoidNerve.chain e ∧
      monoidNerve.chain u.tgt = monoidNerve.chain e :=
  ⟨fun h => by subst h; exact ⟨rfl, rfl⟩,
    fun h => HoArrow.ext_order (P := MonoidChain M k) h.1 h.2⟩

/-- The chain of the source of a face of an arrow between triangles. -/
theorem monoidNerve.chain_src_map_δ (u : HoArrow ((monoidNerve M) _⦋2⦌)) (i : Fin 3) :
    monoidNerve.chain (u.map ((monoidNerve M).δ i)).src =
      MonoidChain.face i (monoidNerve.chain u.src) := rfl

/-- The chain of the target of a face of an arrow between triangles. -/
theorem monoidNerve.chain_tgt_map_δ (u : HoArrow ((monoidNerve M) _⦋2⦌)) (i : Fin 3) :
    monoidNerve.chain (u.map ((monoidNerve M).δ i)).tgt =
      MonoidChain.face i (monoidNerve.chain u.tgt) := rfl

/-- The chain of the source of the arrow between identities induced by an arrow between
triangles. -/
theorem monoidNerve.chain_src_unit (u : HoArrow ((monoidNerve M) _⦋2⦌)) :
    monoidNerve.chain ((((u.map ((monoidNerve M).δ 0)).map ((monoidNerve M).δ 1)).map
      ((monoidNerve M).σ 0)).src) = MonoidChain.unitAt (monoidNerve.chain u.src) := rfl

/-- The chain of the target of the arrow between identities induced by an arrow between
triangles. -/
theorem monoidNerve.chain_tgt_unit (u : HoArrow ((monoidNerve M) _⦋2⦌)) :
    monoidNerve.chain ((((u.map ((monoidNerve M).δ 0)).map ((monoidNerve M).δ 1)).map
      ((monoidNerve M).σ 0)).tgt) = MonoidChain.unitAt (monoidNerve.chain u.tgt) := rfl

/-- The arrows presenting an adjunction, for arbitrary triangles and edges of the double nerve
of a preordered monoid, in terms of inequalities and equalities between the chains and their
faces. -/
theorem monoidNerve.adjunctionArrows_iff
    (sA tA sB tB sC tC sD tD sT tT : (((monoidNerve M) _⦋2⦌) _⦋0⦌) _⦋0⦌)
    (eA eB eC eD e₁ e₂ : (((monoidNerve M) _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    AdjunctionArrows (monoidNerve M) sA tA sB tB sC tC sD tD sT tT eA eB eC eD e₁ e₂ ↔
    (monoidNerve.chain sA ≤ monoidNerve.chain tA ∧ monoidNerve.chain sB ≤ monoidNerve.chain tB ∧
      monoidNerve.chain sC ≤ monoidNerve.chain tC ∧ monoidNerve.chain sD ≤ monoidNerve.chain tD ∧
      monoidNerve.chain sT ≤ monoidNerve.chain tT ∧ monoidNerve.chain tT ≤ monoidNerve.chain sT) ∧
    (MonoidChain.face 0 (monoidNerve.chain sA) = monoidNerve.chain eA ∧
      MonoidChain.face 0 (monoidNerve.chain tA) = monoidNerve.chain eA ∧
      MonoidChain.face 2 (monoidNerve.chain sB) = monoidNerve.chain eB ∧
      MonoidChain.face 2 (monoidNerve.chain tB) = monoidNerve.chain eB ∧
      MonoidChain.face 2 (monoidNerve.chain sC) = monoidNerve.chain eC ∧
      MonoidChain.face 2 (monoidNerve.chain tC) = monoidNerve.chain eC ∧
      MonoidChain.face 0 (monoidNerve.chain sD) = monoidNerve.chain eD ∧
      MonoidChain.face 0 (monoidNerve.chain tD) = monoidNerve.chain eD) ∧
    (MonoidChain.unitAt (monoidNerve.chain sT) = MonoidChain.face 0 (monoidNerve.chain sC) ∧
      MonoidChain.face 2 (monoidNerve.chain sA) = MonoidChain.unitAt (monoidNerve.chain tT) ∧
      MonoidChain.face 2 (monoidNerve.chain tA) = MonoidChain.face 0 (monoidNerve.chain tC)) ∧
    (MonoidChain.face 1 (monoidNerve.chain sT) = MonoidChain.face 2 (monoidNerve.chain sD) ∧
      MonoidChain.face 0 (monoidNerve.chain sB) = MonoidChain.face 1 (monoidNerve.chain tT) ∧
      MonoidChain.face 0 (monoidNerve.chain tB) = MonoidChain.face 2 (monoidNerve.chain tD)) ∧
    (MonoidChain.face 1 (monoidNerve.chain tA) = MonoidChain.face 1 (monoidNerve.chain sB) ∧
      MonoidChain.face 0 (monoidNerve.chain tT) = MonoidChain.face 1 (monoidNerve.chain sA) ∧
      monoidNerve.chain e₁ = MonoidChain.face 0 (monoidNerve.chain sT) ∧
      monoidNerve.chain e₁ = MonoidChain.face 1 (monoidNerve.chain tB)) ∧
    (MonoidChain.face 1 (monoidNerve.chain tC) = MonoidChain.face 1 (monoidNerve.chain sD) ∧
      MonoidChain.face 1 (monoidNerve.chain tD) = MonoidChain.face 2 (monoidNerve.chain tT) ∧
      monoidNerve.chain e₂ = MonoidChain.face 1 (monoidNerve.chain sC) ∧
      monoidNerve.chain e₂ = MonoidChain.face 2 (monoidNerve.chain sT)) := by
  constructor
  · rintro ⟨A, B, C, D, T, T', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hT, hT', hA, hB,
      hC, hD, hu, hv, ⟨z, hz, hz'⟩, ⟨z', hw, hw'⟩⟩
    rw [monoidNerve.isComposite_iff] at hT hT' hu hv hz hz' hw hw'
    rw [monoidNerve.eq_id_iff] at hA hB hC hD
    simp only [monoidNerve.chain_src_map_δ, monoidNerve.chain_tgt_map_δ,
      monoidNerve.chain_src_unit, monoidNerve.chain_tgt_unit, HoArrow.src_id, HoArrow.tgt_id]
      at hT hT' hA hB hC hD hu hv hz hz' hw hw'
    obtain ⟨t1, -, t3⟩ := hT
    have hle := monoidNerve.chain_src_le_chain_tgt T'
    rw [← t1, ← t3] at hle hu hv hw'
    exact ⟨⟨monoidNerve.chain_src_le_chain_tgt A, monoidNerve.chain_src_le_chain_tgt B,
        monoidNerve.chain_src_le_chain_tgt C, monoidNerve.chain_src_le_chain_tgt D,
        monoidNerve.chain_src_le_chain_tgt T, hle⟩,
      ⟨hA.1, hA.2, hB.1, hB.2, hC.1, hC.2, hD.1, hD.2⟩, ⟨hu.1, hu.2.1, hu.2.2⟩,
      ⟨hv.1, hv.2.1, hv.2.2⟩, ⟨hz.1, hz'.1.trans hz.2.1, hz'.2.1, hz'.2.2.trans hz.2.2⟩,
      ⟨hw.1, hw.2.2.symm.trans hw'.1, hw'.2.1.trans hw.2.1, hw'.2.2⟩⟩
  · rintro ⟨⟨hA, hB, hC, hD, hT, hT'⟩, ⟨a1, a2, b1, b2, c1, c2, d1, d2⟩, ⟨u1, u2, u3⟩,
      ⟨v1, v2, v3⟩, ⟨z1, z2, z3, z4⟩, ⟨w1, w2, w3, w4⟩⟩
    obtain ⟨A, rfl, rfl⟩ := (monoidNerve.exists_src_tgt_iff sA tA).2 hA
    obtain ⟨B, rfl, rfl⟩ := (monoidNerve.exists_src_tgt_iff sB tB).2 hB
    obtain ⟨C, rfl, rfl⟩ := (monoidNerve.exists_src_tgt_iff sC tC).2 hC
    obtain ⟨D, rfl, rfl⟩ := (monoidNerve.exists_src_tgt_iff sD tD).2 hD
    obtain ⟨T, rfl, rfl⟩ := (monoidNerve.exists_src_tgt_iff sT tT).2 hT
    obtain ⟨T', hs', ht'⟩ := (monoidNerve.exists_src_tgt_iff T.tgt T.src).2 hT'
    have hz1 : monoidNerve.chain (A.map ((monoidNerve M).δ 1)).src ≤
        monoidNerve.chain (B.map ((monoidNerve M).δ 1)).tgt := by
      rw [monoidNerve.chain_src_map_δ, monoidNerve.chain_tgt_map_δ]
      exact ((MonoidChain.face 1).monotone hA).trans
        (z1.le.trans ((MonoidChain.face 1).monotone hB))
    have hz2 : monoidNerve.chain (C.map ((monoidNerve M).δ 1)).src ≤
        monoidNerve.chain (D.map ((monoidNerve M).δ 1)).tgt := by
      rw [monoidNerve.chain_src_map_δ, monoidNerve.chain_tgt_map_δ]
      exact ((MonoidChain.face 1).monotone hC).trans
        (w1.le.trans ((MonoidChain.face 1).monotone hD))
    obtain ⟨z, hzs, hzt⟩ := (monoidNerve.exists_src_tgt_iff _ _).2 hz1
    obtain ⟨z', hzs', hzt'⟩ := (monoidNerve.exists_src_tgt_iff _ _).2 hz2
    refine ⟨A, B, C, D, T, T', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ⟨z, ?_, ?_⟩, ⟨z', ?_, ?_⟩⟩
    · rw [monoidNerve.isComposite_iff]
      refine ⟨congrArg _ hs'.symm, ?_, ?_⟩
      · rw [HoArrow.src_id]
      · rw [HoArrow.tgt_id, ht']
    · rw [monoidNerve.isComposite_iff]
      refine ⟨congrArg _ ht', ?_, ?_⟩
      · rw [HoArrow.src_id, hs']
      · rw [HoArrow.tgt_id]
    · rw [monoidNerve.eq_id_iff]
      exact ⟨a1, a2⟩
    · rw [monoidNerve.eq_id_iff]
      exact ⟨b1, b2⟩
    · rw [monoidNerve.eq_id_iff]
      exact ⟨c1, c2⟩
    · rw [monoidNerve.eq_id_iff]
      exact ⟨d1, d2⟩
    · simp only [monoidNerve.isComposite_iff, monoidNerve.chain_src_unit,
        monoidNerve.chain_tgt_unit, monoidNerve.chain_src_map_δ, monoidNerve.chain_tgt_map_δ,
        hs', ht']
      exact ⟨u1, u2, u3⟩
    · simp only [monoidNerve.isComposite_iff, monoidNerve.chain_src_map_δ,
        monoidNerve.chain_tgt_map_δ, hs', ht']
      exact ⟨v1, v2, v3⟩
    · simp only [monoidNerve.isComposite_iff, monoidNerve.chain_src_map_δ,
        monoidNerve.chain_tgt_map_δ, hzs, hzt]
      exact ⟨z1, trivial, trivial⟩
    · simp only [monoidNerve.isComposite_iff, monoidNerve.chain_src_map_δ,
        monoidNerve.chain_tgt_map_δ, HoArrow.src_id, HoArrow.tgt_id, hzs, hzt]
      exact ⟨z2, z3, z4⟩
    · simp only [monoidNerve.isComposite_iff, monoidNerve.chain_src_map_δ,
        monoidNerve.chain_tgt_map_δ, hzs', hzt']
      exact ⟨w1, trivial, trivial⟩
    · simp only [monoidNerve.isComposite_iff, monoidNerve.chain_src_map_δ,
        monoidNerve.chain_tgt_map_δ, HoArrow.src_id, HoArrow.tgt_id, hzs', hzt', hs', ht']
      exact ⟨w2, w3, w4⟩

/-- The inequalities saying that a chain of four elements `g', f, g, f'` of a preordered monoid
presents an adjunction between `f` and `g`: the unit inequality `1 ≤ f * g`, the two counit
inequalities `g * f' ≤ 1` and `g' * f ≤ 1`, and `f'` and `g'` related in both directions to `f`
and to `g`. -/
def MonoidChain.IsAdjunction (m : MonoidChain M 4) : Prop :=
  1 ≤ m.1 1 2 * m.1 2 3 ∧ m.1 2 3 * m.1 3 4 ≤ 1 ∧ m.1 0 1 * m.1 1 2 ≤ 1 ∧
    m.1 1 2 ≤ m.1 3 4 ∧ m.1 3 4 ≤ m.1 1 2 ∧ m.1 2 3 ≤ m.1 0 1 ∧ m.1 0 1 ≤ m.1 2 3

/-- A chain of length one is the identity chain of a chain of length two exactly when its
entry is `1`. -/
theorem MonoidChain.eq_unitAt_iff (d : MonoidChain M 1) (c : MonoidChain M 2) :
    d = MonoidChain.unitAt c ↔ d.1 0 1 = 1 :=
  ⟨fun h => h ▸ MonoidChain.unitAt_apply c,
    fun h => MonoidChain.ext_one (h.trans (MonoidChain.unitAt_apply c).symm)⟩

/-- The identity chain of a chain of length two is a given chain of length one exactly when the
entry of the latter is `1`. -/
theorem MonoidChain.unitAt_eq_iff (c : MonoidChain M 2) (d : MonoidChain M 1) :
    MonoidChain.unitAt c = d ↔ d.1 0 1 = 1 :=
  eq_comm.trans (MonoidChain.eq_unitAt_iff d c)

/-- In the double nerve of a preordered monoid whose multiplication is monotone in both
arguments, a 4-simplex presents an adjunction exactly when its chain satisfies the unit and
counit inequalities. -/
theorem monoidNerve.cell_iff [MulLeftMono M] [MulRightMono M]
    (ω : (((monoidNerve M) _⦋4⦌) _⦋0⦌) _⦋0⦌) :
    AdjunctionArrows (monoidNerve M)
      (triangleOf (monoidNerve M) ω 3 3 4) (triangleOf (monoidNerve M) ω 1 3 4)
      (triangleOf (monoidNerve M) ω 1 2 4) (triangleOf (monoidNerve M) ω 1 2 2)
      (triangleOf (monoidNerve M) ω 0 1 1) (triangleOf (monoidNerve M) ω 0 1 3)
      (triangleOf (monoidNerve M) ω 0 2 3) (triangleOf (monoidNerve M) ω 2 2 3)
      (triangleOf (monoidNerve M) ω 0 1 2) (triangleOf (monoidNerve M) ω 2 3 4)
      (edgeOf (monoidNerve M) ω 3 4) (edgeOf (monoidNerve M) ω 1 2)
      (edgeOf (monoidNerve M) ω 0 1) (edgeOf (monoidNerve M) ω 2 3)
      (edgeOf (monoidNerve M) ω 1 2) (edgeOf (monoidNerve M) ω 0 1) ↔
    (monoidNerve.chain ω).IsAdjunction := by
  rw [monoidNerve.adjunctionArrows_iff]
  simp (disch := decide) only [monoidNerve.chain_triangleOf, monoidNerve.chain_edgeOf,
    MonoidChain.tri_le_tri_iff, MonoidChain.face_zero_tri, MonoidChain.face_one_tri,
    MonoidChain.face_two_tri, MonoidChain.eq_unitAt_iff, MonoidChain.unitAt_eq_iff,
    MonoidChain.edge_apply]
  have e11 := (monoidNerve.chain ω).apply_self 1
  have e22 := (monoidNerve.chain ω).apply_self 2
  have e33 := (monoidNerve.chain ω).apply_self 3
  have e13 := (monoidNerve.chain ω).apply_mul_apply (i := 1) (j := 2) (l := 3) (by decide)
    (by decide)
  have e24 := (monoidNerve.chain ω).apply_mul_apply (i := 2) (j := 3) (l := 4) (by decide)
    (by decide)
  have e02 := (monoidNerve.chain ω).apply_mul_apply (i := 0) (j := 1) (l := 2) (by decide)
    (by decide)
  have e14 := (monoidNerve.chain ω).apply_mul_apply (i := 1) (j := 3) (l := 4) (by decide)
    (by decide)
  have e14' := (monoidNerve.chain ω).apply_mul_apply (i := 1) (j := 2) (l := 4) (by decide)
    (by decide)
  have e03 := (monoidNerve.chain ω).apply_mul_apply (i := 0) (j := 1) (l := 3) (by decide)
    (by decide)
  have e03' := (monoidNerve.chain ω).apply_mul_apply (i := 0) (j := 2) (l := 3) (by decide)
    (by decide)
  constructor
  · rintro ⟨⟨⟨a1, -, -⟩, ⟨-, b2, -⟩, -, ⟨d1, -, -⟩, ⟨t1, t2, -⟩, t1', t2', -⟩, -⟩
    exact ⟨(e33.symm.le.trans a1).trans e13.symm.le, e24.le.trans (b2.trans e22.le),
      e02.le.trans (d1.trans e22.le), t2, t2', t1', t1⟩
  · rintro ⟨u, c1, c2, p1, p2, q1, q2⟩
    exact ⟨⟨⟨e33.le.trans (u.trans e13.le), le_rfl,
          (one_mul _).symm.le.trans ((mul_le_mul' (u.trans e13.le) le_rfl).trans e14.le)⟩,
        ⟨le_rfl, e24.symm.le.trans (c1.trans e22.symm.le),
          e14'.symm.le.trans ((mul_le_mul' le_rfl (e24.symm.le.trans c1)).trans (mul_one _).le)⟩,
        ⟨le_rfl, e11.le.trans (u.trans e13.le),
          (mul_one _).symm.le.trans ((mul_le_mul' le_rfl (u.trans e13.le)).trans e03.le)⟩,
        ⟨e02.symm.le.trans (c2.trans e22.symm.le), le_rfl,
          e03'.symm.le.trans ((mul_le_mul' (e02.symm.le.trans c2) le_rfl).trans (one_mul _).le)⟩,
        ⟨q2, p1, e02.symm.le.trans ((mul_le_mul' q2 p1).trans e24.le)⟩,
        q1, p2, e24.symm.le.trans ((mul_le_mul' q1 p2).trans e02.le)⟩,
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩,
      ⟨e11, e33, trivial⟩, ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, trivial, trivial⟩,
      trivial, trivial, trivial, trivial⟩

/-- Invertible arrows between two points of a row of the double nerve exist exactly when their
chains are related in both directions. -/
theorem monoidNerve.exists_isIso_src_tgt_iff {k : ℕ}
    (s t : (((monoidNerve M) _⦋k⦌) _⦋0⦌) _⦋0⦌) :
    (∃ e : HoArrow ((monoidNerve M) _⦋k⦌), e.IsIso ∧ e.src = s ∧ e.tgt = t) ↔
      monoidNerve.chain s ≤ monoidNerve.chain t ∧ monoidNerve.chain t ≤ monoidNerve.chain s := by
  constructor
  · rintro ⟨e, he, hs, ht⟩
    exact ⟨monoidNerve.le_of_src_tgt hs ht, (monoidNerve.isIso_iff hs ht).1 he⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨e, hs, ht⟩ := (monoidNerve.exists_src_tgt_iff s t).2 h1
    exact ⟨e, (monoidNerve.isIso_iff hs ht).2 h2, hs, ht⟩

/-- A 1-morphism of the double nerve is isomorphic to an edge of a simplex exactly when its
element is related in both directions to the entry of the chain of the simplex. -/
theorem monoidNerve.exists_isIso_edgeOf_iff {n : ℕ} (f : (((monoidNerve M) _⦋1⦌) _⦋0⦌) _⦋0⦌)
    (ω : (((monoidNerve M) _⦋n⦌) _⦋0⦌) _⦋0⦌) {a b : Fin (n + 1)} (hab : a ≤ b) :
    (∃ e : HoArrow ((monoidNerve M) _⦋1⦌), e.IsIso ∧ e.src = f ∧
        e.tgt = edgeOf (monoidNerve M) ω a b) ↔
      (monoidNerve.chain f).1 0 1 ≤ (monoidNerve.chain ω).1 a b ∧
        (monoidNerve.chain ω).1 a b ≤ (monoidNerve.chain f).1 0 1 := by
  rw [monoidNerve.exists_isIso_src_tgt_iff, monoidNerve.chain_edgeOf,
    MonoidChain.le_edge_iff _ _ hab, MonoidChain.edge_le_iff _ _ hab]

/-- In the double nerve of a preordered monoid whose multiplication is monotone in both
arguments, a 4-simplex presenting an adjunction with edges isomorphic to `f` and to `g` exists
exactly when the elements `x` of `f` and `y` of `g` satisfy `1 ≤ x * y` and `y * x ≤ 1`. -/
theorem monoidNerve.exists_simplex_edges_iff [MulLeftMono M] [MulRightMono M]
    {cell : (((monoidNerve M) _⦋4⦌) _⦋0⦌) _⦋0⦌ → Prop}
    (hcell : ∀ ω, cell ω ↔ (monoidNerve.chain ω).IsAdjunction)
    (f g : (((monoidNerve M) _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    (∃ ω, cell ω ∧
      (∃ e : HoArrow ((monoidNerve M) _⦋1⦌), e.IsIso ∧ e.src = f ∧
        e.tgt = edgeOf (monoidNerve M) ω 1 2) ∧
      ∃ e : HoArrow ((monoidNerve M) _⦋1⦌), e.IsIso ∧ e.src = g ∧
        e.tgt = edgeOf (monoidNerve M) ω 2 3) ↔
    1 ≤ (monoidNerve.chain f).1 0 1 * (monoidNerve.chain g).1 0 1 ∧
      (monoidNerve.chain g).1 0 1 * (monoidNerve.chain f).1 0 1 ≤ 1 := by
  constructor
  · rintro ⟨ω, hω, hf, hg⟩
    rw [monoidNerve.exists_isIso_edgeOf_iff f ω (by decide)] at hf
    rw [monoidNerve.exists_isIso_edgeOf_iff g ω (by decide)] at hg
    obtain ⟨u, c1, -, p1, -, -, -⟩ := (hcell ω).1 hω
    exact ⟨u.trans (mul_le_mul' hf.2 hg.2), (mul_le_mul' hg.1 (hf.1.trans p1)).trans c1⟩
  · rintro ⟨u, c⟩
    obtain ⟨h01, h12, h23, h34⟩ := MonoidChain.ofList_four_entries
      ((monoidNerve.chain g).1 0 1) ((monoidNerve.chain f).1 0 1) ((monoidNerve.chain g).1 0 1)
      ((monoidNerve.chain f).1 0 1)
    refine ⟨monoidNerve.point (MonoidChain.ofList [(monoidNerve.chain g).1 0 1,
      (monoidNerve.chain f).1 0 1, (monoidNerve.chain g).1 0 1, (monoidNerve.chain f).1 0 1] 4),
      (hcell _).2 ?_, ?_, ?_⟩
    · exact ⟨(congrArg₂ (· * ·) h12 h23).symm ▸ u, (congrArg₂ (· * ·) h23 h34).symm ▸ c,
        (congrArg₂ (· * ·) h01 h12).symm ▸ c, h12.le.trans h34.symm.le, h34.le.trans h12.symm.le,
        h23.le.trans h01.symm.le, h01.le.trans h23.symm.le⟩
    · rw [monoidNerve.exists_isIso_edgeOf_iff f _ (by decide)]
      exact ⟨h12.symm.le, h12.le⟩
    · rw [monoidNerve.exists_isIso_edgeOf_iff g _ (by decide)]
      exact ⟨h23.symm.le, h23.le⟩

end Cell

section Examples

variable {P : Type u} [Preorder P]

/-- Monotone self-maps of a preorder `P`, multiplied in diagrammatic order: `f * g` is `f`
followed by `g`. They are the 1-morphisms of the 2-category with the single object `P`, in which
there is a 2-morphism from `f` to `g` exactly when `f ≤ g` pointwise. -/
structure MonotoneEnd (P : Type u) [Preorder P] where
  /-- The underlying monotone map. -/
  toOrderHom : P →o P

instance MonotoneEnd.instMonoid : Monoid (MonotoneEnd P) where
  mul f g := ⟨g.toOrderHom.comp f.toOrderHom⟩
  one := ⟨OrderHom.id⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

instance MonotoneEnd.instPreorder : Preorder (MonotoneEnd P) :=
  Preorder.lift MonotoneEnd.toOrderHom

instance MonotoneEnd.instMulLeftMono : MulLeftMono (MonotoneEnd P) :=
  ⟨fun f _ _ h a => h (f.toOrderHom a)⟩

instance MonotoneEnd.instMulRightMono : MulRightMono (MonotoneEnd P) :=
  ⟨fun f _ _ h a => f.toOrderHom.monotone (h a)⟩

/-- Two monotone self-maps `l` and `u` form a Galois connection exactly when the identity lies
below `l` followed by `u` and `u` followed by `l` lies below the identity. -/
theorem MonotoneEnd.galoisConnection_iff (l u : P →o P) :
    GaloisConnection l u ↔
      (1 : MonotoneEnd P) ≤ ⟨l⟩ * ⟨u⟩ ∧ (⟨u⟩ * ⟨l⟩ : MonotoneEnd P) ≤ 1 :=
  ⟨fun h => ⟨fun a => h.le_u_l a, fun a => h.l_u_le a⟩,
    fun h => GaloisConnection.monotone_intro u.monotone l.monotone h.1 h.2⟩

end Examples

section Push

variable {M : Type u} [CommMonoid M]

/-- For a family `g i j` with `g i j = 1` for `j ≤ i` and `g i j * g j l = g i l` for
`i ≤ j ≤ l`, the entry `g a b` is the product of the steps `g j (j + 1)` with
`a < j + 1 ≤ b`. -/
theorem prod_steps_eq {m : ℕ} (g : Fin (m + 1) → Fin (m + 1) → M)
    (h1 : ∀ i j, j ≤ i → g i j = 1) (h2 : ∀ i j l, i ≤ j → j ≤ l → g i j * g j l = g i l)
    (a b : Fin (m + 1)) :
    ∏ j : Fin m, (if a < j.succ ∧ j.succ ≤ b then g j.castSucc j.succ else 1) = g a b := by
  induction b using Fin.induction with
  | zero =>
    rw [h1 a 0 (Fin.zero_le a)]
    apply Finset.prod_eq_one
    intro j _
    rw [if_neg]
    rintro ⟨-, h⟩
    exact absurd (Fin.le_zero_iff.1 h) (Fin.succ_ne_zero j)
  | succ i ih =>
    have key : ∀ j : Fin m,
        (if a < j.succ ∧ j.succ ≤ i.succ then g j.castSucc j.succ else 1) =
          (if a < j.succ ∧ j.succ ≤ i.castSucc then g j.castSucc j.succ else 1) *
            (if j = i then (if a < i.succ then g i.castSucc i.succ else 1) else 1) := by
      intro j
      by_cases hji : j = i
      · subst hji
        have hj : ¬ (j.succ ≤ j.castSucc) := by
          simp [Fin.le_def]
        simp only [hj, le_refl, and_true, and_false, if_false, one_mul, if_true]
      · rw [if_neg hji, mul_one]
        have hji' : (j.succ ≤ i.succ) ↔ (j.succ ≤ i.castSucc) := by
          have := Fin.val_ne_of_ne hji
          simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
          omega
        simp only [hji']
    simp only [key]
    rw [Finset.prod_mul_distrib, ih, Finset.prod_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]
    by_cases ha : a < i.succ
    · rw [if_pos ha]
      exact h2 _ _ _ (Fin.le_castSucc_iff.2 ha) (Fin.castSucc_le_succ i)
    · rw [if_neg ha, mul_one, h1 a i.succ (not_lt.1 ha),
        h1 a i.castSucc ((Fin.castSucc_le_succ i).trans (not_lt.1 ha))]

/-- The chain obtained from a chain `c` of length `m` along a map `φ` from `⟨m⟩` to `⟨k⟩`: its
entry from `a` to `b` is the product of the steps of `c` whose index is sent into the interval
from `a + 1` to `b`. For a commutative monoid this is the action of the maps of Segal's category
on tuples: the step `i` of the new chain is the product of the steps sent to `i`. -/
def MonoidChain.push {m k : ℕ} (φ : Fin (m + 1) → Fin (k + 1)) (c : MonoidChain M m) :
    MonoidChain M k :=
  ⟨fun a b => ∏ j : Fin m, if a < φ j.succ ∧ φ j.succ ≤ b then c.1 j.castSucc j.succ else 1,
    fun a b hba => Finset.prod_eq_one fun j _ =>
      if_neg fun h => absurd (h.1.trans_le h.2) (not_lt.2 hba),
    fun a b l hab hbl => by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases h1 : a < φ j.succ
      · by_cases h2 : φ j.succ ≤ b
        · rw [if_pos ⟨h1, h2⟩, if_neg (fun h => absurd h2 (not_le.2 h.1)), mul_one,
            if_pos ⟨h1, h2.trans hbl⟩]
        · rw [if_neg (fun h => h2 h.2), one_mul]
          by_cases h3 : φ j.succ ≤ l
          · rw [if_pos ⟨not_le.1 h2, h3⟩, if_pos ⟨h1, h3⟩]
          · rw [if_neg (fun h => h3 h.2), if_neg (fun h => h3 h.2)]
      · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h1 (hab.trans_lt h.1)),
          if_neg (fun h => h1 h.1), one_mul]⟩

/-- The entries of the chain obtained along a map of pointed sets. -/
theorem MonoidChain.push_apply {m k : ℕ} (φ : Fin (m + 1) → Fin (k + 1)) (c : MonoidChain M m)
    (a b : Fin (k + 1)) :
    (MonoidChain.push φ c).1 a b =
      ∏ j : Fin m, if a < φ j.succ ∧ φ j.succ ≤ b then c.1 j.castSucc j.succ else 1 := rfl

/-- Along the identity map a chain is unchanged. -/
theorem MonoidChain.push_id {m : ℕ} (c : MonoidChain M m) : MonoidChain.push id c = c :=
  Subtype.ext (funext fun a => funext fun b => prod_steps_eq c.1 c.2.1 c.2.2 a b)

/-- The steps of the chain obtained along a map: the step `l` is the product of the steps sent
to `l`. -/
theorem MonoidChain.push_step {m k : ℕ} (φ : Fin (m + 1) → Fin (k + 1)) (c : MonoidChain M m)
    (l : Fin k) :
    (MonoidChain.push φ c).1 l.castSucc l.succ =
      ∏ j : Fin m, if φ j.succ = l.succ then c.1 j.castSucc j.succ else 1 := by
  refine (MonoidChain.push_apply φ c _ _).trans (Finset.prod_congr rfl fun j _ => ?_)
  have h : (l.castSucc < φ j.succ ∧ φ j.succ ≤ l.succ) ↔ φ j.succ = l.succ := by
    rw [Fin.castSucc_lt_iff_succ_le, le_antisymm_iff, and_comm]
  simp only [h]

/-- Composition of maps of pointed sets corresponds to iterating the construction, provided
the second map preserves the base point. -/
theorem MonoidChain.push_comp {m k r : ℕ} (φ : Fin (m + 1) → Fin (k + 1))
    (ψ : Fin (k + 1) → Fin (r + 1)) (hψ : ψ 0 = 0) (c : MonoidChain M m) :
    MonoidChain.push (ψ ∘ φ) c = MonoidChain.push ψ (MonoidChain.push φ c) := by
  apply Subtype.ext
  funext a b
  change (∏ j : Fin m, if a < ψ (φ j.succ) ∧ ψ (φ j.succ) ≤ b then c.1 j.castSucc j.succ else 1) =
    ∏ l : Fin k, if a < ψ l.succ ∧ ψ l.succ ≤ b then
      (MonoidChain.push φ c).1 l.castSucc l.succ else 1
  simp only [MonoidChain.push_step]
  have h : ∀ l : Fin k, (if a < ψ l.succ ∧ ψ l.succ ≤ b then
        ∏ j : Fin m, (if φ j.succ = l.succ then c.1 j.castSucc j.succ else 1) else 1) =
      ∏ j : Fin m, if φ j.succ = l.succ ∧ a < ψ l.succ ∧ ψ l.succ ≤ b then
        c.1 j.castSucc j.succ else 1 := by
    intro l
    by_cases hl : a < ψ l.succ ∧ ψ l.succ ≤ b
    · rw [if_pos hl]
      exact Finset.prod_congr rfl fun j _ => by simp only [hl, and_true, and_self]
    · rw [if_neg hl]
      exact (Finset.prod_eq_one fun j _ => if_neg fun h => hl h.2).symm
  simp only [h]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases Fin.eq_zero_or_eq_succ (φ j.succ) with h0 | ⟨l₀, hl₀⟩
  · rw [h0, hψ, if_neg (fun h => absurd h.1 (Fin.not_lt_zero a))]
    exact (Finset.prod_eq_one fun l _ => if_neg fun h => Fin.succ_ne_zero l h.1.symm).symm
  · rw [hl₀, Finset.prod_eq_single l₀]
    · simp only [true_and]
    · intro l _ hl
      exact if_neg fun h => hl (Fin.succ_injective _ h.1).symm
    · intro h
      exact absurd (Finset.mem_univ l₀) h

end Push

section Gamma

variable {M : Type u} [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- The construction of a chain along a map of pointed sets is monotone in the chain. -/
def MonoidChain.pushHom {m k : ℕ} (φ : Fin (m + 1) → Fin (k + 1)) :
    MonoidChain M m →o MonoidChain M k where
  toFun := MonoidChain.push φ
  monotone' c c' h a b := by
    change (∏ j : Fin m, if a < φ j.succ ∧ φ j.succ ≤ b then c.1 j.castSucc j.succ else 1) ≤
      ∏ j : Fin m, if a < φ j.succ ∧ φ j.succ ≤ b then c'.1 j.castSucc j.succ else 1
    refine Finset.prod_le_prod' fun (j : Fin m) _ => ?_
    by_cases hj : a < φ j.succ ∧ φ j.succ ≤ b
    · rw [if_pos hj, if_pos hj]
      exact h _ _
    · rw [if_neg hj, if_neg hj]

omit [MulLeftMono M] in
/-- Along the pointed map induced by a monotone map `θ` of simplices, the chain obtained is the
restriction of the chain along `θ`: the steps of the source that lie between the images of two
vertices multiply to the entry between these images. -/
theorem MonoidChain.push_cutIndex {m k : ℕ} (θ : Fin (k + 1) →o Fin (m + 1))
    (c : MonoidChain M m) : MonoidChain.push (cutIndex θ) c = MonoidChain.reindex θ c := by
  apply Subtype.ext
  funext a b
  refine (MonoidChain.push_apply _ c a b).trans (Eq.trans
    (Finset.prod_congr rfl fun (j : Fin m) _ => ?_) (prod_steps_eq c.1 c.2.1 c.2.2 (θ a) (θ b)))
  have hcard : (Finset.univ.filter fun i => θ i < j.succ).card ≤ k + 1 := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (k + 1))) fun i => θ i < j.succ
  have h : (a < cutIndex θ j.succ ∧ cutIndex θ j.succ ≤ b) ↔ (θ a < j.succ ∧ j.succ ≤ θ b) := by
    have hb' : j.succ ≤ θ b ↔ (Finset.univ.filter fun i => θ i < j.succ).card ≤ (b : ℕ) := by
      rw [← not_lt, lt_iff_val_lt_card θ j.succ b, not_lt]
    rw [lt_iff_val_lt_card θ j.succ a, hb', Fin.lt_def, Fin.le_def]
    rcases Nat.lt_or_ge (Finset.univ.filter fun i => θ i < j.succ).card (k + 1) with hN | hN
    · have hv : ((cutIndex θ j.succ : Fin (k + 1)) : ℕ) =
          (Finset.univ.filter fun i => θ i < j.succ).card := by
        simp [cutIndex, Nat.mod_eq_of_lt hN]
      rw [hv]
    · have hv : ((cutIndex θ j.succ : Fin (k + 1)) : ℕ) = 0 := by
        have hN' : (Finset.univ.filter fun i => θ i < j.succ).card = k + 1 := le_antisymm hcard hN
        simp [cutIndex, hN']
      rw [hv]
      have hb := b.isLt
      constructor
      · rintro ⟨h0, -⟩
        exact absurd h0 (Nat.not_lt_zero _)
      · rintro ⟨-, h1⟩
        omega
  simp only [h]

variable (M)

/-- A commutative monoid with a preorder for which multiplication is monotone, as a functor
from Segal's category to 1-uple simplicial spaces: it sends `⟨m⟩` to the nerve of the preorder
of chains of length `m`, that is, of `m`-tuples of elements, and a map of pointed sets to the map
multiplying the entries of each fibre. It is the symmetric monoidal category whose objects are
the elements of `M`, with a morphism from `x` to `y` exactly when `x ≤ y`, and whose monoidal
product is the multiplication. -/
def orderedGamma : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1 where
  obj m := NUpleSimplicialSpace.ofSimplicial.obj (orderSpace (MonoidChain M m))
  map {m k} φ := NUpleSimplicialSpace.ofSimplicial.map
    (orderSpace.map (MonoidChain.pushHom φ.hom.toFun))
  map_id m := by
    have h : (MonoidChain.pushHom (M := M) (InducedCategory.Hom.hom (𝟙 m)).toFun) = OrderHom.id :=
      OrderHom.ext _ _ (funext fun c => (MonoidChain.push_id c :))
    rw [h]
    rfl
  map_comp {m k r} φ ψ := by
    have h : (MonoidChain.pushHom (M := M) (φ ≫ ψ).hom.toFun) =
        (MonoidChain.pushHom ψ.hom.toFun).comp (MonoidChain.pushHom φ.hom.toFun) :=
      OrderHom.ext _ _ (funext fun c =>
        (MonoidChain.push_comp φ.hom.toFun ψ.hom.toFun ψ.hom.map_point c :))
    rw [h]
    rfl

/-- Restricted along Segal's functor, the functor of a preordered commutative monoid is its
double nerve: chains are restricted along monotone maps of simplices. -/
def ofSimplexCompOrderedGammaIso :
    SegalGamma.ofSimplex ⋙ orderedGamma M ≅
      monoidNerve M ⋙ NUpleSimplicialSpace.ofSimplicial :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro x y f
    have h : (MonoidChain.pushHom (M := M) (cutIndex f.unop.toOrderHom)) =
        MonoidChain.reindex f.unop.toOrderHom :=
      OrderHom.ext _ _ (funext fun c => (MonoidChain.push_cutIndex f.unop.toOrderHom c :))
    change NUpleSimplicialSpace.ofSimplicial.map (orderSpace.map
        (MonoidChain.pushHom (M := M) (cutIndex f.unop.toOrderHom))) ≫ 𝟙 _ =
      𝟙 _ ≫ NUpleSimplicialSpace.ofSimplicial.map
        (orderSpace.map (MonoidChain.reindex f.unop.toOrderHom))
    rw [h, Category.comp_id, Category.id_comp])

end Gamma

section StrictSegal

variable (P : Type u) [Preorder P]

/-- The nerve of a preorder is strict Segal: a simplex is a chain, determined by its vertices,
and every path of inequalities is the spine of a chain. -/
instance orderNerve.isStrictSegal : (orderNerve P).IsStrictSegal where
  segal n := by
    constructor
    · intro c c' h
      apply OrderHom.ext
      funext i
      have hv := congrArg (fun p => (show Fin 1 →o P from p.vertex i) 0) h
      exact hv
    · intro p
      have hsrc : ∀ i : Fin n, (show Fin 2 →o P from p.arrow i) 0 =
          (show Fin 1 →o P from p.vertex i.castSucc) 0 := fun i =>
        congrArg (fun v => (show Fin 1 →o P from v) 0) (p.arrow_src i)
      have htgt : ∀ i : Fin n, (show Fin 2 →o P from p.arrow i) 1 =
          (show Fin 1 →o P from p.vertex i.succ) 0 := fun i =>
        congrArg (fun v => (show Fin 1 →o P from v) 0) (p.arrow_tgt i)
      let c : Fin (n + 1) →o P :=
        ⟨fun i => (show Fin 1 →o P from p.vertex i) 0, Fin.monotone_iff_le_succ.2 fun i => by
          rw [← hsrc i, ← htgt i]
          exact (show Fin 2 →o P from p.arrow i).monotone (Fin.zero_le _)⟩
      refine ⟨c, ?_⟩
      apply SSet.Path.ext
      · funext i
        exact orderNerve.pt_injective rfl
      · funext i
        apply OrderHom.ext
        funext j
        fin_cases j
        · exact (hsrc i).symm
        · exact (htgt i).symm

/-- The nerve of a preorder, with discrete levels, regarded as a 1-uple simplicial space, is a
1-fold Segal space. -/
theorem isNFoldSegal_ofSimplicial_orderSpace :
    IsNFoldSegal (NUpleSimplicialSpace.ofSimplicial.obj (orderSpace P)) :=
  (NUpleSimplicialSpace.isNFoldSegal_ofSimplicial_iff _).2
    ⟨fun _ => discrete_kanComplex _,
      (forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal (orderNerve P)).2 inferInstance⟩

end StrictSegal

section Steps

variable {M : Type u} [CommMonoid M]

/-- Two chains with the same steps are equal. -/
theorem MonoidChain.ext_steps {m : ℕ} {c c' : MonoidChain M m}
    (h : ∀ j : Fin m, c.1 j.castSucc j.succ = c'.1 j.castSucc j.succ) : c = c' := by
  apply Subtype.ext
  funext a b
  rw [← prod_steps_eq c.1 c.2.1 c.2.2 a b, ← prod_steps_eq c'.1 c'.2.1 c'.2.2 a b]
  exact Finset.prod_congr rfl fun j _ => by rw [h j]

/-- A chain whose steps are below the steps of another chain lies below it. -/
theorem MonoidChain.le_of_steps_le [Preorder M] [MulLeftMono M] {m : ℕ} {c c' : MonoidChain M m}
    (h : ∀ j : Fin m, c.1 j.castSucc j.succ ≤ c'.1 j.castSucc j.succ) : c ≤ c' := by
  intro a b
  rw [← prod_steps_eq c.1 c.2.1 c.2.2 a b, ← prod_steps_eq c'.1 c'.2.1 c'.2.2 a b]
  refine Finset.prod_le_prod' fun (j : Fin m) _ => ?_
  by_cases hj : a < j.succ ∧ j.succ ≤ b
  · rw [if_pos hj, if_pos hj]
    exact h j
  · rw [if_neg hj, if_neg hj]

/-- The steps of the chain of the list of values of a family are the values of the family. -/
theorem MonoidChain.ofList_ofFn_step {m : ℕ} (s : Fin m → M) (j : Fin m) :
    (MonoidChain.ofList (List.ofFn s) m).1 j.castSucc j.succ = s j := by
  rw [MonoidChain.ofList_apply]
  have h1 : ((j.succ : Fin (m + 1)) : ℕ) - (j.castSucc : Fin (m + 1)) = 1 := by simp
  rw [h1, Fin.val_castSucc]
  have hlen : (j : ℕ) < (List.ofFn s).length := by simp
  rw [List.take_one_drop_eq_of_lt_length hlen, List.prod_singleton]
  simp

/-- Along the Segal morphism number `β`, a chain gives the chain of length `1` of its step
number `β`. -/
theorem MonoidChain.push_segalMorphism {m : ℕ} (β : Fin m) (c : MonoidChain M m) :
    (MonoidChain.push (SegalGamma.segalMorphism m β).hom.toFun c).1 0 1 =
      c.1 β.castSucc β.succ := by
  refine (MonoidChain.push_step _ c (0 : Fin 1)).trans ?_
  rw [Finset.prod_eq_single β]
  · rw [if_pos]
    change (if (β.succ : Fin (m + 1)).val = β.succ.val then (1 : Fin 2) else 0) = 1
    rw [if_pos rfl]
  · intro j _ hj
    rw [if_neg]
    change ¬ (if (j.succ : Fin (m + 1)).val = β.succ.val then (1 : Fin 2) else 0) = 1
    rw [if_neg]
    · decide
    · intro h
      exact hj (Fin.succ_injective _ (Fin.ext h))
  · intro h
    exact absurd (Finset.mem_univ β) h

end Steps

section Symmetric

variable (M : Type u) [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- The Segal maps of the functor of a preordered commutative monoid are bijective on the
chains of every length: a monotone family of chains of length `m` is the same as `m` monotone
families of elements, its steps. -/
theorem bijective_pushHom_segalMorphism (m l : ℕ) :
    Function.Bijective fun (c : Fin (l + 1) →o MonoidChain M m) (β : Fin m) =>
      (MonoidChain.pushHom (SegalGamma.segalMorphism m β).hom.toFun).comp c := by
  constructor
  · intro c c' h
    apply OrderHom.ext
    funext i
    apply MonoidChain.ext_steps
    intro β
    have h1 := congrArg (fun d : Fin m → (Fin (l + 1) →o MonoidChain M 1) => (d β i).1 0 1) h
    exact (MonoidChain.push_segalMorphism β (c i)).symm.trans
      (h1.trans (MonoidChain.push_segalMorphism β (c' i)))
  · intro d
    refine ⟨⟨fun i => MonoidChain.ofList (List.ofFn fun β => (d β i).1 0 1) m, fun i i' hi =>
      MonoidChain.le_of_steps_le fun j => ?_⟩, ?_⟩
    · rw [MonoidChain.ofList_ofFn_step, MonoidChain.ofList_ofFn_step]
      exact (d j).monotone hi 0 1
    · funext β
      apply OrderHom.ext
      funext i
      apply MonoidChain.ext_one
      exact (MonoidChain.push_segalMorphism β _).trans
        (MonoidChain.ofList_ofFn_step (fun β => (d β i).1 0 1) β)

/-- The functor of a preordered commutative monoid is a symmetric monoidal 1-fold Segal space:
its values are nerves of preorders, and a chain of length `m` is determined by its `m` steps,
which are arbitrary. -/
theorem isSymmetricMonoidal_orderedGamma : IsSymmetricMonoidal (orderedGamma M) :=
  ⟨fun m => isNFoldSegal_ofSimplicial_orderSpace (MonoidChain M m), fun m k =>
    (isWeakEquivalence_pi_lift_discrete_map_iff
      (fun (β : Fin m) (c : Fin ((k.unop 0).len + 1) →o MonoidChain M m) =>
        (MonoidChain.pushHom (SegalGamma.segalMorphism m β).hom.toFun).comp c)).2
      (bijective_pushHom_segalMorphism M m (k.unop 0).len)⟩

end Symmetric

section Objects

variable {M : Type u} [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- The object of the functor of a preordered commutative monoid given by an element `x`: the
vertex of the nerve of the chains of length `1` at the chain with step `x`. -/
def orderedGamma.object (x : M) : ((orderedGamma M).obj (1 : ℕ)).Obj :=
  monoidNerve.arrow x

/-- The element of a preordered commutative monoid underlying an object of its functor. -/
def orderedGamma.element (c : ((orderedGamma M).obj (1 : ℕ)).Obj) : M :=
  (monoidNerve.chain (k := 1) c).1 0 1

/-- The element underlying the object given by `x` is `x`. -/
theorem orderedGamma.element_object (x : M) :
    orderedGamma.element (orderedGamma.object x) = x :=
  monoidNerve.chain_arrow x

/-- Every object is the object given by its underlying element. -/
theorem orderedGamma.object_element (c : ((orderedGamma M).obj (1 : ℕ)).Obj) :
    orderedGamma.object (orderedGamma.element c) = c :=
  monoidNerve.arrow_chain (M := M) c

end Objects

section MapChain

variable {M N : Type u} [CommMonoid M] [CommMonoid N] [Preorder M] [Preorder N]

/-- The map of chains induced by a monotone homomorphism of monoids. -/
def MonoidChain.mapHom (f : N →* M) (hf : Monotone f) (m : ℕ) :
    MonoidChain N m →o MonoidChain M m where
  toFun c := ⟨fun i j => f (c.1 i j), fun i j h => (congrArg f (c.2.1 i j h)).trans (map_one f),
    fun i j l h h' => (map_mul f _ _).symm.trans (congrArg f (c.2.2 i j l h h'))⟩
  monotone' _ _ h i j := hf (h i j)

/-- The map of chains induced by a homomorphism commutes with the action of maps of pointed
sets. -/
theorem MonoidChain.mapHom_push (f : N →* M) (hf : Monotone f) {m k : ℕ}
    (φ : Fin (m + 1) → Fin (k + 1)) (c : MonoidChain N m) :
    MonoidChain.mapHom f hf k (MonoidChain.push φ c) =
      MonoidChain.push φ (MonoidChain.mapHom f hf m c) := by
  apply Subtype.ext
  funext a b
  change f (∏ j : Fin m, if a < φ j.succ ∧ φ j.succ ≤ b then c.1 j.castSucc j.succ else 1) =
    ∏ j : Fin m, if a < φ j.succ ∧ φ j.succ ≤ b then f (c.1 j.castSucc j.succ) else 1
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : a < φ j.succ ∧ φ j.succ ≤ b
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, map_one]

variable [MulLeftMono M] [MulLeftMono N]

/-- A monotone homomorphism of preordered commutative monoids induces a natural transformation
of their functors from Segal's category: a symmetric monoidal functor. -/
def orderedGamma.map (f : N →* M) (hf : Monotone f) : orderedGamma N ⟶ orderedGamma M where
  app m := NUpleSimplicialSpace.ofSimplicial.map (orderSpace.map (MonoidChain.mapHom f hf m))
  naturality m k φ := by
    change NUpleSimplicialSpace.ofSimplicial.map
          (orderSpace.map (MonoidChain.pushHom φ.hom.toFun)) ≫
        NUpleSimplicialSpace.ofSimplicial.map (orderSpace.map (MonoidChain.mapHom f hf k)) =
      NUpleSimplicialSpace.ofSimplicial.map (orderSpace.map (MonoidChain.mapHom f hf m)) ≫
        NUpleSimplicialSpace.ofSimplicial.map (orderSpace.map (MonoidChain.pushHom φ.hom.toFun))
    have h : (MonoidChain.mapHom f hf k).comp (MonoidChain.pushHom φ.hom.toFun) =
        (MonoidChain.pushHom φ.hom.toFun).comp (MonoidChain.mapHom f hf m) :=
      OrderHom.ext _ _ (funext fun c => (MonoidChain.mapHom_push f hf φ.hom.toFun c :))
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun g => NUpleSimplicialSpace.ofSimplicial.map (orderSpace.map g)) h

/-- The natural transformation induced by a homomorphism sends the object given by an element
to the object given by its image. -/
theorem orderedGamma.map_object (f : N →* M) (hf : Monotone f) (x : N) :
    (((orderedGamma.map f hf).app (1 : ℕ)).app (op (zeroIndex 1))).app (op ⦋0⦌)
      (orderedGamma.object x) = orderedGamma.object (f x) := by
  apply monoidNerve.chain_injective
  apply MonoidChain.ext_one
  change f ((monoidNerve.chain (monoidNerve.arrow x)).1 0 1) =
    (monoidNerve.chain (monoidNerve.arrow (f x))).1 0 1
  rw [monoidNerve.chain_arrow, monoidNerve.chain_arrow]

end MapChain

end HigherCat
