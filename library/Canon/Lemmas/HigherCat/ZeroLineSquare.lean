import Canon.Lemmas.HigherCat.AdjunctionNamed
import Canon.Lemmas.HigherCat.ZeroLineNerve

/-!
# A 2-category of the zero space and the line

The category of the line and the zero space over the field with two elements
(`Canon.Lemmas.HigherCat.ZeroLineNerve`) has a relative one dimension up: the strict symmetric
monoidal 2-category with two objects, a unit `1` and an object `Z` with `Z ⊗ Z = Z`, in which the
1-morphisms from `x` to `y` are the truth values below both, and the 2-morphisms from `f` to `g`
are the truth values below both; all compositions and the product are the conjunction. The
identity of an object, or of a 1-morphism, is the largest truth value allowed. So there are
1-morphisms `e` from `Z` to `1` and `c` from `1` to `Z`, with `c ∘ e` the identity of `Z`, while
`e ∘ c` is an idempotent `d` of `1` that is not the identity, and there are 2-morphisms between
`d` and the identity of `1` in both directions, of which only one composite is an identity.

In this 2-category the object `Z` is its own dual, with evaluation `e` and coevaluation `c`,
and every 1-morphism from `x` to `y` has the 1-morphism with the same truth value from `y` to
`x` as a left adjoint and as a right adjoint. But the counit of the adjunction between `e` and
`c` is a 2-morphism from `d` to the identity of `1` that is not invertible. Regarded as a
3-category with only identity 3-morphisms it is therefore a test object in which an object has
a dual whose evaluation and coevaluation have all adjoints, while the units and counits of these
adjunctions have none.

## Main definitions

* `HigherCat.ZeroLineSquare i j`: the pasting diagrams of `j` composable 2-morphisms between
  chains of `i` composable 1-morphisms, a commutative monoid under the product.
* `HigherCat.ZeroLineChain.alternating l x y f`: the chain of `l` maps between spaces that
  alternate between `x` and `y`.
* `HigherCat.ZeroLineSquare.ofChains d h`: the pasting diagram with given chains of
  1-morphisms and the largest 2-morphisms between them.
* `HigherCat.zeroSquareRow m i`, `HigherCat.zeroSquareNerve`, `HigherCat.zeroSquareGamma`: the
  nerves, and the functor from Segal's category that records the product.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat

section ZeroLineSquare

/-- A pasting diagram of `j` composable 2-morphisms between chains of `i` composable
1-morphisms, in the 2-category with the two objects `true` and `false` whose 1-morphisms and
2-morphisms are truth values: a simplex of its double nerve. The entry `val a a u u` is the
object number `a`. For `a < b` the entry `val a b u u` is the composite 1-morphism from the
object `a` to the object `b` in the chain number `u`, and for `u < v` the entry `val a b u v` is
the composite 2-morphism from that 1-morphism of the chain `u` to the one of the chain `v`. The
table is kept symmetric in both pairs of indices, and the entries multiply along `a ≤ b ≤ c`
and along `u ≤ v ≤ w`: for `a = b` or `u = v` this says that a 1-morphism is below its two
objects and a 2-morphism below its two 1-morphisms. The last condition says that all chains
have the same objects and that the 2-morphisms between identity 1-morphisms are identities. -/
@[ext]
structure ZeroLineSquare (i j : ℕ) where
  /-- The composite from the object `a` to the object `b`, between the chains `u` and `v`. -/
  val : Fin (i + 1) → Fin (i + 1) → Fin (j + 1) → Fin (j + 1) → Bool
  symm₁ : ∀ a b u v, val a b u v = val b a u v
  symm₂ : ∀ a b u v, val a b u v = val a b v u
  and₁ : ∀ a b c u v, a ≤ b → b ≤ c → (val a b u v && val b c u v) = val a c u v
  and₂ : ∀ a b u v w, u ≤ v → v ≤ w → (val a b u v && val a b v w) = val a b u w
  glob : ∀ a u v, val a a u v = val a a 0 0

variable {i j : ℕ}

/-- The product of pasting diagrams, entry by entry: the product of two objects, of two
1-morphisms or of two 2-morphisms is the conjunction of their truth values. The unit is the
diagram of identities of the object `true`. -/
instance ZeroLineSquare.instCommMonoid : CommMonoid (ZeroLineSquare i j) where
  mul s t := ⟨fun a b u v => s.val a b u v && t.val a b u v,
    fun a b u v => by rw [s.symm₁ a b u v, t.symm₁ a b u v],
    fun a b u v => by rw [s.symm₂ a b u v, t.symm₂ a b u v],
    fun a b c u v hab hbc => by
      rw [← s.and₁ a b c u v hab hbc, ← t.and₁ a b c u v hab hbc]
      cases s.val a b u v <;> cases s.val b c u v <;> cases t.val a b u v <;>
        cases t.val b c u v <;> rfl,
    fun a b u v w huv hvw => by
      rw [← s.and₂ a b u v w huv hvw, ← t.and₂ a b u v w huv hvw]
      cases s.val a b u v <;> cases s.val a b v w <;> cases t.val a b u v <;>
        cases t.val a b v w <;> rfl,
    fun a u v => by rw [s.glob a u v, t.glob a u v]⟩
  one := ⟨fun _ _ _ _ => true, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  mul_assoc _ _ _ := ZeroLineSquare.ext (funext fun _ => funext fun _ => funext fun _ =>
    funext fun _ => Bool.and_assoc _ _ _)
  one_mul _ := ZeroLineSquare.ext (funext fun _ => funext fun _ => funext fun _ =>
    funext fun _ => Bool.true_and _)
  mul_one _ := ZeroLineSquare.ext (funext fun _ => funext fun _ => funext fun _ =>
    funext fun _ => Bool.and_true _)
  mul_comm _ _ := ZeroLineSquare.ext (funext fun _ => funext fun _ => funext fun _ =>
    funext fun _ => Bool.and_comm _ _)

/-- Pasting diagrams are compared entry by entry, with `false` below `true`. The order only
serves to use the chains of elements of a preordered monoid. -/
instance ZeroLineSquare.instPreorder : Preorder (ZeroLineSquare i j) :=
  Preorder.lift ZeroLineSquare.val

/-- The product of pasting diagrams is monotone in each factor. -/
instance ZeroLineSquare.instMulLeftMono : MulLeftMono (ZeroLineSquare i j) :=
  ⟨fun s t t' h a b u v => by
    have h' : t.val a b u v ≤ t'.val a b u v := h a b u v
    change (s.val a b u v && t.val a b u v) ≤ (s.val a b u v && t'.val a b u v)
    revert h'
    cases s.val a b u v <;> cases t.val a b u v <;> cases t'.val a b u v <;> decide⟩

/-- The entries of a product are the conjunctions of the entries. -/
theorem ZeroLineSquare.mul_val (s t : ZeroLineSquare i j) (a b : Fin (i + 1))
    (u v : Fin (j + 1)) : (s * t).val a b u v = (s.val a b u v && t.val a b u v) := rfl

/-- The entries of the unit diagram are `true`. -/
theorem ZeroLineSquare.one_val (a b : Fin (i + 1)) (u v : Fin (j + 1)) :
    (1 : ZeroLineSquare i j).val a b u v = true := rfl

/-- Restriction of a pasting diagram along monotone maps of its objects and of its chains: it
composes 1-morphisms and 2-morphisms, inserts identities and omits objects and chains. It is
compatible with products. -/
def ZeroLineSquare.reindex {i i' j j' : ℕ} (ψ : Fin (i' + 1) →o Fin (i + 1))
    (φ : Fin (j' + 1) →o Fin (j + 1)) : ZeroLineSquare i j →* ZeroLineSquare i' j' where
  toFun s := ⟨fun a b u v => s.val (ψ a) (ψ b) (φ u) (φ v), fun _ _ _ _ => s.symm₁ _ _ _ _,
    fun _ _ _ _ => s.symm₂ _ _ _ _,
    fun _ _ _ _ _ hab hbc => s.and₁ _ _ _ _ _ (ψ.monotone hab) (ψ.monotone hbc),
    fun _ _ _ _ _ huv hvw => s.and₂ _ _ _ _ _ (φ.monotone huv) (φ.monotone hvw),
    fun _ _ _ => (s.glob _ _ _).trans (s.glob _ _ _).symm⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Restriction along monotone maps is monotone. -/
theorem ZeroLineSquare.reindex_monotone {i i' j j' : ℕ} (ψ : Fin (i' + 1) →o Fin (i + 1))
    (φ : Fin (j' + 1) →o Fin (j + 1)) : Monotone (ZeroLineSquare.reindex ψ φ) :=
  fun _ _ h a b u v => h (ψ a) (ψ b) (φ u) (φ v)

/-- The chain of 2-morphisms of a pasting diagram between the composites from the object `a` to
the object `b`: a chain of maps of the category of the line and the zero space, whose spaces
are the truth values of these composites. -/
def ZeroLineSquare.row (a b : Fin (i + 1)) : ZeroLineSquare i j →* ZeroLineChain j where
  toFun s := ⟨fun u v => s.val a b u v, fun _ _ => s.symm₂ _ _ _ _,
    fun _ _ _ huv hvw => s.and₂ _ _ _ _ _ huv hvw⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The chain of 2-morphisms between two composites depends monotonically on the diagram. -/
theorem ZeroLineSquare.row_monotone (a b : Fin (i + 1)) :
    Monotone (ZeroLineSquare.row (j := j) a b) := fun _ _ h u v => h a b u v

/-- A chain of maps of the category of the line and the zero space as a pasting diagram with
identity 2-morphisms only: all its chains of 1-morphisms are the given one. -/
def ZeroLineSquare.ofChain (j : ℕ) : ZeroLineChain i →* ZeroLineSquare i j where
  toFun d := ⟨fun a b _ _ => d.val a b, fun _ _ _ _ => d.symm _ _, fun _ _ _ _ => rfl,
    fun _ _ _ _ _ hab hbc => d.and_val _ _ _ hab hbc, fun _ _ _ _ _ _ _ => Bool.and_self _,
    fun _ _ _ => rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The inclusion of chains of 1-morphisms is monotone. -/
theorem ZeroLineSquare.ofChain_monotone (j : ℕ) :
    Monotone (ZeroLineSquare.ofChain (i := i) j) := fun _ _ h a b _ _ => h a b

/-- The first chain of 1-morphisms of a pasting diagram. -/
def ZeroLineSquare.base : ZeroLineSquare i j →* ZeroLineChain i where
  toFun s := ⟨fun a b => s.val a b 0 0, fun _ _ => s.symm₁ _ _ _ _,
    fun _ _ _ hab hbc => s.and₁ _ _ _ _ _ hab hbc⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The first chain of 1-morphisms depends monotonically on the diagram. -/
theorem ZeroLineSquare.base_monotone : Monotone (ZeroLineSquare.base (i := i) (j := j)) :=
  fun _ _ h a b => h a b 0 0

/-- The first chain of the diagram of a chain of 1-morphisms is that chain. -/
theorem ZeroLineSquare.base_ofChain (d : ZeroLineChain i) :
    ZeroLineSquare.base (ZeroLineSquare.ofChain j d) = d := rfl

/-- A pasting diagram without 2-morphisms is the diagram of its chain of 1-morphisms. -/
theorem ZeroLineSquare.ofChain_base (s : ZeroLineSquare i 0) :
    ZeroLineSquare.ofChain 0 (ZeroLineSquare.base s) = s := by
  apply ZeroLineSquare.ext
  funext a b u v
  obtain rfl : u = 0 := Fin.fin_one_eq_zero u
  obtain rfl : v = 0 := Fin.fin_one_eq_zero v
  rfl

end ZeroLineSquare

section Constructors

variable {i j : ℕ}

/-- The chain of `l` maps whose spaces alternate between `x` and `y`, starting with `x`, and in
which every composite of at least one map has the truth value `f`, cut down so as to be below
`x` and `y`. -/
def ZeroLineChain.alternating (l : ℕ) (x y f : Bool) : ZeroLineChain l where
  val a b := if a = b then (if (a : ℕ) % 2 = 0 then x else y) else (f && x && y)
  symm a b := by
    by_cases h : a = b
    · subst h
      rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
  and_val a b c hab hbc := by
    by_cases h : a = b
    · subst h
      by_cases h' : a = c
      · subst h'
        simp only [if_true, Bool.and_self]
      · simp only [if_true, if_neg h']
        split_ifs <;> cases x <;> cases y <;> cases f <;> rfl
    · have hac : a ≠ c := fun h' => h (le_antisymm hab (h' ▸ hbc))
      simp only [if_neg h, if_neg hac]
      split_ifs <;> cases x <;> cases y <;> cases f <;> rfl

/-- The pasting diagram with given chains of 1-morphisms, all with the same objects, and the
largest 2-morphisms between them: the 2-morphism from the chain `u` to the chain `v`, between
the composites from the object `a` to the object `b`, is `true` exactly when these composites
are `true` in all the chains from `u` to `v`. -/
def ZeroLineSquare.ofChains (d : Fin (j + 1) → ZeroLineChain i)
    (h : ∀ u a, (d u).val a a = (d 0).val a a) : ZeroLineSquare i j where
  val a b u v := decide (∀ w, u ⊓ v ≤ w → w ≤ u ⊔ v → (d w).val a b = true)
  symm₁ a b u v := by
    simp only [fun w => (d w).symm a b]
  symm₂ a b u v := by rw [inf_comm, sup_comm]
  and₁ a b c u v hab hbc := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩ w hw hw'
      rw [← (d w).and_val a b c hab hbc, h1 w hw hw', h2 w hw hw']
      rfl
    · intro h3
      refine ⟨fun w hw hw' => ?_, fun w hw hw' => ?_⟩
      · have := h3 w hw hw'
        rw [← (d w).and_val a b c hab hbc, Bool.and_eq_true] at this
        exact this.1
      · have := h3 w hw hw'
        rw [← (d w).and_val a b c hab hbc, Bool.and_eq_true] at this
        exact this.2
  and₂ a b u v w huv hvw := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, inf_eq_left.2 huv, sup_eq_right.2 huv,
      inf_eq_left.2 hvw, sup_eq_right.2 hvw, inf_eq_left.2 (huv.trans hvw),
      sup_eq_right.2 (huv.trans hvw)]
    constructor
    · rintro ⟨h1, h2⟩ t ht ht'
      rcases le_total t v with h' | h'
      · exact h1 t ht h'
      · exact h2 t h' ht'
    · intro h3
      exact ⟨fun t ht ht' => h3 t ht (ht'.trans hvw), fun t ht ht' => h3 t (huv.trans ht) ht'⟩
  glob a u v := by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    constructor
    · intro h1 w _ _
      rw [h w a, ← h (u ⊓ v) a]
      exact h1 _ le_rfl inf_le_sup
    · intro h1 w _ _
      rw [h w a, ← h 0 a]
      exact h1 0 (by simp) (by simp)

end Constructors

section Nerves

/-- The nerve of the category whose objects are the `m`-tuples of chains of `i` composable
1-morphisms and whose morphisms are the 2-morphisms between them: a `j`-simplex is a chain of
`m` composable elements of the monoid of pasting diagrams of `j` composable 2-morphisms between
chains of `i` composable 1-morphisms, that is, an `m`-tuple of such diagrams recorded with the
products of its consecutive entries. -/
def zeroSquareRow (m i : ℕ) : SSet.{0} where
  obj j := MonoidChain (ZeroLineSquare i j.unop.len) m
  map φ := ↾(MonoidChain.mapHom (ZeroLineSquare.reindex OrderHom.id φ.unop.toOrderHom)
    (ZeroLineSquare.reindex_monotone _ _) m)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map between the nerves induced by a monotone map of the objects of the chains of
1-morphisms: it composes 1-morphisms, inserts identities and omits objects. -/
def zeroSquareRow.reindex (m : ℕ) {i i' : ℕ} (ψ : Fin (i' + 1) →o Fin (i + 1)) :
    zeroSquareRow m i ⟶ zeroSquareRow m i' where
  app _ := ↾(MonoidChain.mapHom (ZeroLineSquare.reindex ψ OrderHom.id)
    (ZeroLineSquare.reindex_monotone _ _) m)
  naturality _ _ _ := rfl

/-- The double nerve of the 2-category of the unit and the object `Z`: the level `(i, j)` of
this bisimplicial space is the discrete space of pasting diagrams of `j` composable 2-morphisms
between chains of `i` composable 1-morphisms. Its first direction composes 1-morphisms and its
second direction composes 2-morphisms. -/
def zeroSquareNerve : SimplicialObject (SimplicialObject SSet.{0}) where
  obj a := zeroSquareRow 1 a.unop.len ⋙ discrete
  map θ := Functor.whiskerRight (zeroSquareRow.reindex 1 θ.unop.toOrderHom) discrete
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The 2-uple simplicial space of `m`-tuples of the 2-category of the unit and the object `Z`:
its level `(i, j)` is the discrete space of `m`-tuples of pasting diagrams of `j` composable
2-morphisms between chains of `i` composable 1-morphisms. -/
def zeroSquareSpace (m : ℕ) : NUpleSimplicialSpace.{0} 2 where
  obj k := discrete.obj (MonoidChain (ZeroLineSquare (k.unop 0).len (k.unop 1).len) m)
  map f := discrete.map (↾(MonoidChain.mapHom
    (ZeroLineSquare.reindex (f.unop 0).toOrderHom (f.unop 1).toOrderHom)
    (ZeroLineSquare.reindex_monotone _ _) m))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The 2-category of the unit and the object `Z`, under its product, as a functor from Segal's
category to 2-uple simplicial spaces: it sends `⟨m⟩` to the 2-uple simplicial space of
`m`-tuples and a map of pointed sets to the map multiplying the entries of each fibre. -/
def zeroSquareGamma : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2 where
  obj m := zeroSquareSpace m
  map {m k} φ :=
    { app := fun K => discrete.map (↾(MonoidChain.push
        (M := ZeroLineSquare (K.unop 0).len (K.unop 1).len) φ.hom.toFun))
      naturality := by
        intro K K' f
        ext l c
        exact (MonoidChain.mapHom_push _ _ φ.hom.toFun c).symm }
  map_id m := by
    apply NatTrans.ext
    funext K
    ext l c
    exact MonoidChain.push_id c
  map_comp {m k r} φ ψ := by
    apply NatTrans.ext
    funext K
    ext l c
    exact MonoidChain.push_comp φ.hom.toFun ψ.hom.toFun ψ.hom.map_point c

end Nerves

end HigherCat
