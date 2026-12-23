import Canon.Lemmas.HigherCat.ZeroLineSquare

/-!
# A 3-category of the zero space and the line

The strict symmetric monoidal 2-category of `Canon.Lemmas.HigherCat.ZeroLineSquare` has two
objects, a unit `1` and an object `Z` with `Z ⊗ Z = Z`, and truth values as 1-morphisms and as
2-morphisms. Here it gets 3-morphisms: between two 2-morphisms with the same source and the same
target there is one 3-morphism when the truth value of the first is below that of the second,
and none otherwise. So the identity 2-morphism of the identity of `1` receives a 3-morphism from
the other 2-endomorphism of that identity, and sends none to it.

In this 3-category a 2-morphism can have a right adjoint without having a left adjoint. It is a
test object for notions that ask for adjoints of 2-morphisms on one side only.

## Main definitions

* `HigherCat.ZeroLineSquare.Glob i j`: the pasting diagrams of `j` composable 2-morphisms between
  chains of `i` composable 1-morphisms, ordered by the 3-morphisms between them.
* `HigherCat.zeroCubeSpace m`, `HigherCat.zeroCubeGamma`: the triple nerves of the tuples, and
  the functor from Segal's category that records the product.
* `HigherCat.zeroCubeGamma.ofSquare`: the inclusion of the 2-category, regarded with identity
  3-morphisms only.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat

section Glob

/-- The pasting diagrams of `j` composable 2-morphisms between chains of `i` composable
1-morphisms of the 2-category of the unit and the object `Z`, with the order given by the
3-morphisms: a diagram is below another when both have the same objects and the same
1-morphisms and every 2-morphism of the first is below the corresponding 2-morphism of the
second. -/
def ZeroLineSquare.Glob (i j : ℕ) : Type := ZeroLineSquare i j

variable {i j : ℕ}

/-- The pasting diagram underlying an element of the ordered set of pasting diagrams. -/
def ZeroLineSquare.Glob.square (s : ZeroLineSquare.Glob i j) : ZeroLineSquare i j := s

/-- The product of pasting diagrams, entry by entry. -/
instance ZeroLineSquare.Glob.instCommMonoid : CommMonoid (ZeroLineSquare.Glob i j) :=
  ZeroLineSquare.instCommMonoid

/-- The order of the 3-morphisms: the entries on the diagonal of the second pair of indices,
which are the objects and the 1-morphisms, agree, and all entries of the first diagram are
below those of the second. -/
instance ZeroLineSquare.Glob.instPreorder : Preorder (ZeroLineSquare.Glob i j) where
  le s t := (∀ a b u, s.square.val a b u u = t.square.val a b u u) ∧
    ∀ a b u v, s.square.val a b u v ≤ t.square.val a b u v
  le_refl _ := ⟨fun _ _ _ => rfl, fun _ _ _ _ => le_rfl⟩
  le_trans _ _ _ h h' := ⟨fun a b u => (h.1 a b u).trans (h'.1 a b u),
    fun a b u v => (h.2 a b u v).trans (h'.2 a b u v)⟩

/-- The order of the 3-morphisms, spelled out. -/
theorem ZeroLineSquare.Glob.le_iff (s t : ZeroLineSquare.Glob i j) :
    s ≤ t ↔ (∀ a b u, s.square.val a b u u = t.square.val a b u u) ∧
      ∀ a b u v, s.square.val a b u v ≤ t.square.val a b u v :=
  Iff.rfl

/-- The product of pasting diagrams is monotone in each factor for the order of the
3-morphisms. -/
instance ZeroLineSquare.Glob.instMulLeftMono : MulLeftMono (ZeroLineSquare.Glob i j) :=
  ⟨fun s t t' h => ⟨fun a b u => by
      change (s.square.val a b u u && t.square.val a b u u) =
        (s.square.val a b u u && t'.square.val a b u u)
      rw [h.1 a b u],
    fun a b u v => by
      have h' : t.square.val a b u v ≤ t'.square.val a b u v := h.2 a b u v
      change (s.square.val a b u v && t.square.val a b u v) ≤
        (s.square.val a b u v && t'.square.val a b u v)
      revert h'
      cases s.square.val a b u v <;> cases t.square.val a b u v <;>
        cases t'.square.val a b u v <;> decide⟩⟩

/-- Restriction of a pasting diagram along monotone maps of its objects and of its chains, as a
homomorphism of the ordered monoids. -/
def ZeroLineSquare.Glob.reindex {i i' j j' : ℕ} (ψ : Fin (i' + 1) →o Fin (i + 1))
    (φ : Fin (j' + 1) →o Fin (j + 1)) : ZeroLineSquare.Glob i j →* ZeroLineSquare.Glob i' j' :=
  ZeroLineSquare.reindex ψ φ

/-- Restriction along monotone maps respects the order of the 3-morphisms. -/
theorem ZeroLineSquare.Glob.reindex_monotone {i i' j j' : ℕ} (ψ : Fin (i' + 1) →o Fin (i + 1))
    (φ : Fin (j' + 1) →o Fin (j + 1)) : Monotone (ZeroLineSquare.Glob.reindex ψ φ) :=
  fun _ _ h => ⟨fun a b u => h.1 (ψ a) (ψ b) (φ u), fun a b u v => h.2 (ψ a) (ψ b) (φ u) (φ v)⟩

end Glob

section Nerves

/-- The 3-uple simplicial space of `m`-tuples of the 3-category of the unit and the object `Z`:
its level `(i, j, l)` is the discrete space of chains of `l` composable 3-morphisms between
`m`-tuples of pasting diagrams of `j` composable 2-morphisms between chains of `i` composable
1-morphisms, that is, of increasing families of `l + 1` such tuples for the order of the
3-morphisms. -/
def zeroCubeSpace (m : ℕ) : NUpleSimplicialSpace.{0} 3 where
  obj k := discrete.obj (Fin ((k.unop 2).len + 1) →o
    MonoidChain (ZeroLineSquare.Glob (k.unop 0).len (k.unop 1).len) m)
  map f := discrete.map (↾fun c =>
    (MonoidChain.mapHom
      (ZeroLineSquare.Glob.reindex (f.unop 0).toOrderHom (f.unop 1).toOrderHom)
      (ZeroLineSquare.Glob.reindex_monotone _ _) m).comp (c.comp (f.unop 2).toOrderHom))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The 3-category of the unit and the object `Z`, under its product, as a functor from Segal's
category to 3-uple simplicial spaces: it sends `⟨m⟩` to the 3-uple simplicial space of
`m`-tuples and a map of pointed sets to the map multiplying the entries of each fibre. -/
def zeroCubeGamma : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3 where
  obj m := zeroCubeSpace m
  map {m k} φ :=
    { app := fun K => discrete.map (↾fun c =>
        (MonoidChain.pushHom (M := ZeroLineSquare.Glob (K.unop 0).len (K.unop 1).len)
          φ.hom.toFun).comp c)
      naturality := by
        intro K K' f
        ext l c
        refine OrderHom.ext _ _ (funext fun p => ?_)
        exact (MonoidChain.mapHom_push
          (ZeroLineSquare.Glob.reindex (f.unop 0).toOrderHom (f.unop 1).toOrderHom)
          (ZeroLineSquare.Glob.reindex_monotone _ _) φ.hom.toFun
          ((show Fin ((K.unop 2).len + 1) →o
            MonoidChain (ZeroLineSquare.Glob (K.unop 0).len (K.unop 1).len) m from c)
              ((f.unop 2).toOrderHom p))).symm }
  map_id m := by
    apply NatTrans.ext
    funext K
    ext l c
    exact OrderHom.ext _ _ (funext fun p => MonoidChain.push_id _)
  map_comp {m k r} φ ψ := by
    apply NatTrans.ext
    funext K
    ext l c
    exact OrderHom.ext _ _ (funext fun p =>
      MonoidChain.push_comp φ.hom.toFun ψ.hom.toFun ψ.hom.map_point _)

/-- The inclusion of the 2-category of the unit and the object `Z`, regarded as a 3-category
with identity 3-morphisms only, into the 3-category: a tuple of pasting diagrams goes to the
constant chain of 3-morphisms at it. -/
def zeroCubeGamma.ofSquare :
    zeroSquareGamma ⋙ NUpleSimplicialSpace.extensionFunctor 2 ⟶ zeroCubeGamma where
  app m :=
    { app := fun K => discrete.map (↾fun
        (c : MonoidChain (ZeroLineSquare (K.unop 0).len (K.unop 1).len) m) =>
        (OrderHom.const (Fin ((K.unop 2).len + 1))
          (show MonoidChain (ZeroLineSquare.Glob (K.unop 0).len (K.unop 1).len) m from c)))
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

end Nerves

end HigherCat
