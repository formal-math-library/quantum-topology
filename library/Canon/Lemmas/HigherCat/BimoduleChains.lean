import Canon.Lemmas.HigherCat.MonoidNerveComplete

/-!
# Chains of algebras and bimodules in a preordered monoid

A monoid `M` with a preorder for which the product is monotone is a monoidal category in which
there is an arrow from `a` to `b` exactly when `a ≤ b`.  An algebra in it is an idempotent above
`1`, a bimodule between algebras `a` and `b` is an element `m` with `a * m = m = m * b`, and the
product of two bimodules over the algebra in the middle is their relative tensor product.

A chain of `k` composable bimodules assigns to `i ≤ j ≤ k` an element, the algebra at `i` for
`i = j` and the composite bimodule otherwise, with the value `1` for `j < i`.  The bisimplicial
set whose simplices at `(k, l)` are the chains `P⁰ ≤ … ≤ P^l` of such chains is the candidate
for the uple space of composite algebras of `M`.

## Main definitions

* `HigherCat.BimoduleChain M k`: chains of `k` composable bimodules.
* `HigherCat.bimoduleChainSet M`: the bisimplicial set of chains of chains of bimodules.
* `HigherCat.AlgFamily M P`: the category of monotone families of algebras indexed by `P`, with
  monotone families of bimodules as arrows.

## Main results

* `HigherCat.bimoduleColumnIso`: the first direction is the nerve of a category of families of
  algebras and bimodules.
* `HigherCat.isNUpleSegal_bimoduleChainSet_comp_discrete`: the chains of chains of bimodules
  form a 2-uple Segal space.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable (M : Type u) [Monoid M] [Preorder M]

/-- A chain of `k` composable bimodules in a preordered monoid: an element for each pair
`i, j ≤ k`, which is `1` for `j < i`, at least `1` for `i = j`, and multiplicative along
`i ≤ j ≤ l`. -/
def BimoduleChain (k : ℕ) : Type u :=
  {P : Fin (k + 1) → Fin (k + 1) → M //
    (∀ i j, j < i → P i j = 1) ∧ (∀ i, 1 ≤ P i i) ∧
      ∀ i j l, i ≤ j → j ≤ l → P i j * P j l = P i l}

namespace BimoduleChain

/-- Chains of bimodules are compared entry by entry. -/
instance instPreorder (k : ℕ) : Preorder (BimoduleChain M k) :=
  Subtype.preorder _

variable {M}

/-- Two chains of bimodules with the same entries are equal. -/
theorem ext_of_le {k : ℕ} {P Q : BimoduleChain M k} (h : ∀ i j, i ≤ j → P.1 i j = Q.1 i j) :
    P = Q := by
  refine Subtype.ext (funext fun i => funext fun j => ?_)
  rcases le_or_gt i j with hij | hij
  · exact h i j hij
  · rw [P.2.1 i j hij, Q.2.1 i j hij]

/-- The entries below the diagonal do not matter for the comparison. -/
theorem le_of_forall {k : ℕ} {P Q : BimoduleChain M k} (h : ∀ i j, i ≤ j → P.1 i j ≤ Q.1 i j) :
    P ≤ Q := fun i j => by
  rcases le_or_gt i j with hij | hij
  · exact h i j hij
  · rw [P.2.1 i j hij, Q.2.1 i j hij]

/-- Restriction of a chain of bimodules along a monotone map of vertices. -/
def reindex {k k' : ℕ} (θ : Fin (k' + 1) →o Fin (k + 1)) :
    BimoduleChain M k →o BimoduleChain M k' where
  toFun P :=
    ⟨fun i j => if i ≤ j then P.1 (θ i) (θ j) else 1, fun i j h => if_neg h.not_ge,
      fun i => by simpa using P.2.2.1 (θ i), fun i j l h h' => by
        simpa only [if_pos h, if_pos h', if_pos (h.trans h')] using
          P.2.2.2 _ _ _ (θ.monotone h) (θ.monotone h')⟩
  monotone' P Q h := le_of_forall fun i j hij => by
    simpa only [if_pos hij] using h (θ i) (θ j)

/-- The entries of a restricted chain are entries of the chain. -/
theorem reindex_apply {k k' : ℕ} (θ : Fin (k' + 1) →o Fin (k + 1)) (P : BimoduleChain M k)
    {i j : Fin (k' + 1)} (h : i ≤ j) : (reindex θ P).1 i j = P.1 (θ i) (θ j) :=
  if_pos h

/-- Restriction along an identity is the identity. -/
theorem reindex_id {k : ℕ} (P : BimoduleChain M k) :
    reindex (OrderHom.id : Fin (k + 1) →o Fin (k + 1)) P = P :=
  ext_of_le fun _ _ h => reindex_apply _ P h

/-- Restriction along a composite is the composite of the restrictions. -/
theorem reindex_comp {k k' k'' : ℕ} (θ : Fin (k' + 1) →o Fin (k + 1))
    (η : Fin (k'' + 1) →o Fin (k' + 1)) (P : BimoduleChain M k) :
    reindex (θ.comp η) P = reindex η (reindex θ P) :=
  ext_of_le fun i j h => by
    rw [reindex_apply _ _ h, reindex_apply _ _ h, reindex_apply _ _ (η.monotone h)]
    rfl

/-- An algebra, an idempotent above `1`, as a constant chain of bimodules. -/
def const (a : M) (h₁ : 1 ≤ a) (ha : a * a = a) (k : ℕ) : BimoduleChain M k :=
  ⟨fun i j => if i ≤ j then a else 1, fun _ _ h => if_neg h.not_ge,
    fun i => by simpa using h₁, fun i j l h h' => by
      simp only [if_pos h, if_pos h', if_pos (h.trans h'), ha]⟩

/-- The entries of a constant chain. -/
theorem const_apply (a : M) (h₁ : 1 ≤ a) (ha : a * a = a) {k : ℕ} {i j : Fin (k + 1)}
    (h : i ≤ j) : (const a h₁ ha k).1 i j = a :=
  if_pos h

end BimoduleChain

/-- The bisimplicial set of chains of chains of bimodules: its value at `(k, l)` is the set of
chains `P⁰ ≤ … ≤ P^l` of chains of `k` composable bimodules. -/
def bimoduleChainSet : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type u where
  obj k := Fin ((k.unop 1).len + 1) →o BimoduleChain M (k.unop 0).len
  map f := ↾fun c =>
    ((BimoduleChain.reindex (f.unop 0).toOrderHom).comp c).comp (f.unop 1).toOrderHom
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ =>
    OrderHom.ext _ _ (funext fun _ => BimoduleChain.reindex_id _)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ =>
    OrderHom.ext _ _ (funext fun _ => BimoduleChain.reindex_comp _ _ _)

/-! ### Families of algebras and bimodules -/

/-- A monotone family of algebras in a preordered monoid, indexed by a preorder. -/
@[ext]
structure AlgFamily (P : Type*) [Preorder P] where
  /-- The algebras. -/
  val : P →o M
  one_le : ∀ t, 1 ≤ val t
  mul_self : ∀ t, val t * val t = val t

namespace AlgFamily

variable {M} {P : Type} [Preorder P] [MulLeftMono M] [MulRightMono M]

/-- Monotone families of bimodules, composed by the product. -/
instance category : Category.{u} (AlgFamily M P) where
  Hom a b := {m : P →o M // ∀ t, a.val t * m t = m t ∧ m t * b.val t = m t}
  id a := ⟨a.val, fun t => ⟨a.mul_self t, a.mul_self t⟩⟩
  comp f g := ⟨⟨fun t => f.1 t * g.1 t, fun _ _ h => mul_le_mul' (f.1.monotone h) (g.1.monotone h)⟩,
    fun t => by
      refine ⟨?_, ?_⟩
      · show _ * (f.1 t * g.1 t) = f.1 t * g.1 t
        rw [← mul_assoc, (f.2 t).1]
      · show f.1 t * g.1 t * _ = f.1 t * g.1 t
        rw [mul_assoc, (g.2 t).2]⟩
  id_comp f := Subtype.ext (OrderHom.ext _ _ (funext fun t => (f.2 t).1))
  comp_id f := Subtype.ext (OrderHom.ext _ _ (funext fun t => (f.2 t).2))
  assoc _ _ _ := Subtype.ext (OrderHom.ext _ _ (funext fun _ => mul_assoc _ _ _))

theorem hom_ext {a b : AlgFamily M P} {f g : a ⟶ b} (h : ∀ t, f.1 t = g.1 t) : f = g :=
  Subtype.ext (OrderHom.ext _ _ (funext h))

theorem eqToHom_val {a b : AlgFamily M P} (h : a = b) : (eqToHom h).1 = a.val := by
  subst h
  rfl

/-- Functors to families of algebras with the same bimodules are equal. -/
theorem functor_ext {J : Type*} [Category J] {F G : J ⥤ AlgFamily M P}
    (h : ∀ {i j : J} (f : i ⟶ j) t, (F.map f).1 t = (G.map f).1 t) : F = G := by
  have hobj : ∀ j, F.obj j = G.obj j := fun j => by
    refine AlgFamily.ext (OrderHom.ext _ _ (funext fun t => ?_))
    have e := h (𝟙 j) t
    rw [F.map_id, G.map_id] at e
    exact e
  refine CategoryTheory.Functor.ext hobj fun i j f => hom_ext fun t => ?_
  show _ = (eqToHom (hobj i)).1 t * ((G.map f).1 t * (eqToHom (hobj j).symm).1 t)
  rw [eqToHom_val, eqToHom_val, ((G.map f).2 t).2]
  exact (h f t).trans (((G.map f).2 t).1.symm.trans
    (congrArg (fun a : AlgFamily M P => a.val t * (G.map f).1 t) (hobj i).symm))

end AlgFamily

/-- The first direction of the chains of chains of bimodules at the level `l` of the second. -/
def bimoduleColumn (l : ℕ) : SSet.{u} where
  obj a := Fin (l + 1) →o BimoduleChain M a.unop.len
  map θ := ↾fun c => (BimoduleChain.reindex θ.unop.toOrderHom).comp c
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ =>
    OrderHom.ext _ _ (funext fun _ => BimoduleChain.reindex_id _)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ =>
    OrderHom.ext _ _ (funext fun _ => BimoduleChain.reindex_comp _ _ _)

variable [MulLeftMono M] [MulRightMono M]

/-- A monotone family of chains of bimodules is a chain of families of algebras and bimodules. -/
def bimoduleColumnEquiv (l k : ℕ) :
    (Fin (l + 1) →o BimoduleChain M k) ≃ ComposableArrows (AlgFamily M (Fin (l + 1))) k where
  toFun c :=
    { obj := fun i => ⟨⟨fun t => (c t).1 i i, fun _ _ h => c.monotone h i i⟩,
        fun t => (c t).2.2.1 i, fun t => (c t).2.2.2 i i i le_rfl le_rfl⟩
      map := fun {i j} f => ⟨⟨fun t => (c t).1 i j, fun _ _ h => c.monotone h i j⟩,
        fun t => ⟨(c t).2.2.2 i i j le_rfl (leOfHom f), (c t).2.2.2 i j j (leOfHom f) le_rfl⟩⟩
      map_id := fun _ => rfl
      map_comp := fun f g => AlgFamily.hom_ext fun t =>
        ((c t).2.2.2 _ _ _ (leOfHom f) (leOfHom g)).symm }
  invFun F :=
    ⟨fun t => ⟨fun i j => if h : i ≤ j then (F.map (homOfLE h)).1 t else 1,
        fun _ _ h => dif_neg h.not_ge, fun i => by
          show 1 ≤ dite _ _ _
          rw [dif_pos le_rfl, Subsingleton.elim (homOfLE (le_refl i)) (𝟙 i), F.map_id]
          exact (F.obj i).one_le t,
        fun i j m h h' => by
          show dite _ _ _ * dite _ _ _ = dite _ _ _
          rw [dif_pos h, dif_pos h', dif_pos (h.trans h'), ← homOfLE_comp h h', F.map_comp]
          rfl⟩,
      fun t t' ht => BimoduleChain.le_of_forall fun i j h => by
        simpa only [dif_pos h] using (F.map (homOfLE h)).1.monotone ht⟩
  left_inv c := OrderHom.ext _ _ (funext fun t => BimoduleChain.ext_of_le fun i j h => dif_pos h)
  right_inv F := AlgFamily.functor_ext fun {i j} f t => by
    show dite _ _ _ = _
    rw [dif_pos (leOfHom f)]
    rfl

/-- The first direction of the chains of chains of bimodules is the nerve of the category of
monotone families of algebras and bimodules. -/
def bimoduleColumnIso (l : ℕ) :
    bimoduleColumn M l ≅ nerve (AlgFamily M (Fin (l + 1))) :=
  NatIso.ofComponents (fun a => (bimoduleColumnEquiv M l a.unop.len).toIso) fun {a b} θ => by
    refine ConcreteCategory.hom_ext _ _ fun c => AlgFamily.functor_ext fun {i j} f t => ?_
    exact BimoduleChain.reindex_apply _ _ (leOfHom f)

/-- The chains of chains of bimodules, with discrete levels, form a 2-uple Segal space. -/
theorem isNUpleSegal_bimoduleChainSet_comp_discrete :
    IsNUpleSegal (bimoduleChainSet M ⋙ discrete) := by
  refine fun i k => ?_
  fin_cases i
  · exact IsSegalSpace.of_iso (X := nerve (AlgFamily M (Fin ((k 1).len + 1))) ⋙ discrete)
      (Functor.isoWhiskerRight ((bimoduleColumnIso M (k 1).len).symm) discrete)
      (isSegalSpace_comp_discrete_of_isStrictSegal _)
  · have e : orderNerve (BimoduleChain M (k 0).len) ≅
        (sliceFunctor (1 : Fin 2) k).op ⋙ bimoduleChainSet M :=
      NatIso.ofComponents (fun _ => Iso.refl _) fun θ => ConcreteCategory.hom_ext _ _ fun _ =>
        OrderHom.ext _ _ (funext fun _ => (BimoduleChain.reindex_id _).symm)
    have := orderNerve.isStrictSegal (BimoduleChain M (k 0).len)
    exact IsSegalSpace.of_iso (X := orderNerve (BimoduleChain M (k 0).len) ⋙ discrete)
      (Functor.isoWhiskerRight e discrete) (isSegalSpace_comp_discrete_of_isStrictSegal _)

end HigherCat
