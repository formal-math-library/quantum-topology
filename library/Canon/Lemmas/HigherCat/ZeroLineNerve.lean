import Canon.HigherCat.Extension
import Canon.Lemmas.HigherCat.OrderedMonoidNerve
import Canon.Lemmas.HigherCat.PathArrow

/-!
# The nerves of the category of the zero space and the line

The vector spaces of dimension at most one over the field with two elements form a symmetric
monoidal category under the tensor product. Up to isomorphism it has two objects, the line,
which is the unit, and the zero space, which is a zero object and absorbs every tensor product.
Between two of them there is the zero map, and the line has in addition its identity. The
category is not thin, and the zero space is its own dual although it is not invertible: all
the maps of that duality are zero, the identity of the zero space included.

This file builds the nerves of this category: the simplicial sets `HigherCat.zeroLineRow m` of
chains of maps between `m`-tuples, the double nerve `HigherCat.zeroLineNerve` of the 2-category
with one object whose 1-morphisms are the two spaces, and the functor
`HigherCat.zeroLineGamma` from Segal's category that records the tensor product. It serves as
a test object in which an object has a dual without being invertible.

## Main definitions

* `HigherCat.ZeroLineChain l`: chains of `l` composable maps, a commutative monoid under the
  tensor product.
* `HigherCat.zeroLineRow m`, `HigherCat.zeroLineNerve`, `HigherCat.zeroLineGamma`: the nerves.
* `HigherCat.zeroLineNerve.isLine ω p q`: whether a composite of 1-morphisms is the line.
* `HigherCat.zeroLineNerve.zeroPoint k`: the chain of `k` zero spaces.
* `HigherCat.zeroLineNerve.zeroMaps p`: the chain of zero maps through given tuples.
* `HigherCat.zeroLineGamma.unitMap`: the unit, as a natural transformation from a point into
  the category regarded one dimension up.

## Main results

* `HigherCat.zeroLineRow.isStrictSegal`: the nerves are strict Segal.
* `HigherCat.isSymmetricMonoidal_zeroLineGamma`: `zeroLineGamma` is a symmetric monoidal
  1-fold Segal space.
* `HigherCat.zeroLineNerve.isLine_eq_of_isIso`: isomorphic tuples have the same entries.
* `HigherCat.adjunctionArrows_of_edges`: arrows given by edges present an adjunction, in any
  bisimplicial space.
* `HigherCat.zeroLineNerve.adjunctionArrows_zeroPoint`: the chain of four zero spaces presents
  an adjunction of the zero space with itself.
* `HigherCat.zeroLineNerve.exists_unit_of_adjunctionArrow`: over the double nerve, the unit of
  an adjunction is a map from the line to the composite of the two adjoints.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat

section ZeroLineChain

/-- A chain of `l` composable linear maps between vector spaces of dimension at most one over
the field with two elements: a simplex of the nerve of their category. The entry `val i i`
tells whether the space number `i` is the line, `true`, or the zero space, `false`. For `i < j`
the entry `val i j` tells whether the composite map from the space `i` to the space `j` is the
identity of the line, `true`, or a zero map, `false`. The matrix is kept symmetric, and the
entries multiply along `i ≤ j ≤ h`, which for `i = j` says that a map that is not zero starts
from the line. -/
@[ext]
structure ZeroLineChain (l : ℕ) where
  /-- Whether the composite from the space `i` to the space `j` is the identity of the line. -/
  val : Fin (l + 1) → Fin (l + 1) → Bool
  symm : ∀ i j, val i j = val j i
  and_val : ∀ i j h, i ≤ j → j ≤ h → (val i j && val j h) = val i h

variable {l : ℕ}

/-- The tensor product of chains of maps: the tensor product of two spaces is the line exactly
when both are, and the tensor product of two maps is not zero exactly when neither is. The unit
is the chain of identities of the line. -/
instance ZeroLineChain.instCommMonoid : CommMonoid (ZeroLineChain l) where
  mul d d' := ⟨fun i j => d.val i j && d'.val i j, fun i j => by rw [d.symm i j, d'.symm i j],
    fun i j h hij hjh => by
      rw [← d.and_val i j h hij hjh, ← d'.and_val i j h hij hjh]
      cases d.val i j <;> cases d.val j h <;> cases d'.val i j <;> cases d'.val j h <;> rfl⟩
  one := ⟨fun _ _ => true, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  mul_assoc _ _ _ := ZeroLineChain.ext (funext fun _ => funext fun _ => Bool.and_assoc _ _ _)
  one_mul _ := ZeroLineChain.ext (funext fun _ => funext fun _ => Bool.true_and _)
  mul_one _ := ZeroLineChain.ext (funext fun _ => funext fun _ => Bool.and_true _)
  mul_comm _ _ := ZeroLineChain.ext (funext fun _ => funext fun _ => Bool.and_comm _ _)

/-- Chains of maps are compared entry by entry, with `false` below `true`. The order only
serves to use the chains of elements of a preordered monoid. -/
instance ZeroLineChain.instPreorder : Preorder (ZeroLineChain l) := Preorder.lift ZeroLineChain.val

instance ZeroLineChain.instMulLeftMono : MulLeftMono (ZeroLineChain l) :=
  ⟨fun a b c h i j => by
    have h' : b.val i j ≤ c.val i j := h i j
    change (a.val i j && b.val i j) ≤ (a.val i j && c.val i j)
    revert h'
    cases a.val i j <;> cases b.val i j <;> cases c.val i j <;> decide⟩

/-- The entries of a tensor product are the products of the entries. -/
theorem ZeroLineChain.mul_val (d d' : ZeroLineChain l) (i j : Fin (l + 1)) :
    (d * d').val i j = (d.val i j && d'.val i j) := rfl

/-- The entries of the unit chain are `true`. -/
theorem ZeroLineChain.one_val (i j : Fin (l + 1)) : (1 : ZeroLineChain l).val i j = true := rfl

/-- Restriction of a chain of maps along a monotone map of its members: it composes maps,
inserts identities and omits spaces. It is compatible with tensor products. -/
def ZeroLineChain.reindex {l l' : ℕ} (ψ : Fin (l' + 1) →o Fin (l + 1)) :
    ZeroLineChain l →* ZeroLineChain l' where
  toFun d := ⟨fun i j => d.val (ψ i) (ψ j), fun _ _ => d.symm _ _,
    fun _ _ _ hij hjh => d.and_val _ _ _ (ψ.monotone hij) (ψ.monotone hjh)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Restriction along a monotone map is monotone. -/
theorem ZeroLineChain.reindex_monotone {l l' : ℕ} (ψ : Fin (l' + 1) →o Fin (l + 1)) :
    Monotone (ZeroLineChain.reindex ψ) := fun _ _ h i j => h (ψ i) (ψ j)

/-- If the composite from the space `a` to the space `c` is not zero, then every space between
them is the line. -/
theorem ZeroLineChain.val_self_of_val (d : ZeroLineChain l) {a b c : Fin (l + 1)} (hab : a ≤ b)
    (hbc : b ≤ c) (h : d.val a c = true) : d.val b b = true := by
  have h1 := d.and_val a b c hab hbc
  rw [h, Bool.and_eq_true] at h1
  have h2 := d.and_val a b b hab le_rfl
  rw [h1.1, Bool.true_and] at h2
  exact h2

/-- A chain of maps is determined by its spaces and by its consecutive maps. -/
theorem ZeroLineChain.ext_steps {d d' : ZeroLineChain l} (h0 : ∀ i, d.val i i = d'.val i i)
    (h1 : ∀ i : Fin l, d.val i.castSucc i.succ = d'.val i.castSucc i.succ) : d = d' := by
  have key : ∀ b a : Fin (l + 1), a ≤ b → d.val a b = d'.val a b := by
    intro b
    induction b using Fin.induction with
    | zero =>
      intro a ha
      obtain rfl : a = 0 := Fin.le_zero_iff.1 ha
      exact h0 0
    | succ i ih =>
      intro a ha
      rcases eq_or_lt_of_le ha with rfl | hlt
      · exact h0 _
      · have hai : a ≤ i.castSucc := Fin.le_castSucc_iff.2 hlt
        rw [← d.and_val a i.castSucc i.succ hai (Fin.castSucc_le_succ i),
          ← d'.and_val a i.castSucc i.succ hai (Fin.castSucc_le_succ i), ih a hai, h1 i]
  apply ZeroLineChain.ext
  funext a b
  rcases le_total a b with h | h
  · exact key b a h
  · rw [d.symm a b, d'.symm a b]
    exact key a b h

/-- The chain of maps with given spaces `o` and given consecutive maps `s`, where a map that is
not zero ends at the line: the composite from `a` to `b` is not zero exactly when both spaces
are the line and no map between them is zero. -/
def ZeroLineChain.ofSteps (o : Fin (l + 1) → Bool) (s : Fin l → Bool)
    (ht : ∀ i, s i = true → o i.succ = true) : ZeroLineChain l where
  val a b := o a && o b && decide (∀ i : Fin l, a ⊓ b ≤ i.castSucc → i.succ ≤ a ⊔ b → s i = true)
  symm a b := by rw [Bool.and_comm (o a), inf_comm, sup_comm]
  and_val a b c hab hbc := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, inf_eq_left.2 hab, sup_eq_right.2 hab,
      inf_eq_left.2 hbc, sup_eq_right.2 hbc, inf_eq_left.2 (hab.trans hbc),
      sup_eq_right.2 (hab.trans hbc)]
    constructor
    · rintro ⟨⟨⟨ha, -⟩, h1⟩, ⟨⟨-, hc⟩, h2⟩⟩
      refine ⟨⟨ha, hc⟩, fun i hi hi' => ?_⟩
      rcases le_total i.succ b with h | h
      · exact h1 i hi h
      · rcases eq_or_lt_of_le h with h' | h'
        · exact h1 i hi h'.ge
        · exact h2 i (Fin.le_castSucc_iff.2 h') hi'
    · rintro ⟨⟨ha, hc⟩, h⟩
      have hb : o b = true := by
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact ha
        · obtain ⟨i, rfl⟩ : ∃ i : Fin l, b = i.succ := by
            refine ⟨b.pred (fun h0 => ?_), (Fin.succ_pred _ _).symm⟩
            rw [h0] at hlt
            exact absurd hlt (Fin.not_lt_zero a)
          exact ht i (h i (Fin.le_castSucc_iff.2 hlt) hbc)
      exact ⟨⟨⟨ha, hb⟩, fun i hi hi' => h i hi (hi'.trans hbc)⟩,
        ⟨⟨hb, hc⟩, fun i hi hi' => h i (hab.trans hi) hi'⟩⟩

/-- The spaces of the chain with given spaces and consecutive maps. -/
theorem ZeroLineChain.ofSteps_self (o : Fin (l + 1) → Bool) (s : Fin l → Bool)
    (ht : ∀ i, s i = true → o i.succ = true) (a : Fin (l + 1)) :
    (ZeroLineChain.ofSteps o s ht).val a a = o a := by
  change (o a && o a &&
    decide (∀ i : Fin l, a ⊓ a ≤ i.castSucc → i.succ ≤ a ⊔ a → s i = true)) = _
  have : ∀ i : Fin l, a ⊓ a ≤ i.castSucc → i.succ ≤ a ⊔ a → s i = true := by
    intro i h h'
    rw [inf_idem] at h
    rw [sup_idem] at h'
    exact absurd (h'.trans h) (not_le.2 (Fin.castSucc_lt_succ (i := i)))
  rw [decide_eq_true this, Bool.and_self, Bool.and_true]

/-- The consecutive maps of the chain with given spaces and consecutive maps, where a map that
is not zero starts from the line. -/
theorem ZeroLineChain.ofSteps_step (o : Fin (l + 1) → Bool) (s : Fin l → Bool)
    (hs : ∀ i, s i = true → o i.castSucc = true) (ht : ∀ i, s i = true → o i.succ = true)
    (j : Fin l) : (ZeroLineChain.ofSteps o s ht).val j.castSucc j.succ = s j := by
  change (o j.castSucc && o j.succ &&
    decide (∀ i : Fin l, j.castSucc ⊓ j.succ ≤ i.castSucc → i.succ ≤ j.castSucc ⊔ j.succ →
      s i = true)) = _
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, inf_eq_left.2 (Fin.castSucc_le_succ j),
    sup_eq_right.2 (Fin.castSucc_le_succ j)]
  constructor
  · rintro ⟨-, h⟩
    exact h j le_rfl le_rfl
  · intro h
    refine ⟨⟨hs j h, ht j h⟩, fun i hi hi' => ?_⟩
    have : i = j := by
      apply Fin.ext
      have h1 : (j : ℕ) ≤ i := hi
      have h2 : (i : ℕ) + 1 ≤ j + 1 := hi'
      omega
    rw [this]
    exact h

end ZeroLineChain

section Rows

/-- The nerve of the category of `m`-tuples of vector spaces of dimension at most one over the
field with two elements: an `l`-simplex is a chain of `m` composable elements of the monoid of
chains of `l` composable maps, that is, an `m`-tuple of such chains, recorded with the tensor
products of its consecutive entries. -/
def zeroLineRow (m : ℕ) : SSet.{0} where
  obj l := MonoidChain (ZeroLineChain l.unop.len) m
  map ψ := ↾(MonoidChain.mapHom (ZeroLineChain.reindex ψ.unop.toOrderHom)
    (ZeroLineChain.reindex_monotone _) m)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map between the nerves of the categories of tuples induced by a monotone map of places:
it tensors adjacent entries, inserts lines and omits entries. -/
def zeroLineRow.reindex {k k' : ℕ} (θ : Fin (k' + 1) →o Fin (k + 1)) :
    zeroLineRow k ⟶ zeroLineRow k' where
  app _ := ↾(MonoidChain.reindex θ)
  naturality _ _ _ := rfl

/-- The map between the nerves of the categories of tuples induced by a map of pointed sets:
the entry number `i` of the image is the tensor product of the entries sent to `i`. -/
def zeroLineRow.push {m k : ℕ} (φ : Fin (m + 1) → Fin (k + 1)) :
    zeroLineRow m ⟶ zeroLineRow k where
  app _ := ↾(MonoidChain.push φ)
  naturality _ _ ψ := by
    ext c
    exact (MonoidChain.mapHom_push (ZeroLineChain.reindex ψ.unop.toOrderHom)
      (ZeroLineChain.reindex_monotone _) φ c).symm

/-- The double nerve of the 2-category with one object given by the vector spaces of dimension
at most one over the field with two elements: its 1-morphisms are the line and the zero space,
composed by the tensor product, and its 2-morphisms are the linear maps. The level `(k, l)` of
this bisimplicial space is the discrete space of chains of `l` composable maps between
`k`-tuples of spaces. -/
def zeroLineNerve : SimplicialObject (SimplicialObject SSet.{0}) where
  obj k := zeroLineRow k.unop.len ⋙ discrete
  map θ := Functor.whiskerRight (zeroLineRow.reindex θ.unop.toOrderHom) discrete
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The vector spaces of dimension at most one over the field with two elements, under the
tensor product, as a functor from Segal's category to 1-uple simplicial spaces: it sends `⟨m⟩`
to the nerve of the category of `m`-tuples, with discrete levels, and a map of pointed sets to
the map tensoring the entries of each fibre. The line is the unit and the zero space is a zero
object. -/
def zeroLineGamma : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1 where
  obj m := NUpleSimplicialSpace.ofSimplicial.obj (zeroLineRow m ⋙ discrete)
  map {m k} φ := NUpleSimplicialSpace.ofSimplicial.map
    (Functor.whiskerRight (zeroLineRow.push φ.hom.toFun) discrete)
  map_id m := by
    have h : zeroLineRow.push (InducedCategory.Hom.hom (𝟙 m)).toFun = 𝟙 (zeroLineRow m) := by
      ext l c
      exact MonoidChain.push_id c
    rw [h]
    rfl
  map_comp {m k r} φ ψ := by
    have h : zeroLineRow.push (φ ≫ ψ).hom.toFun =
        zeroLineRow.push φ.hom.toFun ≫ zeroLineRow.push ψ.hom.toFun := by
      ext l c
      exact MonoidChain.push_comp φ.hom.toFun ψ.hom.toFun ψ.hom.map_point c
    rw [h]
    rfl

end Rows

section StrictSegal

variable (m : ℕ)

/-- The nerve of the category of `m`-tuples is strict Segal: a chain of maps is determined by
its spaces and its consecutive maps, and every path of composable maps is the spine of a
chain. -/
instance zeroLineRow.isStrictSegal : (zeroLineRow m).IsStrictSegal where
  segal n := by
    constructor
    · intro c c' h
      apply Subtype.ext
      funext P Q
      apply ZeroLineChain.ext_steps
      · intro i
        exact congrArg (fun p =>
          ((show MonoidChain (ZeroLineChain 0) m from p.vertex i).1 P Q).val 0 0) h
      · intro i
        exact congrArg (fun p =>
          ((show MonoidChain (ZeroLineChain 1) m from p.arrow i).1 P Q).val 0 1) h
    · intro p
      have hsrc : ∀ (i : Fin n) (P Q : Fin (m + 1)),
          ((show MonoidChain (ZeroLineChain 1) m from p.arrow i).1 P Q).val 0 0 =
            ((show MonoidChain (ZeroLineChain 0) m from p.vertex i.castSucc).1 P Q).val 0 0 :=
        fun i P Q => congrArg
          (fun v => ((show MonoidChain (ZeroLineChain 0) m from v).1 P Q).val 0 0) (p.arrow_src i)
      have htgt : ∀ (i : Fin n) (P Q : Fin (m + 1)),
          ((show MonoidChain (ZeroLineChain 1) m from p.arrow i).1 P Q).val 1 1 =
            ((show MonoidChain (ZeroLineChain 0) m from p.vertex i.succ).1 P Q).val 0 0 :=
        fun i P Q => congrArg
          (fun v => ((show MonoidChain (ZeroLineChain 0) m from v).1 P Q).val 0 0) (p.arrow_tgt i)
      have hs : ∀ (P Q : Fin (m + 1)) (i : Fin n),
          ((show MonoidChain (ZeroLineChain 1) m from p.arrow i).1 P Q).val 0 1 = true →
            ((show MonoidChain (ZeroLineChain 0) m from p.vertex i.castSucc).1 P Q).val 0 0 =
              true := by
        intro P Q i h
        have h' := ((show MonoidChain (ZeroLineChain 1) m from p.arrow i).1 P Q).and_val 0 0 1
          (by decide) (by decide)
        rw [h, Bool.and_true] at h'
        exact (hsrc i P Q).symm.trans h'
      have ht : ∀ (P Q : Fin (m + 1)) (i : Fin n),
          ((show MonoidChain (ZeroLineChain 1) m from p.arrow i).1 P Q).val 0 1 = true →
            ((show MonoidChain (ZeroLineChain 0) m from p.vertex i.succ).1 P Q).val 0 0 =
              true := by
        intro P Q i h
        have h' := ((show MonoidChain (ZeroLineChain 1) m from p.arrow i).1 P Q).and_val 0 1 1
          (by decide) (by decide)
        rw [h, Bool.true_and] at h'
        exact (htgt i P Q).symm.trans h'
      let G : Fin (m + 1) → Fin (m + 1) → ZeroLineChain n := fun P Q =>
        ZeroLineChain.ofSteps
          (fun a => ((show MonoidChain (ZeroLineChain 0) m from p.vertex a).1 P Q).val 0 0)
          (fun i => ((show MonoidChain (ZeroLineChain 1) m from p.arrow i).1 P Q).val 0 1)
          (ht P Q)
      have hG0 : ∀ P Q a, (G P Q).val a a =
          ((show MonoidChain (ZeroLineChain 0) m from p.vertex a).1 P Q).val 0 0 := fun P Q a =>
        ZeroLineChain.ofSteps_self _ _ _ a
      have hG1 : ∀ P Q (i : Fin n), (G P Q).val i.castSucc i.succ =
          ((show MonoidChain (ZeroLineChain 1) m from p.arrow i).1 P Q).val 0 1 := fun P Q i =>
        ZeroLineChain.ofSteps_step _ _ (hs P Q) _ i
      let c : MonoidChain (ZeroLineChain n) m := ⟨G, fun P Q h => by
          apply ZeroLineChain.ext_steps
          · intro a
            rw [hG0, (show MonoidChain (ZeroLineChain 0) m from p.vertex a).2.1 P Q h]
            rfl
          · intro i
            rw [hG1, (show MonoidChain (ZeroLineChain 1) m from p.arrow i).2.1 P Q h]
            rfl,
        fun P Q R h h' => by
          apply ZeroLineChain.ext_steps
          · intro a
            rw [ZeroLineChain.mul_val, hG0, hG0, hG0,
              ← (show MonoidChain (ZeroLineChain 0) m from p.vertex a).2.2 P Q R h h']
            rfl
          · intro i
            rw [ZeroLineChain.mul_val, hG1, hG1, hG1,
              ← (show MonoidChain (ZeroLineChain 1) m from p.arrow i).2.2 P Q R h h']
            rfl⟩
      refine ⟨c, ?_⟩
      apply SSet.Path.ext
      · funext a
        apply Subtype.ext
        funext P Q
        apply ZeroLineChain.ext_steps
        · intro i
          obtain rfl : i = 0 := Fin.fin_one_eq_zero i
          exact hG0 P Q a
        · intro i
          exact i.elim0
      · funext i
        apply Subtype.ext
        funext P Q
        apply ZeroLineChain.ext_steps
        · intro j
          fin_cases j
          · exact (hG0 P Q i.castSucc).trans (hsrc i P Q).symm
          · exact (hG0 P Q i.succ).trans (htgt i P Q).symm
        · intro j
          obtain rfl : j = 0 := Fin.fin_one_eq_zero j
          exact hG1 P Q i

/-- The nerve of the category of `m`-tuples, with discrete levels, is a 1-fold Segal space. -/
theorem isNFoldSegal_ofSimplicial_zeroLineRow :
    IsNFoldSegal (NUpleSimplicialSpace.ofSimplicial.obj (zeroLineRow m ⋙ discrete)) :=
  (NUpleSimplicialSpace.isNFoldSegal_ofSimplicial_iff _).2
    ⟨fun _ => discrete_kanComplex _,
      (forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal (zeroLineRow m)).2 inferInstance⟩

end StrictSegal

section Symmetric

/-- The Segal maps of `zeroLineGamma` are bijective on the simplices of every dimension: a
chain of maps between `m`-tuples is the same as `m` chains of maps. -/
theorem bijective_push_segalMorphism_zeroLineChain (m l : ℕ) :
    Function.Bijective fun (c : MonoidChain (ZeroLineChain l) m) (β : Fin m) =>
      MonoidChain.push (SegalGamma.segalMorphism m β).hom.toFun c := by
  constructor
  · intro c c' h
    apply MonoidChain.ext_steps
    intro β
    have h1 := congrArg (fun d : Fin m → MonoidChain (ZeroLineChain l) 1 => (d β).1 0 1) h
    exact (MonoidChain.push_segalMorphism β c).symm.trans
      (h1.trans (MonoidChain.push_segalMorphism β c'))
  · intro d
    refine ⟨MonoidChain.ofList (List.ofFn fun β => (d β).1 0 1) m, ?_⟩
    funext β
    apply MonoidChain.ext_one
    exact (MonoidChain.push_segalMorphism β _).trans
      (MonoidChain.ofList_ofFn_step (fun β => (d β).1 0 1) β)

/-- The functor `zeroLineGamma` is a symmetric monoidal 1-fold Segal space: its values are
nerves of categories, and a chain of maps between `m`-tuples is determined by its `m`
components, which are arbitrary. -/
theorem isSymmetricMonoidal_zeroLineGamma : IsSymmetricMonoidal zeroLineGamma :=
  ⟨fun m => isNFoldSegal_ofSimplicial_zeroLineRow m, fun m k =>
    (isWeakEquivalence_pi_lift_discrete_map_iff
      (fun (β : Fin m) (c : MonoidChain (ZeroLineChain (k.unop 0).len) m) =>
        MonoidChain.push (SegalGamma.segalMorphism m β).hom.toFun c)).2
      (bijective_push_segalMorphism_zeroLineChain m (k.unop 0).len)⟩

/-- Restricted along Segal's functor, `zeroLineGamma` is the double nerve: tuples are
restricted along monotone maps of simplices. -/
def ofSimplexCompZeroLineGammaIso :
    SegalGamma.ofSimplex ⋙ zeroLineGamma ≅ zeroLineNerve ⋙ NUpleSimplicialSpace.ofSimplicial :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro x y f
    have h : zeroLineRow.push (cutIndex f.unop.toOrderHom) =
        zeroLineRow.reindex f.unop.toOrderHom := by
      ext l c
      exact MonoidChain.push_cutIndex f.unop.toOrderHom c
    change NUpleSimplicialSpace.ofSimplicial.map (Functor.whiskerRight
        (zeroLineRow.push (cutIndex f.unop.toOrderHom)) discrete) ≫ 𝟙 _ =
      𝟙 _ ≫ NUpleSimplicialSpace.ofSimplicial.map
        (Functor.whiskerRight (zeroLineRow.reindex f.unop.toOrderHom) discrete)
    rw [h, Category.comp_id, Category.id_comp])

end Symmetric

section Points

/-- Whether the tensor product of the entries number `p + 1, …, q` of a point of the row `k` of
the double nerve, a `k`-tuple of spaces, is the line, `true`, or the zero space, `false`. -/
def zeroLineNerve.isLine {k : ℕ} (ω : ((zeroLineNerve _⦋k⦌) _⦋0⦌) _⦋0⦌) (p q : Fin (k + 1)) :
    Bool :=
  ((show MonoidChain (ZeroLineChain 0) k from ω).1 p q).val 0 0

/-- The empty tensor products of a tuple are the line. -/
theorem zeroLineNerve.isLine_of_le {k : ℕ} (ω : ((zeroLineNerve _⦋k⦌) _⦋0⦌) _⦋0⦌)
    {p q : Fin (k + 1)} (h : q ≤ p) : zeroLineNerve.isLine ω p q = true :=
  congrArg (fun d : ZeroLineChain 0 => d.val 0 0)
    ((show MonoidChain (ZeroLineChain 0) k from ω).2.1 p q h)

/-- A tensor product is the line exactly when its two factors are. -/
theorem zeroLineNerve.isLine_and_isLine {k : ℕ} (ω : ((zeroLineNerve _⦋k⦌) _⦋0⦌) _⦋0⦌)
    {p q r : Fin (k + 1)} (h : p ≤ q) (h' : q ≤ r) :
    (zeroLineNerve.isLine ω p q && zeroLineNerve.isLine ω q r) = zeroLineNerve.isLine ω p r :=
  congrArg (fun d : ZeroLineChain 0 => d.val 0 0)
    ((show MonoidChain (ZeroLineChain 0) k from ω).2.2 p q r h h')

/-- A point of a row of the double nerve is determined by its tensor products. -/
theorem zeroLineNerve.ext_point {k : ℕ} {ω ω' : ((zeroLineNerve _⦋k⦌) _⦋0⦌) _⦋0⦌}
    (h : ∀ p q, zeroLineNerve.isLine ω p q = zeroLineNerve.isLine ω' p q) : ω = ω' := by
  refine Subtype.ext (a1 := (show MonoidChain (ZeroLineChain 0) k from ω))
    (a2 := (show MonoidChain (ZeroLineChain 0) k from ω')) ?_
  funext p q
  apply ZeroLineChain.ext
  funext a b
  obtain rfl : a = 0 := Fin.fin_one_eq_zero a
  obtain rfl : b = 0 := Fin.fin_one_eq_zero b
  exact h p q

/-- A 1-morphism of the double nerve is determined by whether it is the line. -/
theorem zeroLineNerve.ext_one {f f' : ((zeroLineNerve _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : zeroLineNerve.isLine f 0 1 = zeroLineNerve.isLine f' 0 1) : f = f' := by
  apply zeroLineNerve.ext_point
  intro p q
  fin_cases p <;> fin_cases q
  · exact (zeroLineNerve.isLine_of_le f (p := 0) (q := 0) le_rfl).trans
      (zeroLineNerve.isLine_of_le f' (p := 0) (q := 0) le_rfl).symm
  · exact h
  · exact (zeroLineNerve.isLine_of_le f (p := 1) (q := 0) (by decide)).trans
      (zeroLineNerve.isLine_of_le f' (p := 1) (q := 0) (by decide)).symm
  · exact (zeroLineNerve.isLine_of_le f (p := 1) (q := 1) le_rfl).trans
      (zeroLineNerve.isLine_of_le f' (p := 1) (q := 1) le_rfl).symm

/-- The edge from `a` to `b` of a simplex, for `a ≤ b`, is the tensor product of the entries
between `a` and `b`. -/
theorem zeroLineNerve.isLine_edgeOf {n : ℕ} (ω : ((zeroLineNerve _⦋n⦌) _⦋0⦌) _⦋0⦌)
    {a b : Fin (n + 1)} (hab : a ≤ b) :
    zeroLineNerve.isLine (edgeOf zeroLineNerve ω a b) 0 1 = zeroLineNerve.isLine ω a b := by
  change zeroLineNerve.isLine ω a (a ⊔ b) = zeroLineNerve.isLine ω a b
  rw [sup_eq_right.2 hab]

/-- The first entry of the triangle on `a ≤ b ≤ c` of a simplex. -/
theorem zeroLineNerve.isLine_triangleOf_zero_one {n : ℕ}
    (ω : ((zeroLineNerve _⦋n⦌) _⦋0⦌) _⦋0⦌) {a b : Fin (n + 1)} (c : Fin (n + 1)) (hab : a ≤ b) :
    zeroLineNerve.isLine (triangleOf zeroLineNerve ω a b c) 0 1 = zeroLineNerve.isLine ω a b := by
  change zeroLineNerve.isLine ω a (a ⊔ b) = zeroLineNerve.isLine ω a b
  rw [sup_eq_right.2 hab]

/-- The face of a composable pair opposite to the vertex `2` is its first member. -/
theorem zeroLineNerve.isLine_δ_two (t : ((zeroLineNerve _⦋2⦌) _⦋0⦌) _⦋0⦌) :
    zeroLineNerve.isLine (((zeroLineNerve.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) t) 0 1 =
      zeroLineNerve.isLine t 0 1 := rfl

/-- The identity 1-morphism of the object of the double nerve is the line. -/
theorem zeroLineNerve.isLine_degenerateSimplex (x : ((zeroLineNerve _⦋0⦌) _⦋0⦌) _⦋0⦌) :
    zeroLineNerve.isLine (degenerateSimplex zeroLineNerve 1 x) 0 1 = true :=
  zeroLineNerve.isLine_of_le x (p := 0) (q := 0) le_rfl

end Points

section Arrows

/-- If the identity of a tuple `x` is a composite of two maps `u` and `v`, then every tensor
product that is the line in `x` is the line in the tuple through which the composite passes:
the identity of the line does not factor through the zero space. -/
theorem zeroLineNerve.isLine_tgt_of_isComposite_id {k : ℕ} {u v : HoArrow (zeroLineNerve _⦋k⦌)}
    {x : ((zeroLineNerve _⦋k⦌) _⦋0⦌) _⦋0⦌} (h : HoArrow.IsComposite u v (HoArrow.id x))
    (p q : Fin (k + 1)) (hx : zeroLineNerve.isLine x p q = true) :
    zeroLineNerve.isLine u.tgt p q = true := by
  rw [HoArrow.isComposite_iff_exists_triangle
    (hasConstantPaths_discrete ((zeroLineRow k).obj (op ⦋0⦌)))] at h
  obtain ⟨t, rfl, -, h3⟩ := h
  rw [HoArrow.id_eq_ofEdge] at h3
  have h4 := HoArrow.ofEdge_injective_discrete (zeroLineRow k) h3
  have h5 : ((show MonoidChain (ZeroLineChain 2) k from t).1 p q).val 0 2 =
      zeroLineNerve.isLine x p q :=
    (congrArg (fun e => ((show MonoidChain (ZeroLineChain 1) k from e).1 p q).val 0 1) h4).symm
  exact ((show MonoidChain (ZeroLineChain 2) k from t).1 p q).val_self_of_val (a := 0) (b := 1)
    (c := 2) (by decide) (by decide) (h5.trans hx)

/-- Isomorphic tuples of spaces have the same tensor products: the zero space is not isomorphic
to the line. -/
theorem zeroLineNerve.isLine_eq_of_isIso {k : ℕ} {u : HoArrow (zeroLineNerve _⦋k⦌)}
    (h : u.IsIso) (p q : Fin (k + 1)) :
    zeroLineNerve.isLine u.src p q = zeroLineNerve.isLine u.tgt p q := by
  obtain ⟨⟨v, hv⟩, ⟨v', hv'⟩⟩ := h
  rw [Bool.eq_iff_iff]
  refine ⟨zeroLineNerve.isLine_tgt_of_isComposite_id hv p q, fun h' => ?_⟩
  have := zeroLineNerve.isLine_tgt_of_isComposite_id hv' p q h'
  rwa [hv'.endpoints.1] at this

end Arrows

section EdgeArrows

universe u

/-- The arrow given by an arrow `e` of a simplicial space is a composite of the identity arrow
of its source with itself, through the degenerate triangle on `e`. -/
theorem HoArrow.isComposite_id_ofEdge {X : SimplicialObject SSet.{u}} (e : (X _⦋1⦌) _⦋0⦌) :
    HoArrow.IsComposite (HoArrow.id (edgeSource X e)) (HoArrow.ofEdge e) (HoArrow.ofEdge e) := by
  have h := HoArrow.isComposite_of_triangle ((X.σ 0).app (op ⦋0⦌) e)
  have h2 : (X.δ 2).app (op ⦋0⦌) ((X.σ 0).app (op ⦋0⦌) e) =
      (X.σ 0).app (op ⦋0⦌) (edgeSource X e) := by
    have hh : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
        SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by
      ext i
      fin_cases i <;> rfl
    simp only [SimplicialObject.δ, SimplicialObject.σ, edgeSource, ← NatTrans.comp_app_apply,
      ← Functor.map_comp, ← op_comp, hh]
  have h0 : (X.δ 0).app (op ⦋0⦌) ((X.σ 0).app (op ⦋0⦌) e) = e := by
    have hh : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
      ext i
      fin_cases i <;> rfl
    simp only [SimplicialObject.δ, SimplicialObject.σ, ← NatTrans.comp_app_apply,
      ← Functor.map_comp, ← op_comp, hh]
    simp
  have h1 : (X.δ 1).app (op ⦋0⦌) ((X.σ 0).app (op ⦋0⦌) e) = e := by
    have hh : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
      ext i
      fin_cases i <;> rfl
    simp only [SimplicialObject.δ, SimplicialObject.σ, ← NatTrans.comp_app_apply,
      ← Functor.map_comp, ← op_comp, hh]
    simp
  rw [h2, h0, h1, ← HoArrow.id_eq_ofEdge] at h
  exact h

/-- Arrows given by edges present an adjunction between triangles, with identity arrows in the
place of `T` and `T'`: four edges `EA`, …, `ED` of the simplicial space `Y_{2,•}` between the
given triangles, whose faces are degenerate on the given edges `eA`, …, `eD`, with a common
unit and a common counit, and two triangles `t₁`, `t₂` of the simplicial space `Y_{1,•}` that
exhibit the identity arrows of `e₁` and of `e₂` as the two triangle composites. -/
theorem adjunctionArrows_of_edges (Y : SimplicialObject (SimplicialObject SSet.{u}))
    (sA tA sB tB sC tC sD tD sT : ((Y _⦋2⦌) _⦋0⦌) _⦋0⦌)
    (eA eB eC eD e₁ e₂ : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌)
    (EA EB EC ED : ((Y _⦋2⦌) _⦋1⦌) _⦋0⦌) (t₁ t₂ : ((Y _⦋1⦌) _⦋2⦌) _⦋0⦌)
    (hAs : edgeSource (Y _⦋2⦌) EA = sA) (hAt : edgeTarget (Y _⦋2⦌) EA = tA)
    (hBs : edgeSource (Y _⦋2⦌) EB = sB) (hBt : edgeTarget (Y _⦋2⦌) EB = tB)
    (hCs : edgeSource (Y _⦋2⦌) EC = sC) (hCt : edgeTarget (Y _⦋2⦌) EC = tC)
    (hDs : edgeSource (Y _⦋2⦌) ED = sD) (hDt : edgeTarget (Y _⦋2⦌) ED = tD)
    (hA0 : ((Y.δ 0).app (op ⦋1⦌)).app (op ⦋0⦌) EA = ((Y _⦋1⦌).σ 0).app (op ⦋0⦌) eA)
    (hB2 : ((Y.δ 2).app (op ⦋1⦌)).app (op ⦋0⦌) EB = ((Y _⦋1⦌).σ 0).app (op ⦋0⦌) eB)
    (hC2 : ((Y.δ 2).app (op ⦋1⦌)).app (op ⦋0⦌) EC = ((Y _⦋1⦌).σ 0).app (op ⦋0⦌) eC)
    (hD0 : ((Y.δ 0).app (op ⦋1⦌)).app (op ⦋0⦌) ED = ((Y _⦋1⦌).σ 0).app (op ⦋0⦌) eD)
    (hu : ((Y.δ 0).app (op ⦋1⦌)).app (op ⦋0⦌) EC = ((Y.δ 2).app (op ⦋1⦌)).app (op ⦋0⦌) EA)
    (hTu : ((Y.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌) (((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((Y.δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) sT)) =
        edgeSource (Y _⦋1⦌) (((Y.δ 0).app (op ⦋1⦌)).app (op ⦋0⦌) EC))
    (hc : ((Y.δ 2).app (op ⦋1⦌)).app (op ⦋0⦌) ED = ((Y.δ 0).app (op ⦋1⦌)).app (op ⦋0⦌) EB)
    (hTc : ((Y.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) sT =
      edgeSource (Y _⦋1⦌) (((Y.δ 2).app (op ⦋1⦌)).app (op ⦋0⦌) ED))
    (h₁2 : ((Y _⦋1⦌).δ 2).app (op ⦋0⦌) t₁ = ((Y.δ 1).app (op ⦋1⦌)).app (op ⦋0⦌) EA)
    (h₁0 : ((Y _⦋1⦌).δ 0).app (op ⦋0⦌) t₁ = ((Y.δ 1).app (op ⦋1⦌)).app (op ⦋0⦌) EB)
    (h₁1 : ((Y _⦋1⦌).δ 1).app (op ⦋0⦌) t₁ = ((Y _⦋1⦌).σ 0).app (op ⦋0⦌) e₁)
    (hT0 : ((Y.δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) sT = e₁)
    (h₂2 : ((Y _⦋1⦌).δ 2).app (op ⦋0⦌) t₂ = ((Y.δ 1).app (op ⦋1⦌)).app (op ⦋0⦌) EC)
    (h₂0 : ((Y _⦋1⦌).δ 0).app (op ⦋0⦌) t₂ = ((Y.δ 1).app (op ⦋1⦌)).app (op ⦋0⦌) ED)
    (h₂1 : ((Y _⦋1⦌).δ 1).app (op ⦋0⦌) t₂ = ((Y _⦋1⦌).σ 0).app (op ⦋0⦌) e₂)
    (hT2 : ((Y.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) sT = e₂) :
    AdjunctionArrows Y sA tA sB tB sC tC sD tD sT sT eA eB eC eD e₁ e₂ := by
  refine ⟨HoArrow.ofEdge EA, HoArrow.ofEdge EB, HoArrow.ofEdge EC, HoArrow.ofEdge ED,
    HoArrow.id sT, HoArrow.id sT, hAs, hAt, hBs, hBt, hCs, hCt, hDs, hDt, rfl, rfl,
    HoArrow.isComposite_id _, HoArrow.isComposite_id _, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨HoArrow.id e₁, ?_, ?_⟩, ⟨HoArrow.id e₂, ?_, ?_⟩⟩
  · rw [HoArrow.map_ofEdge, hA0, HoArrow.id_eq_ofEdge]
  · rw [HoArrow.map_ofEdge, hB2, HoArrow.id_eq_ofEdge]
  · rw [HoArrow.map_ofEdge, hC2, HoArrow.id_eq_ofEdge]
  · rw [HoArrow.map_ofEdge, hD0, HoArrow.id_eq_ofEdge]
  · rw [HoArrow.map_id_arrow, HoArrow.map_id_arrow, HoArrow.map_id_arrow, HoArrow.map_ofEdge,
      HoArrow.map_ofEdge, ← hu, hTu]
    exact HoArrow.isComposite_id_ofEdge _
  · rw [HoArrow.map_id_arrow, HoArrow.map_ofEdge, HoArrow.map_ofEdge, ← hc, hTc]
    exact HoArrow.isComposite_id_ofEdge _
  · have h := HoArrow.isComposite_of_triangle (X := Y _⦋1⦌) t₁
    rw [h₁2, h₁0, h₁1, ← HoArrow.id_eq_ofEdge] at h
    rw [HoArrow.map_ofEdge, HoArrow.map_ofEdge]
    exact h
  · rw [HoArrow.map_id_arrow, hT0]
    exact HoArrow.isComposite_id e₁
  · have h := HoArrow.isComposite_of_triangle (X := Y _⦋1⦌) t₂
    rw [h₂2, h₂0, h₂1, ← HoArrow.id_eq_ofEdge] at h
    rw [HoArrow.map_ofEdge, HoArrow.map_ofEdge]
    exact h
  · rw [HoArrow.map_id_arrow, hT2]
    exact HoArrow.isComposite_id e₂

end EdgeArrows

section ZeroCell

/-- Two chains of chains of maps with the same entries are equal. -/
theorem MonoidChain.ext_val {k l : ℕ} {c c' : MonoidChain (ZeroLineChain l) k}
    (h : ∀ P Q a b, (c.1 P Q).val a b = (c'.1 P Q).val a b) : c = c' :=
  Subtype.ext (funext fun P => funext fun Q => ZeroLineChain.ext (funext fun a => funext fun b =>
    h P Q a b))

/-- The point of the row `k` of the double nerve given by the `k`-tuple of zero spaces. -/
def zeroLineNerve.zeroPoint (k : ℕ) : ((zeroLineNerve _⦋k⦌) _⦋0⦌) _⦋0⦌ :=
  (⟨fun P Q => ⟨fun _ _ => decide (Q ≤ P), fun _ _ => rfl, fun _ _ _ _ _ => Bool.and_self _⟩,
    fun _ _ h => ZeroLineChain.ext (funext fun _ => funext fun _ => decide_eq_true h),
    fun P Q R h h' => ZeroLineChain.ext (funext fun _ => funext fun _ => by
      change (decide (Q ≤ P) && decide (R ≤ Q)) = decide (R ≤ P)
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun hh => hh.2.trans hh.1, fun hh => ⟨h'.trans hh, hh.trans h⟩⟩)⟩ :
    MonoidChain (ZeroLineChain 0) k)

/-- The chain of zero maps through given tuples of spaces: between two tensor products of the
entries of different tuples it has the zero map, and within one tuple it has the identities. -/
def zeroLineNerve.zeroMaps {k l : ℕ} (p : Fin (l + 1) → MonoidChain (ZeroLineChain 0) k) :
    MonoidChain (ZeroLineChain l) k :=
  ⟨fun P Q =>
    { val := fun a b => if a = b then ((p a).1 P Q).val 0 0 else decide (Q ≤ P)
      symm := fun a b => by
        by_cases h : a = b
        · subst h
          rfl
        · rw [if_neg h, if_neg (Ne.symm h)]
      and_val := fun a b c hab hbc => by
        by_cases hQ : Q ≤ P
        · have h1 : ∀ x, ((p x).1 P Q).val 0 0 = true := fun x => by
            rw [(p x).2.1 P Q hQ]
            rfl
          simp only [h1, decide_eq_true hQ, ite_self, Bool.and_self]
        · by_cases hab' : a = b
          · subst hab'
            by_cases hac : a = c
            · subst hac
              simp only [if_true, Bool.and_self]
            · simp only [if_true, if_neg hac, decide_eq_false hQ, Bool.and_false]
          · have hac : a ≠ c := fun h => hab' (le_antisymm hab (h ▸ hbc))
            simp only [if_neg hab', if_neg hac, decide_eq_false hQ, Bool.false_and] },
    fun P Q h => ZeroLineChain.ext (funext fun a => funext fun b => by
      change (if a = b then ((p a).1 P Q).val 0 0 else decide (Q ≤ P)) = true
      rw [(p a).2.1 P Q h, decide_eq_true h]
      exact ite_self _),
    fun P Q R h h' => ZeroLineChain.ext (funext fun a => funext fun b => by
      change ((if a = b then ((p a).1 P Q).val 0 0 else decide (Q ≤ P)) &&
        (if a = b then ((p a).1 Q R).val 0 0 else decide (R ≤ Q))) =
          if a = b then ((p a).1 P R).val 0 0 else decide (R ≤ P)
      by_cases hab : a = b
      · rw [if_pos hab, if_pos hab, if_pos hab, ← (p a).2.2 P Q R h h']
        rfl
      · rw [if_neg hab, if_neg hab, if_neg hab, Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨fun hh => hh.2.trans hh.1, fun hh => ⟨h'.trans hh, hh.trans h⟩⟩)⟩

/-- The chain of four zero spaces presents an adjunction of the zero space with itself: its
unit, from the line to the zero space, and its counit, from the zero space to the line, are
zero maps, and the triangle identities hold because the identity of the zero space is zero. -/
theorem zeroLineNerve.adjunctionArrows_zeroPoint :
    AdjunctionArrows zeroLineNerve
      (triangleOf zeroLineNerve (zeroLineNerve.zeroPoint 4) 3 3 4)
      (triangleOf zeroLineNerve (zeroLineNerve.zeroPoint 4) 1 3 4)
      (triangleOf zeroLineNerve (zeroLineNerve.zeroPoint 4) 1 2 4)
      (triangleOf zeroLineNerve (zeroLineNerve.zeroPoint 4) 1 2 2)
      (triangleOf zeroLineNerve (zeroLineNerve.zeroPoint 4) 0 1 1)
      (triangleOf zeroLineNerve (zeroLineNerve.zeroPoint 4) 0 1 3)
      (triangleOf zeroLineNerve (zeroLineNerve.zeroPoint 4) 0 2 3)
      (triangleOf zeroLineNerve (zeroLineNerve.zeroPoint 4) 2 2 3)
      (triangleOf zeroLineNerve (zeroLineNerve.zeroPoint 4) 0 1 2)
      (triangleOf zeroLineNerve (zeroLineNerve.zeroPoint 4) 2 3 4)
      (edgeOf zeroLineNerve (zeroLineNerve.zeroPoint 4) 3 4)
      (edgeOf zeroLineNerve (zeroLineNerve.zeroPoint 4) 1 2)
      (edgeOf zeroLineNerve (zeroLineNerve.zeroPoint 4) 0 1)
      (edgeOf zeroLineNerve (zeroLineNerve.zeroPoint 4) 2 3)
      (edgeOf zeroLineNerve (zeroLineNerve.zeroPoint 4) 1 2)
      (edgeOf zeroLineNerve (zeroLineNerve.zeroPoint 4) 0 1) := by
  have hT : triangleOf zeroLineNerve (zeroLineNerve.zeroPoint 4) 2 3 4 =
      triangleOf zeroLineNerve (zeroLineNerve.zeroPoint 4) 0 1 2 := MonoidChain.ext_val (by decide)
  rw [hT]
  refine adjunctionArrows_of_edges zeroLineNerve _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (zeroLineNerve.zeroMaps ![triangleOf zeroLineNerve (zeroLineNerve.zeroPoint 4) 3 3 4,
      triangleOf zeroLineNerve (zeroLineNerve.zeroPoint 4) 1 3 4])
    (zeroLineNerve.zeroMaps ![triangleOf zeroLineNerve (zeroLineNerve.zeroPoint 4) 1 2 4,
      triangleOf zeroLineNerve (zeroLineNerve.zeroPoint 4) 1 2 2])
    (zeroLineNerve.zeroMaps ![triangleOf zeroLineNerve (zeroLineNerve.zeroPoint 4) 0 1 1,
      triangleOf zeroLineNerve (zeroLineNerve.zeroPoint 4) 0 1 3])
    (zeroLineNerve.zeroMaps ![triangleOf zeroLineNerve (zeroLineNerve.zeroPoint 4) 0 2 3,
      triangleOf zeroLineNerve (zeroLineNerve.zeroPoint 4) 2 2 3])
    (zeroLineNerve.zeroMaps ![zeroLineNerve.zeroPoint 1, zeroLineNerve.zeroPoint 1,
      zeroLineNerve.zeroPoint 1])
    (zeroLineNerve.zeroMaps ![zeroLineNerve.zeroPoint 1, zeroLineNerve.zeroPoint 1,
      zeroLineNerve.zeroPoint 1])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  exact MonoidChain.ext_val (by decide)

end ZeroCell

section Units

universe u

/-- Every arrow of the homotopy category of a simplicial space `X` is represented by an arrow
`a` of `X` whose source and target are joined by paths to those of the given arrow: a map to a
simplicial space with discrete levels sends the source and the target of `a` to the images of
the source and the target of the given arrow. -/
theorem HoArrow.exists_arrow_map_discrete {X : SimplicialObject SSet.{u}} (v : HoArrow X) :
    ∃ a : (X _⦋1⦌) _⦋0⦌, ∀ (S : SSet.{u}) (φ : X ⟶ S ⋙ discrete),
      (φ.app (op ⦋0⦌)).app (op ⦋0⦌) (edgeSource X a) = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) v.src ∧
        (φ.app (op ⦋0⦌)).app (op ⦋0⦌) (edgeTarget X a) =
          (φ.app (op ⦋0⦌)).app (op ⦋0⦌) v.tgt := by
  obtain ⟨x, y, c⟩ := v
  obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨a, ⟨e₁⟩, ⟨e₂⟩⟩ := mapSpace.exists_edges _ f
  refine ⟨a, fun S φ => ⟨?_, ?_⟩⟩
  · exact (e₁.map (φ.app (op ⦋0⦌))).src_eq.symm.trans (e₁.map (φ.app (op ⦋0⦌))).tgt_eq
  · exact (e₂.map (φ.app (op ⦋0⦌))).src_eq.symm.trans (e₂.map (φ.app (op ⦋0⦌))).tgt_eq

/-- The unit of an adjunction over the category of the line and the zero space: if a 4-simplex
`ω` of a bisimplicial space `Y` carries the arrow `A` of an adjunction and `Ψ` maps `Y` to the
double nerve of the line and the zero space, then `Y` has a 2-morphism that `Ψ` sends to a map
from the line to the composite of the edges of `ω` from `1` to `2` and from `2` to `3`. -/
theorem zeroLineNerve.exists_unit_of_adjunctionArrow
    {Y : SimplicialObject (SimplicialObject SSet.{0})} (Ψ : Y ⟶ zeroLineNerve)
    (ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌) (A : HoArrow (Y _⦋2⦌)) (hAs : A.src = triangleOf Y ω 3 3 4)
    (hAt : A.tgt = triangleOf Y ω 1 3 4) :
    ∃ a : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌,
      ((show MonoidChain (ZeroLineChain 1) 1 from
        ((Ψ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) a).1 0 1).val 0 0 = true ∧
      ((show MonoidChain (ZeroLineChain 1) 1 from
        ((Ψ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) a).1 0 1).val 1 1 =
          zeroLineNerve.isLine (((Ψ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) 1 3 := by
  obtain ⟨a, ha⟩ := HoArrow.exists_arrow_map_discrete (A.map (Y.δ 2))
  obtain ⟨h1, h2⟩ := ha (zeroLineRow 1) (Ψ.app (op ⦋1⦌))
  have hnat : ∀ t : ((Y _⦋2⦌) _⦋0⦌) _⦋0⦌,
      ((Ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (((Y.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) t) =
        ((zeroLineNerve.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌)
          (((Ψ.app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) t) := fun t =>
    congrArg (fun f => (f.app (op ⦋0⦌)).app (op ⦋0⦌) t) (Ψ.naturality (SimplexCategory.δ 2).op)
  have k1 : ((Ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (edgeSource (Y _⦋1⦌) a) =
      ((zeroLineNerve.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌)
        (triangleOf zeroLineNerve (((Ψ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) 3 3 4) :=
    h1.trans ((congrArg (fun t => ((Ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((Y.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) t)) hAs).trans ((hnat _).trans
        (congrArg (fun t => ((zeroLineNerve.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) t)
          (triangleOf_map Ψ ω 3 3 4).symm)))
  have k2 : ((Ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (edgeTarget (Y _⦋1⦌) a) =
      ((zeroLineNerve.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌)
        (triangleOf zeroLineNerve (((Ψ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) 1 3 4) :=
    h2.trans ((congrArg (fun t => ((Ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((Y.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) t)) hAt).trans ((hnat _).trans
        (congrArg (fun t => ((zeroLineNerve.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) t)
          (triangleOf_map Ψ ω 1 3 4).symm)))
  refine ⟨a, ?_, ?_⟩
  · exact (congrArg (fun p => zeroLineNerve.isLine p 0 1)
      ((edgeSource_map (Ψ.app (op ⦋1⦌)) a).trans k1)).trans
        ((zeroLineNerve.isLine_δ_two _).trans
          ((zeroLineNerve.isLine_triangleOf_zero_one _ 4 le_rfl).trans
            (zeroLineNerve.isLine_of_le _ le_rfl)))
  · exact (congrArg (fun p => zeroLineNerve.isLine p 0 1)
      ((edgeTarget_map (Ψ.app (op ⦋1⦌)) a).trans k2)).trans
        ((zeroLineNerve.isLine_δ_two _).trans
          (zeroLineNerve.isLine_triangleOf_zero_one _ 4 (by decide)))

end Units

section UnitSection

universe u

/-- The chain of units of a monoid: the tuple of unit objects. -/
def MonoidChain.unit (M : Type u) [Monoid M] (k : ℕ) : MonoidChain M k :=
  ⟨fun _ _ => 1, fun _ _ _ => rfl, fun _ _ _ _ _ => mul_one 1⟩

/-- Maps of pointed sets send the tuple of units to the tuple of units. -/
theorem MonoidChain.push_unit (M : Type u) [CommMonoid M] {m k : ℕ}
    (φ : Fin (m + 1) → Fin (k + 1)) :
    MonoidChain.push φ (MonoidChain.unit M m) = MonoidChain.unit M k :=
  Subtype.ext (funext fun a => funext fun b => by
    rw [MonoidChain.push_apply]
    refine Finset.prod_eq_one fun j _ => ?_
    change (if _ then (1 : M) else 1) = 1
    exact ite_self _)

/-- The unit of the category of the line and the zero space regarded one dimension up, as a
natural transformation from the constant functor on a point: it sends the point to the tuples
of lines and their identity maps. -/
def zeroLineGamma.unitMap :
    (Functor.const SegalGamma).obj (NUpleSimplicialSpace.const 2 (discrete.obj PUnit)) ⟶
      zeroLineGamma ⋙ NUpleSimplicialSpace.extensionFunctor 1 where
  app m :=
    { app := fun k => discrete.map (↾fun _ => MonoidChain.unit (ZeroLineChain (k.unop 0).len) m)
      naturality := by
        intro k k' f
        rfl }
  naturality := by
    intro m m' φ
    apply NatTrans.ext
    funext k
    ext l x
    exact (MonoidChain.push_unit _ _).symm

end UnitSection

end HigherCat
