import Canon.HigherCat.InftyCategory
import Canon.Lemmas.HigherCat.DiscreteDouble
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.OrderSpaceAntisymm
import Canon.Lemmas.HigherCat.UnboundedEnd
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# The double nerve of a preordered monoid is an `(∞, 2)`-category

A monoid `M` with a preorder for which the product is monotone in both arguments is a
2-category with one object. Its double nerve `HigherCat.monoidNerve M`, regarded as a 2-uple
simplicial space, is a 2-fold Segal space: chains of chains are determined by their steps, and
steps can be multiplied. It is complete when the preorder is antisymmetric, so that the only
invertible 2-morphisms are identities, and `1` is the only invertible element of `M`, so that
the only invertible 1-morphism is the identity.

The monoid of unbounded monotone self-maps of the natural numbers is such a monoid. Its double
nerve is therefore an `(∞, 2)`-category in which every 1-morphism has a left adjoint while the
successor map has no right adjoint.

## Main definitions

* `HigherCat.monoidNerveSet M`: the double nerve as a bisimplicial set.
* `HigherCat.monoidColumn M l`: its first direction at the level `l` of the second.

## Main results

* `HigherCat.ofBisimplicialMonoidNerveIso`: the double nerve has discrete levels.
* `HigherCat.monoidColumn.isStrictSegal`: the first direction is strict Segal.
* `HigherCat.isInftyNCategory_ofBisimplicial_monoidNerve`: the double nerve of a partially
  ordered monoid with monotone product and no invertible element besides `1` is an
  `(∞, 2)`-category.
* `HigherCat.isInftyNCategory_ofBisimplicial_monoidNerve_unboundedEnd`: the case of the
  unbounded monotone self-maps of the natural numbers.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

section Chains

variable {M : Type u} [Monoid M]

/-- Two chains in a monoid, commutative or not, with the same steps are equal. -/
theorem MonoidChain.ext_of_steps {n : ℕ} {m m' : MonoidChain M n}
    (h : ∀ j : Fin n, m.1 j.castSucc j.succ = m'.1 j.castSucc j.succ) : m = m' := by
  apply Subtype.ext
  funext i j
  induction j using Fin.induction with
  | zero => rw [m.2.1 i 0 (Fin.zero_le i), m'.2.1 i 0 (Fin.zero_le i)]
  | succ j ih =>
    by_cases hij : i ≤ j.castSucc
    · rw [← m.2.2 i j.castSucc j.succ hij (Fin.castSucc_le_succ j),
        ← m'.2.2 i j.castSucc j.succ hij (Fin.castSucc_le_succ j), ih, h j]
    · have hji : j.succ ≤ i := Fin.castSucc_lt_iff_succ_le.1 (not_le.1 hij)
      rw [m.2.1 i j.succ hji, m'.2.1 i j.succ hji]

/-- The steps of the chain of the list of values of a family in a monoid, commutative or not,
are the values of the family. -/
theorem MonoidChain.ofList_ofFn_apply_succ {n : ℕ} (s : Fin n → M) (j : Fin n) :
    (MonoidChain.ofList (List.ofFn s) n).1 j.castSucc j.succ = s j := by
  rw [MonoidChain.ofList_apply]
  have h1 : ((j.succ : Fin (n + 1)) : ℕ) - (j.castSucc : Fin (n + 1)) = 1 := by simp
  rw [h1, Fin.val_castSucc]
  have hlen : (j : ℕ) < (List.ofFn s).length := by simp
  rw [List.take_one_drop_eq_of_lt_length hlen, List.prod_singleton]
  simp

/-- There is only one chain of length `0`. -/
theorem MonoidChain.eq_of_eq_zero {n : ℕ} (hn : n = 0) (m m' : MonoidChain M n) : m = m' := by
  subst hn
  apply Subtype.ext
  funext i j
  have hji : j ≤ i := Fin.le_def.2 (by omega)
  rw [m.2.1 i j hji, m'.2.1 i j hji]

/-- In a preordered monoid whose product is monotone in both arguments, the chain of a family
of elements lies below the chain of a larger family. -/
theorem MonoidChain.ofList_ofFn_le [Preorder M] [MulLeftMono M] [MulRightMono M] {n : ℕ}
    {s s' : Fin n → M} (h : ∀ j, s j ≤ s' j) :
    MonoidChain.ofList (List.ofFn s) n ≤ MonoidChain.ofList (List.ofFn s') n := by
  intro i j
  refine List.Forall₂.prod_le_prod' (List.forall₂_take _ (List.forall₂_drop _ ?_))
  exact List.forall₂_iff_get.2 ⟨by simp, fun a h₁ h₂ => by simpa using h _⟩

end Chains

section Column

variable (M : Type u) [Monoid M] [Preorder M]

/-- The first direction of the double nerve of a preordered monoid at the level `l` of the
second direction: the simplicial set whose `a`-simplices are the chains `m⁰ ≤ … ≤ m^l` of
chains of `a` composable elements of the monoid. -/
def monoidColumn (l : ℕ) : SSet.{u} where
  obj a := Fin (l + 1) →o MonoidChain M a.unop.len
  map θ := ↾fun c => (MonoidChain.reindex θ.unop.toOrderHom).comp c
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The first direction of the double nerve of a preordered monoid whose product is monotone
in both arguments is strict Segal: a chain of chains is determined by its steps, and the
products of chains of steps are again chains. -/
instance monoidColumn.isStrictSegal [MulLeftMono M] [MulRightMono M] (l : ℕ) :
    (monoidColumn M l).IsStrictSegal where
  segal n := by
    constructor
    · intro c c' h
      apply OrderHom.ext
      funext t
      refine MonoidChain.ext_of_steps fun j => ?_
      have hj := congrArg
        (fun p => ((show Fin (l + 1) →o MonoidChain M 1 from p.arrow j) t).1 0 1) h
      exact hj
    · intro p
      let c : Fin (l + 1) →o MonoidChain M n :=
        ⟨fun t => MonoidChain.ofList
            (List.ofFn fun j => ((show Fin (l + 1) →o MonoidChain M 1 from p.arrow j) t).1 0 1) n,
          fun t t' htt' => MonoidChain.ofList_ofFn_le fun j =>
            (show Fin (l + 1) →o MonoidChain M 1 from p.arrow j).monotone htt' 0 1⟩
      refine ⟨c, ?_⟩
      apply SSet.Path.ext
      · funext i
        apply OrderHom.ext
        funext t
        exact MonoidChain.eq_of_eq_zero rfl _ _
      · funext j
        apply OrderHom.ext
        funext t
        apply MonoidChain.ext_one
        exact MonoidChain.ofList_ofFn_apply_succ _ j

variable {M}

/-- An invertible arrow of the first direction of the double nerve is degenerate when `1` is
the only invertible element of the monoid: each of its entries has a right inverse and a left
inverse. -/
theorem monoidColumn.exists_σ_eq_of_isInvertible (hunit : ∀ a : M, IsUnit a → a = 1) (l : ℕ)
    (e : (monoidColumn M l) _⦋1⦌) (h : IsInvertible (monoidColumn M l ⋙ discrete) e) :
    ∃ v, (monoidColumn M l).σ (0 : Fin 1) v = e := by
  obtain ⟨⟨g, ⟨c⟩⟩, ⟨g', ⟨c'⟩⟩⟩ :=
    (isInvertible_comp_discrete_iff_exists_compStruct _ e).1 h
  have key : ∀ t, ((show Fin (l + 1) →o MonoidChain M 1 from e) t).1 0 1 = 1 := by
    intro t
    have h1 : ((show Fin (l + 1) →o MonoidChain M 2 from c.simplex) t).1 0 1 =
        ((show Fin (l + 1) →o MonoidChain M 1 from e) t).1 0 1 :=
      congrArg (fun x : (monoidColumn M l) _⦋1⦌ =>
        ((show Fin (l + 1) →o MonoidChain M 1 from x) t).1 0 1) c.d₂
    have h2 : ((show Fin (l + 1) →o MonoidChain M 2 from c.simplex) t).1 0 2 = 1 :=
      (congrArg (fun x : (monoidColumn M l) _⦋1⦌ =>
        ((show Fin (l + 1) →o MonoidChain M 1 from x) t).1 0 1) c.d₁).trans
        (((show Fin (l + 1) →o MonoidChain M 0 from
          (monoidColumn M l).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e) t).2.1 0 0 le_rfl)
    have h3 := ((show Fin (l + 1) →o MonoidChain M 2 from c.simplex) t).2.2 0 1 2
      (by decide) (by decide)
    have h1' : ((show Fin (l + 1) →o MonoidChain M 2 from c'.simplex) t).1 1 2 =
        ((show Fin (l + 1) →o MonoidChain M 1 from e) t).1 0 1 :=
      congrArg (fun x : (monoidColumn M l) _⦋1⦌ =>
        ((show Fin (l + 1) →o MonoidChain M 1 from x) t).1 0 1) c'.d₀
    have h2' : ((show Fin (l + 1) →o MonoidChain M 2 from c'.simplex) t).1 0 2 = 1 :=
      (congrArg (fun x : (monoidColumn M l) _⦋1⦌ =>
        ((show Fin (l + 1) →o MonoidChain M 1 from x) t).1 0 1) c'.d₁).trans
        (((show Fin (l + 1) →o MonoidChain M 0 from
          (monoidColumn M l).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e) t).2.1 0 0 le_rfl)
    have h3' := ((show Fin (l + 1) →o MonoidChain M 2 from c'.simplex) t).2.2 0 1 2
      (by decide) (by decide)
    rw [h1, h2] at h3
    rw [h1', h2'] at h3'
    exact hunit _ (isUnit_iff_exists.2 ⟨_, h3, by
      rw [← left_inv_eq_right_inv h3' h3]
      exact h3'⟩)
  refine ⟨(monoidColumn M l).δ (1 : Fin 2) e, ?_⟩
  apply OrderHom.ext
  funext t
  refine MonoidChain.ext_one (m := (show Fin (l + 1) →o MonoidChain M 1 from
    (monoidColumn M l).σ (0 : Fin 1) ((monoidColumn M l).δ (1 : Fin 2) e)) t)
    (m' := (show Fin (l + 1) →o MonoidChain M 1 from e) t) ?_
  exact (((show Fin (l + 1) →o MonoidChain M 0 from
    (monoidColumn M l).δ (1 : Fin 2) e) t).2.1 0 0 le_rfl).trans (key t).symm

/-- The first direction of the double nerve of a preordered monoid whose product is monotone
in both arguments and whose only invertible element is `1` is a complete Segal space. -/
theorem isCompleteSegalSpace_monoidColumn [MulLeftMono M] [MulRightMono M]
    (hunit : ∀ a : M, IsUnit a → a = 1) (l : ℕ) :
    IsCompleteSegalSpace (monoidColumn M l ⋙ discrete) :=
  (isCompleteSegalSpace_comp_discrete_iff_forall_isInvertible (monoidColumn M l)).2
    ⟨inferInstance, fun e => ⟨monoidColumn.exists_σ_eq_of_isInvertible hunit l e, by
      rintro ⟨v, rfl⟩
      exact isInvertible_degenerate (X := monoidColumn M l ⋙ discrete) v⟩⟩

end Column

section Double

variable (M : Type u) [Monoid M] [Preorder M]

/-- The double nerve of a preordered monoid as a bisimplicial set: its value at `(k, l)` is the
set of chains `m⁰ ≤ … ≤ m^l` of chains of `k` composable elements of the monoid. -/
def monoidNerveSet : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type u where
  obj k := Fin ((k.unop 1).len + 1) →o MonoidChain M (k.unop 0).len
  map f := ↾fun c =>
    ((MonoidChain.reindex (f.unop 0).toOrderHom).comp c).comp (f.unop 1).toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The double nerve of a preordered monoid, regarded as a 2-uple simplicial space, is the
bisimplicial set of chains of chains with discrete levels. -/
def ofBisimplicialMonoidNerveIso :
    NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve M) ≅
      monoidNerveSet M ⋙ discrete :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro k k' f
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    rfl)

/-- A level of the double nerve whose first index is `0` has at most one element. -/
theorem monoidNerveSet_subsingleton (k : Fin 2 → SimplexCategory) (h : (k 0).len = 0) :
    Subsingleton ((monoidNerveSet M).obj (op k)) :=
  ⟨fun (_ _ : Fin ((k 1).len + 1) →o MonoidChain M (k 0).len) =>
    OrderHom.ext _ _ (funext fun _ => MonoidChain.eq_of_eq_zero h _ _)⟩

variable [MulLeftMono M] [MulRightMono M]

/-- The bisimplicial set of chains of chains of a preordered monoid, with discrete levels, is a
complete 2-fold Segal space when the product is monotone in both arguments, the preorder is
antisymmetric and `1` is the only invertible element. -/
theorem isCompleteNFoldSegal_monoidNerveSet_comp_discrete
    (hanti : ∀ a b : M, a ≤ b → b ≤ a → a = b) (hunit : ∀ a : M, IsUnit a → a = 1) :
    IsCompleteNFoldSegal (monoidNerveSet M ⋙ discrete) := by
  refine ⟨(isNFoldSegal_comp_discrete_iff _).2 ⟨fun i k => ?_, fun i k l => ?_⟩,
    fun _ => discrete_kanComplex _, fun i => (satisfiesCSS_comp_discrete_iff _ i).2 fun k => ?_⟩
  · fin_cases i
    · exact monoidColumn.isStrictSegal M (k 1).len
    · exact orderNerve.isStrictSegal (MonoidChain M (k 0).len)
  · fin_cases i
    · have hs := monoidNerveSet_subsingleton M
        ((freezeFunctor (0 : Fin 2) k).obj (zeroIndex 2)) rfl
      have ht := monoidNerveSet_subsingleton M ((freezeFunctor (0 : Fin 2) k).obj l) rfl
      exact ⟨fun a b _ => hs.elim a b, fun b =>
        ⟨OrderHom.const _ (MonoidChain.ofList [] _), ht.elim _ b⟩⟩
    · exact (Function.bijective_id :
        Function.Bijective (id : (Fin 1 →o MonoidChain M (k 0).len) → _))
  · fin_cases i
    · exact isCompleteSegalSpace_monoidColumn hunit _
    · exact (isCompleteSegalSpace_orderSpace_iff
        (MonoidChain M (zeroAfter (1 : Fin 2) k 0).len)).2 fun _ _ hcc' hc'c =>
        Subtype.ext (funext fun i => funext fun j => hanti _ _ (hcc' i j) (hc'c i j))

/-- The double nerve of a preordered monoid is an `(∞, 2)`-category when the product is
monotone in both arguments, the preorder is antisymmetric and `1` is the only invertible
element: a 2-category with one object in which the only invertible 1-morphism is the identity
and the only invertible 2-morphisms are identities. -/
theorem isInftyNCategory_ofBisimplicial_monoidNerve
    (hanti : ∀ a b : M, a ≤ b → b ≤ a → a = b) (hunit : ∀ a : M, IsUnit a → a = 1) :
    IsInftyNCategory (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve M)) :=
  IsCompleteNFoldSegal.of_iso (ofBisimplicialMonoidNerveIso M).symm
    (isCompleteNFoldSegal_monoidNerveSet_comp_discrete M hanti hunit)

end Double

namespace UnboundedEnd

/-- Two unbounded monotone maps with the same values are equal. -/
theorem eq_of_forall_apply_eq {f g : UnboundedEnd}
    (h : ∀ a, f.toOrderHom a = g.toOrderHom a) : f = g := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  obtain rfl : f = g := OrderHom.ext _ _ (funext h)
  rfl

/-- The pointwise preorder of the unbounded monotone maps is antisymmetric. -/
theorem eq_of_le_of_le {f g : UnboundedEnd} (hfg : f ≤ g) (hgf : g ≤ f) : f = g :=
  eq_of_forall_apply_eq fun a => le_antisymm (hfg a) (hgf a)

/-- The only invertible unbounded monotone self-map of the natural numbers is the identity: a
monotone bijection of the natural numbers and its inverse both send every number to a number
at least as large. -/
theorem eq_one_of_isUnit {f : UnboundedEnd} (h : IsUnit f) : f = 1 := by
  obtain ⟨g, hfg, hgf⟩ := isUnit_iff_exists.1 h
  have h1 : ∀ a, g.toOrderHom (f.toOrderHom a) = a := fun a =>
    congrArg (fun x : UnboundedEnd => x.toOrderHom a) hfg
  have h2 : ∀ a, f.toOrderHom (g.toOrderHom a) = a := fun a =>
    congrArg (fun x : UnboundedEnd => x.toOrderHom a) hgf
  have hf : StrictMono f.toOrderHom :=
    f.toOrderHom.monotone.strictMono_of_injective (Function.LeftInverse.injective h1)
  have hg : StrictMono g.toOrderHom :=
    g.toOrderHom.monotone.strictMono_of_injective (Function.LeftInverse.injective h2)
  refine eq_of_forall_apply_eq fun a => le_antisymm ?_ hf.le_apply
  exact hg.le_apply.trans (h1 a).le

end UnboundedEnd

/-- The double nerve of the monoid of unbounded monotone self-maps of the natural numbers is an
`(∞, 2)`-category: the pointwise order is antisymmetric and the only invertible such map is the
identity. In it every 1-morphism has a left adjoint, and the successor map has no right
adjoint. -/
theorem isInftyNCategory_ofBisimplicial_monoidNerve_unboundedEnd :
    IsInftyNCategory
      (NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve UnboundedEnd)) :=
  isInftyNCategory_ofBisimplicial_monoidNerve UnboundedEnd
    (fun _ _ => UnboundedEnd.eq_of_le_of_le) fun _ => UnboundedEnd.eq_one_of_isUnit

end HigherCat
