import Canon.LanglandsStatement.SatakeFunctor.ChainSections
import Canon.Lemmas.LanglandsStatement.ChainPointFixtures
import Canon.Lemmas.LanglandsStatement.RepresentationPointsFixtures
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Two steps for the trivial group

Chains of two steps of trivial bundles, for tests of chains with roots: at two labels of one cluster
over the base, and at two different points.

## Main definitions

* `LanglandsStatement.RootedPointFixtures.baseChain`, with the runs `pairRun`.
* `LanglandsStatement.RootedPointFixtures.twoPointsChain`, with the runs `exteriorRun`.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands TensorProduct

namespace LanglandsStatement.RootedPointFixtures

open FactorisationOperation in
/-- The first, the second, and both of two steps. -/
def pairRun (s : Set (Fin 2)) (hs : s.Nonempty) :
    RootSet.{w} ChainPoint.Sanity.pairConv where
  carrier := s
  subset_heckeInputs a _ := by
    refine ⟨?_, rfl⟩
    match a with
    | (0 : Fin 2) => rfl
    | (1 : Fin 2) => rfl
  nonempty := hs
  mem_of_between {a b c} _ _ h₁ h₂ := by
    have key : ∀ {x y : Fin 2}, Relation.TransGen (Precedes ChainPoint.Sanity.pairConv.{w}) x y →
        x.val < y.val := by
      intro x y h
      induction h with
      | single h => obtain ⟨_, h⟩ := h; exact h
      | tail _ h ih => obtain ⟨_, h⟩ := h; exact ih.trans h
    have := key h₁
    have := key h₂
    have : (b : Fin 2).val < 2 := b.isLt
    omega

open FactorisationOperation in
/-- Two steps split into the first and the second. -/
theorem isSplit_pairRun :
    RootSet.IsSplit (pairRun.{w} {0} ⟨0, rfl⟩) (pairRun {1} ⟨1, rfl⟩)
      (pairRun Set.univ ⟨0, trivial⟩) where
  union_eq := Set.eq_univ_of_forall fun (a : Fin 2) => by
    change a ∈ ({0} : Set (Fin 2)) ∪ {1}
    match a with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr rfl
  disjoint := Set.disjoint_singleton.2 (show (0 : Fin 2) ≠ 1 by decide)
  not_precedes {a b} ha hb h := by
    obtain ⟨_, h⟩ := h
    obtain rfl : a = (0 : Fin 2) := ha
    obtain rfl : b = (1 : Fin 2) := hb
    exact Nat.not_lt_zero _ h

open FactorisationOperation InfinityCat in
/-- Two steps at two labels in separate clusters. -/
def exteriorPair : FactorisationOperation.{w} where
  src := ⟨FinPtd.of 2, fun _ => .whole 0 true⟩
  tgt := ⟨FinPtd.of 1, fun _ => { size := 1, cluster := ⊥, isHecke := true }⟩
  root := (0 : Fin 1)
  hom :=
    { index := fun _ => some (0 : Fin 1)
      label := fun a _ _ _ => a
      reflects := fun _ _ _ _ _ _ => trivial
      isHecke_eq_false := fun _ _ _ h => nomatch h
      exists_eq_label := fun b _ j =>
        ⟨j, congrArg some (Subsingleton.elim (0 : Fin 1) b), (0 : Fin 1), rfl, rfl⟩
      before := fun _ _ _ _ => False
      before_congr := fun _ _ _ _ => rfl
      meets_of_before := fun _ _ _ _ h => h.elim
      acyclic := fun _ h =>
        (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
      before_trans := fun _ _ _ _ _ h => h.elim
      before_total := fun b j a a' => by
        rintro ⟨-, h, i, hi⟩ ⟨-, h', i', hi'⟩ hne
        exact absurd (hi.trans hi'.symm) hne }

open FactorisationOperation in
/-- A run at separate clusters: any non-empty set. -/
def exteriorRun (s : Set (Fin 2)) (hs : s.Nonempty) : RootSet.{w} exteriorPair where
  carrier := s
  subset_heckeInputs _ _ := ⟨rfl, rfl⟩
  nonempty := hs
  mem_of_between _ _ h _ :=
    (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ h => h.elim

open FactorisationOperation in
/-- At separate clusters two steps split in either order. -/
theorem isSplit_exteriorRun (a b : Fin 2) (h : a ≠ b) :
    RootSet.IsSplit (exteriorRun.{w} {a} ⟨a, rfl⟩) (exteriorRun {b} ⟨b, rfl⟩)
      (exteriorRun Set.univ ⟨a, trivial⟩) where
  union_eq := Set.eq_univ_of_forall fun (c : Fin 2) => by
    change c ∈ ({a} : Set (Fin 2)) ∪ {b}
    simp only [Set.mem_union, Set.mem_singleton_iff]
    omega
  disjoint := Set.disjoint_singleton.2 h
  not_precedes _ _ h := h.elim fun _ h => h.elim

/-- The trivial group is the base. -/
instance isIso_hopfGroup (k : Type u) [Field k] : IsIso (hopfGroup k k).hom :=
  inferInstanceAs (IsIso (Spec.map (𝟙 (CommRingCat.of k))))

/-- The base as a curve. -/
def base (k : Type u) [Field k] : Over (Spec (CommRingCat.of k)) :=
  Over.mk (𝟙 _)

instance (k : Type u) [Field k] : IsProper (base k).hom :=
  inferInstanceAs (IsProper (𝟙 (Spec (CommRingCat.of k))))

/-- Two steps of trivial bundles over the base. -/
def baseChain (k : Type u) [Field k] : ChainPoint.{u, w} (base k) (hopfGroup k k) :=
  ChainPoint.Sanity.trivialPoint (R := CommAlgCat.of k k) ChainPoint.Sanity.pairConv
    (fun _ => Over.homMk (testScheme (CommAlgCat.of k k)).hom (Category.comp_id _))
    (fun _ _ h => absurd trivial h)

/-- Two points, as a curve. -/
def twoPoints (k : Type u) [Field k] : Over (Spec (CommRingCat.of k)) :=
  (algSpec (CommRingCat.of k)).obj (Opposite.op (CommAlgCat.of k (k × k)))

instance (k : Type u) [Field k] : IsProper (twoPoints k).hom :=
  have : IsFinite (twoPoints k).hom :=
    (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap k (k × k)))).2
      (RingHom.finite_algebraMap.2 inferInstance)
  inferInstance

/-- The first or the second of the two points. -/
def twoPointsPoint (k : Type u) [Field k] (i : Fin 2) :
    testScheme (CommAlgCat.of k k) ⟶ twoPoints k :=
  (algSpec (CommRingCat.of k)).map
    (CommAlgCat.ofHom (if i = 0 then AlgHom.fst k k k else AlgHom.snd k k k)).op

/-- The two points are different. -/
theorem twoPointsPoint_left_injective (k : Type u) [Field k] :
    Function.Injective fun i => (twoPointsPoint k i).left := fun i j h => by
  match i, j with
  | 0, 0 => rfl
  | 1, 1 => rfl
  | 0, 1 => exact absurd (show (1 : k) = 0 from
      congrArg (fun φ => φ.hom ((1 : k), (0 : k))) (Spec.map_injective h)) one_ne_zero
  | 1, 0 => exact absurd (show (0 : k) = 1 from
      congrArg (fun φ => φ.hom ((1 : k), (0 : k))) (Spec.map_injective h)) zero_ne_one

/-- Two steps of trivial bundles at two different points. -/
def twoPointsChain (k : Type u) [Field k] : ChainPoint.{u, w} (twoPoints k) (hopfGroup k k) :=
  ChainPoint.Sanity.trivialPoint (R := CommAlgCat.of k k) exteriorPair (twoPointsPoint k)
    (fun i j hij t _ h => by
      have := RepresentationPointsFixtures.isIso_residue (k := k) t
      exact hij (twoPointsPoint_left_injective k (by simpa [cancel_epi] using h :
        (twoPointsPoint k j).left = (twoPointsPoint k i).left)).symm)

end LanglandsStatement.RootedPointFixtures

end
