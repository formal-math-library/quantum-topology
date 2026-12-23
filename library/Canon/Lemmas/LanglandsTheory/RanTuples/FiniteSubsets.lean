import Canon.LanglandsStatement.SatakeFunctor.RepresentationPoints
import Canon.Lemmas.LanglandsStatement.RepresentationPointsFixtures
import Mathlib.Data.Set.Finite.Basic

/-!
# Tuples at whole colours and finite sets of points

At a colour with one cluster every family of points is a tuple.  A surjection `φ` of labels is an
operation between two such colours, along which a tuple `y` goes to `y ∘ φ`; this changes neither
the finite set of points nor the union of the graphs.  Two tuples are joined by these diagonals
exactly when they have the same set of points, so the classes of tuples are the non-empty finite
sets of points, the points of the Ran space as the colimit of the powers along surjections.

## Main results

* `LanglandsTheory.RanTuples.wholeTupleEquiv`: the tuples at a whole colour.
* `LanglandsTheory.RanTuples.map_diagonalPart`, `range_map_diagonalPart`,
  `operationIncidence_diagonalPart_iff`: a diagonal.
* `LanglandsTheory.RanTuples.exists_diagonals_iff_range_eq`, `exists_wholeTuple_range_eq`: tuples up
  to diagonals.
* `LanglandsTheory.RanTuples.diagonalClassesEquiv`: their classes are the non-empty finite sets.
-/

universe u v

open CategoryTheory AlgebraicGeometry InfinityCat ClassicalLanglands LanglandsStatement
  LanglandsStatement.RepresentationPointsFixtures

noncomputable section

namespace LanglandsTheory.RanTuples

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- One Hecke colour with `n + 1` labels in one cluster. -/
abbrev wholeObj (n : ℕ) : FactorisationOperad.{u + 1} :=
  ⟨FinPtd.of 1, fun _ => FactorisationColour.whole n true⟩

/-- A surjection of labels, as a map between colours with one cluster. -/
def diagonal {n m : ℕ} (φ : Fin (n + 1) → Fin (m + 1)) (hφ : Function.Surjective φ) :
    wholeObj.{u} n ⟶ wholeObj m where
  index := 𝟙 _
  label _ _ _ := φ
  reflects _ _ _ _ _ _ := trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label b _ j :=
    have ⟨i, hi⟩ := hφ j
    ⟨b, rfl, i, rfl, hi⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.choose_spec.choose_spec
  before_trans _ _ _ _ _ h := h.elim
  before_total _ _ a a' _ _ h := absurd (Subsingleton.elim (α := Fin 1) a a') h

/-- The identity operation of a colour with `n + 1` labels in one cluster. -/
abbrev wholeOperation (n : ℕ) : FactorisationOperation.{u + 1} :=
  identityOperation (FactorisationColour.whole n true)

/-- The diagonal as an operation. -/
abbrev diagonalOperation {n m : ℕ} (φ : Fin (n + 1) → Fin (m + 1)) (hφ : Function.Surjective φ) :
    FactorisationOperation.{u + 1} :=
  ⟨wholeObj n, wholeObj m, diagonal φ hφ, (0 : Fin 1)⟩

/-- The colour with more labels is a part of the diagonal. -/
def diagonalPart {n m : ℕ} (φ : Fin (n + 1) → Fin (m + 1)) (hφ : Function.Surjective φ) :
    diagonalOperation.{u} φ hφ ⟶ wholeOperation n where
  pre := 𝟙 _
  post := diagonal φ hφ
  fac := (congrArg _ (Category.id_comp _)).trans (Category.id_comp _)
  map_root := rfl

/-- At a colour with one cluster every family of points is a tuple. -/
def wholeTupleEquiv (n : ℕ) (R : CommAlgCat.{u} k) :
    OperationTuple X (wholeOperation.{u} n, R) ≃ (Fin (n + 1) → (testScheme R ⟶ X)) where
  toFun y := y.1
  invFun x := ⟨x, fun _ _ h => absurd trivial h⟩

/-- The tuples of a diagonal are all families labelled by its output. -/
def diagonalTupleEquiv {n m : ℕ} (φ : Fin (n + 1) → Fin (m + 1)) (hφ : Function.Surjective φ)
    (R : CommAlgCat.{u} k) :
    OperationTuple X (diagonalOperation.{u} φ hφ, R) ≃ (Fin (m + 1) → (testScheme R ⟶ X)) where
  toFun y := y.1
  invFun x := ⟨x, fun _ _ h => absurd trivial h⟩

/-- Along a diagonal a tuple `y` goes to `y ∘ φ`. -/
theorem map_diagonalPart {n m : ℕ} (φ : Fin (n + 1) → Fin (m + 1)) (hφ : Function.Surjective φ)
    (R : CommAlgCat.{u} k) (y : OperationTuple X (diagonalOperation.{u} φ hφ, R)) :
    (OperationTuple.map X ((diagonalPart φ hφ, 𝟙 R) :
      ((diagonalOperation φ hφ, R) : OperationWithAlgebra k) ⟶ (wholeOperation n, R)) y).1 =
      y.1 ∘ φ := by
  funext i
  change (algSpec _).map (𝟙 R).op ≫ y.1 (φ i) = y.1 (φ i)
  simp

/-- A diagonal keeps the set of points. -/
theorem range_map_diagonalPart {n m : ℕ} (φ : Fin (n + 1) → Fin (m + 1))
    (hφ : Function.Surjective φ) (R : CommAlgCat.{u} k)
    (y : OperationTuple X (diagonalOperation.{u} φ hφ, R)) :
    Set.range (OperationTuple.map X ((diagonalPart φ hφ, 𝟙 R) :
      ((diagonalOperation φ hφ, R) : OperationWithAlgebra k) ⟶ (wholeOperation n, R)) y).1 =
      Set.range y.1 := by
  rw [map_diagonalPart]
  exact hφ.range_comp y.1

/-- A diagonal keeps the union of the graphs: the incidences depend on the set of points alone. -/
theorem operationIncidence_diagonalPart_iff {n m : ℕ} (φ : Fin (n + 1) → Fin (m + 1))
    (hφ : Function.Surjective φ) (R : CommAlgCat.{u} k)
    (y : OperationTuple X (diagonalOperation.{u} φ hφ, R)) (z : testScheme R ⟶ X) :
    operationIncidenceProperty X ⟨(wholeOperation n, R),
      ⟨(OperationTuple.map X ((diagonalPart φ hφ, 𝟙 R) :
        ((diagonalOperation φ hφ, R) : OperationWithAlgebra k) ⟶ (wholeOperation n, R)) y, z)⟩⟩ ↔
    operationIncidenceProperty X ⟨(diagonalOperation φ hφ, R), ⟨(y, z)⟩⟩ := by
  refine and_congr (iff_of_true rfl rfl) (forall_congr' fun t => ⟨fun ⟨i, hi⟩ => ⟨φ i, ?_⟩,
    fun ⟨j, hj⟩ => ?_⟩)
  · exact hi.trans (congrArg (fun p => _ ≫ _ ≫ p.left) (congrFun (map_diagonalPart X φ hφ R y) i))
  · obtain ⟨i, rfl⟩ := hφ j
    exact ⟨i, hj.trans
      (congrArg (fun p => _ ≫ _ ≫ p.left) (congrFun (map_diagonalPart X φ hφ R y) i)).symm⟩

/-- Every non-empty finite set of points is the set of points of a tuple at a whole colour, with
distinct points. -/
theorem exists_wholeTuple_range_eq {R : CommAlgCat.{u} k} {s : Set (testScheme R ⟶ X)}
    (hs : s.Finite) (hne : s.Nonempty) :
    ∃ (n : ℕ) (y : OperationTuple X (wholeOperation.{u} n, R)),
      Set.range y.1 = s ∧ Function.Injective y.1 := by
  obtain ⟨n, f, hf, rfl⟩ : ∃ n, ∃ f : Fin n → (testScheme R ⟶ X),
      Function.Injective f ∧ Set.range f = s := by
    have := hs.fintype
    exact ⟨Fintype.card s, fun i => ((Fintype.equivFin s).symm i : _),
      Subtype.val_injective.comp (Equiv.injective _), by
        rw [Set.range_comp' (f := (Fintype.equivFin s).symm) Subtype.val,
          (Fintype.equivFin s).symm.range_eq_univ, Set.image_univ, Subtype.range_coe]⟩
  have hn : Nonempty (Fin n) := by
    obtain ⟨_, i, -⟩ := hne
    exact ⟨i⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hn.some.isLt; omega⟩
  exact ⟨m, (wholeTupleEquiv X m R).symm f, rfl, hf⟩

/-- Two tuples at whole colours are the images of one tuple along two diagonals exactly when they
have the same set of points. -/
theorem exists_diagonals_iff_range_eq {n n' : ℕ} (R : CommAlgCat.{u} k)
    (y : OperationTuple X (wholeOperation.{u} n, R))
    (y' : OperationTuple X (wholeOperation.{u} n', R)) :
    (∃ (m : ℕ) (z : Fin (m + 1) → (testScheme R ⟶ X)) (φ : Fin (n + 1) → Fin (m + 1))
        (φ' : Fin (n' + 1) → Fin (m + 1)) (hφ : Function.Surjective φ)
        (hφ' : Function.Surjective φ'),
      OperationTuple.map X ((diagonalPart φ hφ, 𝟙 R) :
          ((diagonalOperation φ hφ, R) : OperationWithAlgebra k) ⟶ (wholeOperation n, R))
          ((diagonalTupleEquiv X φ hφ R).symm z) = y ∧
      OperationTuple.map X ((diagonalPart φ' hφ', 𝟙 R) :
          ((diagonalOperation φ' hφ', R) : OperationWithAlgebra k) ⟶ (wholeOperation n', R))
          ((diagonalTupleEquiv X φ' hφ' R).symm z) = y') ↔
      Set.range y.1 = Set.range y'.1 := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨m, z, φ, φ', hφ, hφ', rfl, rfl⟩
    rw [range_map_diagonalPart, range_map_diagonalPart]
    rfl
  obtain ⟨m, z, hz, hinj⟩ := exists_wholeTuple_range_eq X (Set.finite_range y.1)
    (Set.range_nonempty y.1)
  have hy : ∀ i, ∃ j, z.1 j = y.1 i := fun i => hz.ge ⟨i, rfl⟩
  have hy' : ∀ i, ∃ j, z.1 j = y'.1 i := fun i => hz.ge (h.ge ⟨i, rfl⟩)
  choose φ hφe using hy
  choose φ' hφe' using hy'
  have hφ : Function.Surjective φ := fun j => by
    obtain ⟨i, hi⟩ := hz.le ⟨j, rfl⟩
    exact ⟨i, hinj ((hφe i).trans hi)⟩
  have hφ' : Function.Surjective φ' := fun j => by
    obtain ⟨i, hi⟩ := h.le (hz.le ⟨j, rfl⟩)
    exact ⟨i, hinj ((hφe' i).trans hi)⟩
  exact ⟨m, z.1, φ, φ', hφ, hφ',
    Subtype.ext ((map_diagonalPart X φ hφ R _).trans (funext hφe)),
    Subtype.ext ((map_diagonalPart X φ' hφ' R _).trans (funext hφe'))⟩

/-- Two tuples at whole colours have the same set of points. -/
def samePoints (R : CommAlgCat.{u} k) :
    Setoid (Σ n : ℕ, OperationTuple X (wholeOperation.{u} n, R)) :=
  Setoid.ker fun y => (Set.range (wholeTupleEquiv X y.1 R y.2) : Set (testScheme R ⟶ X))

/-- The classes of tuples with the same points, that is joined by diagonals
(`exists_diagonals_iff_range_eq`), are the non-empty finite sets of points: the points of the Ran
space as the colimit of the powers of `X` along surjections of labels. -/
def diagonalClassesEquiv (R : CommAlgCat.{u} k) :
    Quotient (samePoints X R) ≃ {s : Set (testScheme R ⟶ X) // s.Finite ∧ s.Nonempty} :=
  Equiv.ofBijective
    (Quotient.lift
      (fun y => (⟨Set.range y.2.1, Set.finite_range _, Set.range_nonempty _⟩ :
        {s : Set (testScheme R ⟶ X) // s.Finite ∧ s.Nonempty}))
      fun a b (h : Set.range a.2.1 = Set.range b.2.1) => Subtype.ext h)
    ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ h => Quotient.sound (congrArg Subtype.val h),
      fun s => by
        obtain ⟨n, y, hy, -⟩ := exists_wholeTuple_range_eq X s.2.1 s.2.2
        exact ⟨Quotient.mk _ ⟨n, y⟩, Subtype.ext hy⟩⟩

end LanglandsTheory.RanTuples
