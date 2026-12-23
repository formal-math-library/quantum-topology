/-
Homotopies between chain complexes read as cochain complexes.
-/
import Mathlib.Algebra.Homology.CochainComplexOpposite

/-!
# Chain complexes read as cochain complexes

Mathlib's equivalence `ChainComplex.cochainComplexEquivalence` reads a chain complex indexed by the
integers as a cochain complex, its object in degree `n` being the one in degree `-n` before.  It
takes homotopies to homotopies, hence homotopy equivalences to homotopy equivalences.

## Main definitions

* `Homotopy.cochainReading`: a homotopy between the maps read on cochain complexes.
* `HomotopyEquiv.cochainReading`: the same for a homotopy equivalence.
-/

open CategoryTheory

variable {V : Type*} [Category* V] [Preadditive V] {K L : ChainComplex V ℤ}

/-- A homotopy between two maps of chain complexes, read as one between maps of cochain
complexes. -/
def Homotopy.cochainReading {f g : K ⟶ L} (h : Homotopy f g) :
    Homotopy ((ChainComplex.cochainComplexEquivalence V).functor.map f)
      ((ChainComplex.cochainComplexEquivalence V).functor.map g) where
  hom p q := (h.hom (-p) (-q) : K.X (-p) ⟶ L.X (-q))
  zero p q hpq := h.zero _ _ fun hr => hpq (by
    change -p + 1 = -q at hr
    change q + 1 = p
    omega)
  comm n := by
    let F := (ChainComplex.cochainComplexEquivalence V).functor
    let k : ∀ p q, (F.obj K).X p ⟶ (F.obj L).X q := fun p q => h.hom (-p) (-q)
    have h1 := dNext_eq h.hom (i := -n) (i' := -(n + 1)) (by change -(n + 1) + 1 = -n; omega)
    have h2 := prevD_eq h.hom (j := -n) (j' := -(n - 1)) (by change -n + 1 = -(n - 1); omega)
    have h3 : dNext n k = _ := dNext_eq k (i' := n + 1) rfl
    have h4 : prevD n k = _ := prevD_eq k (j' := n - 1) (by change n - 1 + 1 = n; omega)
    exact (h.comm (-n)).trans (congrArg₂ _ (congrArg₂ _ (h1.trans h3.symm) (h2.trans h4.symm)) rfl)

/-- A homotopy equivalence of chain complexes, read as one of cochain complexes. -/
def HomotopyEquiv.cochainReading (e : HomotopyEquiv K L) :
    HomotopyEquiv ((ChainComplex.cochainComplexEquivalence V).functor.obj K)
      ((ChainComplex.cochainComplexEquivalence V).functor.obj L) where
  hom := (ChainComplex.cochainComplexEquivalence V).functor.map e.hom
  inv := (ChainComplex.cochainComplexEquivalence V).functor.map e.inv
  homotopyHomInvId := (Homotopy.ofEq (CategoryTheory.Functor.map_comp _ _ _).symm).trans
    (e.homotopyHomInvId.cochainReading.trans (Homotopy.ofEq (CategoryTheory.Functor.map_id _ _)))
  homotopyInvHomId := (Homotopy.ofEq (CategoryTheory.Functor.map_comp _ _ _).symm).trans
    (e.homotopyInvHomId.cochainReading.trans (Homotopy.ofEq (CategoryTheory.Functor.map_id _ _)))
