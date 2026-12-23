import Canon.Lemmas.HigherCat.MonoidNerveComplete

/-!
# A 2-fold Segal space that is complete in the first direction only

On the additive monoid of natural numbers declare any two elements comparable.  Its double
nerve is the 2-category with one object whose 1-morphisms are the natural numbers, with exactly
one 2-morphism between any two of them.  The only invertible 1-morphism is the identity, so the
first direction is complete, while all 2-morphisms are invertible and most are no identities,
so the second direction is not.

## Main definitions and results

* `HigherCat.IndiscreteNat`: the monoid with this preorder.
* `HigherCat.indiscreteNatNerve`: its double nerve.
* `HigherCat.not_satisfiesCSS_one_indiscreteNatNerve`: completeness fails in the second
  direction.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- The natural numbers under addition, written multiplicatively, with any two comparable. -/
def IndiscreteNat : Type := Multiplicative ℕ

/-- The sum of natural numbers as a product. -/
instance : CommMonoid IndiscreteNat := inferInstanceAs (CommMonoid (Multiplicative ℕ))

/-- Any two elements are comparable in both orders. -/
instance : Preorder IndiscreteNat where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial

/-- Products on the left are monotone, everything being comparable. -/
instance : MulLeftMono IndiscreteNat := ⟨fun _ _ _ _ => trivial⟩

/-- Products on the right are monotone, everything being comparable. -/
instance : MulRightMono IndiscreteNat := ⟨fun _ _ _ _ => trivial⟩

/-- The double nerve of `IndiscreteNat`, with discrete levels. -/
def indiscreteNatNerve : NUpleSimplicialSpace.{0} 2 :=
  monoidNerveSet IndiscreteNat ⋙ discrete

/-- The double nerve of `IndiscreteNat` is a 2-fold Segal space. -/
theorem isNFoldSegal_indiscreteNatNerve : IsNFoldSegal indiscreteNatNerve := by
  refine (isNFoldSegal_comp_discrete_iff _).2 ⟨fun i k => ?_, fun i k l => ?_⟩
  · fin_cases i
    · exact monoidColumn.isStrictSegal IndiscreteNat (k 1).len
    · exact orderNerve.isStrictSegal (MonoidChain IndiscreteNat (k 0).len)
  · fin_cases i
    · have hs := monoidNerveSet_subsingleton IndiscreteNat
        ((freezeFunctor (0 : Fin 2) k).obj (zeroIndex 2)) rfl
      have ht := monoidNerveSet_subsingleton IndiscreteNat ((freezeFunctor (0 : Fin 2) k).obj l) rfl
      exact ⟨fun a b _ => hs.elim a b, fun b =>
        ⟨OrderHom.const _ (MonoidChain.ofList [] _), ht.elim _ b⟩⟩
    · exact (Function.bijective_id :
        Function.Bijective (id : (Fin 1 →o MonoidChain IndiscreteNat (k 0).len) → _))

/-- All levels of the double nerve of `IndiscreteNat` are Kan complexes. -/
theorem kanComplex_indiscreteNatNerve (k : Fin 2 → SimplexCategory) :
    SSet.KanComplex (indiscreteNatNerve.obj (op k)) :=
  discrete_kanComplex _

/-- The double nerve of `IndiscreteNat` is complete in the first direction: only the identity
is an invertible 1-morphism. -/
theorem satisfiesCSS_zero_indiscreteNatNerve : SatisfiesCSS indiscreteNatNerve 0 :=
  (satisfiesCSS_comp_discrete_iff _ (0 : Fin 2)).2 fun _ =>
    isCompleteSegalSpace_monoidColumn (M := IndiscreteNat)
      (fun _ h => (isUnit_iff_eq_one (M := Multiplicative ℕ)).1 h) _

/-- The double nerve of `IndiscreteNat` is not complete in the second direction: the
1-morphisms `0` and `1` are different and are joined by an invertible 2-morphism. -/
theorem not_satisfiesCSS_one_indiscreteNatNerve : ¬ SatisfiesCSS indiscreteNatNerve 1 := by
  intro h
  have h1 := (satisfiesCSS_comp_discrete_iff _ (1 : Fin 2)).1 h fun _ => ⦋1⦌
  have h2 := (isCompleteSegalSpace_orderSpace_iff (MonoidChain IndiscreteNat 1)).1 h1
    (MonoidChain.ofList [(1 : IndiscreteNat)] 1)
    (MonoidChain.ofList [(Multiplicative.ofAdd 1 : Multiplicative ℕ)] 1)
    (fun _ _ => trivial) (fun _ _ => trivial)
  have h3 := congrArg (fun c : MonoidChain IndiscreteNat 1 => c.1 0 1) h2
  rw [MonoidChain.ofList_one_entry, MonoidChain.ofList_one_entry] at h3
  exact absurd (congrArg (fun x : Multiplicative ℕ => Multiplicative.toAdd x) h3) (by decide)

end HigherCat
