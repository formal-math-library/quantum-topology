/-
The exchange of the two elements of ⟨2⟩ in Segal's category.
-/
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.GammaDiagramMonoidal
import Canon.Published2.GammaMonoid

/-!
# The exchange of two elements

The map of Segal's category that exchanges the two elements of `⟨2⟩` carries the exchange of two
objects of a Γ-category.  In the Γ-space of a simplicial commutative monoid it fixes the pairs of
equal vertices.

## Main definitions and results

* `Published3.GammaCategory.swap`: the exchange of the two elements.
* `Published3.GammaCategory.exists_fixed_vertex`: the pairs of equal vertices.
-/

universe u

open CategoryTheory HigherCat Published2 Simplicial

namespace Published3.GammaCategory

/-- The exchange of the two elements of `⟨2⟩`. -/
abbrev swap : @Quiver.Hom SegalGamma _ (2 : ℕ) (2 : ℕ) := SegalGamma.ofFun ![2, 1]

/-- The first element after the exchange is the second one. -/
theorem swap_fst : swap ≫ SegalGamma.segalMorphism 2 0 = SegalGamma.segalMorphism 2 1 :=
  SegalGamma.hom_ext (by decide)

/-- The second element after the exchange is the first one. -/
theorem swap_snd : swap ≫ SegalGamma.segalMorphism 2 1 = SegalGamma.segalMorphism 2 0 :=
  SegalGamma.hom_ext (by decide)

/-- The fold map does not see the exchange. -/
theorem swap_fold : swap ≫ gammaFold = gammaFold :=
  SegalGamma.hom_ext (by decide)

/-- A Segal map of the Γ-set of a commutative monoid carries a tuple to one of its entries. -/
theorem map_segalMorphism {M : Type u} [AddCommMonoid M] {m : ℕ} (i : Fin m) (a : Fin m → M) :
    (GammaMonoid.gammaSet.obj (AddCommMonCat.of M)).map (SegalGamma.segalMorphism m i) a =
      fun _ => a i := by
  funext j
  exact (Finset.sum_filter _ _).trans (gammaPush_segalMorphism m i a j)

/-- In the Γ-set of a commutative monoid the exchange fixes the pairs of equal elements. -/
theorem map_swap {M : Type u} [AddCommMonoid M] (a : M) :
    (GammaMonoid.gammaSet.obj (AddCommMonCat.of M)).map swap (fun _ => a) = fun _ => a := by
  funext j
  change (∑ i with swap.hom.toFun (Fin.succ i) = j.succ, a) = a
  rw [Finset.sum_filter]
  fin_cases j <;> simp [Fin.sum_univ_two, SegalGamma.ofFun]

/-- In the Γ-space of a simplicial commutative monoid every vertex over `⟨1⟩` is twice the image of
a vertex over `⟨2⟩` that the exchange fixes. -/
theorem exists_fixed_vertex (A : SimplicialObject AddCommMonCat.{u})
    (a : ((GammaMonoid.gammaSpace.obj A).obj (1 : ℕ)) _⦋0⦌) :
    ∃ b : ((GammaMonoid.gammaSpace.obj A).obj (2 : ℕ)) _⦋0⦌,
      ((GammaMonoid.gammaSpace.obj A).map swap).app (.op ⦋0⦌) b = b ∧
        ∀ i, ((GammaMonoid.gammaSpace.obj A).map (SegalGamma.segalMorphism 2 i)).app _ b = a := by
  let a' : Fin 1 → A _⦋0⦌ := a
  exact ⟨fun _ => a' 0, map_swap (a' 0), fun i => (map_segalMorphism (M := A _⦋0⦌) i _).trans
    (funext fun j => by rw [Subsingleton.elim j 0])⟩

end Published3.GammaCategory
