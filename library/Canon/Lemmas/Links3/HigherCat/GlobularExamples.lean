import Canon.HigherCat.GammaComplete
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.UnderlyingSegalNUple
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.GammaNerve
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.HigherCat.ToConstGamma

/-!
# Γ-objects that vary behind an index `0`

An n-fold Segal space is essentially constant in the directions after an index `0`. This file has
examples on both sides of this condition, among the Γ-objects of n-uple simplicial spaces.

A diagram of non-empty sets on Segal's category `Γ` and the multi-indices gives a symmetric monoidal
complete n-fold Segal space whose levels are the nerves of the codiscrete categories on these sets.
It is equivalent to the trivial one, and behind an index `0` its structure maps are weak homotopy
equivalences, but isomorphisms only where the functions of the diagram are bijective.

The double bar construction of the natural numbers, placed in the first and third of three
directions, is essentially constant behind an index `0` wherever the earlier indices are `0`, and
not otherwise.

## Main definitions

* `Published3.codiscreteGamma V`: the Γ-object of the diagram of sets `V`.
* `Published3.chainTuples`: the tuples of chains of natural numbers, in the second of two
  directions.
* `Published3.outerBar`: the double bar construction in the first and third of three directions.

## Main results

* `Published3.isSymmetricMonoidalComplete_codiscreteGamma`
* `Published3.not_surjective_chainTuples`, `Published3.not_isIso_codiscreteGamma_chainTuples`
* `Published3.isEssentiallyConstant_outerBar`, `Published3.not_isEssentiallyConstant_outerBar`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace Published3

variable {n : ℕ}

/-- The Γ-object of a diagram `V` of sets whose levels are the nerves of the codiscrete categories
on the sets of `V`. -/
def codiscreteGamma (V : SegalGamma ⥤ (Fin n → SimplexCategory)ᵒᵖ ⥤ Type u) :
    SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  V ⋙ (Functor.whiskeringRight _ _ _).obj (Codiscrete.functorToCat ⋙ nerveFunctor)

/-- For sets that are not empty this is a symmetric monoidal complete n-fold Segal space, since its
levels are contractible Kan complexes. -/
theorem isSymmetricMonoidalComplete_codiscreteGamma
    (V : SegalGamma ⥤ (Fin n → SimplexCategory)ᵒᵖ ⥤ Type u)
    [hV : ∀ m k, Nonempty ((V.obj m).obj k)] :
    IsSymmetricMonoidalComplete (codiscreteGamma V) := by
  have hC (m) : IsCompleteNFoldSegal ((codiscreteGamma V).obj m) := by
    have := kanComplex_nerve_codiscrete PUnit.{u + 1}
    let φ : (codiscreteGamma V).obj m ⟶ const n (nerve (Codiscrete PUnit.{u + 1})) :=
      { app _ := nerveMap (Codiscrete.functorOfFun fun _ => PUnit.unit)
        naturality _ _ _ := rfl }
    exact (isCompleteNFoldSegal_iff_of_isWeakEquivalence φ
      (fun _ => isWeakEquivalence_nerveMap_functorOfFun _)
      (fun k => kanComplex_nerve_codiscrete ((V.obj m).obj k)) fun _ => this).2
        (isCompleteNFoldSegal_const_of_kanComplex n _)
  exact ⟨⟨fun m => (hC m).1, fun m k => isWeakEquivalence_pi_lift_nerveMap
    (fun β => Codiscrete.functorOfFun ((V.map (SegalGamma.segalMorphism m β)).app k))
      { faithful := ⟨fun _ => rfl⟩
        full := ⟨fun _ => ⟨⟨⟩, rfl⟩⟩
        essSurj := ⟨fun _ => ⟨Codiscrete.mk (Classical.arbitrary _),
          ⟨⟨fun _ => ⟨⟩, fun _ => ⟨⟩, rfl, rfl⟩⟩⟩⟩ }⟩, hC⟩

/-- The tuples of chains of natural numbers, placed in the second of two directions. -/
def chainTuples : SegalGamma ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type :=
  (((Functor.pi' fun _ : Fin 1 => Pi.eval (fun _ : Fin 2 => SimplexCategory) 1).op ⋙ natChains) ⋙
    gammaSet).flip

/-- There is always the tuple of chains of zeros. -/
instance (m : SegalGamma) (k : (Fin 2 → SimplexCategory)ᵒᵖ) :
    Nonempty ((chainTuples.obj m).obj k) :=
  ⟨fun _ => 0⟩

/-- At the index `0` of the first direction there are chains of length one that are not constant. -/
theorem not_surjective_chainTuples :
    ¬ Function.Surjective ((chainTuples.obj (1 : ℕ)).map
      ((freezeFunctor 0 (zeroIndex 2)).map (toZero fun _ => ⦋1⦌)).op) := by
  intro h
  obtain ⟨x, hx⟩ := h fun _ => ⟨fun i => i.val, fun _ _ h => h⟩
  have e (i : Fin 2) : (x 0).1 0 = i.val := congrFun (congrArg Subtype.val (congrFun hx 0)) i
  exact absurd ((e 0).symm.trans (e 1)) (by decide)

/-- So the corresponding degeneracy map between nerves of codiscrete categories is not an
isomorphism. -/
theorem not_isIso_codiscreteGamma_chainTuples :
    ¬ IsIso (((codiscreteGamma chainTuples).obj (1 : ℕ)).map
      ((freezeFunctor 0 (zeroIndex 2)).map (toZero fun _ => ⦋1⦌)).op) := by
  refine fun h => not_surjective_chainTuples fun y => ?_
  obtain ⟨x, hx⟩ := ((isIso_iff_bijective _).1 ((NatTrans.isIso_iff_isIso_app _).1 h (op ⦋0⦌))).2
    (nerveEquiv.symm (Codiscrete.mk y))
  exact ⟨(nerveCodiscreteVertexIso _).hom x, congrArg (nerveCodiscreteVertexIso _).hom hx⟩

/-- The first and the third entry of a multi-index of length three. -/
def outerIndex : (Fin 3 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory) :=
  Functor.pi' fun j => Pi.eval (fun _ : Fin 3 => SimplexCategory) (![0, 2] j)

/-- The Γ-object of the double bar construction of the natural numbers, placed in the first and
third of three directions. -/
def outerBar : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3 :=
  (barGamma 2).obj (AddCommMonCat.of ℕ) ⋙ (Functor.whiskeringLeft _ _ _).obj outerIndex.op

/-- The values of this Γ-object satisfy the Segal conditions. -/
theorem isNUpleSegal_outerBar (m : SegalGamma) : IsNUpleSegal (outerBar.obj m) := by
  let X := ((barGamma 2).obj (AddCommMonCat.of ℕ)).obj m
  have hX : IsNUpleSegal X := ((isSymmetricMonoidal_barGamma (k := 2) ℕ).1 m).1
  intro i k
  let l (j : Fin 2) := k (![0, 2] j)
  have h (F : SimplexCategory ⥤ (Fin 2 → SimplexCategory)) (hF : IsSegalSpace (F.op ⋙ X))
      (e : sliceFunctor i k ⋙ outerIndex = F) : IsSegalSpace ((outerBar.obj m).slice i k) := by
    subst e
    exact hF
  have hc : IsSegalSpace (((Functor.const SimplexCategory).obj l).op ⋙ X) := by
    have := hX.kanComplex_obj 0 l
    rw [show ((Functor.const SimplexCategory).obj l).op ⋙ X =
        (Functor.const _).obj (X.obj (op l)) from
      CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by simp]
    exact isSegalSpace_const _
  fin_cases i
  · exact h _ (hX 0 l) (Functor.pi_ext _ _ fun j => by fin_cases j <;> rfl)
  · exact h _ hc (Functor.pi_ext _ _ fun j => by fin_cases j <;> rfl)
  · exact h _ (hX 1 l) (Functor.pi_ext _ _ fun j => by fin_cases j <;> rfl)

/-- Behind an index `0` this Γ-object is trivial where the earlier indices are `0`. -/
theorem isEssentiallyConstant_outerBar (m : SegalGamma) (j : Fin 3) :
    IsEssentiallyConstant ((freezeFunctor j (zeroIndex 3)).op ⋙ outerBar.obj m) := by
  have h (l : Fin 3 → SimplexCategory)
      (z : boxSubmonoid ℕ (outerIndex.obj ((freezeFunctor j (zeroIndex 3)).obj l))) : z = 0 :=
    boxSubmonoid.eq_zero_of_len_eq_zero (i := 0) (by fin_cases j <;> rfl) z
  exact fun l => (isWeakEquivalence_discrete_map_iff _).2
    ⟨fun x y _ => funext fun i => (h _ (x i)).trans (h _ (y i)).symm,
      fun y => ⟨fun _ => 0, funext fun i => (h l (y i)).symm⟩⟩

/-- Above the index `1` of the first direction it varies in the third one. -/
theorem not_isEssentiallyConstant_outerBar :
    ¬ IsEssentiallyConstant ((freezeFunctor 1 fun _ => ⦋1⦌).op ⋙ outerBar.obj (1 : ℕ)) := by
  intro h
  have e : outerIndex.obj ((freezeFunctor 1 fun _ => ⦋1⦌).obj fun _ => ⦋1⦌) = fun _ => ⦋1⦌ := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨y, hy⟩ := (boxSubmonoid.eval_corner_bijective (A := ℕ) e).2 1
  obtain ⟨x, hx⟩ := ((isWeakEquivalence_discrete_map_iff _).1 (h fun _ => ⦋1⦌)).2 fun _ => y
  have h0 : x 0 = (0 : boxSubmonoid ℕ _) := boxSubmonoid.eq_zero_of_len_eq_zero (i := 1) rfl (x 0)
  have h1 : boxSubmonoid.comap _ (x 0) = y := congrFun hx 0
  rw [← h1, h0, map_zero, map_zero] at hy
  exact absurd hy (by decide)

end Published3
