import Canon.InfinityCat.Models.TypeProductsColimits
import Canon.InfinityCat.RelativeTensor.Sanity
import Canon.Lemmas.FurtherNotions.CompositeChains.Witnesses.BalancedConverse
import Canon.Lemmas.FurtherNotions.CompositeChains.Witnesses.ChainComposite
import Canon.Lemmas.InfinityCat.GoodOfCompatible
import Canon.Lemmas.InfinityCat.NerveConnected

/-!
# When the algebra of composition of chains is composite

In the types with the cartesian product, the algebra of composition of chains of three objects
`v 0`, `v 1`, `v 2` of a category has the hom-type from `v i` to `v j` as its value at `(i, j)`.
It is composite exactly when the composition `v 0 ⟶ v 1 ⟶ v 2` makes the value at `(0, 2)` the
balanced product, over the endomorphisms of `v 1`, of the values at `(0, 1)` and `(1, 2)`, and
then this value is their relative tensor product.

## Main results

* `FurtherNotions.CompositeChains.hasGoodRelativeTensorProducts_typeProd`: the types with the cartesian
  product have good relative tensor products.
* `FurtherNotions.CompositeChains.isComposite_overAlg_iff`: the criterion.
* `FurtherNotions.CompositeChains.exists_isRelativeTensorProduct_of_isComposite`: the value at `(0, 2)`
  of a composite algebra is a relative tensor product.
-/

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat FoundationalLemmas.Chain

noncomputable section

namespace FurtherNotions.CompositeChains

/-- The types with the cartesian product have good relative tensor products. -/
theorem hasGoodRelativeTensorProducts_typeProd {k : Fin 1} {D : SSet.{1}} {r : D ⟶ NDelta.{1} 1}
    (h : IsUnderlyingMonoidal (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) k r) :
    HasGoodRelativeTensorProducts r := by
  obtain rfl : k = 0 := Subsingleton.elim k 0
  obtain ⟨-, t, sq⟩ := h
  rw [RelativeTensorSanity.incl_zero_eq_id_nerve] at sq
  have sq' := sq.paste_horiz (IsPullback.of_hasPullback TypeProd.proj (NDelta.cut.{1} 1))
  rw [Category.id_comp] at sq'
  exact hasGoodRelativeTensorProducts_of_isCompatible_nerveMap sq' TypeProd.isSymmetricMonoidal_proj
    (TypeProd.isCompatibleWithColimitsOfShape_proj _)

variable {K : Type} [Category.{0} K] (v : Fin 3 → K)

/-- **The algebra of chains over `[2]` is composite** exactly when every morphism `v 0 ⟶ v 2` is a
composite through `v 1` and two factorisations differ by moving endomorphisms of `v 1` from one
factor to the other. -/
theorem isComposite_overAlg_iff :
    DeltaAlg.IsComposite (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) DeltaN.two
        (overAlg (I := DeltaN.two) v) ↔
      (∀ q : v 0 ⟶ v 2, ∃ (a : v 0 ⟶ v 1) (b : v 1 ⟶ v 2), a ≫ b = q) ∧
        ∀ (a a' : v 0 ⟶ v 1) (b b' : v 1 ⟶ v 2), a ≫ b = a' ≫ b' →
          Relation.EqvGen (MoveRel v) (a, b) (a', b') := by
  rw [← nonempty_isColimit_chainCocone_iff, ← nonempty_isColimit_pushCocone_iff]
  refine ⟨fun h => (exists_composite_iff (I := DeltaN.two) v _).1
    (h.2.2.2 endPoints), fun h =>
    ⟨isDeltaMonoidal_of_isPullback_cut (IsPullback.of_hasPullback _ _)
      TypeProd.isSymmetricMonoidal_proj, fun k D r hr => hasGoodRelativeTensorProducts_typeProd hr,
      isDeltaAlg_overAlg (I := DeltaN.two) v,
      fun ξ => (exists_composite_iff (I := DeltaN.two) v ξ).2 ?_⟩⟩
  by_cases hξ : DeltaN.IsCellular ξ
  · exact nonempty_isColimit_of_isCellular (I := DeltaN.two) v ξ hξ
  · obtain ⟨h₀, h₁⟩ := DeltaN.ActCell.toOrderHom_eq_of_not_isCellular ξ hξ
    obtain rfl : ξ = endPoints := funext fun k => by
      obtain rfl : k = 0 := Subsingleton.elim k 0
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
      fin_cases i
      · exact h₀
      · exact h₁
    exact h

/-- The value at `(0, 2)` of a composite algebra of chains is a relative tensor product of its
restriction to the cellular objects over `[2]`. -/
theorem exists_isRelativeTensorProduct_of_isComposite
    (h : DeltaAlg.IsComposite (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) DeltaN.two
      (overAlg (I := DeltaN.two) v)) :
    ∃ x : (deltaUnderlying 1 (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) : SSet.{1}) _⦋0⦌,
      IsRelativeTensorProduct (pullback.snd TypeProd.proj (NDelta.cut.{1} 1))
        (nerveMap (DeltaN.cellular.{1} DeltaN.two).ι.op ≫ overAlg (I := DeltaN.two) v) x ∧
      nerveEquiv ((pullback.fst TypeProd.proj (NDelta.cut.{1} 1)).app (op ⦋0⦌) x.1) =
        TypeProd.single.obj (v 0 ⟶ v 2) := by
  obtain ⟨hc⟩ := nonempty_isColimit_chainCocone_iff.2 ((isComposite_overAlg_iff v).1 h)
  obtain ⟨x, hx, hval⟩ := exists_isRelativeTensorProduct (chainCocone v) hc
  exact ⟨x, (nerveMap_comp_overAlg (I := DeltaN.two) v).symm ▸ hx, hval⟩

end FurtherNotions.CompositeChains
