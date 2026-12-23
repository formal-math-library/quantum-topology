/-
When the chains of bimodules in an ordered monoid are already complete.
-/
import Canon.HigherCat.HigherMorita
import Canon.Lemmas.HigherCat.AlgUpleOrderedMonoid
import Canon.Lemmas.HigherCat.DiscreteDouble
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.HigherCat.OrderSpaceAntisymm

/-!
# Higher Morita categories of ordered monoids without invertible bimodules

In an ordered monoid the uple space of composite algebras is the bisimplicial set of chains of
chains of bimodules.  If a bimodule with an inverse is always the identity bimodule of an algebra,
this space is complete in both directions, so the 2-fold Segal space underlying it is a higher
Morita category, with the identity as completion map: then two algebras are equivalent there only
when they are equal.

## Main definitions and results

* `HigherCat.InvertibleBimodulesTrivial M`: every invertible bimodule is an identity bimodule.
* `HigherCat.satisfiesCSS_bimoduleChainSet`: completeness in both directions.
* `HigherCat.isHigherMoritaCategory_underlyingSegal_bimoduleChainSet`: the underlying 2-fold Segal
  space is a higher Morita category.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.MonoidBar

namespace HigherCat

variable (M : Type u) [Monoid M] [PartialOrder M]

/-- In the ordered monoid `M` the only invertible bimodules are the identity bimodules of the
algebras: a bimodule `m` from `a` to `b` with a bimodule `n` back, such that `m * n = a` and
`n * m = b`, has `a = b` and `m = a`. -/
def InvertibleBimodulesTrivial : Prop :=
  ∀ a b m n : M, 1 ≤ a → a * a = a → 1 ≤ b → b * b = b →
    a * m = m → m * b = m → b * n = n → n * a = n → m * n = a → n * m = b → a = b ∧ m = a

variable [MulLeftMono M] [MulRightMono M] {M}

/-- An isomorphism between families of algebras is an identity. -/
theorem AlgFamily.eq_eqToHom_of_isIso (hM : InvertibleBimodulesTrivial M) {P : Type} [Preorder P]
    {a b : AlgFamily M P} (f : a ⟶ b) [IsIso f] : ∃ h : a = b, f = eqToHom h := by
  have key : ∀ t, a.val t = b.val t ∧ f.1 t = a.val t := fun t =>
    hM _ _ _ ((inv f).1 t) (a.one_le t) (a.mul_self t) (b.one_le t) (b.mul_self t)
      (f.2 t).1 (f.2 t).2 ((inv f).2 t).1 ((inv f).2 t).2
      (congrArg (fun g : a ⟶ a => g.1 t) (IsIso.hom_inv_id f))
      (congrArg (fun g : b ⟶ b => g.1 t) (IsIso.inv_hom_id f))
  refine ⟨AlgFamily.ext (OrderHom.ext _ _ (funext fun t => (key t).1)),
    AlgFamily.hom_ext fun t => ?_⟩
  rw [AlgFamily.eqToHom_val]
  exact (key t).2

/-- The chains of chains of bimodules satisfy the completeness condition in both directions. -/
theorem satisfiesCSS_bimoduleChainSet (hM : InvertibleBimodulesTrivial M) (i : Fin 2) :
    SatisfiesCSS (bimoduleChainSet M ⋙ discrete) i := by
  refine (satisfiesCSS_comp_discrete_iff _ i).2 fun k => ?_
  fin_cases i
  · exact IsCompleteSegalSpace.of_iso
      (X := nerve (AlgFamily M (Fin ((zeroAfter (0 : Fin 2) k 1).len + 1))) ⋙ discrete)
      (Functor.isoWhiskerRight ((bimoduleColumnIso M (zeroAfter (0 : Fin 2) k 1).len).symm)
        discrete)
      ((isCompleteSegalSpace_nerve_comp_discrete_iff _).2
        fun _ _ f _ => AlgFamily.eq_eqToHom_of_isIso hM f)
  · have e : orderNerve (BimoduleChain M (zeroAfter (1 : Fin 2) k 0).len) ≅
        (sliceFunctor (1 : Fin 2) (zeroAfter (1 : Fin 2) k)).op ⋙ bimoduleChainSet M :=
      NatIso.ofComponents (fun _ => Iso.refl _) fun θ => ConcreteCategory.hom_ext _ _ fun _ =>
        OrderHom.ext _ _ (funext fun _ => (BimoduleChain.reindex_id _).symm)
    exact IsCompleteSegalSpace.of_iso
      (X := orderNerve (BimoduleChain M (zeroAfter (1 : Fin 2) k 0).len) ⋙ discrete)
      (Functor.isoWhiskerRight e discrete)
      ((isCompleteSegalSpace_orderSpace_iff _).2 fun a b hab hba =>
        Subtype.ext (funext fun i => funext fun j => le_antisymm (hab i j) (hba i j)))

/-- The 2-fold Segal space underlying the chains of chains of bimodules is complete. -/
theorem isCompleteNFoldSegal_underlyingSegal_bimoduleChainSet
    (hM : InvertibleBimodulesTrivial M) :
    IsCompleteNFoldSegal ((underlyingSegal 2).obj (bimoduleChainSet M ⋙ discrete)) :=
  isCompleteNFoldSegal_underlyingSegal_two_comp_discrete _
    (isNUpleSegal_bimoduleChainSet_comp_discrete M) (satisfiesCSS_bimoduleChainSet hM)

/-- Every underlying monoidal infinity-category of an ordered monoid has good relative tensor
products. -/
theorem hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_orderedBar {k : Fin 1} {D : SSet.{u}}
    {r : D ⟶ NDelta.{u} 1} (hr : IsUnderlyingMonoidal (orderedBarProj M) k r) :
    HasGoodRelativeTensorProducts r := by
  obtain ⟨-, t, sq⟩ := id hr
  exact hasGoodRelativeTensorProducts_of_isPullback_orderedBarProj sq
    (isDeltaMonoidal_of_isUnderlyingMonoidal_one hr)

/-- Without invertible bimodules other than identities, the 2-fold Segal space underlying the
chains of chains of bimodules is a higher Morita category of the ordered monoid. -/
theorem isHigherMoritaCategory_underlyingSegal_bimoduleChainSet
    (hM : InvertibleBimodulesTrivial M) :
    IsHigherMoritaCategory (orderedBarProj M)
      ((underlyingSegal 2).obj (bimoduleChainSet M ⋙ discrete)) :=
  ⟨isDeltaMonoidal_orderedBarProj M,
    fun _ _ _ hr => hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_orderedBar hr,
    bimoduleChainSet M ⋙ discrete, 𝟙 _, isAlgUple_bimoduleChainSet M,
    isCompletion_id_hom (isCompleteNFoldSegal_underlyingSegal_bimoduleChainSet hM)⟩

end HigherCat
