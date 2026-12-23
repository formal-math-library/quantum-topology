import Canon.InfinityCat.TensorPresentable
import Canon.Lemmas.FoundationalLemmas.TensorPresentable.SmallShapes
import Canon.Lemmas.InfinityCat.FiniteChainPresentable

/-!
# Finite chains under addition are ⊗-presentable

Let `L` be a finite linearly ordered commutative monoid whose least element is absorbing.  Addition
in `L` then preserves all least upper bounds, that of the empty set included, and each element under
the least upper bound of a nonempty set lies under a member.  So the finite families of elements of
`L`, to be added up, are a ⊗-presentable symmetric monoidal infinity-category relative to every
uncountable regular cardinal.

## Main results

* `InfinityCat.SumFam.isTensorPresentable_of_finite`
-/

universe w u

open CategoryTheory SSet Simplicial
open FoundationalLemmas.TensorPresentable
open scoped Cardinal

namespace InfinityCat.SumFam

variable {L : Type u} [AddCommMonoid L] [LinearOrder L] [IsOrderedAddMonoid L] [Finite L]

omit [AddCommMonoid L] [IsOrderedAddMonoid L] in
/-- In a finite chain the least upper bound of a nonempty set belongs to it. -/
theorem mem_of_isLUB_of_finite {S : Set L} {b : L} (hS : S.Nonempty) (hb : IsLUB S b) : b ∈ S := by
  obtain ⟨m, hm⟩ := S.toFinite.exists_maximal hS
  exact (IsGreatest.isLUB ⟨hm.1, fun x hx => (le_total x m).elim id (hm.2 hx)⟩).unique hb ▸ hm.1

variable [OrderBot L]

omit [AddCommMonoid L] [IsOrderedAddMonoid L] in
/-- Every set in a finite chain has a least upper bound. -/
theorem exists_isLUB_of_finite (S : Set L) : ∃ b, IsLUB S b := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨⊥, isLUB_empty⟩
  · obtain ⟨m, hm⟩ := S.toFinite.exists_maximal hS
    exact ⟨m, IsGreatest.isLUB ⟨hm.1, fun x hx => (le_total x m).elim id (hm.2 hx)⟩⟩

/-- If the least element is absorbing, addition preserves least upper bounds. -/
theorem isLUB_add_of_finite (h : ∀ a : L, a + ⊥ = ⊥) (a : L) {S : Set L} {b : L}
    (hb : IsLUB S b) : IsLUB ((a + ·) '' S) (a + b) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · obtain rfl : b = ⊥ := hb.unique isLUB_empty
    simp [h]
  · refine IsGreatest.isLUB ⟨⟨b, mem_of_isLUB_of_finite hS hb, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact add_le_add le_rfl (hb.1 hx)

/-- **A finite chain with an absorbing least element is ⊗-presentable** under addition. -/
theorem isTensorPresentable_of_finite (h : ∀ a : L, a + ⊥ = ⊥) {κ : Cardinal.{w}}
    (hκ : κ.IsRegular) (h₀ : ℵ₀ < κ) :
    SymmetricMonoidalInfinityCategory.IsTensorPresentable κ ⟨_, proj L, inferInstance⟩ := by
  have hprime : ∀ (x : L) (S : Set L) (b : L), S.Nonempty → IsLUB S b → x ≤ b → ∃ y ∈ S, x ≤ y :=
    fun x S b hS hb hx => ⟨b, mem_of_isLUB_of_finite hS hb, hx⟩
  refine ⟨hκ, h₀, ⟨exists_isColimitCocone_of_iso SumTensor.underlyingIso.symm fun K _ p =>
    (NerveColimit.exists_isColimitCocone_iff p).2 (exists_isLUB_of_finite _),
    exists_small_isWeakEquivalence_homSpace_of_iso SumTensor.underlyingIso.symm
      fun a b => exists_small_isWeakEquivalence_homSpace_nerve a b,
    exists_generators_of_iso SumTensor.underlyingIso.symm ?_⟩, fun V G hG K _ p c hc => ?_⟩
  · refine ⟨Set.univ, ?_, fun s _ => ?_, fun x => ?_⟩
    · have : Finite ((nerve L) _⦋0⦌) := .of_injective _ nerveEquiv.injective
      exact Countable.toSmall _
    · obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective s
      exact isCardinalCompact_nerve_of_exists_le y (hprime y) h₀.le
    · let q : (Δ[0] : SSet.{u}) ⟶ nerve L := const x
      have hr : (Set.range fun k : (Δ[0] : SSet.{u}) _⦋0⦌ => nerveEquiv (q.app _ k)) =
          {nerveEquiv x} := by
        ext y
        constructor
        · rintro ⟨k, rfl⟩
          exact congrArg nerveEquiv (InitialVertex.const_app_zero x k)
        · rintro rfl
          exact ⟨stdSimplex.obj₀Equiv.symm 0,
            congrArg nerveEquiv (InitialVertex.const_app_zero x _)⟩
      obtain ⟨c, hc⟩ := (exists_coconeApex_eq_nerve_iff q (nerveEquiv x)).2
        (by rw [hr]; exact isLUB_singleton.1)
      exact ⟨Δ[0], fun _ => Countable.toSmall _, q, c, isCardinalFiltered_point _,
        fun _ => trivial,
        (isColimitCocone_nerve_iff_isLUB q c).2 (by rw [hr, hc]; exact isLUB_singleton),
        nerveEquiv.injective hc⟩
  · rw [SumTensor.eq_of_isTensorFunctor hG]
    refine (mapsToColimit_of_isIso _ hc).comp fun c' hc' => MapsToColimit.comp ?_
      fun c'' hc'' => mapsToColimit_of_isIso _ hc''
    rw [mapsToColimit_nerve_iff_isLUB]
    have h' := isLUB_add_of_finite h (SumTensor.val V)
      ((isColimitCocone_nerve_iff_isLUB _ c').1 hc')
    rw [← Set.range_comp] at h'
    exact h'

end InfinityCat.SumFam
