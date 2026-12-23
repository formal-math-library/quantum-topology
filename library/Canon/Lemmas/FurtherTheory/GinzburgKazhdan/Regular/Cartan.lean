/-
Regular elements of a semisimple Lie algebra lie in Cartan subalgebras.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.NilpotentConjugate
import Canon.Lemmas.Lie.Cohomology.Whitehead
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Lie.Rank

/-!
# Regular elements and Cartan subalgebras

The elements killed by a power of the bracket with a regular element form a Cartan subalgebra, so
in a semisimple Lie algebra a regular element is conjugate into any given root-spanned subspace.

## Main results

* `FurtherTheory.isCartanSubalgebra_engel`: the Cartan subalgebra of a regular element.
* `FurtherTheory.exists_apply_mem_of_isRegular`: conjugacy.
-/

noncomputable section

open Module LieAlgebra

namespace FurtherTheory

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- The generalised centraliser of a regular element is a Cartan subalgebra. -/
theorem isCartanSubalgebra_engel [Infinite K] {x : L} (hx : IsRegular K x) :
    (LieSubalgebra.engel K x).IsCartanSubalgebra := by
  refine ⟨LieSubalgebra.isNilpotent_of_forall_le_engel (LieSubalgebra.engel K x) fun y hy ↦ ?_,
    LieSubalgebra.normalizer_engel _ _⟩
  refine engel_isBot_of_isMin (Cardinal.natCast_le_aleph0.trans (Cardinal.infinite_iff.1 ‹_›))
    (LieSubalgebra.engel K x)
    ⟨LieSubalgebra.engel K x, x, LieSubalgebra.self_mem_engel _ _, rfl⟩ le_rfl ?_
    ⟨LieSubalgebra.engel K y, y, hy, rfl⟩
  rintro ⟨_, z, hz, rfl⟩ hzx
  refine (LieSubalgebra.toSubmodule_injective
    (Submodule.eq_of_le_of_finrank_le hzx ?_)).ge
  exact ((isRegular_iff_finrank_engel_eq_rank K x).1 hx).trans_le (rank_le_finrank_engel K z)

variable [CharZero K] [IsAlgClosed K] [IsKilling K L]

/-- A regular element of a semisimple Lie algebra lies in a root-spanned subspace. -/
theorem exists_isRootSpanned_of_isRegular {x : L} (hx : IsRegular K x) :
    ∃ (c : Submodule K L) (m : ℕ) (e : Fin m → L) (α : Fin m → Dual K c),
      IsRootSpanned c e α ∧ x ∈ c := by
  have := isCartanSubalgebra_engel hx
  have hs : (ad K L x).IsSemisimple :=
    IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra (LieSubalgebra.self_mem_engel K x)
  have hx' : x ∈ derivedSeries K L 1 :=
    IsKilling.derivedSeries_one_eq_top K L ▸ LieSubmodule.mem_top x
  have hinv : (derivedSeries K L 1).toSubmodule ∈ (ad K L x).invtSubmodule :=
    fun y hy ↦ (derivedSeries K L 1).lie_mem hy
  exact exists_isRootSpanned_mem (K := K) (L := L)
    (by rw [HasTrivialRadical.radical_eq_bot, center_eq_bot]) (s := ⟨x, hx'⟩)
    (hs.restrict hinv)

variable {Γ : Type*} [Group Γ] {ρ : Representation K Γ L} {c : Submodule K L} {m : ℕ}
  {e : Fin m → L} {α : Fin m → Dual K c}

/-- A regular element is conjugate into each root-spanned subspace. -/
theorem exists_apply_mem_of_isRegular (hexp : HasExponentials ρ)
    (hρ : ∀ g x y, ρ g ⁅x, y⁆ = ⁅ρ g x, ρ g y⁆) (hc : IsRootSpanned c e α) {x : L}
    (hx : IsRegular K x) : ∃ g, ρ g x ∈ c := by
  obtain ⟨c', m', e', α', hc', hxc⟩ := exists_isRootSpanned_of_isRegular hx
  obtain ⟨g, hg⟩ := hc'.exists_map_eq hexp hρ hc
  exact ⟨g, hg x hxc⟩

end FurtherTheory

end
