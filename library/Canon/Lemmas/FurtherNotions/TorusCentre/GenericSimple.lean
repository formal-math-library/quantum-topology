/-
Generic representations of the De Concini-Kac form of small dimension are onto.
-/
import Canon.Lemmas.FurtherNotions.TorusCentre.GenericSurjective
import Canon.Lemmas.QuantumGroup.DCK.LCenterBasis
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationLeading
import Canon.Lemmas.RingTheory.LeadingExponent.Azumaya

/-!
# Generic representations of the De Concini–Kac form

Let `l` be the order of `ζ` and `N` the number of positive roots.  A representation of `U_ζ` of
dimension at most `l ^ N` over a field, on which the nonzero elements of the `l`-centre act by
nonzero scalars, is onto and has dimension `l ^ N`.

## Main results

* `QuantumGroup.Uq.span_range_eq_top`
-/

open LeadingExponent Module

namespace QuantumGroup

namespace Uq

universe u v w

variable {I : Type u} [Fintype I] [DecidableEq I] {k : Type v} [Field k] {C : CartanDatum I}
  {ζ : kˣ} {l : ℕ} {K : Type w} [Field K]

/-- **Generic representations of small dimension are onto.** -/
theorem span_range_eq_top (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l) {w : List I}
    (hw : C.IsLongestWord w) {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Nontrivial V] (ρ : deConciniKacSpecialization k C ζ →+* Module.End K V)
    (hρ : ∀ r ∈ deConciniKacSpecialization.lCenter k C ζ w l, r ≠ 0 →
      ∃ μ : K, μ ≠ 0 ∧ ∀ v, ρ r v = μ • v) (hn : finrank K V ≤ l ^ w.length) :
    Submodule.span K (Set.range ρ) = ⊤ ∧ finrank K V = l ^ w.length := by
  have : NeZero l := ⟨by omega⟩
  have hg := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  obtain ⟨b, hb⟩ := exists_basis_specMonomial hC hg hw
  have hlat := isCentralLattice_specMonomial hC hl hodd hd hζ hg hw b hb
  have hlead := isLeadingBasis_specMonomial hC hg hw b hb
  have := hlead.isDomain
  have hcard : (Fintype.card ((Fin w.length → ZMod l) × (I → ZMod l) × (Fin w.length → ZMod l)) :
      k) ≠ 0 := by
    have := hζ.neZero'
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card]
    push_cast
    simp [NeZero.ne]
  obtain ⟨z, hz, hA⟩ :=
    hlat.exists_isAzumaya_tensor.{_, _, _, _, _, w} hlead hcard _ (dckClass_mem_iff hζ w)
  rw [CartanDatum.IsLongestWord.index_dckRadical hodd hd hw, pow_mul'] at hA
  refine FurtherNotions.TorusCentre.span_range_eq_top hA ρ ?_ hn
  -- a multiple of `z` lies in the `l`-centre
  let _ : Algebra (AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)))
      (deConciniKacSpecialization k C ζ) :=
    hlat.latticeHom.toRingHom.toAlgebra' fun p y => (hlat.latticeHom_commute p y).eq
  have : Module.Finite (AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)))
      (deConciniKacSpecialization k C ζ) := by
    classical
    refine ⟨⟨Finset.univ.image fun g => b (dckRep l w g), eq_top_iff.mpr fun y _ => ?_⟩⟩
    rw [← hlat.sum_latticeHom_classCoord_mul y]
    exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ (classCoord b _ _ g y)
      (Submodule.subset_span (by simp))
  obtain ⟨r, hr, a, ha⟩ := (Algebra.IsIntegral.isIntegral (R := AddMonoidAlgebra k
    ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)))
      (z : deConciniKacSpecialization k C ζ)).isAlgebraic.exists_nonzero_dvd
        (mem_nonZeroDivisors_of_ne_zero fun h => hz (Subtype.ext h))
  refine ⟨a, ?_⟩
  rw [← ha]
  refine hρ _ ?_ fun h => hr (hlat.latticeHom_injective (h.trans (map_zero _).symm))
  rw [lCenter_eq_range_latticeHom hC hg hw b hb hlat]
  exact ⟨r, rfl⟩

end Uq

end QuantumGroup
