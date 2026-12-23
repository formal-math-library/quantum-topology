import Canon.Lemmas.ClassicalLanglands.CurveField.Residue.Place
import Canon.Published3.FunctionField.Residue
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.RingTheory.Unramified.Field

/-!
# Regular differentials

In the proofs a differential is regular at a place of a curve over an algebraically closed field if
its multiples by regular functions have no residue there.  These are the official regular
differentials, the sums of `a db` with regular functions `a` and `b`.

## Main results

* `regularForms_eq`: the differentials that are regular at a place.
-/

open AlgebraicSet KaehlerDifferential IntermediateField

namespace Published3.Links.RegularForms

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CurveField.IsCurveField k K]

/-- The differentials of a function field of one variable over a perfect field form a line. -/
theorem exists_span_D_eq_top [PerfectField k] : ∃ t : K, Submodule.span K {D k K t} = ⊤ := by
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  obtain ⟨t, rfl⟩ : ∃ t, s = {t} := by
    have h := hs.cardinalMk_eq_trdeg
    rw [CurveField.IsCurveField.trdeg_eq_one] at h
    exact Finset.card_eq_one.1 (by simpa using h)
  rw [Finset.coe_singleton] at hsep
  have := Algebra.FormallyUnramified.of_isSeparable k⟮t⟯ K
  set N := Submodule.span K {D k K t}
  have ht : D k K t ∈ N := Submodule.mem_span_singleton_self _
  -- the differentials over `k(t)` are multiples of `dt`
  have h (η : Ω[k⟮t⟯⁄k]) : map k k k⟮t⟯ K η ∈ N := by
    have hη : η ∈ Submodule.span k⟮t⟯ (Set.range (D k k⟮t⟯)) :=
      span_range_derivation k k⟮t⟯ ▸ Submodule.mem_top
    induction hη using Submodule.span_induction with
    | mem η hη =>
      obtain ⟨a, rfl⟩ := hη
      obtain ⟨p, q, hpq⟩ := (mem_adjoin_simple_iff k (a : K)).1 a.2
      rw [map_D, algebraMap_apply, hpq, Derivation.leibniz_div, Derivation.map_aeval,
        Derivation.map_aeval]
      exact N.smul_mem _ (sub_mem (N.smul_mem _ (N.smul_mem _ ht))
        (N.smul_mem _ (N.smul_mem _ ht)))
    | zero => rw [map_zero]; exact zero_mem N
    | add η ω _ _ hη hω => rw [map_add]; exact add_mem hη hω
    | smul a η _ hη => rw [map_smul, ← algebraMap_smul K a]; exact N.smul_mem _ hη
  refine ⟨t, eq_top_iff.2 fun ω _ => ?_⟩
  obtain ⟨x, rfl⟩ : ω ∈ LinearMap.range (mapBaseChange k k⟮t⟯ K) := by
    rw [range_mapBaseChange]
    exact Subsingleton.elim _ _
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem N
  | tmul b η => rw [mapBaseChange_tmul]; exact N.smul_mem b (h η)
  | add x y hx hy => rw [map_add]; exact add_mem (hx trivial) (hy trivial)

variable [IsAlgClosed k]

/-- **The differentials that are regular at a place.** -/
theorem regularForms_eq (x : Place k K) :
    CurveField.regularForms x = Published3.FunctionField.regularForms x := by
  refine le_antisymm (fun ω hω => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨π, -, hπ⟩ := CurveField.exists_ord_eq_one x
    obtain ⟨f, rfl⟩ : ∃ f : K, f • D k K π = ω := by
      obtain ⟨t, ht⟩ := exists_span_D_eq_top (k := k) (K := K)
      have h (η : Ω[K⁄k]) := Submodule.mem_span_singleton.1 (ht ▸ Submodule.mem_top : η ∈ _)
      obtain ⟨a, ha⟩ := h (D k K π)
      obtain ⟨b, hb⟩ := h ω
      have ha0 : a ≠ 0 := fun h0 =>
        CurveField.D_ne_zero_of_ord_eq_one x hπ (by rw [← ha, h0, zero_smul])
      exact ⟨b / a, by rw [← ha, ← hb, smul_smul, div_mul_cancel₀ b ha0]⟩
    exact Submodule.subset_span ⟨f, (CurveField.smul_D_mem_regularForms_iff x hπ f).1 hω, π,
      CurveField.mem_ring_of_ord_nonneg x (by omega), rfl⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact CurveField.smul_mem_regularForms ha (CurveField.D_mem_regularForms hb)

end Published3.Links.RegularForms
