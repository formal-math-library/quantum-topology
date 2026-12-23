/-
The residue theorem for a function field of one variable over any field.
-/
import Canon.Lemmas.Links3.FunctionField.Finiteness
import Canon.Lemmas.Links3.FunctionField.TateResidue
import Canon.Published3.FunctionField.Residue

/-!
# The residue theorem

Let `K` be a function field of one variable over any field `k`, and let `f dg` be a differential
whose poles are among those of an element `t`.  The elements of `K` that are regular where `t` is
finite are stable under `f` and `g`, so their residue is zero.  Together with the elements that are
regular at the poles of `t` they have finite codimension in `K`, and they meet them in a space of
finite dimension.  So the residue of the latter is zero as well, and it is the sum of the residues
at the poles of `t`.

## Main results

* `Published3.FunctionField.residue_smul_D`: the residue of `f dg` at a place.
* `Published3.FunctionField.finsum_residue_eq_zero`: the residue theorem.
-/

open AlgebraicSet CurveField KaehlerDifferential

namespace Published3.FunctionField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]

/-- The residue at a place is the trace of a commutator on the local ring. -/
theorem residue_smul_D (x : Place k K) (f g : K) :
    residue x (f • D k K g) = CurveField.residue (localRing x) f g := by
  rw [residue, dif_pos (isAlmostStable_localRing x), tateResidue_smul_D]

omit [IsFunctionField k K] in
/-- The residue of `f dg` is zero where `f` and `g` are regular. -/
theorem residue_localRing_eq_zero {x : Place k K} {f g : K} (hf : f ∈ x.ring) (hg : g ∈ x.ring) :
    CurveField.residue (localRing x) f g = 0 :=
  residue_eq_zero_of_stable (fun _ => mul_mem (S := ValuationSubring K) hf)
    fun _ => mul_mem (S := ValuationSubring K) hg

/-- Some element has a pole wherever one of two given elements has one. -/
theorem exists_forall_mem_ring (f g : K) :
    ∃ t : K, ∀ x : Place k K, t ∈ x.ring → f ∈ x.ring ∧ g ∈ x.ring := by
  classical
  obtain ⟨M, hM⟩ := ((finite_poles f).toFinset.image fun x : Place k K =>
    (ord x g).natAbs).exists_le
  refine ⟨f ^ (M + 1) + g, fun x hx => ?_⟩
  suffices hf : f ∈ x.ring from ⟨hf, (add_mem_cancel_left (pow_mem hf _)).1 hx⟩
  by_contra hf
  have h1 : 0 ≤ ord x (f ^ (M + 1) + g) := x.ord_nonneg_iff.2 hx
  have h2 := le_ord_add x (f := f ^ (M + 1) + g) (g := -g)
    (by simpa using fun h : f = 0 => hf (h ▸ zero_mem _))
  have h3 : (ord x g).natAbs ≤ M :=
    hM _ (Finset.mem_image_of_mem _ ((finite_poles f).mem_toFinset.2 hf))
  rw [add_neg_cancel_right, ord_neg, ord_pow, Nat.cast_succ] at h2
  have h4 : ((M : ℤ) + 1) * ord x f ≤ -(M + 1) := by
    have := ord_neg_of_notMem x hf
    nlinarith
  omega

open scoped Classical in
/-- The residue on the elements that are regular at finitely many places is the sum of the
residues at these places. -/
theorem residue_iInf_localRing (P : Finset (Place k K)) (f g : K) :
    IsAlmostStable K (⨅ x ∈ P, localRing x) ∧ CurveField.residue (⨅ x ∈ P, localRing x) f g =
      ∑ x ∈ P, CurveField.residue (localRing x) f g := by
  induction P using Finset.induction_on with
  | empty =>
    have h (r : K) (v) (_ : v ∈ ⨅ x ∈ (∅ : Finset (Place k K)), localRing x) :
        r • v ∈ ⨅ x ∈ (∅ : Finset (Place k K)), localRing x := by simp
    exact ⟨isNearlyStable_of_stable h, residue_eq_zero_of_stable (h f) (h g)⟩
  | insert y P hy ih =>
    have hsup : localRing y ⊔ ⨅ x ∈ P, localRing x = ⊤ := eq_top_iff.2 fun h _ => by
      obtain ⟨u, hu⟩ := exists_forall_sub_mem (insert y P) (Pi.single y h)
      refine Submodule.mem_sup.2 ⟨h - u, ?_, u, ?_, sub_add_cancel h u⟩
      · change h - u ∈ y.ring
        simpa using neg_mem (hu y (Finset.mem_insert_self y P))
      · simp only [Submodule.mem_iInf]
        intro x hx
        change u ∈ x.ring
        simpa [ne_of_mem_of_not_mem hx hy] using hu x (Finset.mem_insert_of_mem hx)
    have h := residue_sup_add_residue_inf (isAlmostStable_localRing y) ih.1 f g
    rw [hsup, residue_eq_zero_of_stable (fun _ _ => Submodule.mem_top)
      fun _ _ => Submodule.mem_top, zero_add, ih.2] at h
    rw [Finset.iInf_insert, Finset.sum_insert hy]
    exact ⟨(isAlmostStable_localRing y).inf ih.1, h⟩

/-- The residues of `f dg` add up to zero. -/
theorem finsum_residue_localRing (f g : K) :
    ∑ᶠ x : Place k K, CurveField.residue (localRing x) f g = 0 := by
  obtain ⟨t, ht⟩ := exists_forall_mem_ring (k := k) f g
  by_cases halg : IsAlgebraic k t
  · exact (finsum_congr fun x => residue_localRing_eq_zero (ht x (mem_ring_of_isAlgebraic x halg)).1
      (ht x (mem_ring_of_isAlgebraic x halg)).2).trans finsum_zero
  set P := (finite_poles (k := k) t).toFinset
  rw [finsum_eq_sum_of_support_subset _ (s := P) fun x hx => (Set.Finite.mem_toFinset _).2
      fun h => hx (residue_localRing_eq_zero (ht x h).1 (ht x h).2),
    ← (residue_iInf_localRing P f g).2]
  set A : Submodule k K := ⨅ x ∈ P, localRing x
  set C : Submodule k K := ⨅ (x : Place k K) (_ : t ∈ x.ring), localRing x
  let R := Algebra.adjoin k {f, g}
  let F : R := ⟨f, Algebra.subset_adjoin (Set.mem_insert f {g})⟩
  let G : R := ⟨g, Algebra.subset_adjoin (Set.mem_insert_of_mem f rfl)⟩
  have hR (x : Place k K) (hx : t ∈ x.ring) {r : K} (hr : r ∈ R) : r ∈ x.ring := by
    induction hr using Algebra.adjoin_induction with
    | mem r h => rcases h with rfl | rfl; exacts [(ht x hx).1, (ht x hx).2]
    | algebraMap c => exact x.algebraMap_mem c
    | add _ _ _ _ h h' => exact add_mem h h'
    | mul _ _ _ _ h h' => exact mul_mem h h'
  have hstab (r : R) (v) (hv : v ∈ C) : r • v ∈ C := by
    simp only [C, Submodule.mem_iInf] at hv ⊢
    exact fun x hx => mul_mem (S := ValuationSubring K) (hR x hx r.2) (hv x hx)
  have hC : IsAlmostStable R C := isNearlyStable_of_stable hstab
  have hA : IsAlmostStable R A := fun r => (residue_iInf_localRing P f g).1 r
  have h := residue_sup_add_residue_inf hC hA F G
  have h1 : CurveField.residue (C ⊔ A) F G = 0 := by
    have hfin : (C ⊔ A).CoFG := by
      convert cofg_iInf_localRing_sup (k := k) halg
      simp [P]
    have := Submodule.CoFG.ker ((C ⊔ A).mkQ ∘ₗ (⊤ : Submodule k K).subtype)
    rw [LinearMap.ker_comp, Submodule.ker_mkQ] at this
    rw [← (residue_eq_of_le le_top (hC.sup hA) F G).2]
    exact residue_eq_zero_of_stable (fun _ _ => Submodule.mem_top) fun _ _ => Submodule.mem_top
  have h2 : CurveField.residue (C ⊓ A) F G = 0 := by
    have := finiteDimensional_globalSections_localRing (k := k) (K := K)
    have hle : C ⊓ A ≤ globalSections localRing := le_iInf fun x => by
      by_cases hx : t ∈ x.ring
      · exact inf_le_left.trans (iInf₂_le x hx)
      · exact inf_le_right.trans (iInf₂_le x ((Set.Finite.mem_toFinset _).2 hx))
    have := Submodule.finiteDimensional_of_le hle
    exact residue_eq_zero_of_finiteDimensional F G
  rw [h1, h2, residue_eq_zero_of_stable (hstab F) (hstab G), zero_add, zero_add] at h
  exact h.symm

/-- **The residue theorem.** A differential has residue zero at almost every place, and its residues
add up to zero. -/
theorem finsum_residue_eq_zero (ω : Ω[K⁄k]) :
    (Function.support fun x : Place k K => residue x ω).Finite ∧
      ∑ᶠ x : Place k K, residue x ω = 0 := by
  have h : ω ∈ Submodule.span K (Set.range (D k K)) := by
    rw [span_range_derivation]
    exact Submodule.mem_top
  induction h using Submodule.closure_induction with
  | zero => simp
  | add ω η _ _ h1 h2 =>
    simp only [map_add]
    refine ⟨(h1.1.union h2.1).subset (Function.support_add _ _), ?_⟩
    rw [finsum_add_distrib h1.1 h2.1, h1.2, h2.2, add_zero]
  | smul_mem f _ h =>
    obtain ⟨g, rfl⟩ := h
    simp only [residue_smul_D]
    refine ⟨((finite_poles f).union (finite_poles g)).subset fun x hx => ?_,
      finsum_residue_localRing f g⟩
    by_contra h
    rw [Set.mem_union, not_or] at h
    exact hx (residue_localRing_eq_zero (not_not.1 h.1) (not_not.1 h.2))

end Published3.FunctionField
