/-
The representation of a simple Lie algebra of the highest short root.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.SmallCharacters
import Canon.Lemmas.FurtherProofs.LevelVacua.WeightMultiplicity
import Canon.Lemmas.RootSystem.MarkTwoThree

/-!
# The representation of the highest short root

Let `V` be the irreducible representation of a simple complex Lie algebra whose highest weight is
the highest short root.  Its weights are zero and the short roots; the latter have multiplicity one
and the former that of the number of short simple roots.

## Main results

* `LieAlgebra.Basis.finrank_weightVectors_shortRoot`: the multiplicities.
* `LieAlgebra.Basis.exists_linearIndepOn_shortRoot`: the images of the weight spaces of `-α i` under
  the `e i`, for the short simple roots `α i`, are independent lines.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open Module QuantumGroup

namespace LieAlgebra.Basis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  [IsKilling ℂ g] [FiniteDimensional ℂ g] {H : LieSubalgebra ℂ g} {b : LieAlgebra.Basis ι H}
  {C : CartanDatum ι} {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {R : g →ₗ⁅ℂ⁆ Module.End ℂ V}

section ShortRoot

variable (hC : C.IsSimple) (hA : ∀ i j, b.A i j = C.cartan j i)
  (hR : ∀ S : Submodule ℂ V, (∀ x, ∀ u ∈ S, R x u ∈ S) → S = ⊥ ∨ S = ⊤) {v : V} (hv : v ≠ 0)
  (he : ∀ i, R (b.e i) v = 0) (hw : v ∈ b.weightVectors R (C.toWeight C.highestShortRoot))

include hC hA hR hv he hw

open Classical in
/-- The multiplicities of the weights. -/
theorem finrank_weightVectors_shortRoot (μ : ι → ℤ) :
    (finrank ℂ (b.weightVectors R μ) : ℤ) =
      if μ = 0 then ((Finset.univ.filter fun i => Pi.single i 1 ∈ C.shortRoots).card : ℤ)
      else if ∃ β ∈ C.shortRoots, μ = C.toWeight β then 1 else 0 := by
  rw [b.finrank_weightVectors hA hR hv (hC.1.toWeight_highestShortRoot_nonneg C hC.2.1) he hw,
    hC.coeff_weylCharacter_highestShortRoot]

/-- A weight with a pairing below `-1` with the coroot of a root is the negative of this root. -/
theorem eq_neg_of_weightVectors_ne_bot {μ α : ι → ℤ} (hμ : b.weightVectors R μ ≠ ⊥)
    (hα : α ∈ C.roots) (h : C.corootPairing α μ ≤ -2) :
    α ∈ C.shortRoots ∧ μ = -C.toWeight α := by
  have h1 := finrank_weightVectors_shortRoot hC hA hR hv he hw μ
  split_ifs at h1 with h2 h3
  · rw [h2, C.corootPairing_eq_sum_of_mem_roots hα] at h
    simp at h
  · obtain ⟨β, hβ, rfl⟩ := h3
    have h4 : β = -α := by
      by_contra h4
      have := CartanDatum.neg_one_le_corootPairing_toWeight hC.1 hβ hα h4
      omega
    rw [h4] at hβ ⊢
    exact ⟨CartanDatum.neg_mem_shortRoots.1 hβ, C.toWeight_neg α⟩
  · exact absurd (Submodule.finrank_eq_zero.1 (by exact_mod_cast h1)) hμ

/-- The zero weight space is spanned by the images of the weight spaces of the negatives of the
simple roots. -/
theorem weightVectors_zero_le :
    b.weightVectors R 0 ≤ ⨆ i, (b.weightVectors R (-b.A i)).map (R (b.e i)) := by
  have hA0 (i : ι) : b.A i ≠ 0 := fun h => by
    have h1 := congrFun h i
    rw [hA, C.cartan_diag] at h1
    exact two_ne_zero h1
  have hf (i j : ι) : ⁅b.h j, b.f i⁆ = (-b.A i) j • b.f i := b.lie_h_f i j
  set M := ⨆ i, (b.weightVectors R (-b.A i)).map (R (b.e i)) with hM
  set N := ⨆ (μ) (_ : μ ≠ 0), b.weightVectors R μ with hN
  have hMi (i : ι) {z : V} (hz : z ∈ b.weightVectors R (-b.A i)) : R (b.e i) z ∈ M :=
    Submodule.mem_iSup_of_mem i ⟨z, hz, rfl⟩
  have hNμ {μ : ι → ℤ} (hμ : μ ≠ 0) {z : V} (hz : z ∈ b.weightVectors R μ) : z ∈ N :=
    Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hz)
  have hM0 : M ≤ b.weightVectors R 0 := iSup_le fun i => by
    rintro _ ⟨z, hz, rfl⟩
    simpa using apply_mem_weightVectors (b.lie_h_e i) hz
  have hmove {y : g} {m : ι → ℤ} (hy : ∀ i, ⁅b.h i, y⁆ = m i • y) (hm : m ≠ 0)
      (h : ∀ z ∈ b.weightVectors R (-m), R y z ∈ M) : ∀ u ∈ M ⊔ N, R y u ∈ M ⊔ N := by
    change M ⊔ N ≤ (M ⊔ N).comap (R y)
    refine sup_le (fun z hz => Submodule.mem_sup_right (hNμ hm ?_)) (iSup₂_le fun μ hμ z hz => ?_)
    · simpa using apply_mem_weightVectors hy (hM0 hz)
    · by_cases h0 : μ + m = 0
      · exact Submodule.mem_sup_left (h z (eq_neg_of_add_eq_zero_left h0 ▸ hz))
      · exact Submodule.mem_sup_right (hNμ h0 (apply_mem_weightVectors hy hz))
  have hlow (i : ι) (z : V) (hz : z ∈ b.weightVectors R (-(-b.A i))) : R (b.f i) z ∈ M := by
    rw [neg_neg] at hz
    have h1 : R (b.e i) z = 0 := by
      refine (Submodule.eq_bot_iff _).1 (not_not.1 fun h => hA0 i ?_) _
        (apply_mem_weightVectors (b.lie_h_e i) hz)
      have h2 := (eq_neg_of_weightVectors_ne_bot hC hA hR hv he hw h
        (CartanDatum.neg_mem_roots (C.single_mem_roots i)) ?_).2
      · rw [C.toWeight_neg, neg_neg, C.toWeight_single,
          show C.simpleRoot i = b.A i from funext fun j => (hA i j).symm] at h2
        simpa using h2
      · rw [C.corootPairing_neg_of_mem_roots (C.single_mem_roots i), C.corootPairing_single_left,
          Pi.add_apply, hA, C.cartan_diag]
        norm_num
    have h2 : R (b.f i) z ∈ b.weightVectors R 0 := by
      simpa using apply_mem_weightVectors (hf i) hz
    have h3 : R (b.e i) (R (b.f i) (R (b.f i) z)) = (2 : ℂ) • R (b.f i) z := by
      rw [apply_apply, apply_apply (b.e i) (b.f i) z, (b.sl2 i).lie_e_f, h1,
        mem_weightVectors.1 h2 i, mem_weightVectors.1 hz i, hA, C.cartan_diag]
      simp
    rw [← M.smul_mem_iff (two_ne_zero (α := ℂ)), ← h3]
    exact hMi i (by simpa using apply_mem_weightVectors (hf i) h2)
  have htop : M ⊔ N = ⊤ := by
    refine (hR _ (apply_mem_of_forall (fun i => hmove (b.lie_h_e i) (hA0 i) fun z => hMi i)
      fun i => hmove (hf i) (neg_ne_zero.2 (hA0 i)) (hlow i))).resolve_left fun h => hv ?_
    refine (Submodule.mem_bot ℂ).1 (h ▸ Submodule.mem_sup_right (hNμ (fun h0 => ?_) hw))
    exact CartanDatum.ne_zero_of_mem_roots (hC.1.isGreatest_highestShortRoot hC.2.1).1.1
      (hC.1.toWeight_injective (h0.trans C.toWeight_zero.symm))
  have h := sup_inf_assoc_of_le N hM0
  rw [htop, top_inf_eq, inf_comm, (iSupIndep_weightVectors (b := b) (R := R) 0).eq_bot,
    sup_bot_eq] at h
  exact h.le

/-- The weight space of a short root is spanned by each of its vectors. -/
theorem weightVectors_eq_span {β : ι → ℤ} (hβ : β ∈ C.shortRoots) {z : V}
    (hz : z ∈ b.weightVectors R (C.toWeight β)) (hz0 : z ≠ 0) :
    b.weightVectors R (C.toWeight β) = Submodule.span ℂ {z} := by
  have h1 := finrank_weightVectors_shortRoot hC hA hR hv he hw (C.toWeight β)
  rw [if_neg fun h => CartanDatum.ne_zero_of_mem_roots hβ.1
    (hC.1.toWeight_injective (h.trans C.toWeight_zero.symm)), if_pos ⟨β, hβ, rfl⟩] at h1
  refine (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hz) ?_).symm
  rw [finrank_span_singleton hz0]
  exact_mod_cast h1.symm

/-- The images of the weight spaces of the negatives of the simple roots that are short are
independent lines. -/
theorem exists_linearIndepOn_shortRoot :
    ∃ u : ι → V, LinearIndepOn ℂ u {i | Pi.single i 1 ∈ C.shortRoots} ∧
      ∀ i, Pi.single i 1 ∈ C.shortRoots →
        (b.weightVectors R (-b.A i)).map (R (b.e i)) = Submodule.span ℂ {u i} := by
  classical
  have hsimple (i : ι) : -b.A i = C.toWeight (-Pi.single i 1) := by
    rw [C.toWeight_neg, C.toWeight_single]
    exact congrArg _ (funext fun j => hA i j)
  have hz (i : ι) : ∃ z, (Pi.single i 1 ∈ C.shortRoots →
      b.weightVectors R (-b.A i) = Submodule.span ℂ {z}) ∧
      (Pi.single i 1 ∉ C.shortRoots → b.weightVectors R (-b.A i) = ⊥) := by
    have h1 := finrank_weightVectors_shortRoot hC hA hR hv he hw (-b.A i)
    rw [hsimple] at h1 ⊢
    rw [if_neg fun h => CartanDatum.ne_zero_of_mem_roots
      (CartanDatum.neg_mem_roots (C.single_mem_roots i))
      (hC.1.toWeight_injective (h.trans C.toWeight_zero.symm))] at h1
    by_cases hi : Pi.single i 1 ∈ C.shortRoots
    · have hi' := CartanDatum.neg_mem_shortRoots.2 hi
      rw [if_pos ⟨_, hi', rfl⟩] at h1
      obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (p := b.weightVectors R (C.toWeight (-Pi.single i 1))) fun h => by
          rw [h, finrank_bot] at h1
          exact absurd h1 (by norm_num)
      exact ⟨z, fun _ => weightVectors_eq_span hC hA hR hv he hw hi' hz hz0, fun h => absurd hi h⟩
    · refine ⟨0, fun h => absurd h hi, fun _ => Submodule.finrank_eq_zero.1 ?_⟩
      rw [if_neg] at h1
      · exact_mod_cast h1
      · rintro ⟨β, hβ, h⟩
        exact hi (CartanDatum.neg_mem_shortRoots.1 (hC.1.toWeight_injective h ▸ hβ))
  choose z hz hz' using hz
  refine ⟨fun i => R (b.e i) (z i), ?_, fun i hi => by
    rw [hz i hi, Submodule.map_span, Set.image_singleton]⟩
  rw [LinearIndepOn, linearIndependent_iff_card_le_finrank_span]
  have h1 := finrank_weightVectors_shortRoot hC hA hR hv he hw 0
  rw [if_pos rfl] at h1
  have h2 : b.weightVectors R 0 ≤ Submodule.span ℂ (Set.range
      fun i : {i | Pi.single i 1 ∈ C.shortRoots} => R (b.e i) (z i)) := by
    refine (weightVectors_zero_le hC hA hR hv he hw).trans (iSup_le fun i => ?_)
    by_cases hi : Pi.single i 1 ∈ C.shortRoots
    · rw [hz i hi, Submodule.map_span, Set.image_singleton, Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    · rw [hz' i hi, Submodule.map_bot]
      exact bot_le
  have h3 := Submodule.finrank_mono h2
  rw [Set.finrank]
  refine le_trans ?_ h3
  rw [Fintype.card_subtype]
  exact_mod_cast h1.ge

end ShortRoot

end LieAlgebra.Basis
