/-
The fusion forms of the small representations of a simple Lie algebra.
-/
import Canon.Lemmas.FurtherProofs.AffineModules.Mark
import Canon.Lemmas.FurtherProofs.LevelVacua.FusionKernel
import Canon.Lemmas.FurtherProofs.LevelVacua.ShortRootModule

/-!
# The fusion forms of the small representations

Let `V` be an irreducible representation of a simple complex Lie algebra whose highest weight is
minuscule or the highest short root, and `x`, `y` weights of level `K`.  The fusion kernel of `x`
and `y` is zero, except for `x = y` and the highest short root: then it is the sum of a line for
every short simple root at whose coroot `x` is zero and, if all roots have the same length, one for
the affine coroot.  So the number of the fusion forms is the multiplicity of the weight `y - x`, or
for `x = y` that of zero minus the number of these lines.

## Main results

* `LieAlgebra.AffineDatum.finrank_fusionForms_minuscule`
* `LieAlgebra.AffineDatum.finrank_fusionForms_highestShortRoot`
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open Module QuantumGroup

namespace LieAlgebra.AffineDatum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {D : AffineDatum ι g} {C : CartanDatum ι} {K : ℕ} {x y : D.Label K}

omit [DecidableEq ι] in
private theorem eq_of_sub_eq_zero (h : (fun j => (y.1 j : ℤ) - x.1 j) = 0) : y = x :=
  Subtype.ext (funext fun j => by exact_mod_cast sub_eq_zero.1 (congrFun h j))

omit [DecidableEq ι] in
/-- The value at the affine coroot of the weights on which the power of the highest root vector
acts. -/
theorem sum_comark_mul_sub_mark : ∑ i, (D.comark i : ℤ) *
    ((fun j => (y.1 j : ℤ) - x.1 j) - (x.coord none + 1) • D.mark) i =
      -(x.coord none + y.coord none + 2) := by
  have h (w : D.Label K) : ∑ i, (D.comark i : ℤ) * w.1 i = K - w.coord none := by
    rw [Label.coord, Nat.cast_sub w.2]
    push_cast
    ring
  simp only [Pi.sub_apply, Pi.smul_apply, mul_sub, Finset.sum_sub_distrib, h x, h y,
    mul_smul_comm, ← Finset.smul_sum, D.sum_comark_mul_mark]
  rw [nsmul_eq_mul]
  push_cast
  ring

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {R : g →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- The fusion kernel is zero when the pairings of the weights with the coroots are at least
`-1`. -/
theorem fusionKernel_eq_bot (hC : C.IsFiniteType) (hI : C.IsIndecomposable)
    (hA : ∀ i j, D.gen.A i j = C.cartan j i) (hcm : D.comark = C.comark)
    (h : ∀ μ, D.gen.weightVectors R μ ≠ ⊥ → ∀ α ∈ C.roots, -1 ≤ C.corootPairing α μ) :
    fusionKernel R x y = ⊥ := by
  have h1 (i : ι) : D.gen.weightVectors R ((fun j => (y.1 j : ℤ) - x.1 j) -
      (y.1 i + 1) • D.gen.A i) = ⊥ := by
    by_contra h0
    have h1 := h _ h0 _ (C.single_mem_roots i)
    rw [C.corootPairing_single_left, Pi.sub_apply, Pi.smul_apply, hA, C.cartan_diag,
      nsmul_eq_mul] at h1
    push_cast at h1
    omega
  have h2 : D.gen.weightVectors R ((fun j => (y.1 j : ℤ) - x.1 j) -
      (x.coord none + 1) • D.mark) = ⊥ := by
    by_contra h0
    have h1 := h _ h0 _ (hC.isGreatest_highestRoot hI).1
    rw [C.corootPairing_highestRoot_eq_sum_comark, ← hcm, sum_comark_mul_sub_mark] at h1
    omega
  rw [fusionKernel, h2, Submodule.map_bot, sup_bot_eq, iSup_eq_bot]
  exact fun i => by rw [h1, Submodule.map_bot]

variable [LieAlgebra.IsSimple ℂ g] [FiniteDimensional ℂ g] [FiniteDimensional ℂ V]

open Classical in
/-- **The fusion with a minuscule module.** -/
theorem finrank_fusionForms_minuscule (hC : C.IsSimple) (hA : ∀ i j, D.gen.A i j = C.cartan j i)
    (hcm : D.comark = C.comark)
    (hR : ∀ S : Submodule ℂ V, (∀ x, ∀ u ∈ S, R x u ∈ S) → S = ⊥ ∨ S = ⊤) {v : V} (hv : v ≠ 0)
    (he : ∀ i, R (D.gen.e i) v = 0) {i : ι}
    (hi : C.corootPairing C.highestShortRoot (Pi.single i 1) = 1)
    (hw : v ∈ D.gen.weightVectors R (Pi.single i 1)) :
    (finrank ℂ (fusionForms R x y) : ℤ) =
      if ∃ w ∈ C.weylGroup, (fun j => (y.1 j : ℤ) - x.1 j) = w (Pi.single i 1) then 1 else 0 := by
  have hdim (μ : ι → ℤ) := D.gen.finrank_weightVectors hA hR hv (C.isDominant_single i) he hw μ
  simp only [hC.coeff_weylCharacter_minuscule hi] at hdim
  have h := finrank_fusionForms (x := x) (y := y) (Basis.iSup_weightVectors_eq_top hR hv hw)
  rw [fusionKernel_eq_bot hC.1 hC.2.1 hA hcm fun μ hμ α hα => ?_, finrank_bot, add_zero] at h
  · rw [h, hdim]
  · have h1 := hdim μ
    split_ifs at h1 with h2
    · obtain ⟨w, hw, rfl⟩ := h2
      have h3 := hC.corootPairing_apply_le_highestShortRoot (C.isDominant_single i) hw
        (CartanDatum.neg_mem_roots hα)
      rw [C.corootPairing_neg_of_mem_roots hα, hi] at h3
      omega
    · exact absurd (Submodule.finrank_eq_zero.1 (by exact_mod_cast h1)) hμ

section ShortRoot

variable (hC : C.IsSimple) (hA : ∀ i j, D.gen.A i j = C.cartan j i) (hcm : D.comark = C.comark)
  (hR : ∀ S : Submodule ℂ V, (∀ x, ∀ u ∈ S, R x u ∈ S) → S = ⊥ ∨ S = ⊤) {v : V} (hv : v ≠ 0)
  (he : ∀ i, R (D.gen.e i) v = 0)
  (hw : v ∈ D.gen.weightVectors R (C.toWeight C.highestShortRoot))

include hC hA hcm hR hv he hw

/-- The lines in the zero weight space of which the fusion kernels are the sums. -/
theorem exists_linearIndepOn :
    ∃ u : ι → V, LinearIndepOn ℂ u {i | Pi.single i 1 ∈ C.shortRoots} ∧
      (∀ i, Pi.single i 1 ∈ C.shortRoots →
        (D.gen.weightVectors R (-D.gen.A i)).map (R (D.gen.e i)) = Submodule.span ℂ {u i}) ∧
      (C.highestRoot ∈ C.shortRoots →
        (D.gen.weightVectors R (-D.mark)).map (R D.E) =
          Submodule.span ℂ {∑ i, D.comark i • u i}) := by
  by_cases hθ : C.highestRoot ∈ C.shortRoots
  · have hφ : C.highestRoot = C.highestShortRoot :=
      le_antisymm ((hC.1.isGreatest_highestShortRoot hC.2.1).2 hθ)
        ((hC.1.isGreatest_highestRoot hC.2.1).2 (hC.1.isGreatest_highestShortRoot hC.2.1).1.1)
    have hmark := mark_eq_toWeight hC.1 hC.2.1 hA hcm
    have hE : D.E ≠ 0 := fun h => by simpa [h] using D.form_E_F
    have hF : D.F ≠ 0 := fun h => by simpa [h] using D.form_E_F
    have had (S : Submodule ℂ g) (hS : ∀ x, ∀ u ∈ S, ad ℂ g x u ∈ S) : S = ⊥ ∨ S = ⊤ :=
      (LieAlgebra.IsSimple.eq_bot_or_eq_top ({ S with
        lie_mem := fun {x u} hu => hS x u hu } : LieIdeal ℂ g)).imp
        (congrArg LieSubmodule.toSubmodule) (congrArg LieSubmodule.toSubmodule)
    obtain ⟨T, hT⟩ := D.gen.exists_equiv_of_highest (R := ad ℂ g) (R' := R)
      (x := fun i => (D.mark i : ℂ)) had hR hE hv D.e_lie_E he
      (fun i => (D.h_lie_E i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm)
      (by rw [hmark, hφ]; exact Basis.mem_weightVectors.1 hw)
    have hneg {β : ι → ℤ} (hβ : β ∈ C.shortRoots) {a z : g}
        (hz : ∀ i, ⁅D.gen.h i, z⁆ = -(C.toWeight β i • z)) (hz0 : z ≠ 0) :
        (D.gen.weightVectors R (-C.toWeight β)).map (R a) = Submodule.span ℂ {T ⁅a, z⁆} := by
      have h : T z ∈ D.gen.weightVectors R (C.toWeight (-β)) :=
        Basis.mem_weightVectors.2 fun i => by
          rw [← hT, ad_apply, hz, map_neg, map_zsmul, C.toWeight_neg, Pi.neg_apply, Int.cast_neg,
            neg_smul, Int.cast_smul_eq_zsmul]
      rw [← C.toWeight_neg, Basis.weightVectors_eq_span hC hA hR hv he hw
        (CartanDatum.neg_mem_shortRoots.2 hβ) h (T.map_ne_zero_iff.2 hz0), Submodule.map_span,
        Set.image_singleton, ← hT, ad_apply]
    refine ⟨fun i => T (D.gen.h i), (D.gen.linInd.map' T.toLinearMap T.ker).comp _
      Subtype.val_injective, fun i hi => ?_, fun _ => ?_⟩
    · have h1 : D.gen.A i = C.toWeight (Pi.single i 1) := by
        rw [C.toWeight_single]
        exact funext fun j => hA i j
      rw [h1, hneg hi (fun j => ?_) (D.gen.sl2 i).f_ne_zero, (D.gen.sl2 i).lie_e_f]
      rw [← h1, D.gen.lie_h_f, neg_smul]
    · rw [hmark, hneg hθ (fun j => by rw [D.h_lie_F, hmark]) hF, D.E_lie_F, map_sum]
      simp only [map_nsmul]
  · obtain ⟨u, hu, hu'⟩ := Basis.exists_linearIndepOn_shortRoot hC hA hR hv he hw
    exact ⟨u, hu, hu', fun h => absurd h hθ⟩

omit hcm in
/-- The weight spaces that enter a fusion kernel are zero except for `x = y`. -/
theorem eq_of_weightVectors_ne_bot {i : ι}
    (h : D.gen.weightVectors R ((fun j => (y.1 j : ℤ) - x.1 j) - (y.1 i + 1) • D.gen.A i) ≠ ⊥) :
    Pi.single i 1 ∈ C.shortRoots ∧ y = x ∧ x.1 i = 0 := by
  have h1 := Basis.eq_neg_of_weightVectors_ne_bot hC hA hR hv he hw h (C.single_mem_roots i) (by
    rw [C.corootPairing_single_left, Pi.sub_apply, Pi.smul_apply, hA, C.cartan_diag, nsmul_eq_mul]
    push_cast
    omega)
  rw [C.toWeight_single, show C.simpleRoot i = D.gen.A i from funext fun j => (hA i j).symm] at h1
  have h2 := congrFun h1.2 i
  rw [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, hA, C.cartan_diag, nsmul_eq_mul] at h2
  push_cast at h2
  have h3 := h1.2
  rw [show y.1 i = 0 by omega, zero_add, one_smul, sub_eq_neg_self] at h3
  exact ⟨h1.1, eq_of_sub_eq_zero h3, by omega⟩

theorem eq_of_weightVectors_mark_ne_bot
    (h : D.gen.weightVectors R ((fun j => (y.1 j : ℤ) - x.1 j) - (x.coord none + 1) • D.mark) ≠ ⊥) :
    C.highestRoot ∈ C.shortRoots ∧ y = x ∧ x.coord none = 0 := by
  have hθ := (hC.1.isGreatest_highestRoot hC.2.1).1
  have hs := sum_comark_mul_sub_mark (x := x) (y := y)
  have h1 := Basis.eq_neg_of_weightVectors_ne_bot hC hA hR hv he hw h hθ (by
    rw [C.corootPairing_highestRoot_eq_sum_comark, ← hcm, hs]
    omega)
  rw [← mark_eq_toWeight hC.1 hC.2.1 hA hcm] at h1
  rw [h1.2] at hs
  have h2 := D.sum_comark_mul_mark
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, h2] at hs
  have h3 := h1.2
  rw [show x.coord none = 0 by omega, zero_add, one_smul, sub_eq_neg_self] at h3
  exact ⟨h1.1, eq_of_sub_eq_zero h3, by omega⟩

open Classical in
/-- The dimension of the fusion kernel. -/
theorem finrank_fusionKernel_self
    (hK : C.toWeight C.highestShortRoot ∈ C.levelWeights K) (x : D.Label K) :
    finrank ℂ (fusionKernel R x x) =
      (Finset.univ.filter fun i => Pi.single i 1 ∈ C.shortRoots ∧ x.1 i = 0).card +
        if C.highestRoot ∈ C.shortRoots ∧ x.coord none = 0 then 1 else 0 := by
  obtain ⟨u, hu, hui, hu0⟩ := exists_linearIndepOn hC hA hcm hR hv he hw
  have h0 : (fun j => (x.1 j : ℤ) - x.1 j) = 0 := funext fun j => sub_self _
  have hterm {i : ι} (hi : Pi.single i 1 ∈ C.shortRoots) (hx : x.1 i = 0) :
      (D.gen.weightVectors R ((fun j => (x.1 j : ℤ) - x.1 j) - (x.1 i + 1) • D.gen.A i)).map
        (R (D.gen.e i) ^ (x.1 i + 1)) = Submodule.span ℂ {u i} := by
    rw [h0, hx, zero_add, one_smul, pow_one, zero_sub, hui i hi]
  have h1 : ⨆ i, (D.gen.weightVectors R ((fun j => (x.1 j : ℤ) - x.1 j) -
      (x.1 i + 1) • D.gen.A i)).map (R (D.gen.e i) ^ (x.1 i + 1)) =
      Submodule.span ℂ (u '' {i | Pi.single i 1 ∈ C.shortRoots ∧ x.1 i = 0}) := by
    refine le_antisymm (iSup_le fun i => ?_) (Submodule.span_le.2 ?_)
    · by_cases hi : D.gen.weightVectors R ((fun j => (x.1 j : ℤ) - x.1 j) -
          (x.1 i + 1) • D.gen.A i) = ⊥
      · rw [hi, Submodule.map_bot]
        exact bot_le
      · obtain ⟨hi, -, hx⟩ := eq_of_weightVectors_ne_bot hC hA hR hv he hw hi
        rw [hterm hi hx, Submodule.span_singleton_le_iff_mem]
        exact Submodule.subset_span ⟨i, ⟨hi, hx⟩, rfl⟩
    · rintro _ ⟨i, ⟨hi, hx⟩, rfl⟩
      exact Submodule.mem_iSup_of_mem i ((hterm hi hx).ge (Submodule.mem_span_singleton_self _))
  have h3 : finrank ℂ (Submodule.span ℂ
      (u '' {i | Pi.single i 1 ∈ C.shortRoots ∧ x.1 i = 0})) =
      (Finset.univ.filter fun i => Pi.single i 1 ∈ C.shortRoots ∧ x.1 i = 0).card := by
    rw [Set.image_eq_range, finrank_span_eq_card (hu.mono fun i hi => hi.1)]
    exact Fintype.card_subtype _
  rw [fusionKernel, h1]
  by_cases h : C.highestRoot ∈ C.shortRoots ∧ x.coord none = 0
  · have hs : ∑ i, D.comark i • u i ∉ Submodule.span ℂ
        (u '' {i | Pi.single i 1 ∈ C.shortRoots ∧ x.1 i = 0}) := fun hs => by
      have hli : LinearIndependent ℂ u := linearIndepOn_univ_iff.1 (hu.mono fun i _ =>
        ⟨C.single_mem_roots i, fun γ hγ => (hC.1.rootNorm_le_rootNorm_highestRoot C hC.2.1
          (C.single_mem_roots i)).trans (h.1.2 γ hγ)⟩)
      obtain ⟨j, hj⟩ : ∃ j, x.1 j ≠ 0 := by
        by_contra! h7
        have h8 := (C.mem_levelWeights_iff.1 hK).2.2.2
        have h9 := h.2
        simp only [Label.coord, h7, mul_zero, Finset.sum_const_zero, tsub_zero] at h9
        have h10 : C.highestShortRoot = C.highestRoot :=
          le_antisymm ((hC.1.isGreatest_highestRoot hC.2.1).2
            (hC.1.isGreatest_highestShortRoot hC.2.1).1.1)
            ((hC.1.isGreatest_highestShortRoot hC.2.1).2 h.1)
        have h11 : C.corootPairing C.highestRoot (C.toWeight C.highestRoot) = 2 :=
          mul_right_cancel₀ (C.rootNorm_pos_of_mem_roots h.1.1).ne'
            (C.corootPairing_mul_rootNorm h.1.1 _)
        rw [h10, h11] at h8
        omega
      refine hli.notMem_span_image (s := {j}ᶜ) (x := j) (by simp) ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hs
      have h6 : ∑ i ∈ Finset.univ.erase j, D.comark i • u i ∈ Submodule.span ℂ (u '' {j}ᶜ) :=
        sum_mem fun i hi => nsmul_mem (Submodule.subset_span (Set.mem_image_of_mem u
          (Finset.ne_of_mem_erase hi))) _
      have h5 := (Submodule.add_mem_iff_left _ h6).1 (Submodule.span_mono
        (Set.image_mono fun i hi => by rintro rfl; exact hj hi.2) hs)
      rw [← Nat.cast_smul_eq_nsmul ℂ] at h5
      refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 ?_)).1 h5
      rw [hcm]
      exact (C.comark_pos ⟨_, hC.1.isGreatest_highestRoot hC.2.1⟩ j).ne'
    have hs0 : ∑ i, D.comark i • u i ≠ 0 := fun h => hs (h ▸ zero_mem _)
    have h4 := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span ℂ (u '' {i | Pi.single i 1 ∈ C.shortRoots ∧ x.1 i = 0}))
      (Submodule.span ℂ {∑ i, D.comark i • u i})
    rw [(Submodule.disjoint_span_singleton_of_notMem hs).eq_bot, finrank_bot, add_zero,
      finrank_span_singleton hs0, h3] at h4
    rw [if_pos h, h0, h.2, zero_add, one_smul, pow_one, zero_sub, hu0 h.1, h4]
  · rw [not_not.1 fun h2 => h ((eq_of_weightVectors_mark_ne_bot hC hA hcm hR hv he hw h2).imp
      id And.right), Submodule.map_bot, sup_bot_eq, h3, if_neg h, add_zero]

open Classical in
/-- **The fusion with the module of the highest short root.** -/
theorem finrank_fusionForms_highestShortRoot
    (hK : C.toWeight C.highestShortRoot ∈ C.levelWeights K) (x y : D.Label K) :
    (finrank ℂ (fusionForms R x y) : ℤ) =
      if y = x then ((Finset.univ.filter fun i => Pi.single i 1 ∈ C.shortRoots ∧
          x.1 i ≠ 0).card : ℤ) - if C.highestRoot ∈ C.shortRoots ∧ x.coord none = 0 then 1 else 0
      else if ∃ β ∈ C.shortRoots, (fun j => (y.1 j : ℤ) - x.1 j) = C.toWeight β then 1 else 0 := by
  have h := finrank_fusionForms (x := x) (y := y) (Basis.iSup_weightVectors_eq_top hR hv hw)
  have h1 := Basis.finrank_weightVectors_shortRoot hC hA hR hv he hw fun j => (y.1 j : ℤ) - x.1 j
  by_cases hxy : y = x
  · subst hxy
    rw [finrank_fusionKernel_self hC hA hcm hR hv he hw hK] at h
    rw [if_pos (show (fun j => (y.1 j : ℤ) - y.1 j) = 0 from funext fun j => sub_self _), ← h] at h1
    have h2 := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun i => Pi.single i 1 ∈ C.shortRoots) (p := fun i => y.1 i = 0)
    rw [Finset.filter_filter, Finset.filter_filter] at h2
    rw [if_pos rfl]
    push_cast at h1
    simp only [ne_eq]
    omega
  · have h2 : fusionKernel R x y = ⊥ := by
      rw [fusionKernel, not_not.1 fun h2 => hxy (eq_of_weightVectors_mark_ne_bot hC hA hcm hR hv he
        hw h2).2.1, Submodule.map_bot, sup_bot_eq, iSup_eq_bot]
      exact fun i => by rw [not_not.1 fun h2 => hxy (eq_of_weightVectors_ne_bot hC hA hR hv he
        hw h2).2.1, Submodule.map_bot]
    rw [h2, finrank_bot, add_zero] at h
    rw [h, h1, if_neg hxy, if_neg fun h3 => hxy (eq_of_sub_eq_zero h3)]

end ShortRoot

end LieAlgebra.AffineDatum
