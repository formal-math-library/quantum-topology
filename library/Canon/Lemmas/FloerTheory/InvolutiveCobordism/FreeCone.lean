/-
The three correction terms of a complex without differential and the identity as involution.
-/
import Canon.Lemmas.HeegaardFloer.Involutive.LocalEquivalence
import Canon.Lemmas.HeegaardFloer.Involutive.Sandwich

/-!
# No differential, trivial involution

With no differential and `ι = 1` the differential of the cone is zero.  If moreover `U` is
injective and the degrees have a greatest value, which is attained, that value shifted is each of
the three correction terms.

## Main results

* `FloerTheory.InvolutiveCobordism.correctionTerms_of_free`: the three terms.
-/

open scoped Polynomial
open Polynomial HeegaardFloer HeegaardFloer.Involutive HeegaardFloer.Involutive.Cone
  HeegaardFloer.PolynomialHomology

noncomputable section

namespace FloerTheory.InvolutiveCobordism

variable {B : Type*} {U : Module.End (ZMod 2) (B →₀ ZMod 2)} {gr : B → ℤ}

/-- The differential of the cone vanishes. -/
theorem differential_zero_one :
    differential (0 : Module.End (ZMod 2) (B →₀ ZMod 2)) 1 = 0 := by
  refine lhom_ext (fun x => ?_) fun y => ?_
  · rw [differential_inclFirst, LinearMap.zero_apply, map_zero, zero_add, Module.End.one_apply,
      ZModModule.add_self, map_zero, LinearMap.zero_apply]
  · rw [differential_inclSecond, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

/-- Powers of `U` are injective when `U` is. -/
theorem pow_apply_eq_zero (hU : Function.Injective U) (n : ℕ) {v : B →₀ ZMod 2}
    (h : (U ^ n) v = 0) : v = 0 := by
  rw [Module.End.coe_pow] at h
  exact hU.iterate n (h.trans (iterate_map_zero U n).symm)

/-- The difference of cycles of the same class is a boundary. -/
theorem sub_mem_range_of_cycleClass_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {U δ : Module.End R M} (h : Commute U δ) {v w : M} {hv : δ v = 0} {hw : δ w = 0}
    (e : cycleClass h v hv = cycleClass h w hw) : v - w ∈ LinearMap.range δ := by
  have hs : δ (v - w) = 0 := by rw [map_sub, hv, hw, sub_zero]
  have : cycleClass h (v - w) hs = cycleClass h v hv - cycleClass h w hw :=
    congrArg Submodule.Quotient.mk (Subtype.ext (map_sub (Module.AEval'.of U) v w))
  exact (cycleClass_eq_zero h).1 (this.trans (by rw [e, sub_self]))

/-- **The three terms** are the greatest degree, shifted. -/
theorem correctionTerms_of_free (hU : Function.Injective U) {b₀ : B} (hN : ∀ b, gr b ≤ gr b₀)
    (c : ℚ) :
    IsCorrectionTerm U 0 gr c (gr b₀ + c) ∧
      IsLowerCorrectionTerm U 0 gr 1 c (gr b₀ + c) ∧
      IsUpperCorrectionTerm U 0 gr 1 c (gr b₀ + c) := by
  classical
  have h0 : Commute U 0 := Commute.zero_right U
  have hc : Commute (coneU U) (differential (0 : Module.End (ZMod 2) (B →₀ ZMod 2)) 1) := by
    rw [differential_zero_one]
    exact Commute.zero_right _
  have hz : ∀ z : B ⊕ B →₀ ZMod 2,
      differential (0 : Module.End (ZMod 2) (B →₀ ZMod 2)) 1 z = 0 := fun z => by
    rw [differential_zero_one, LinearMap.zero_apply]
  set v₀ : B →₀ ZMod 2 := Finsupp.single b₀ 1 with hv₀
  have hv₀ne : v₀ ≠ 0 := fun e => one_ne_zero (Finsupp.single_eq_zero.1 e)
  have hs₀ : v₀ ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = gr b₀} :=
    Finsupp.single_mem_supported _ _ rfl
  have hs₀' : v₀ ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = gr b₀ - 1 + 1} := by
    rw [sub_add_cancel]
    exact hs₀
  have hrange : ∀ z : B ⊕ B →₀ ZMod 2,
      z ∈ LinearMap.range (differential (0 : Module.End (ZMod 2) (B →₀ ZMod 2)) 1) → z = 0 := by
    rintro _ ⟨u, rfl⟩
    exact hz u
  have hle : ∀ {k : ℤ} {x : B →₀ ZMod 2},
      x ∈ Finsupp.supported (ZMod 2) (ZMod 2) {b | gr b = k} → x ≠ 0 → k ≤ gr b₀ := by
    intro k x hx hne
    obtain ⟨b, hb⟩ := Finsupp.support_nonempty_iff.2 hne
    exact ((Finsupp.mem_supported _ x).1 hx hb).symm.trans_le (hN b)
  refine ⟨⟨⟨gr b₀, cycleClass h0 v₀ rfl, cycleClass_mem_piece h0 hs₀, fun n e => ?_, rfl⟩, ?_⟩,
    ⟨⟨gr b₀, cycleClass hc (inclFirst B v₀) (hz _), cycleClass_mem_piece hc ?_, ?_, rfl⟩, ?_⟩,
    ⟨⟨gr b₀ - 1, cycleClass hc (inclSecond B v₀) (hz _), cycleClass_mem_piece hc ?_, ?_, ?_,
      by push_cast; ring⟩, ?_⟩⟩
  · rw [pow_smul_cycleClass, cycleClass_eq_zero] at e
    obtain ⟨u, hu⟩ := e
    exact hv₀ne (pow_apply_eq_zero hU n hu.symm)
  · rintro q ⟨k, v, hv, hne, rfl⟩
    obtain ⟨x, hx, hxs, rfl⟩ := exists_of_mem_piece h0 hv
    by_cases hx0 : x = 0
    · subst hx0
      exact absurd ((cycleClass_eq_zero h0).2 (zero_mem _)) (by simpa using hne 0)
    · have := hle hxs hx0
      gcongr
  · simpa using InvolutiveCone.pair_mem_supported hs₀ (Submodule.zero_mem _)
  · rw [mem_qLocalized]
    rintro ⟨m, w, hw⟩
    obtain ⟨u, hu, rfl⟩ := exists_cycleClass_eq hc w
    rw [pow_smul_cycleClass, qMap_cycleClass] at hw
    have e := hrange _ (sub_mem_range_of_cycleClass_eq hc hw)
    obtain ⟨x, y, rfl⟩ := exists_eq_add u
    rw [sub_eq_zero, map_add (coneQ B), coneQ_apply_inclFirst, coneQ_apply_inclSecond, add_zero,
      ← add_zero (inclFirst B v₀), ← map_zero (inclSecond B), coneU_pow_apply,
      ← zero_add (inclSecond B x), ← map_zero (inclFirst B)] at e
    exact hv₀ne (pow_apply_eq_zero hU m (add_inj.1 e).1)
  · rintro q ⟨k, v, hv, hne, rfl⟩
    obtain ⟨z, hz', hzs, rfl⟩ := exists_of_mem_piece hc hv
    obtain ⟨x, y, rfl⟩ := exists_eq_add z
    by_cases hx : x = 0
    · subst hx
      refine absurd ?_ hne
      rw [mem_qLocalized]
      refine ⟨0, cycleClass hc (inclFirst B y) (hz _), ?_⟩
      rw [pow_zero, one_smul, qMap_cycleClass]
      refine cycleClass_eq hc ⟨0, ?_⟩
      simp [coneQ_apply_inclFirst]
    · have := hle (InvolutiveCone.fst_mem_supported hzs) hx
      gcongr
  · simpa using InvolutiveCone.pair_mem_supported
      (x := 0) (gr := gr) (k := gr b₀ - 1) (Submodule.zero_mem _) hs₀'
  · rw [Ne, toLocalized_eq_zero]
    rintro ⟨m, hm⟩
    rw [pow_smul_cycleClass, cycleClass_eq_zero, coneU_pow_inclSecond] at hm
    exact hv₀ne (pow_apply_eq_zero hU m (inclSecond_eq_zero_iff.1 (hrange _ hm)))
  · rw [mem_qLocalized]
    refine ⟨0, cycleClass hc (inclFirst B v₀) (hz _), ?_⟩
    rw [pow_zero, one_smul, qMap_cycleClass]
    simp only [coneQ_apply_inclFirst]
  · rintro q ⟨k, v, hv, hne, hmem, rfl⟩
    obtain ⟨z, hz', hzs, rfl⟩ := exists_of_mem_piece hc hv
    obtain ⟨x, y, rfl⟩ := exists_eq_add z
    rw [mem_qLocalized] at hmem
    obtain ⟨m, w, hw⟩ := hmem
    obtain ⟨u, hu, rfl⟩ := exists_cycleClass_eq hc w
    rw [pow_smul_cycleClass, qMap_cycleClass] at hw
    have e := hrange _ (sub_mem_range_of_cycleClass_eq hc hw)
    obtain ⟨x', y', rfl⟩ := exists_eq_add u
    rw [sub_eq_zero, map_add (coneQ B), coneQ_apply_inclFirst, coneQ_apply_inclSecond, add_zero,
      coneU_pow_apply, ← zero_add (inclSecond B x'), ← map_zero (inclFirst B)] at e
    obtain rfl := pow_apply_eq_zero hU m (add_inj.1 e).1
    by_cases hy : y = 0
    · subst hy
      refine absurd ?_ hne
      rw [toLocalized_eq_zero]
      refine ⟨0, ?_⟩
      rw [pow_smul_cycleClass, cycleClass_eq_zero]
      exact ⟨0, by simp⟩
    · obtain ⟨b, hb⟩ := Finsupp.support_nonempty_iff.2 hy
      have hb' : (inclFirst B (0 : B →₀ ZMod 2) + inclSecond B y) (Sum.inr b) = y b := by
        simp [inclSecond, Finsupp.mapDomain_apply Sum.inr_injective]
      have hk : grading gr (Sum.inr b) = k := by
        by_contra hk
        exact (Finsupp.mem_support_iff.1 hb) (hb' ▸ (Finsupp.mem_supported' _ _).1 hzs _ hk)
      have := hN b
      simp only [grading, Sum.elim_inr] at hk
      have hk' : ((k + 1 : ℤ) : ℚ) ≤ gr b₀ := by exact_mod_cast (by omega : k + 1 ≤ gr b₀)
      push_cast at hk'
      linarith

end FloerTheory.InvolutiveCobordism
