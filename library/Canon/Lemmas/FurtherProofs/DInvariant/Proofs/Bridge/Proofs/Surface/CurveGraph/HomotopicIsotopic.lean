import Canon.Lemmas.Surface.NormalCurve
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Have
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Freely homotopic curves are isotopic

A simple closed curve of a punctured surface is carried onto a smooth one by an isotopy of the
closed surface that fixes the punctures, and a smooth curve which is not null-homotopic is
isotopic to every smooth curve freely homotopic to it.  So two simple closed curves of a
punctured surface, of which one is not null-homotopic, are isotopic as soon as some
parametrisations of them are freely homotopic.

## Main results

* `FurtherProofs.DInvariant.Surface.exists_sign_loopHomotopic`: two parametrisations of a simple
  closed curve are freely homotopic up to direction. -/

open Set Function Topology

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

/-- The parametrisations of one simple closed curve are freely homotopic up to the direction. -/
theorem exists_sign_loopHomotopic {X : Type*} [TopologicalSpace X] [T2Space X] {γ δ : ℝ → X}
    (hγ : Continuous γ) (hγp : Periodic γ 1) (hγi : ∀ s t, γ s = γ t → ∃ n : ℤ, t = s + n)
    (hδ : Continuous δ) (hδp : Periodic δ 1) (hδi : ∀ s t, δ s = δ t → ∃ n : ℤ, t = s + n)
    (hr : range δ ⊆ range γ) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic δ fun t => γ (ε * t) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  set q : AddCircle (1 : ℝ) → X := hγp.lift with hq
  have hqc : Continuous q := hγ.quotient_lift _
  have hqi : Injective q := by
    intro a b
    induction a using QuotientAddGroup.induction_on with | H s => ?_
    induction b using QuotientAddGroup.induction_on with | H t => ?_
    intro h
    obtain ⟨n, rfl⟩ := hγi s t h
    exact QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-n, by simp⟩)
  have hqr : range q = range γ := by
    refine Subset.antisymm ?_ (range_subset_iff.2 fun t => ⟨(t : AddCircle (1 : ℝ)), rfl⟩)
    rintro _ ⟨a, rfl⟩
    induction a using QuotientAddGroup.induction_on with | H s => exact ⟨s, rfl⟩
  have hqe : IsEmbedding q := (hqc.isClosedEmbedding hqi).isEmbedding
  choose v hv using fun t => hqr.symm.subset (hr (mem_range_self t))
  have hvc : Continuous v := hqe.continuous_iff.2 (hδ.congr fun t => (hv t).symm)
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (v 0)
  obtain ⟨u, ⟨-, hu⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨v, hvc⟩ 0 a ha
  have hγu : ∀ t, γ (u t) = δ t := fun t => by
    rw [← hv t, show v t = (u t : AddCircle (1 : ℝ)) from (congrFun hu t).symm]
    rfl
  -- one turn of the second is one turn of the first
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ∀ t, u (t + 1) = u t + n := by
    have hper : ∀ x, ∃ m : ℤ, u (x + 1) = u x + m := fun x =>
      hγi _ _ (by rw [hγu, hγu]; exact (hδp x).symm)
    obtain ⟨m, hm⟩ := hper 0
    refine ⟨m, fun t => ?_⟩
    have hc : Continuous fun x => u (x + 1) - u x :=
      (u.continuous.comp (continuous_id.add continuous_const)).sub u.continuous
    have hsub : range (fun x => u (x + 1) - u x) ⊆ range ((↑) : ℤ → ℝ) := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨k, hk⟩ := hper x
      exact ⟨k, by simp [hk]⟩
    have hfin := (countable_range ((↑) : ℤ → ℝ)).mono hsub
    have hss : (range fun x => u (x + 1) - u x).Subsingleton :=
      hfin.isTotallyDisconnected _ subset_rfl (isPreconnected_range hc)
    have := hss (mem_range_self t) (mem_range_self (0 : ℝ))
    linarith
  have h01 : u 1 = u 0 + n := by simpa using hn 0
  have hn1 : n = 1 ∨ n = -1 := by
    rcases lt_trichotomy n 0 with hlt | rfl | hgt
    · by_contra hcon
      have hn2 : (n : ℝ) ≤ -2 := by exact_mod_cast (show n ≤ -2 by omega)
      obtain ⟨t, ht, he⟩ := intermediate_value_Icc' zero_le_one u.continuous.continuousOn
        (show u 0 - 1 ∈ Icc (u 1) (u 0) from ⟨by linarith, by linarith⟩)
      obtain ⟨k, hk⟩ := hδi 0 t (by rw [← hγu, ← hγu, he]; exact (hγp.sub_eq _).symm)
      rw [zero_add] at hk
      subst hk
      have h1 : (0 : ℤ) ≤ k := by exact_mod_cast ht.1
      have h2 : k ≤ 1 := by exact_mod_cast ht.2
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · push_cast at he; linarith
      · push_cast at he; linarith
    · -- a periodic lift would repeat a value within one turn
      exfalso
      have h10 : u 1 = u 0 := by simpa using h01
      set f := fun t => u (t + 1 / 2) - u t with hf
      have hfc : Continuous f :=
        (u.continuous.comp (continuous_id.add continuous_const)).sub u.continuous
      have hf0 : f (1 / 2) = -f 0 := by
        simp only [hf]
        norm_num
        linarith
      obtain ⟨t, -, ht⟩ : (0 : ℝ) ∈ f '' uIcc 0 (1 / 2) :=
        intermediate_value_uIcc hfc.continuousOn (by
          rw [hf0, mem_uIcc]
          rcases le_total (f 0) 0 with h | h
          · exact .inl ⟨h, by linarith⟩
          · exact .inr ⟨by linarith, h⟩)
      obtain ⟨k, hk⟩ := hδi t (t + 1 / 2)
        (by rw [← hγu, ← hγu]; exact congrArg γ (by linarith [ht]))
      have hk' : (2 * k : ℤ) = 1 := by exact_mod_cast (show (2 : ℝ) * k = 1 by linarith)
      omega
    · by_contra hcon
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one u.continuous.continuousOn
        (show u 0 + 1 ∈ Icc (u 0) (u 1) from ⟨by linarith, by linarith⟩)
      obtain ⟨k, hk⟩ := hδi 0 t (by rw [← hγu, ← hγu, he]; exact (hγp _).symm)
      rw [zero_add] at hk
      subst hk
      have h1 : (0 : ℤ) ≤ k := by exact_mod_cast ht.1
      have h2 : k ≤ 1 := by exact_mod_cast ht.2
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · push_cast at he; linarith
      · push_cast at he; linarith
  refine ⟨n, by rcases hn1 with rfl | rfl <;> simp,
    fun x => γ ((1 - x.1) * u x.2 + x.1 * (n * x.2)), by fun_prop, fun t => ?_, fun t => ?_,
    fun s t => ?_⟩
  · simp [hγu]
  · simp
  · show γ _ = γ _
    rw [hn, show (1 - s) * (u t + (n : ℝ)) + s * ((n : ℝ) * (t + 1)) =
      (1 - s) * u t + s * ((n : ℝ) * t) + n by ring]
    simpa using hγp.int_mul n _

end FurtherProofs.DInvariant.Surface
