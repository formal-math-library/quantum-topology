/-
Spinors on a closed part of a closed three-manifold extend without zeros.
-/
import Canon.Lemmas.EulerStructure.DifferenceClass.NorthSpinor
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.RelativeHomotopy
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.UrysohnsLemma

/-!
# Extending spinors over a closed three-manifold

A map without zeros from a closed subset of a closed three-manifold to four-space extends to the
manifold without zeros.  So a map without zeros to three-space that lifts to spinors on a closed set
extends together with its lift.

## Main results

* `FloerTheory.NegativeDefinite.exists_ne_zero_extension`: maps to four-space.
* `FloerTheory.NegativeDefinite.exists_isSpinor_extension`: maps to three-space and their lifts.
-/

open scoped Manifold ContDiff Topology
open Set Function PoleDegree FloerAnalysis.SpinClass EulerVect

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {K : Set M}

/-- **Maps without zeros to four-space extend** from a closed subset of a closed three-manifold. -/
theorem exists_ne_zero_extension (hK : IsClosed K) {g : M → ℂ × ℂ} (hg : ContinuousOn g K)
    (h0 : ∀ x ∈ K, g x ≠ 0) : ∃ G : M → ℂ × ℂ, Continuous G ∧ (∀ x, G x ≠ 0) ∧ EqOn G g K := by
  let L : (ℂ × ℂ) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])
  obtain ⟨P, hP, hP0, hPK⟩ := exists_ne_zero_segment hK (G := fun x => L (g x))
    (L.continuous.comp_continuousOn hg) fun x hx => by simpa using h0 x hx
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hK ⟨_, hg.domRestrict⟩
  have hGK : EqOn G g K := fun x hx => DFunLike.congr_fun hG ⟨x, hx⟩
  let H : unitInterval × M → ℂ × ℂ := fun q => (1 - q.1 : ℝ) • G q.2 + (q.1 : ℝ) • L.symm (P q.2)
  have hH : Continuous H := by fun_prop
  have hZ : IsClosed (Prod.snd '' {q | H q = 0}) :=
    isClosedMap_snd_of_compactSpace _ (isClosed_eq hH continuous_const)
  obtain ⟨φ, hφK, hφZ, hφ⟩ := exists_continuous_zero_one_of_isClosed hK hZ (by
    refine disjoint_left.2 fun x hx => ?_
    rintro ⟨q, hq, rfl⟩
    refine hPK q.1 q.1.2 q.2 hx ?_
    rw [← hGK hx]
    simpa [H] using congrArg L hq)
  refine ⟨fun x => H (⟨φ x, hφ x⟩, x), by fun_prop, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 : φ x = 1 := hφZ ⟨_, hx, rfl⟩
    exact hP0 x (by simpa [H, h1] using hx)
  · have h1 : φ x = 0 := hφK hx
    simpa [H, h1] using hGK hx

/-- **Maps without zeros to three-space extend with their lifts** to spinors from a closed subset of
a closed three-manifold. -/
theorem exists_isSpinor_extension (hK : IsClosed K) {n : M → ℝ × ℂ} {s : M → ℂ × ℂ}
    (hn : ContinuousOn n K) (hs : ContinuousOn s K) (h0 : ∀ x ∈ K, n x ≠ 0)
    (h : ∀ x ∈ K, IsSpinor (n x) (s x) ∧ s x ≠ 0) :
    ∃ (n' : M → ℝ × ℂ) (s' : M → ℂ × ℂ), Continuous n' ∧ Continuous s' ∧ (∀ x, n' x ≠ 0) ∧
      (∀ x, IsSpinor (n' x) (s' x) ∧ s' x ≠ 0) ∧ EqOn n' n K ∧ EqOn s' s K := by
  obtain ⟨s', hs', h0', hsK⟩ := exists_ne_zero_extension hK hs fun x hx => (h x hx).2
  obtain ⟨l, hl⟩ := ContinuousMap.exists_restrict_eq hK
    ⟨_, ((continuous_len.comp_continuousOn hn).log fun x hx => (len_pos (h0 x hx)).ne').domRestrict⟩
  have hN (x) : 0 < Complex.normSq (s' x).1 + Complex.normSq (s' x).2 := normSq_add_pos (h0' x)
  have hr (x) : 0 < Real.exp (l x) / (Complex.normSq (s' x).1 + Complex.normSq (s' x).2) :=
    div_pos (Real.exp_pos _) (hN x)
  refine ⟨fun x => (Real.exp (l x) / (Complex.normSq (s' x).1 + Complex.normSq (s' x).2)) •
    spinorRotation (s' x) (1, 0), s', ?_, hs', fun x => smul_ne_zero (hr x).ne' fun e => ?_,
    fun x => ⟨isSpinor_nonneg_smul (SpinorCocycle.isSpinor_spinorRotation_north _) (hr x).le,
      h0' x⟩, fun x hx => ?_, hsK⟩
  · have h1 : Continuous fun x => Complex.normSq (s' x).1 + Complex.normSq (s' x).2 :=
      (Complex.continuous_normSq.comp hs'.fst).add (Complex.continuous_normSq.comp hs'.snd)
    exact ((Real.continuous_exp.comp l.continuous).div h1 fun x => (hN x).ne').smul
      ((continuousOn_univ.1 (continuousOn_spinorRotation hs'.continuousOn)).clm_apply
        continuous_const)
  · simpa using injective_spinorRotation (h0' x) (e.trans (map_zero _).symm)
  · have h1 : Real.exp (l x) = len (n x) := by
      rw [show l x = Real.log (len (n x)) from DFunLike.congr_fun hl ⟨x, hx⟩,
        Real.exp_log (len_pos (h0 x hx))]
    show (Real.exp (l x) / _) • spinorRotation (s' x) (1, 0) = n x
    rw [div_eq_inv_mul, mul_smul, h1, hsK hx, spinorRotation_north (h x hx).1, smul_smul,
      inv_mul_cancel₀ (normSq_add_pos (h x hx).2).ne', one_smul]

end FloerTheory.NegativeDefinite
