/-
The Kontsevich integral along a family of Morse knots.
-/
import Canon.Lemmas.Kontsevich.Invariance.BridgeMorse
import Canon.Lemmas.Kontsevich.Invariance.FamilyBasic
import Canon.Lemmas.Kontsevich.Invariance.PictureInvariance
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Kontsevich integral does not change along a family of Morse knots

Along a smooth family of Morse knots whose critical points lie on pairwise different levels,
except at finitely many times, the Kontsevich integral is constant.  Near every time the family
is presented by a family of pictures, so that each part of the integral, seen through a linear
functional, is a continuous function of the time which is constant on the intervals without
exceptional times; such a function on a compact interval is constant.

## Main results

* `Kontsevich.Invariance.Picture.Presents.injective_tipLevel`: the critical levels of a picture
  that presents a knot with pairwise different critical values are pairwise different.
* `Kontsevich.Invariance.eq_of_continuousOn_of_forall_exists_eq`: a continuous function on a
  compact interval which is constant on the small intervals that avoid a finite set takes the
  same value at the two ends.
* `Kontsevich.Invariance.integral_eq_of_isMorse_family`: the Kontsevich integral is constant
  along a family of Morse knots.
-/

open scoped Topology
open ChordDiagram Set

namespace Kontsevich

namespace Invariance

/-! ### The critical levels of the picture of a knot -/

/-- The critical levels of a picture that presents a knot with pairwise different
critical values are pairwise different.  The level of the critical point number `e` is the
height of the knot at the critical parameter at the end of the edge `e`; two of these parameters
with the same height differ by a multiple of the period, and they lie in one period. -/
theorem Picture.Presents.injective_tipLevel {K : Knot3} {M : Picture} (hP : M.Presents K)
    (hK : HasDistinctCriticalValues K) : Function.Injective M.tipLevel := by
  obtain ⟨s, hs, hlast, hcrit, hedge⟩ := hP
  have htip : ∀ e : Fin M.c, M.tipLevel e = K.height 0 (s e.succ) := by
    intro e
    obtain ⟨hup, hlo, hhi, -⟩ := hedge e
    unfold Picture.tipLevel
    by_cases h : M.up e = true
    · rw [if_pos h, hhi, max_eq_right (hup.1 h).le]
    · rw [if_neg h, hlo, min_eq_right (not_lt.1 fun h' => h (hup.2 h'))]
  have hcr : ∀ e : Fin M.c, deriv (K.height 0) (s e.succ) = 0 := by
    intro e
    rw [hcrit]
    by_cases he : (e : ℕ) + 1 < M.c
    · refine ⟨⟨e + 1, he⟩, 0, ?_⟩
      rw [show (⟨e + 1, he⟩ : Fin M.c).castSucc = e.succ from Fin.ext rfl]
      simp
    · have he' : e.succ = Fin.last M.c := Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
      refine ⟨⟨0, e.pos⟩, 1, ?_⟩
      rw [he', hlast, show (⟨0, e.pos⟩ : Fin M.c).castSucc = 0 from Fin.ext rfl]
      simp
  have hper : ∀ e : Fin M.c, s 0 < s e.succ ∧ s e.succ ≤ s 0 + 2 * Real.pi := fun e =>
    ⟨hs (Fin.succ_pos e), hlast ▸ hs.monotone (Fin.le_last _)⟩
  intro e e' h
  rw [htip, htip] at h
  obtain ⟨k, hk⟩ := hK _ _ (hcr e) (hcr e') h
  have hpi : 0 < 2 * Real.pi := by positivity
  have hk0 : k = 0 := by
    have h₁ : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
      linarith [(hper e).2, (hper e').1]
    have h₂ : (-1 : ℝ) * (2 * Real.pi) < k * (2 * Real.pi) := by
      linarith [(hper e).1, (hper e').2]
    have h₃ : (k : ℝ) < 1 := lt_of_mul_lt_mul_right h₁ hpi.le
    have h₄ : (-1 : ℝ) < k := lt_of_mul_lt_mul_right h₂ hpi.le
    have h₅ : k < 1 := by exact_mod_cast h₃
    have h₆ : -1 < k := by exact_mod_cast h₄
    omega
  rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
  exact Fin.succ_injective _ (hs.injective hk)

/-! ### Functions that are constant off a finite set of times -/

/-- A continuous function on a compact interval takes the same value at the two ends, if near
every point of the interval it takes the same value at the two ends of each interval that avoids
a given finite set. -/
theorem eq_of_continuousOn_of_forall_exists_eq {X : Type*} [TopologicalSpace X] [T2Space X]
    {φ : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn φ (Icc a b)) (S : Finset ℝ)
    (hloc : ∀ u₀ ∈ Icc a b, ∃ ε > 0, ∀ c d, c ≤ d → Icc c d ⊆ Ioo (u₀ - ε) (u₀ + ε) →
      Icc c d ⊆ Icc a b → (∀ u ∈ Icc c d, u ∉ S) → φ c = φ d) :
    φ a = φ b := by
  have key : Icc a b ⊆ {x | φ x = φ a} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ rfl ?_
    · rw [inter_comm]
      exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    · rintro x ⟨hx, hxab⟩
      obtain ⟨ε, hε, h⟩ := hloc x (Ico_subset_Icc_self hxab)
      have hcl : IsClosed ((S.erase x : Finset ℝ) : Set ℝ) := (Finset.finite_toSet _).isClosed
      obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
        (hcl.isOpen_compl.mem_nhds (by simp : x ∉ ((S.erase x : Finset ℝ) : Set ℝ)))
      have hmem : Ioo x (min (min (x + ε) (x + ρ)) b) ∈ 𝓝[>] x :=
        Ioo_mem_nhdsGT (lt_min (lt_min (by linarith) (by linarith)) hxab.2)
      filter_upwards [hmem] with y hy
      have hy1 : y < x + ε := lt_of_lt_of_le hy.2 ((min_le_left _ _).trans (min_le_left _ _))
      have hy2 : y < x + ρ := lt_of_lt_of_le hy.2 ((min_le_left _ _).trans (min_le_right _ _))
      have hy3 : y < b := lt_of_lt_of_le hy.2 (min_le_right _ _)
      have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hxab.1 hy3.le
      have heq : EqOn φ (fun _ => φ y) (Ioo x y) := by
        intro x' hx'
        refine h x' y hx'.2.le ?_ ((Icc_subset_Icc hx'.1.le le_rfl).trans hsub) ?_
        · intro z hz
          exact ⟨by linarith [hz.1, hx'.1], by linarith [hz.2]⟩
        · intro z hz hzS
          have hzx : x < z := lt_of_lt_of_le hx'.1 hz.1
          have hzb : z ∈ Metric.ball x ρ := by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            exact ⟨by linarith, by linarith [hz.2]⟩
          exact hball hzb (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hzx.ne', hzS⟩))
      have hx' : φ x = φ y :=
        heq.of_subset_closure (hc.mono hsub) continuousOn_const Ioo_subset_Icc_self
          (by rw [closure_Ioo hy.1.ne]) (left_mem_Icc.2 hy.1.le)
      exact hx'.symm.trans hx
  exact (key (right_mem_Icc.2 hab)).symm

/-! ### The integral along a family of Morse knots -/

/-- The Kontsevich integral is constant along a smooth family of Morse knots whose
critical values are pairwise different except at finitely many times. -/
theorem integral_eq_of_isMorse_family {F : ℝ → Knot3} (hF : IsSmoothFamily F) {a b : ℝ}
    (hab : a ≤ b) (hM : ∀ u ∈ Icc a b, (F u).IsMorse) (S : Finset ℝ)
    (hS : ∀ u ∈ Icc a b, u ∉ S → HasDistinctCriticalValues (F u)) :
    integral (F a) = integral (F b) := by
  funext m
  refine Subtype.ext ?_
  change integral.term (F a) m = integral.term (F b) m
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  rw [map_sub, sub_eq_zero]
  have hlocal : ∀ u₀ ∈ Icc a b, ∃ ε > 0,
      ContinuousOn (fun u => ℓ (integral.term (F u) m)) (Ioo (u₀ - ε) (u₀ + ε)) ∧
      ∀ c d, c ≤ d → Icc c d ⊆ Ioo (u₀ - ε) (u₀ + ε) → Icc c d ⊆ Icc a b →
        (∀ u ∈ Icc c d, u ∉ S) → ℓ (integral.term (F c) m) = ℓ (integral.term (F d) m) := by
    intro u₀ hu₀
    obtain ⟨P, ε, hε, hPM, hPP, -⟩ := exists_pictureFamily_presentsOn hF (hM u₀ hu₀)
    have hbridge : ∀ u ∈ Ioo (u₀ - ε) (u₀ + ε), integral.term (F u) m = (P.pic u).term m :=
      fun u hu => integral_term_eq_of_presents (hPP u hu) (hPM.pic isOpen_Ioo hu) m
    refine ⟨ε, hε, ?_, ?_⟩
    · exact (hPM.continuousOn_term isOpen_Ioo m ℓ).congr fun u hu => by rw [hbridge u hu]
    · intro c d hcd hsub hsub' hcdS
      rw [hbridge c (hsub (left_mem_Icc.2 hcd)), hbridge d (hsub (right_mem_Icc.2 hcd)),
        hPM.term_eq_of_isStrictAt isOpen_Ioo hcd hsub (fun u hu =>
          (hPP u (hsub hu)).injective_tipLevel (hS u (hsub' hu) (hcdS u hu))) m]
  refine eq_of_continuousOn_of_forall_exists_eq (φ := fun u => ℓ (integral.term (F u) m)) hab
    (fun u hu => ?_) S fun u₀ hu₀ => ?_
  · obtain ⟨ε, hε, hcont, -⟩ := hlocal u hu
    exact (hcont.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))).continuousWithinAt
  · obtain ⟨ε, hε, -, h⟩ := hlocal u₀ hu₀
    exact ⟨ε, hε, h⟩

end Invariance

end Kontsevich
