/-
The bands of a skein triple of stated tangles stand upward in the ball of the crossing.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.StandingPictures

/-!
# Skein triples which stand in a ball

The three members of a skein triple of stated tangles have parametrisations which run along each
other outside the ball of the crossing.  Inside the ball their transversals stand vertically over
the core lines of the standard pictures.

## Main results

* `Published2.Links.StatedTangle.exists_standing_of_isSkeinTriple`.
-/

noncomputable section

open Set Function Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open Skein.Bigon (stdRibbon)
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

variable {F : Type*}

/-- The transversals in the ball of a picture stand over its core lines, when they stand over points
of the ball. -/
theorem standing_over_cores {k : Fin 3} {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ}
    (hφ : InjOn φ standardBall) {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    (hset : bandSystemSet c a ∩ φ '' standardBall = φ '' (stdRibbon k ∩ standardBall))
    (hin : ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim c a x (s, t) ∈ φ '' standardBall →
      ∀ t' ∈ Icc (-1 : ℝ) 1, Sum.elim c a x (s, t') ∈ φ '' standardBall)
    (hst : ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, core c a x s ∈ φ '' standardBall →
      ∃ q ∈ standardBall, (k ≠ 0 → q 2 = 0) ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
        Sum.elim c a x (s, t) = φ !₂[q 0, q 1, q 2 + t / 4]) :
    (∀ q ∈ tripleCores k, ∃ x, ∃ s ∈ coreDom (n := n) (m := m) x, ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim c a x (s, t) = φ !₂[q 0, q 1, q 2 + t / 4]) ∧
    ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, core c a x s ∈ φ '' standardBall →
      ∃ q ∈ tripleCores k, ∀ t ∈ Icc (-1 : ℝ) 1,
        Sum.elim c a x (s, t) = φ !₂[q 0, q 1, q 2 + t / 4] := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have hmem : ∀ {q : EuclideanSpace ℝ (Fin 3)}, q ∈ standardBall → |q 2| ≤ 5 / 4 →
      ∀ t ∈ Icc (-1 : ℝ) 1, (!₂[q 0, q 1, q 2 + t / 4] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall :=
    fun hq h2 t ht => by
      simpa using Bigon.standing_mem_standardBall hq (h2.trans (by norm_num)) abs_one ht
  have hpic : ∀ {p : EuclideanSpace ℝ (Fin 3)}, p ∈ standardBall → φ p ∈ bandSystemSet c a →
      p ∈ stdRibbon k := fun {p} hp h => by
    obtain ⟨p', hp', e⟩ := hset.subset ⟨h, mem_image_of_mem φ hp⟩
    exact hφ hp'.2 hp e ▸ hp'.1
  have hzero : ∀ q : EuclideanSpace ℝ (Fin 3), !₂[q 0, q 1, q 2 + 0 / 4] = q := fun q => by
    ext i
    fin_cases i <;> simp
  have key : ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, core c a x s ∈ φ '' standardBall →
      ∃ q ∈ tripleCores k, ∀ t ∈ Icc (-1 : ℝ) 1,
        Sum.elim c a x (s, t) = φ !₂[q 0, q 1, q 2 + t / 4] := by
    intro x s hs hx
    obtain ⟨q, hq, hq0, hqt⟩ := hst x s hs hx
    have hband : ∀ t ∈ Icc (-1 : ℝ) 1, φ !₂[q 0, q 1, q 2 + t / 4] ∈ bandSystemSet c a :=
      fun t ht => mem_bandSystemSet_iff_elim.2 ⟨x, s, hs, t, ht, hqt t ht⟩
    have hq2 : |q 2| ≤ 5 / 4 := abs_le_of_mem_stdRibbon (k := k) <| by
      have := hband 0 h0
      rw [hzero] at this
      exact hpic hq this
    exact ⟨q, mem_tripleCores hq hq0 fun t ht => hpic (hmem hq hq2 t ht) (hband t ht), hqt⟩
  refine ⟨fun q hq => ?_, key⟩
  obtain ⟨⟨hqR, hqb⟩, hq2⟩ := tripleCores_subset hq
  obtain ⟨x, s, hs, t, ht, e⟩ := mem_bandSystemSet_iff_elim.1
    (hset.symm.subset (mem_image_of_mem φ ⟨hqR, hqb⟩)).1
  have hx : core c a x s ∈ φ '' standardBall := by
    rw [core_eq_elim]
    exact hin x s hs t ht (e ▸ mem_image_of_mem φ hqb) 0 h0
  obtain ⟨q', hq', hqt⟩ := key x s hs hx
  obtain ⟨⟨-, hqb'⟩, hq2'⟩ := tripleCores_subset hq'
  have e' : (!₂[q' 0, q' 1, q' 2 + t / 4] : EuclideanSpace ℝ (Fin 3)) = q :=
    hφ (hmem hqb' (hq2'.trans (by norm_num)) t ht) hqb ((hqt t ht).symm.trans e)
  have hqq : q' = q := by
    refine eq_of_mem_tripleCores hq' hq (by simp [← e']) (by simp [← e']) ?_
    have h2 : q' 2 - q 2 = -(t / 4) := by simp [← e']
    rw [h2, abs_neg, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  exact ⟨x, s, hs, hqq ▸ hqt⟩

/-- **The members of a skein triple stand upward in a ball**: they have parametrisations which run
along each other outside the ball, and whose transversals in the ball are the standing segments over
the core lines of the crossing and of its two smoothings. -/
theorem exists_standing_of_isSkeinTriple [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]
    {o : Manifold.Orientation (𝓡∂ 2) F} {T TA TB : StatedSurfaceTangle (𝓡∂ 2) F}
    (h : Skein.StatedTangle.IsSkeinTriple o T TA TB) :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → F × ℝ) (n m : Fin 3 → ℕ)
      (c : ∀ k, Fin (n k) → ℝ × ℝ → F × ℝ) (a : ∀ k, Fin (m k) → ℝ × ℝ → F × ℝ)
      (σ : ∀ k, Fin (m k) → Bool → ℤˣ)
      (hc : ∀ k, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (c k) (a k)),
      IsOrientedBall (thickenedOrientation o) φ ∧
      T = StatedTangle.ofParam (hc 0) (σ 0) ∧ TA = StatedTangle.ofParam (hc 1) (σ 1) ∧
      TB = StatedTangle.ofParam (hc 2) (σ 2) ∧
      (∀ k l, bandEnds (a k) (σ k) = bandEnds (a l) (σ l)) ∧
      (∀ k, ∀ q ∈ tripleCores k, ∃ x, ∃ s ∈ coreDom (n := n k) (m := m k) x,
        ∀ t ∈ Icc (-1 : ℝ) 1,
          Sum.elim (c k) (a k) x (s, t) = φ !₂[q 0, q 1, q 2 + t / 4]) ∧
      (∀ k x, ∀ s ∈ coreDom (n := n k) (m := m k) x, core (c k) (a k) x s ∈ φ '' standardBall →
        ∃ q ∈ tripleCores k, ∀ t ∈ Icc (-1 : ℝ) 1,
          Sum.elim (c k) (a k) x (s, t) = φ !₂[q 0, q 1, q 2 + t / 4]) ∧
      ∀ k l x, ∀ s ∈ coreDom (n := n k) (m := m k) x,
        core (c k) (a k) x s ∉ φ '' standardBall →
        (core (c k) (a k) x s).1 ∉ (𝓡∂ 2).boundary F →
          RunsAlongAt (c k) (a k) (c l) (a l) x s := by
  obtain ⟨φ, hφ, hpar, hp, hA, hB, houtA, houtB, heA, heB⟩ := h
  obtain ⟨n, m, c, a, σ, hc, hT, hTA, hTB, -, -, hin, hrun, e, he, hst⟩ :=
    StatedTangle.exists_param_runsAlong_standing_of_isSkeinTriple hφ hpar hp hA hB houtA houtB
      heA heB
  have hset : ∀ k, bandSystemSet (c k) (a k) ∩ φ '' standardBall =
      φ '' (stdRibbon k ∩ standardBall) := by
    intro k
    fin_cases k
    · rw [hT] at hp
      exact hp
    · rw [hTA] at hA
      exact hA
    · rw [hTB] at hB
      exact hB
  have hends : ∀ k, bandEnds (a k) (σ k) = T.1.2 := by
    intro k
    fin_cases k
    · exact (congrArg (fun T => T.1.2) hT).symm
    · exact (heA.trans (congrArg (fun T => T.1.2) hTA)).symm
    · exact (heB.trans (congrArg (fun T => T.1.2) hTB)).symm
  rcases (abs_eq zero_le_one).1 he with rfl | rfl
  · have key := fun k => standing_over_cores hφ.2.2 (hset k) (hin k) fun x s hs hx => by
      simpa only [one_mul] using hst k x s hs hx
    exact ⟨φ, n, m, c, a, σ, hc, hφ, hT, hTA, hTB, fun k l => (hends k).trans (hends l).symm,
      fun k => (key k).1, fun k => (key k).2, hrun⟩
  · -- the ball turned upside down
    have hball : (φ ∘ KCF.crossingSwap) '' standardBall = φ '' standardBall := by
      rw [image_comp, KCF.image_crossingSwap_standardBall]
    have hφ' : IsOrientedBall (thickenedOrientation o) (φ ∘ KCF.crossingSwap) :=
      hφ.comp_euclidean KCF.isOrientedBall_crossingSwap KCF.image_crossingSwap_standardBall.subset
    have key := fun k => standing_over_cores (k := k) (c := c k) (a := a k) hφ'.2.2
      (by rw [hball, image_comp, Bigon.image_crossingSwap_stdRibbon_inter]; exact hset k)
      (by rw [hball]; exact hin k) fun x s hs hx => by
        rw [hball] at hx
        obtain ⟨q, hq, hq0, hqt⟩ := hst k x s hs hx
        refine ⟨KCF.crossingSwap q, KCF.crossingSwap_mem_standardBall hq, fun hk => ?_,
          fun t ht => ?_⟩
        · rw [KCF.crossingSwap_apply_two, hq0 hk, neg_zero]
        · rw [hqt t ht, comp_apply]
          congr 1
          ext i
          fin_cases i
          · simp [KCF.crossingSwap]
          · simp [KCF.crossingSwap]
          · simp [KCF.crossingSwap]
            ring
    exact ⟨φ ∘ KCF.crossingSwap, n, m, c, a, σ, hc, hφ', hT, hTA, hTB,
      fun k l => (hends k).trans (hends l).symm, fun k => (key k).1, fun k => (key k).2,
      by rw [hball]; exact hrun⟩

end Published2.Links.StatedTangle
