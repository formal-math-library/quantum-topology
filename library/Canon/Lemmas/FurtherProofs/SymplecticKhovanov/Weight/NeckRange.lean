/-
The parts in the fibre of the discs in the total space, without pole or with one inside a neck.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.FibreParts
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NearNecks

/-!
# Bounds on the necks

The parts in the fibre of the discs in the total space have common bounds off the half discs about
the points `0` and `1` of the edges, and on the necks there.  A disc without pole is treated like
one with a pole at the mouth of a neck.

## Main results

* `SymplecticKhovanov.IsPoleTarget.exists_forall_neck_le`: the common bounds.
-/

open EmbeddedKahler FloerAnalysis Function HeegaardFloer Metric FurtherProofs.SeidelSmith
open SeidelSmith Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-- The points of a neck in the coordinate about the point of the edges. -/
theorem equivRealProdCLM_edgeCoordinate {b : Bool} {ρ : ℝ} {β : ℂ} {z : ℝ × ℝ}
    (h : Complex.equivRealProdCLM β = neckPoint b ρ z) :
    Complex.equivRealProdCLM (edgeCoordinate b β) = ρ • neckMap z := by
  cases b
  · exact h
  · rw [edgeCoordinate, if_pos rfl, map_sub, h, neckPoint, if_pos rfl,
      show Complex.equivRealProdCLM 1 = (1, 0) from rfl, sub_sub_cancel]

/-- The necks lie in the strip. -/
theorem neckPoint_mem_strip {b : Bool} {ρ : ℝ} {z : ℝ × ℝ} (hρ : 0 ≤ ρ) (hz : z.1 ∈ Icc (0 : ℝ) 1)
    (h : ρ * Real.exp (-(Real.pi * z.2)) ≤ 1) : neckPoint b ρ z ∈ HeegaardFloer.strip := by
  have h1 := equivRealProdCLM_edgeCoordinate
    (Complex.equivRealProdCLM.apply_symm_apply (neckPoint b ρ z))
  have h2 := (congrArg Prod.fst h1).ge.trans' (mul_nonneg hρ (mul_nonneg (Real.exp_pos _).le
    (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hz.1)
      (mul_le_of_le_one_right Real.pi_pos.le hz.2))))
  have h3 := (Complex.re_le_norm _).trans ((norm_eq_of_neckMap hρ h1).trans_le h)
  cases b
  · exact ⟨⟨h2, h3⟩, mem_univ _⟩
  · exact ⟨⟨by simpa [edgeCoordinate] using h3, by simpa [edgeCoordinate] using h2⟩, mem_univ _⟩

/-- A neck has no double points. -/
theorem injOn_neckPoint {b : Bool} {ρ : ℝ} (hρ : 0 < ρ) :
    InjOn (neckPoint b ρ) (Icc (0 : ℝ) 1 ×ˢ univ) := fun z hz q hq h => by
  have h1 := equivRealProdCLM_edgeCoordinate
    (Complex.equivRealProdCLM.apply_symm_apply (neckPoint b ρ z))
  have h2 := equivRealProdCLM_edgeCoordinate
    ((Complex.equivRealProdCLM.apply_symm_apply (neckPoint b ρ z)).trans h)
  have h3 := mul_left_cancel₀ hρ.ne'
    ((norm_eq_of_neckMap hρ.le h1).symm.trans (norm_eq_of_neckMap hρ.le h2))
  have h4 := congrArg Prod.snd (smul_right_injective _ hρ.ne' (h1.symm.trans h2))
  rw [neckMap, neckMap, h3] at h4
  have h5 := Real.injOn_cos ⟨by nlinarith [hz.1.1, Real.pi_pos], by nlinarith [hz.1.2, Real.pi_pos]⟩
    ⟨by nlinarith [hq.1.1, Real.pi_pos], by nlinarith [hq.1.2, Real.pi_pos]⟩
    (mul_left_cancel₀ (Real.exp_pos _).ne' (neg_injective h4))
  exact Prod.ext (mul_left_cancel₀ Real.pi_ne_zero h5)
    (mul_left_cancel₀ Real.pi_ne_zero (neg_injective (Real.exp_injective h3)))

/-- **The parts in the fibre of all discs** have a common bound on the necks and off the half discs,
without pole (then `q = (0, -1)`) and with one pole inside a neck. -/
theorem IsPoleTarget.exists_forall_neck_le {n N : ℕ} {M P X : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin (2 * n) → ℂ) M] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M] [TopologicalSpace P]
    [ChartedSpace (Fin (2 * n) → ℂ) P] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ P] [TopologicalSpace X]
    [ChartedSpace (Fin (2 * n) → ℂ) X] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X] {ι : M → Slice n}
    {κ : P → Slice n} {j : M → X} {i : P → X} (h : IsPoleTarget ι κ j i) (hn : n ≠ 0)
    (hι : IsKahlerEmbedding (d := 2 * n) ι) (hκ : IsKahlerEmbedding (d := 2 * n) κ)
    {μ : Fin (2 * n) → ℂ} (hY : range ι = fibre n μ) (hZ : range κ = poleSet n (fibrePolynomial μ))
    {C : Set M} (hC : IsCompact C) {Q : Set ℝ} (hQ : IsCompact Q) (hQs : Q ⊆ Ioo 0 1) :
    ∃ R : ℝ, ∀ {A : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ)
        ((X × (Fin N → ℂ)) × PlanePair)}, (∀ s ∈ Icc (0 : ℝ) 1, ∀ p v, A s p (A s p v) = -v) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ p : (X × (Fin N → ℂ)) × PlanePair, p.1.1 ∉ j '' C →
        ∀ v : Fin (2 * n + N + (1 + 1)) → ℂ,
          ((joinEquiv (2 * n) N).symm ((joinEquiv (2 * n + N) (1 + 1)).symm (A s p v)).1).1 =
            Complex.I • ((joinEquiv (2 * n) N).symm ((joinEquiv (2 * n + N) (1 + 1)).symm v).1).1) →
      ∀ {L V : Set (M × (Fin N → ℂ))}, (∀ p ∈ L ∪ V, p.1 ∈ C) → ∀ {x y u},
        IsDiscBetween (restingSet (Prod.map j id '' L))
          (movingSet (fun _ => id) (Prod.map j id '' V)) A x y u →
        ∀ {b ρ r q}, 0 < ρ → r ≤ 1 / 16 → ((∀ z, (u z).1.1 ∈ range j) ∧ q = (0, -1) ∨
          q.1 ∈ Q ∧ 2 * (ρ * Real.exp (-(Real.pi * q.2))) ≤ r ∧
            ∃ a c, HasResidue {p | p.1.1 ∈ range i}
              (fun p => extend i (fun z => poleFunction n (κ z)) 0 p.1.1) (stripForm u) a c ∧
                Complex.equivRealProdCLM a = neckPoint b ρ q) →
        (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ outerPart r, ∃ m, j m = (stripForm u z).1.1 ∧ ‖ι m‖ ≤ R) ∧
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, ρ * Real.exp (-(Real.pi * z.2)) ≤ 1 / 16 → z ≠ q →
          ∃ m, j m = (stripForm u (neckPoint b ρ z)).1.1 ∧ min 1 (dist z q) * ‖ι m‖ ≤ R := by
  obtain ⟨R, hR⟩ := h.exists_fibre_le (N := N) hn hι hκ hY hZ hC hQ hQs
  have hj := h.setOf_ne_zero hn hY hZ
  refine ⟨R, fun {A} hA hAC {L V} hLV {x y u} hu {b ρ r q} hρ hr hq => ?_⟩
  obtain ⟨h1, h2⟩ := hR hA hAC hLV hu
  rcases hq with ⟨hq, rfl⟩ | ⟨hqQ, hqr, a, c, ha, haq⟩
  · have hm : ∀ z ∈ HeegaardFloer.strip, ∃ m, j m = (stripForm u z).1.1 ∧ ‖ι m‖ ≤ R :=
      fun z hz => by
        obtain ⟨m, hm⟩ := hq (StripPath.stripPoint (z.2, ⟨z.1, hz.1⟩))
        rw [show u (StripPath.stripPoint (z.2, ⟨z.1, hz.1⟩)) = stripForm u z from
          StripPath.stripArc_eq_stripForm u z.2 ⟨z.1, hz.1⟩] at hm
        exact ⟨m, hm, h1 hq z hz m hm⟩
    refine ⟨fun z hz => hm z hz.1, fun z hz hz1 _ => ?_⟩
    obtain ⟨m, hm, hmR⟩ := hm _ (neckPoint_mem_strip (b := b) hρ.le hz.1 (by linarith))
    exact ⟨m, hm, (mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)).trans hmR⟩
  · have hm : ∀ z ∈ HeegaardFloer.strip, z ≠ neckPoint b ρ q → ∃ m, j m = (stripForm u z).1.1 :=
      fun z hz hza => hj.subset fun hzi h0 => hza <| by
        rw [← haq, ← (ha.eq_zero_iff (Complex.equivRealProdCLM.symm z) hz.1).1 (by
          simpa [planeForm] using ⟨hzi, h0⟩), ContinuousLinearEquiv.apply_symm_apply]
    obtain ⟨h3, h4⟩ := h2 ha
    refine ⟨fun z hz => ?_, fun z hz hz1 hzq => ?_⟩
    · have h5 := le_norm_edgeCoordinate_of_mem_outerPart hz.2 b
      have h6 := norm_eq_of_neckMap hρ.le (equivRealProdCLM_edgeCoordinate haq)
      have h7 : 2 * ‖edgeCoordinate b a‖ ≤ ‖edgeCoordinate b (z.1 + z.2 * Complex.I)‖ :=
        (h6 ▸ hqr).trans h5
      obtain ⟨m, hm⟩ := hm z hz.1 fun hzq => by
        rw [← Complex.equivRealProdCLM_symm_apply, hzq, ← haq,
          ContinuousLinearEquiv.symm_apply_apply, h6] at h7
        linarith [mul_pos hρ (Real.exp_pos (-(Real.pi * q.2)))]
      exact ⟨m, hm, h3 z hz.1 h7 m hm⟩
    · have hz2 : ρ * Real.exp (-(Real.pi * z.2)) ≤ 1 := by linarith
      obtain ⟨m, hm⟩ := hm _ (neckPoint_mem_strip hρ.le hz.1 hz2) fun h =>
        hzq (injOn_neckPoint hρ hz ⟨Ioo_subset_Icc_self (hQs hqQ), mem_univ _⟩ h)
      exact ⟨m, hm, h4 hρ hqQ (by linarith) haq hz.1 hz2 hm⟩

end SymplecticKhovanov
