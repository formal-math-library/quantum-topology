/-
The loops and the code of an analytic model of a bordered diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.CodeTransport
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.Diagram
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Loops

/-!
# The code of an analytic model

On an analytic model of a bordered diagram the pulled back loops leave backwards by the back ends,
so the code of the diagram is one of the model, which is nice if the diagram is.

## Main definitions

* `FloerTheory.BorderedUniqueness.pulledLoop`: the loops pulled back.

## Main results

* `FloerTheory.BorderedUniqueness.IsModel.isLoopPair`: they form a pair of loops.
* `FloerTheory.BorderedUniqueness.IsModel.isBorderedCode`: the code.
* `FloerTheory.BorderedUniqueness.IsModel.isNiceBorderedDiagram`: niceness.
-/

open scoped Topology Real
open Set Filter Metric Function HeegaardFloer BorderedFloer
open BorderedFloer.AnalyticDiagramTest (torusCircle directions)
open BorderedFloer.AnalyticDiagramTest renaming rotation → eighthTurn

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {S : Set M}

/-- The loops of the surface pulled back to the model. -/
def pulledLoop (Φ : X ≃ₜ S) (l : Fin 2 → Circle → M) (hlS : ∀ s u, l s u ∈ S) (s : Fin 2)
    (u : Circle) : X :=
  Φ.symm ⟨l s u, hlS s u⟩

/-- The pulled back loops lie over the loops. -/
theorem coe_pulledLoop (Φ : X ≃ₜ S) {l : Fin 2 → Circle → M} (hlS : ∀ s u, l s u ∈ S) (s : Fin 2)
    (u : Circle) : (Φ (pulledLoop Φ l hlS s u) : M) = l s u := by
  simp [pulledLoop]

/-- The back ends are the directions one and `i` turned. -/
theorem exp_directions_backEnd (s : Fin 2) :
    Complex.exp ((directions (backEnd s) : ℂ) * Complex.I) =
      eighthTurn (![1, Complex.I] s) := by
  fin_cases s
  · exact (AnalyticDiagramTest.turned_direction 0).trans (by simp)
  · exact (AnalyticDiagramTest.turned_direction 3).trans (by simp)

variable {g m : ℕ} {H : AnalyticBorderedDiagram torusCircle} {hg : H.alphaCount = g}
  {Φ : H.Surface ≃ₜ S} {ρ : ℝ} {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M}
  {l : Fin 2 → Circle → M} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
  {pt : Fin m → M} {c : Fin m → OpenPartialHomeomorph S ℂ} {w : M}

/-- **The pulled back loops form a pair of loops.** -/
theorem IsModel.isLoopPair (hM : IsModel H hg Φ ρ a b l (c p₀))
    (hl : ∀ s, Topology.IsEmbedding (l s)) (hl1 : l 1 1 = l 0 1) (hlS : ∀ s u, l s u ∈ S)
    (h : IsBorderedCodeAt S a b l p₀ edge low up P pt c w) :
    IsLoopPair H (pulledLoop Φ l hlS) := by
  obtain ⟨-, -, hc, ⟨ε, hε, hll⟩, -⟩ := h
  obtain ⟨hPs, hP0, hft, -, -⟩ := H.endChart_spec
  intro s
  refine ⟨Φ.symm.isEmbedding.comp ((hl s).codRestrict S _), ?_, ?_, ?_⟩
  · ext x
    rw [hM.mem_arc]
    exact ⟨fun ⟨u, e⟩ => ⟨u, by rw [← e, coe_pulledLoop]⟩,
      fun ⟨u, e⟩ => ⟨u, Φ.injective (Subtype.ext ((coe_pulledLoop Φ hlS s u).trans e))⟩⟩
  · refine Φ.injective (Subtype.ext ?_)
    rw [coe_pulledLoop, hM.puncture_eq]
    fin_cases s
    exacts [rfl, hl1]
  · have hlim : Tendsto (fun t : ℝ => pulledLoop Φ l hlS s (Circle.exp (2 * π * -t)))
        (𝓝[>] 0) (𝓝 H.puncture) := by
      have hc : Continuous fun t : ℝ => pulledLoop Φ l hlS s (Circle.exp (2 * π * -t)) :=
        Φ.symm.continuous.comp (((hl s).continuous.comp (by fun_prop)).subtype_mk _)
      have hl0 : pulledLoop Φ l hlS s (Circle.exp (2 * π * -0)) = H.puncture := by
        refine Φ.injective (Subtype.ext ?_)
        rw [coe_pulledLoop, hM.puncture_eq]
        simp only [neg_zero, mul_zero, Circle.exp_zero]
        fin_cases s
        exacts [rfl, hl1]
      exact hl0 ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [hlim (H.endChart.open_source.mem_nhds hPs), Ioo_mem_nhdsGT hε] with t hx ht
    set x := pulledLoop Φ l hlS s (Circle.exp (2 * π * -t))
    obtain ⟨r, hr, hr'⟩ : ∃ r ∈ Ioo (0 : ℝ) 1, l s (Circle.exp (2 * π * -t)) =
        (((c p₀).symm ((r : ℂ) * ![1, Complex.I] s) : S) : M) := by
      fin_cases s
      · simpa using (hll t ht).1
      · simpa using (hll t ht).2
    have hz : H.endChart x ∈ ball (0 : ℂ) 1 := hft ▸ H.endChart.map_source hx
    have hnorm : ∀ (r : ℝ), 0 ≤ r → ‖(r : ℂ) * ![1, Complex.I] s‖ = r := fun r hr => by
      fin_cases s <;> simp [abs_of_nonneg hr]
    have hsmall : (ρ : ℂ) * eighthTurn.symm (H.endChart x) ∈ (c p₀).target := by
      rw [(hc p₀).1, mem_ball_zero_iff, norm_mul, norm_rotation_symm, Complex.norm_real,
        Real.norm_of_nonneg hM.factor_mem.1.le]
      nlinarith [hM.factor_mem.1, hM.factor_mem.2, norm_nonneg (H.endChart x),
        mem_ball_zero_iff.1 hz]
    have hu : (r : ℂ) * ![1, Complex.I] s ∈ (c p₀).target := by
      rw [(hc p₀).1, mem_ball_zero_iff, hnorm r hr.1.le]
      exact hr.2
    have e : (r : ℂ) * ![1, Complex.I] s =
        (ρ : ℂ) * eighthTurn.symm (H.endChart x) := by
      refine (c p₀).symm.injOn hu hsmall (Subtype.ext ?_)
      rw [← hM.chart_eq _ hz, H.endChart.left_inv hx, ← hr']
      exact (coe_pulledLoop Φ hlS s _).symm
    have hrρ : r = ρ * ‖H.endChart x‖ := by
      have := congrArg norm e
      rwa [hnorm r hr.1.le, norm_mul, norm_rotation_symm, Complex.norm_real,
        Real.norm_of_nonneg hM.factor_mem.1.le] at this
    have hne : ((ρ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hM.factor_mem.1.ne'
    have hrot : ((r / ρ : ℝ) : ℂ) * ![1, Complex.I] s =
        eighthTurn.symm (H.endChart x) := by
      push_cast
      rw [div_mul_eq_mul_div, e, mul_div_cancel_left₀ _ hne]
    refine ⟨r / ρ, ⟨div_pos hr.1 hM.factor_mem.1, ?_⟩, ?_⟩
    · rw [div_lt_one hM.factor_mem.1, hrρ]
      nlinarith [hM.factor_mem.1, mem_ball_zero_iff.1 hz]
    · rw [BorderedFloer.Gluing.chartPolar, hM.angle_eq, exp_directions_backEnd]
      have : ((r / ρ : ℝ) : ℂ) * eighthTurn (![1, Complex.I] s) =
          H.endChart x := by
        rw [← eighthTurn.apply_symm_apply (H.endChart x), ← hrot]
        exact mul_left_comm _ _ _
      rw [this, H.endChart.left_inv hx]

/-- **The code of the model.** -/
theorem IsModel.isBorderedCode (hM : IsModel H hg Φ ρ a b l (c p₀)) (hlS : ∀ s u, l s u ∈ S)
    (hS : (⋃ i, range (a i)) ∪ (⋃ s, range (l s)) ∪ (⋃ j, range (b j)) ⊆ S)
    (h : IsBorderedCodeAt S a b l p₀ edge low up P pt c w) :
    IsBorderedCode univ (fun i => H.alpha (i.cast hg.symm))
      (fun j => H.beta (j.cast (by omega))) (pulledLoop Φ l hlS) p₀ edge low up P := by
  obtain ⟨pt', w', -, -, h'⟩ := isBorderedCodeAt_pullback (a' := fun i => H.alpha (i.cast hg.symm))
    (b' := fun j => H.beta (j.cast (by omega))) (l' := pulledLoop Φ l hlS) Φ hM.mem_alpha
    hM.mem_beta (coe_pulledLoop Φ hlS) hS h
  exact ⟨pt', _, w', h'⟩

/-- **The model of a nice diagram is nice.** -/
theorem IsModel.isNiceBorderedDiagram {c₀ : OpenPartialHomeomorph S ℂ}
    (hM : IsModel H hg Φ ρ a b l c₀) (hlS : ∀ s u, l s u ∈ S)
    (hS : (⋃ i, range (a i)) ∪ (⋃ s, range (l s)) ∪ (⋃ j, range (b j)) ⊆ S)
    (h : IsNiceBorderedDiagram S a b l) :
    IsNiceBorderedDiagram univ (fun i => H.alpha (i.cast hg.symm))
      (fun j => H.beta (j.cast (by omega))) (pulledLoop Φ l hlS) :=
  isNiceBorderedDiagram_pullback Φ hM.mem_alpha hM.mem_beta (coe_pulledLoop Φ hlS) hS h

end FloerTheory.BorderedUniqueness
