/-
Paths of diffeomorphisms shifting a column of space up or down.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Marking
import Canon.Lemmas.Manifold.GermExtension
import Canon.Other.Proofs.Lemmas.Analysis.FibreDiffeomorph

/-!
# Shifts of columns

A compact set of the plane spans a column in space. A path of diffeomorphisms keeps the vertical
lines, moves an interval of heights in the column linearly in time and rests off a larger column
and a larger interval.

## Main results

* `HandleCalculus.Gamma4.exists_columnShift`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

/-- **Shifts of a column**, in heights measured from `o` in units of `k`: heights in `[a, b]`
which stay there move by `t * d` at the times `t` in the unit interval. -/
theorem exists_columnShift {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {l a b u : ℝ} (hla : l < a) (hbu : b < u) (d o : ℝ) {k : ℝ} (hk : k ≠ 0) :
    ∃ T : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath T ∧ (∀ p, T 0 p = p) ∧
      (∀ t p, (T t p).1 = p.1) ∧ (∀ t v, StrictMono fun z => (T t (v, z)).2) ∧
      (∀ t p, p.1 ∉ U ∨ (p.2 - o) / k ∉ Ioo l u → T t p = p) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ K, ∀ ζ ∈ Icc a b, ζ + t * d ∈ Icc a b →
        T t (v, o + k * ζ) = (v, o + k * (ζ + t * d)) := by
  obtain ⟨χ, hχ, hχI, hχ1, C, -, hCU, hχ0⟩ := Manifold.exists_contDiff_eq_one_near hK hU hKU
  let τ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  set s : ℂ × ℝ → ℝ := fun q => χ q.1 * (d * (q.2 * τ q.2))
  have hs : ContDiff ℝ ∞ s := (hχ.comp contDiff_fst).mul
    (contDiff_const.mul (contDiff_snd.mul (τ.contDiff.comp contDiff_snd)))
  have hS : ∀ q, |s q| ≤ |d| * 2 := fun q => by
    have h2 : |q.2 * τ q.2| ≤ 2 := by
      by_cases hq : |q.2| ≤ 2
      · rw [abs_mul, abs_of_nonneg (τ.nonneg (x := q.2))]
        nlinarith [τ.le_one (x := q.2), τ.nonneg (x := q.2), abs_nonneg q.2]
      · rw [τ.zero_of_le_dist (by rw [Real.dist_0_eq_abs]; exact (not_le.1 hq).le), mul_zero,
          abs_zero]
        norm_num
    rw [abs_mul, abs_mul, abs_of_nonneg (hχI q.1).1]
    nlinarith [(hχI q.1).2, (hχI q.1).1, abs_nonneg d, abs_nonneg (q.2 * τ q.2),
      mul_le_mul_of_nonneg_left h2 (abs_nonneg d)]
  obtain ⟨Φ, hΦ1, hΦm, hΦt, hΦ0⟩ := Canon.exists_diffeomorph_shift hs hS hla hbu
  have hsymm1 : ∀ p, (Φ.symm p).1 = p.1 := fun p => by
    conv_rhs => rw [← Φ.apply_symm_apply p]
    rw [hΦ1]
  let f : ℝ → ℂ × ℝ → ℂ × ℝ := fun t p => (p.1, o + k * (Φ ((p.1, t), (p.2 - o) / k)).2)
  let g : ℝ → ℂ × ℝ → ℂ × ℝ := fun t p => (p.1, o + k * (Φ.symm ((p.1, t), (p.2 - o) / k)).2)
  have hin : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => ((q.2.1, q.1), (q.2.2 - o) / k) :=
    ((contDiff_fst.comp contDiff_snd).prodMk contDiff_fst).prodMk
      (((contDiff_snd.comp contDiff_snd).sub contDiff_const).div_const _)
  have hsec : ∀ {Ψ : ((ℂ × ℝ) × ℝ) → (ℂ × ℝ) × ℝ}, ContDiff ℝ ∞ Ψ →
      ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) =>
        ((q.2.1, o + k * (Ψ ((q.2.1, q.1), (q.2.2 - o) / k)).2) : ℂ × ℝ) := fun hΨ =>
    (contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_const.add (contDiff_const.mul (contDiff_snd.comp (hΨ.comp hin))))
  have hinv : ∀ {Ψ Ψ' : ((ℂ × ℝ) × ℝ) → (ℂ × ℝ) × ℝ}, (∀ p, (Ψ p).1 = p.1) →
      (∀ p, Ψ' (Ψ p) = p) → ∀ (t : ℝ) (p : ℂ × ℝ),
        ((p.1, o + k * (Ψ' ((p.1, t), (o + k * (Ψ ((p.1, t), (p.2 - o) / k)).2 - o) / k)).2) :
          ℂ × ℝ) = p := by
    intro Ψ Ψ' h1 h2 t p
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hk]
    conv_lhs => rw [show ((p.1, t), (Ψ ((p.1, t), (p.2 - o) / k)).2) =
      Ψ ((p.1, t), (p.2 - o) / k) from Prod.ext (h1 ((p.1, t), (p.2 - o) / k)).symm rfl, h2]
    simp [mul_div_cancel₀ _ hk]
  let T : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun t =>
    { toEquiv := ⟨f t, g t, hinv hΦ1 Φ.symm_apply_apply t, hinv hsymm1 Φ.apply_symm_apply t⟩
      contMDiff_toFun :=
        ((hsec Φ.contDiff).comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun :=
        ((hsec Φ.symm.contDiff).comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  have hfix : ∀ t p, s (p.1, t) = 0 ∨ (p.2 - o) / k ∉ Ioo l u → T t p = p := fun t p h => by
    show f t p = p
    simp only [f, hΦ0 _ _ h]
    simp [mul_div_cancel₀ _ hk]
  refine ⟨T, ⟨hsec Φ.contDiff, hsec Φ.symm.contDiff⟩, fun p => hfix 0 p (.inl (by simp [s])),
    fun t p => rfl, fun t v z z' hz => ?_, fun t p h => hfix t p (h.imp_left fun hv => ?_),
    fun t ht v hv ζ hζ hζ' => ?_⟩
  · show o + k * (Φ ((v, t), (z - o) / k)).2 < o + k * (Φ ((v, t), (z' - o) / k)).2
    rcases hk.lt_or_gt with hk | hk
    · have := hΦm (v, t) (div_lt_div_of_neg_of_lt hk (sub_lt_sub_right hz o))
      simpa using mul_lt_mul_of_neg_left this hk
    · have := hΦm (v, t) (div_lt_div_of_pos_right (sub_lt_sub_right hz o) hk)
      simpa using mul_lt_mul_of_pos_left this hk
  · simp [s, hχ0 _ fun hC => hv (hCU hC)]
  · have e : s (v, t) = t * d := by
      simp only [s]
      rw [hχ1.self_of_nhdsSet v hv, τ.one_of_mem_closedBall
        (by rw [Metric.mem_closedBall, Real.dist_0_eq_abs, abs_le]; constructor <;> linarith [ht.1,
            ht.2])]
      ring
    show f t (v, o + k * ζ) = _
    simp only [f, add_sub_cancel_left, mul_div_cancel_left₀ _ hk]
    rw [hΦt _ _ hζ (by rw [e]; exact hζ'), e]

end HandleCalculus.Gamma4

end
