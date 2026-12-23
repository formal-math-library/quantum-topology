/-
Representations on the graphs of odd periodic functions, from those of trigonometric polynomials.
-/
import Canon.Lemmas.Gauge.TorusSU2
import Canon.Lemmas.SU2Rep.HomSpace
import Mathlib.Analysis.Fourier.AddCircle

/-!
# From trigonometric polynomials to continuous functions

If every graph of an odd trigonometric polynomial in the pillowcase meets the representations of a
group, so does the graph of every continuous odd periodic function: the representations form a
compact space.

## Main results

* `FurtherProofs.PropertyP.exists_finsupp_abs_sub_lt`: odd trigonometric polynomials approximate.
* `FurtherProofs.PropertyP.exists_of_forall_trigonometric`: the passage to the limit.
-/

open Filter Topology Set Gauge
open Matrix (specialUnitaryGroup)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The difference of the values at `α` and `-α` of a trigonometric polynomial is a combination of
sines. -/
theorem odd_part_mem_span {q : C(AddCircle (2 * Real.pi), ℂ)}
    (hq : q ∈ Submodule.span ℂ (range (@fourier (2 * Real.pi)))) :
    (fun α : ℝ => (q α).re - (q ((-α : ℝ) : AddCircle (2 * Real.pi))).re) ∈
        Submodule.span ℝ (range fun (k : ℕ) (α : ℝ) => Real.sin (k * α)) ∧
      (fun α : ℝ => (q α).im - (q ((-α : ℝ) : AddCircle (2 * Real.pi))).im) ∈
        Submodule.span ℝ (range fun (k : ℕ) (α : ℝ) => Real.sin (k * α)) := by
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨n, rfl⟩ := hq
    have h : ∀ α : ℝ, fourier n (α : AddCircle (2 * Real.pi)) =
        Complex.exp ((n * α : ℝ) * Complex.I) := fun α => by
        rw [fourier_coe_apply]
        congr 1
        have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        push_cast
        field_simp
    simp only [h, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, mul_neg, Real.cos_neg,
      Real.sin_neg, sub_self, sub_neg_eq_add]
    refine ⟨Submodule.zero_mem _, ?_⟩
    rcases Int.natAbs_eq n with hn | hn
    · have hs : (fun α : ℝ => Real.sin (n * α)) ∈
          Submodule.span ℝ (range fun (k : ℕ) (α : ℝ) => Real.sin (k * α)) :=
        Submodule.subset_span ⟨n.natAbs, funext fun α => by
          conv_rhs => rw [hn]
          simp⟩
      exact Submodule.add_mem _ hs hs
    · have hs : (fun α : ℝ => Real.sin (n * α)) ∈
          Submodule.span ℝ (range fun (k : ℕ) (α : ℝ) => Real.sin (k * α)) := by
        have e : (fun α : ℝ => Real.sin (n * α)) = -fun α : ℝ => Real.sin (n.natAbs * α) :=
          funext fun α => by
            conv_lhs => rw [hn]
            simp
        rw [e]
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨n.natAbs, rfl⟩)
      exact Submodule.add_mem _ hs hs
  | zero =>
    simp only [ContinuousMap.zero_apply, Complex.zero_re, Complex.zero_im, sub_self]
    exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  | add q r _ _ hq hr =>
    refine ⟨?_, ?_⟩
    · convert Submodule.add_mem _ hq.1 hr.1 using 1
      ext α
      simp only [ContinuousMap.add_apply, Complex.add_re, Pi.add_apply]
      ring
    · convert Submodule.add_mem _ hq.2 hr.2 using 1
      ext α
      simp only [ContinuousMap.add_apply, Complex.add_im, Pi.add_apply]
      ring
  | smul a q _ hq =>
    refine ⟨?_, ?_⟩
    · convert Submodule.sub_mem _ (Submodule.smul_mem _ a.re hq.1)
        (Submodule.smul_mem _ a.im hq.2) using 1
      ext α
      simp only [ContinuousMap.smul_apply, smul_eq_mul, Complex.mul_re, Pi.sub_apply, Pi.smul_apply]
      ring
    · convert Submodule.add_mem _ (Submodule.smul_mem _ a.re hq.2)
        (Submodule.smul_mem _ a.im hq.1) using 1
      ext α
      simp only [ContinuousMap.smul_apply, smul_eq_mul, Complex.mul_im, Pi.add_apply, Pi.smul_apply]
      ring

/-- An odd continuous periodic function is a uniform limit of odd trigonometric polynomials. -/
theorem exists_finsupp_abs_sub_lt {g : ℝ → ℝ} (hg : Continuous g) (hodd : Function.Odd g)
    (hper : Function.Periodic g (2 * Real.pi)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℕ →₀ ℝ, ∀ α, |g α - c.sum fun k a => a * Real.sin (k * α)| < ε := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let F : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨fun x => (hper.lift x : ℂ), Complex.continuous_ofReal.comp (hg.quotient_liftOn' _)⟩
  have hF : F ∈ closure (Submodule.span ℂ (range (@fourier (2 * Real.pi))) : Set _) := by
    rw [← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]
    exact mem_univ _
  obtain ⟨q, hq, hd⟩ := Metric.mem_closure_iff.1 hF ε hε
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (Submodule.smul_mem _ (1 / 2 : ℝ) (odd_part_mem_span hq).1)
  refine ⟨c, fun α => ?_⟩
  have e : (c.sum fun k a => a * Real.sin (k * α)) =
      1 / 2 * ((q α).re - (q ((-α : ℝ) : AddCircle (2 * Real.pi))).re) := by
    have h := congrFun hc α
    rw [Finsupp.sum, Finset.sum_apply] at h
    exact h
  have hre : ∀ β : ℝ, |g β - (q β).re| < ε := fun β => by
    have h1 := (ContinuousMap.dist_apply_le_dist (f := F) (g := q) (β : AddCircle (2 * Real.pi))
      ).trans_lt hd
    rw [dist_eq_norm] at h1
    exact (Complex.abs_re_le_norm (F β - q β)).trans_lt h1
  have h1 := abs_lt.1 (hre α)
  have h2 := abs_lt.1 (hre (-α))
  rw [hodd α] at h2
  rw [e, abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Passage to the limit.**  If every graph `β = π + Σ c_k sin (k α)` of the pillowcase meets the
representations of the group in `SU(2)`, then the graph of every odd continuous periodic function
does. -/
theorem exists_of_forall_trigonometric {G : Type*} [Group G] {μ lam : G}
    (H : ∀ c : ℕ →₀ ℝ, ∃ (ρ : G →* specialUnitaryGroup (Fin 2) ℂ)
      (u : specialUnitaryGroup (Fin 2) ℂ) (α : ℝ), u * ρ μ * u⁻¹ = torusSU2 (Circle.exp α) ∧
        u * ρ lam * u⁻¹ =
          torusSU2 (Circle.exp (Real.pi + c.sum fun k a => a * Real.sin (k * α))))
    {g : ℝ → ℝ} (hg : Continuous g) (hodd : Function.Odd g)
    (hper : Function.Periodic g (2 * Real.pi)) :
    ∃ (ρ : G →* specialUnitaryGroup (Fin 2) ℂ) (u : specialUnitaryGroup (Fin 2) ℂ) (α : ℝ),
      u * ρ μ * u⁻¹ = torusSU2 (Circle.exp α) ∧
        u * ρ lam * u⁻¹ = torusSU2 (Circle.exp (Real.pi + g α)) := by
  have := SU2Rep.compactSpace_su2
  have hT : Continuous torusSU2 := continuous_induced_rng.2 (Continuous.matrix_diagonal
    (continuous_pi fun i => by
      fin_cases i
      · exact continuous_subtype_val
      · exact continuous_subtype_val.comp continuous_inv))
  choose c hc using fun n : ℕ => exists_finsupp_abs_sub_lt hg hodd hper (ε := 1 / (n + 1))
    (by positivity)
  have H' : ∀ n, ∃ (ρ : G →* specialUnitaryGroup (Fin 2) ℂ) (α : ℝ), α ∈ Icc (-Real.pi) Real.pi ∧
      ρ μ = torusSU2 (Circle.exp α) ∧ ρ lam =
        torusSU2 (Circle.exp (Real.pi + (c n).sum fun k a => a * Real.sin (k * α))) := fun n => by
    obtain ⟨ρ, u, α, h1, h2⟩ := H (c n)
    have he : Circle.exp (Complex.arg (Circle.exp α : ℂ)) = Circle.exp α := Circle.exp_arg _
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
    refine ⟨(MulAut.conj u).toMonoidHom.comp ρ, Complex.arg (Circle.exp α : ℂ),
      ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, h1.trans (congrArg torusSU2 he.symm), ?_⟩
    refine h2.trans (congrArg (fun t => torusSU2 (Circle.exp (Real.pi + t)))
      (Finsupp.sum_congr fun k _ => ?_))
    rw [hm, mul_add, ← mul_assoc, ← Int.cast_natCast k, ← Int.cast_mul, Real.sin_add_int_mul_two_pi]
  choose ρ α hα hμ hl using H'
  obtain ⟨⟨φ, t⟩, ⟨⟨σ, rfl⟩, -⟩, hlim⟩ := ((SU2Rep.isClosed_range_coe (Γ := G)).isCompact.prod
    (isCompact_Icc (a := -Real.pi) (b := Real.pi))).ultrafilter_le_nhds
    ((hyperfilter ℕ).map fun n => ((fun γ => ρ n γ), α n))
    (tendsto_principal.2 (Eventually.of_forall fun n => ⟨⟨ρ n, rfl⟩, hα n⟩))
  replace hlim : Tendsto (fun n => ((fun γ => ρ n γ), α n)) (hyperfilter ℕ)
    (𝓝 ((fun γ => σ γ), t)) := hlim
  have hσ : ∀ γ, Tendsto (fun n => ρ n γ) (hyperfilter ℕ) (𝓝 (σ γ)) := fun γ =>
    tendsto_pi_nhds.1 hlim.fst_nhds γ
  have ht : Tendsto α (hyperfilter ℕ) (𝓝 t) := hlim.snd_nhds
  have hsmall : Tendsto (fun n => ((c n).sum fun k a => a * Real.sin (k * α n)) - g (α n))
      (hyperfilter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop)
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (hc n (α n)).le
  refine ⟨σ, 1, t, ?_, ?_⟩
  · rw [one_mul, inv_one, mul_one]
    refine tendsto_nhds_unique (hσ μ) ?_
    simp only [hμ]
    exact ((hT.comp Circle.exp.continuous).tendsto t).comp ht
  · rw [one_mul, inv_one, mul_one]
    refine tendsto_nhds_unique (hσ lam) ?_
    simp only [hl]
    refine ((hT.comp Circle.exp.continuous).tendsto _).comp (tendsto_const_nhds.add ?_)
    simpa using hsmall.add ((hg.tendsto t).comp ht)

end FurtherProofs.PropertyP

end
