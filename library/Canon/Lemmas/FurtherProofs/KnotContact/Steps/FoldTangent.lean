/-
The tangent spaces of a conormal cone at a fold of its chords.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.SymmetrySolutions
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.Lens
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.LineFrame

/-!
# The tangent spaces of the cone at a fold

At a fold of the chords of a knot the two edges of a strip over the lens lie on the conormal cone.
In the frame of the lines the tangent spaces of the cone along them are known: the first coordinate
moves along the edge of the lens, and the last one is real.

## Main results

* `KnotContact.LineFamily.IsFold.range_linkFrame_lower`,
  `KnotContact.LineFamily.IsFold.range_linkFrame_upper`: the tangent spaces along the two edges.
-/

open Set Filter Topology Metric

noncomputable section

namespace KnotContact

namespace LineFamily

variable {F : LineFamily} {r b ϱ a ε : ℝ} {h : ℝ → ℝ} {K : SpaceKnot} {p : Space} {ζ : ℂ × ℂ}
  {z t : ℝ}

/-- If curves of the cone have the given velocities in the frame, these are all tangent vectors. -/
theorem IsContact.range_linkFrame_eq (hF : F.IsContact r b) (hp : ∀ s, K 0 s ≠ p)
    (hζ : ζ ∈ ball 0 r) (ht : 0 < t) {d d' : ℂ} (hd : d ≠ 0) (hd' : d' ≠ 0)
    (hc : ∀ e : Fin 3 → ℝ, ∃ c : ℝ → (ℂ × ℂ) × ℂ, ∃ v, HasDerivAt c v 0 ∧
      c 0 = (ζ, Real.log t + z * Complex.I) ∧ F.toFrame ζ v = ![e 0 * d, e 1 * d', e 2] ∧
        ∀ᶠ s in 𝓝 0, F.chart (c s) ∈ conormalCone K ∪ fibreCone p) :
    range (linkFrame K p (F.point ζ z t)) =
      range fun e : Fin 3 → ℝ => F.frame ζ z t ![e 0 * d, e 1 * d', e 2] := by
  let A : (Fin 3 → ℝ) →ₗ[ℝ] Vec :=
    { toFun := fun e => ![e 0 * d, e 1 * d', e 2]
      map_add' := fun e e' => by
        ext i
        fin_cases i <;> simp [add_mul]
      map_smul' := fun s e => by
        ext i
        fin_cases i <;> simp [mul_assoc] }
  have hA : Function.Injective A := (injective_iff_map_eq_zero _).2 fun e he => by
    have h0 := congrFun he 0
    have h1 := congrFun he 1
    have h2 := congrFun he 2
    ext i
    fin_cases i
    · simpa [A, hd] using h0
    · simpa [A, hd'] using h1
    · simpa [A] using h2
  let B : (Fin 3 → ℝ) →ₗ[ℝ] Phase := (F.frame ζ z t).toLinearMap ∘ₗ A
  have hB : Function.Injective B := (hF.bijective_frame hζ z ht).injective.comp hA
  have h0 : F.chart (ζ, Real.log t + z * Complex.I) = F.point ζ z t := by
    simp [chart, Real.exp_log ht]
  have hle : LinearMap.range B ≤ (linkFrame K p (F.point ζ z t)).range := by
    rintro _ ⟨e, rfl⟩
    obtain ⟨c, v, hc, hc0, hv, hcL⟩ := hc e
    have h1 : HasFDerivAt F.chart _ (c 0) := ((hF.contDiffOn_chart.contDiffAt
      ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨by rwa [hc0], mem_univ _⟩)).differentiableAt
        (by simp)).hasFDerivAt
    have h2 := h1.comp_hasDerivAt 0 hc
    have h3 : _ ∈ range (linkFrame K p (F.chart (c 0))) := mem_range_linkFrame hp h2 hcL
    rw [hc0, h0, hF.fderiv_chart_eq_frame (q := (ζ, Real.log t + z * Complex.I)) hζ, hv] at h3
    simpa [Real.exp_log ht, B, A] using h3
  have heq := Submodule.eq_of_le_of_finrank_le hle (by
    rw [LinearMap.finrank_range_of_inj hB]
    exact LinearMap.finrank_range_le _)
  exact (congrArg ((↑) : Submodule ℝ Phase → Set Phase) heq).symm

namespace IsFold

variable (hF : F.IsFold (conormalCone K ∪ fibreCone p) r b ϱ a ε h) (hp : ∀ s, K 0 s ≠ p)
include hF hp

/-- The tangent spaces of the cone near the beginning of the chords. -/
theorem range_linkFrame_lower {x : ℝ} (hx : ((x : ℂ), (0 : ℂ)) ∈ ball 0 r) (ht : 0 < t) :
    range (linkFrame K p (F.point (x, 0) 0 t)) =
      range fun e : Fin 3 → ℝ => F.frame (x, 0) 0 t ![e 0 * 1, e 1 * 1, e 2] := by
  refine hF.toIsContact.range_linkFrame_eq hp hx ht one_ne_zero one_ne_zero fun e => ?_
  have hl (c : ℝ) : HasDerivAt (fun s : ℝ => (s * c : ℂ)) c 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const (c : ℂ)
  have h1 := (((hl (e 0)).const_add (x : ℂ)).prodMk (hl (e 1))).prodMk
    ((hl (e 2)).const_add (Real.log t : ℂ))
  refine ⟨_, _, h1, by simp, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [toFrame, slopeForm_apply, slope]
  · filter_upwards [h1.continuousAt.fst.eventually ((isOpen_ball (x := 0) (ε := r)).mem_nhds
      (by simpa using hx))] with s hs
    refine (hF.mem_iff _ hs _ ?_ _ (Real.exp_pos _)).2 (.inl ?_)
    · have := hF.pos
      have := hF.lt_length
      constructor <;> simp <;> linarith
    · simp

/-- The tangent spaces of the cone near the end of the chords. -/
theorem range_linkFrame_upper {x : ℝ}
    (hx : (x + arcHeight ϱ a x * Complex.I, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) r) (ht : 0 < t) :
    range (linkFrame K p (F.point (x + arcHeight ϱ a x * Complex.I, 0) (h x) t)) =
      range fun e : Fin 3 → ℝ => F.frame (x + arcHeight ϱ a x * Complex.I, 0) (h x) t
        ![e 0 * (1 + deriv (arcHeight ϱ a) x * Complex.I), e 1 * (1 + ε * Complex.I), e 2] := by
  have hd (y : ℝ) : (1 + y * Complex.I : ℂ) ≠ 0 := fun h => by
    simpa using congrArg Complex.re h
  have hxr : x ∈ Ioo (-r) r := abs_lt.1 <| by
    simpa using ((Complex.abs_re_le_norm _).trans (norm_fst_le _)).trans_lt (mem_ball_zero_iff.1 hx)
  refine hF.toIsContact.range_linkFrame_eq hp hx ht (hd _) (hd ε) fun e => ?_
  have hl (c : ℝ) : HasDerivAt (fun s : ℝ => s * c) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const c
  have h1 : HasDerivAt (fun s : ℝ => x + s * e 0) (e 0) 0 := (hl (e 0)).const_add x
  have h2 : HasDerivAt (fun s : ℝ => arcHeight ϱ a (x + s * e 0)) _ 0 :=
    (differentiableAt_arcHeight (a := a)
      ((abs_lt.2 hxr).trans hF.lt_radius)).hasDerivAt.comp_of_eq 0 h1 (by simp)
  have h3 : HasDerivAt (fun s : ℝ => h (x + s * e 0)) _ 0 :=
    (hF.hasDerivAt x hxr).comp_of_eq 0 h1 (by simp)
  have h4 : HasDerivAt (fun s : ℝ => ε * (s * e 1) ^ 2 / 2) 0 0 := by
    simpa using (((hl (e 1)).pow 2).const_mul ε).div_const 2
  have h5 := ((h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)).prodMk
    ((hl (e 1)).ofReal_comp.mul_const (1 + ε * Complex.I))).prodMk (((hl (e 2)).const_add
      (Real.log t)).ofReal_comp.add ((h3.add h4).ofReal_comp.mul_const Complex.I))
  refine ⟨_, _, h5, by simp, ?_, ?_⟩
  · ext i
    fin_cases i
    · simp [toFrame]
      ring
    · simp [toFrame]
    · simp [toFrame, slopeForm_apply, slope]
  · have h6 : h x ∈ Ioo (-r) (b + r) := by
      have h6 := abs_lt.1 (hF.abs_sub_lt x hxr)
      have := hF.pos
      have := hF.lt_length
      constructor <;> linarith
    filter_upwards [h5.continuousAt.fst.eventually ((isOpen_ball (x := 0) (ε := r)).mem_nhds
      (by simpa using hx)), (Complex.continuous_im.continuousAt.comp h5.continuousAt.snd).eventually
        ((isOpen_Ioo (a := -r) (b := b + r)).mem_nhds (by simpa using h6))] with s hs hs'
    exact (hF.mem_iff _ hs _ hs' _ (Real.exp_pos _)).2
      (.inr ⟨by simp, by simp [mul_comm], by simp [-Complex.ofReal_mul, -Complex.ofReal_pow]⟩)

end IsFold

end LineFamily

end KnotContact

end
