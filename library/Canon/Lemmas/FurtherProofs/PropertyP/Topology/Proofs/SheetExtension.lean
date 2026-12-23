/-
A map to the circle next to a side extends to the complement of a fibre.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.DualSpineMap
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.SideCrossing

/-!
# Extension to the complement of a fibre

In the context of a hierarchy a map to the circle next to the side extends to the complement of the
fibre of the turning map `E` over `1`.  Next to the fibre the extension does not depend on the
distance and is, on each side, a crossing map.

The complement of the fibre is carried by a flow into the union of the level `-1` and a
neighbourhood of the side, along which the map was extended before.

## Main results

* `FurtherProofs.PropertyP.exists_sheetExtension`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {H : N → ℝ} {E f : N → ℂ} {φ : ℝ → N → N}

/-- Every point is carried to the level `-1` or next to the side. -/
theorem IsSlowFlow.arrive_arg (hφ : IsSlowFlow H E φ) (hE1 : ∀ x, ‖E x‖ = 1) {x : N}
    (h0 : H (φ (-arg (-E x)) x) = 0) : E (φ (-arg (-E x)) x) = -1 := by
  set θ := arg (-E x)
  have hθ : E x = -exp (θ * I) := by
    have h1 := norm_mul_exp_arg_mul_I (-E x)
    rw [norm_neg, hE1, ofReal_one, one_mul] at h1
    rw [h1, neg_neg]
  rcases le_total θ 0 with h1 | h1
  · have h2 := (hφ.arrive (x := x) (θ := Real.pi + θ) (T := -θ)
      (by linarith [neg_pi_lt_arg (-E x)]) (by linarith) (by linarith) (by
        rw [hθ]
        push_cast
        rw [add_mul, exp_add, exp_pi_mul_I, neg_one_mul]) h0 (right_mem_Icc.2 (by linarith))).2
    rw [h2]
    simp
  · have h2 := (hφ.reverse.arrive (x := x) (θ := Real.pi - θ) (T := θ)
      (by linarith [arg_le_pi (-E x)]) h1 (by linarith) (by
        simp only [hθ]
        rw [map_neg, ← exp_conj]
        push_cast
        rw [sub_mul, exp_sub, exp_pi_mul_I]
        simp [exp_neg, neg_div]) h0 (right_mem_Icc.2 h1)).2
    have h3 := congrArg conj h2
    simpa using h3

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {h : N → ℝ} {a b χ : N → ℂ} {J : S × ℝ → N} {ρ : ℝ} {U : Set N}

/-- **A map to the circle next to the side extends to the complement of the fibre** and is, on both
sides of the fibre, a crossing map.  It winds along a closed curve in the level `-1`. -/
theorem exists_sheetExtension (o : Manifold.Orientation (𝓡 3) N) (hc : IsContext h a b E)
    (hJ : IsCollar E J ρ) (hU : IsOpen U) (hhU : {x | 0 ≤ h x} ⊆ U)
    (hχ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ χ U) (hχ1 : ∀ x ∈ U, ‖χ x‖ = 1) :
    ∃ (Φ : N → ℂ) (g g' : S → ℂ) (ρ' : ℝ) (c : ℝ → N) (n : ℤ),
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ Φ {x | E x ≠ 1} ∧ (∀ x, E x ≠ 1 → ‖Φ x‖ = 1) ∧
      IsCrossing g (fun s => b (J (s, 0))) ∧ IsCrossing g' (fun s => b (J (s, 0))) ∧
      ρ' ∈ Ioc 0 ρ ∧ (∀ s, ∀ t ∈ Ioo 0 ρ', Φ (J (s, t)) = g s) ∧
      (∀ s, ∀ t ∈ Ioo (-ρ') 0, Φ (J (s, t)) = g' s) ∧
      (∀ x, 0 ≤ h x → ∀ᶠ y in 𝓝 x, Φ y = χ y) ∧
      IsClosedCurve {x | h x < 0 ∧ E x = -1} c ∧ n ≠ 0 ∧ HasDegree Φ c n := by
  have hπ := Real.pi_gt_three
  have hE := hc.contMDiff
  have hE1 := hc.toTurnsOutside.norm_eq_one
  -- a narrow collar
  obtain ⟨ρ₁, hρ₁, hρ₁ρ, hρ₁1⟩ : ∃ ρ₁ > 0, ρ₁ ≤ ρ ∧ ρ₁ ≤ 1 :=
    ⟨min ρ 1, lt_min hJ.pos one_pos, min_le_left _ _, min_le_right _ _⟩
  have hρπ : ρ₁ < Real.pi := by linarith
  have hJ₁ := hJ.mono hρ₁ hρ₁ρ
  have hJ₂ := hJ₁.reverse hρπ.le
  obtain ⟨oS⟩ := hJ₁.nonempty_orientation hρπ.le hE o
  have h3 := hJ₁.hasDualCurves hρπ.le hc.hasDualCurves
  obtain ⟨H, φ, f, c, n, hφ, hfχ, hf, hp, hp', hcc, hn, θ, hθ, hθn, hθf⟩ :=
    hc.exists_spineMap oS hJ₁ hρπ.le hU hhU hχ hχ1
  -- the map on the complement of the fibre
  set ψ : N → N := fun x => φ (-arg (-E x)) x with hψ
  have hψs : ∀ x, E x ≠ 1 → ContMDiffAt (𝓡 3) (𝓡 3) ∞ ψ x := fun x hx => by
    have h1 : -E x ∈ slitPlane := by
      let w : Circle := ⟨-E x, mem_sphere_zero_iff_norm.2 (by rw [norm_neg, hE1])⟩
      exact Circle.coe_mem_slitPlane fun e : w = -1 =>
        hx (neg_injective (congrArg ((↑) : Circle → ℂ) e))
    exact hφ.contMDiff.contMDiffAt.comp x (((contDiff_neg.contMDiff.contMDiffAt.comp x
      ((Manifold.contDiffAt_arg h1).contMDiffAt.comp x
        ((contDiff_neg.comp_contMDiff hE) x)))).prodMk contMDiffAt_id)
  have hfψ : ∀ x, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ f (ψ x) ∧ ‖f (ψ x)‖ = 1 := fun x =>
    hf _ (hφ.arrive_arg hE1)
  -- crossing maps on both sides
  obtain ⟨η, hη, hg⟩ := hφ.exists_isCrossing oS hJ₁ hρπ hf hc.contMDiff_right hc.norm_right h3 hp
  obtain ⟨η', hη', hg'⟩ := hφ.reverse.exists_isCrossing oS hJ₂ hρπ (f := f) (b := b)
    (fun y hy => hf y fun h0 => by simpa using congrArg conj (hy h0)) hc.contMDiff_right
    hc.norm_right h3 (by simpa using hp')
  simp only [neg_zero] at hg'
  -- constancy on both sides
  obtain ⟨Φ₁, h11, h12, h13, h14⟩ := hJ₁.exists_constant hρπ hE (Φ := f ∘ ψ)
    (fun x hx => ((hfψ x).1.comp x (hψs x hx)).contMDiffWithinAt) (fun x _ => (hfψ x).2) hη
  have hconj : ∀ x, conj (E x) ≠ 1 ↔ E x ≠ 1 := fun x =>
    (map_eq_one_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).not
  obtain ⟨Φ, h21, h22, h23, h24⟩ := hJ₂.exists_constant hρπ (conjCLE.contDiff.comp_contMDiff hE)
    (Φ := Φ₁) (by simpa only [hconj] using h11) (fun x hx => h12 x ((hconj x).1 hx)) hη'
  simp only [hconj] at h21 h22
  refine ⟨Φ, _, _, ρ₁ / 4, c, n, h21, h22, hg, hg', ⟨by positivity, by linarith⟩, fun s t ht => ?_,
    fun s t ht => ?_, fun x hx => ?_, hcc, hn, θ, hθ, hθn, fun t => ?_⟩
  · have h1 := hJ₂.arg_apply hρπ.le s (t := -t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simp only [neg_neg] at h1
    have h2 := hJ₁.apply_eq s (ρ₁ / 2) ⟨by linarith, by linarith⟩
    have h4 := hJ₁.arg_apply hρπ.le s (t := ρ₁ / 2) ⟨by linarith, by linarith⟩
    have h5 : 0 < (E (J (s, ρ₁ / 2))).im := by
      rw [h2, exp_ofReal_mul_I_im]
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
    rw [h24 _ (by rw [h1]; exact fun h => by linarith [h.1, ht.1]), h13 s t ht, comp_apply, hψ]
    simp only
    rw [arg_neg_eq_arg_sub_pi_of_im_pos h5, h4, neg_sub]
  · have h2 := hJ₁.apply_eq s (-(ρ₁ / 2)) ⟨by linarith, by linarith⟩
    have h4 := hJ₁.arg_apply hρπ.le s (t := -(ρ₁ / 2)) ⟨by linarith, by linarith⟩
    have h5 : (E (J (s, -(ρ₁ / 2)))).im < 0 := by
      rw [h2, exp_ofReal_mul_I_im, Real.sin_neg, neg_lt_zero]
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
    have h6 := h23 s (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simp only [neg_neg] at h6
    rw [h6, h14 _ (by rw [h4]; exact fun h => by linarith [h.1]), comp_apply, hψ]
    simp only
    rw [arg_neg_eq_arg_add_pi_of_im_neg h5, h4, neg_add_eq_sub]
  · have h1 : ∀ z : ℂ, z.re < 0 → arg z ∉ Ioo 0 ρ₁ := fun z hz h => by
      refine hz.not_ge (abs_arg_le_pi_div_two_iff.1 ?_)
      rw [abs_of_pos h.1]
      linarith [h.2]
    filter_upwards [hfχ x hx, (continuous_re.comp hE.continuous).continuousAt.eventually_lt_const
      (hc.re_neg x hx)] with y hy hy1
    rw [h24 y (h1 _ (by simpa using hy1)), h14 y (h1 _ hy1), comp_apply, hψ]
    simp only
    rw [hφ.fixed y hy.1, hy.2]
  · have h1 := (hcc.mem t).2
    have h2 : Real.pi ∉ Ioo 0 ρ₁ := fun h => hρπ.not_gt h.2
    rw [h24 _ (by simpa [h1] using h2), h14 _ (by simpa [h1] using h2), comp_apply, hψ]
    simp only
    rw [h1, neg_neg, arg_one, neg_zero, hφ.zero, hθf]

end FurtherProofs.PropertyP

end
