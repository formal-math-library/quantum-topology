import Canon.Lemmas.FloerTheory.NegativeDefinite.Cancel.Proofs.PairCoordinates
import Canon.Lemmas.HandleCalculus.Proofs.Morse.GeneralPosition.Tube

/-!
# Orbits into the upper point of a pair

The orbits into a linear zero of index two on a four-manifold cross a circle of its stable disc.
If one point of the circle lies on an orbit out of a zero of index one and the orbits of all
other points pass below a level, then this is the only orbit into the upper point from above the
level.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.eq_lower_of_into_upper`: the uniqueness.
-/

noncomputable section

open Set Filter Canon Canon.MorseDynamics

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
  {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {p q : M}
  {χp χq : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))} {Rp Rq ρ r β : ℝ}

/-- **Orbits into the upper point.**  An orbit into the upper point from a rest point above the
level `β` is the orbit through the section at the lower point. -/
theorem eq_lower_of_into_upper (hX : IsPseudoGradient f X) (hF : IsFlowOf φ X)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (hp : IsLinearChart X p 1 χp)
    (hq : IsLinearChart X q 2 χq) (hRp : coordBox Rp ⊆ χp.target)
    (hRq : coordBox Rq ⊆ χq.target) (hρ : |ρ| < Rp) (hr : 0 < r) (hrR : r < Rq)
    (hcen : ∃ τ, φ τ (χp.symm (lowerSection ρ 0)) = χq.symm !₂[r, 0, 0, 0])
    (hlow : ∀ θ : ℝ, 0 < |θ| → |θ| ≤ Real.pi →
      ∃ τ, f (φ τ (χq.symm !₂[r * Real.cos θ, r * Real.sin θ, 0, 0])) ≤ β)
    {x z : M} (hzβ : β < f z) (hzq : z ≠ q)
    (h1 : Tendsto (fun t => φ t x) atBot (𝓝 z)) (h2 : Tendsto (fun t => φ t x) atTop (𝓝 q)) :
    z = p ∧ ∃ t, x = φ t (χp.symm (lowerSection ρ 0)) := by
  have hXs := hX.contMDiff_field
  obtain ⟨t₀, hs, hbox, hzero⟩ := (hq.tendsto_atTop_iff hF hXs (hr.trans hrR) hRq).1 h2
  set y := χq (φ t₀ x)
  have hy2 : y 2 = 0 := hzero 2 (by simp [morseSign])
  have hy3 : y 3 = 0 := hzero 3 (by simp [morseSign])
  set c : ℂ := ⟨y 0, y 1⟩
  have hc : 0 < ‖c‖ := norm_pos_iff.2 fun hc => hzq <| by
    have hy : y = 0 := by
      ext l
      fin_cases l
      exacts [congrArg Complex.re hc, congrArg Complex.im hc, hy2, hy3]
    have hxq : φ t₀ x = q := χq.injOn hs hq.mem_source (hy.trans hq.map_center.symm)
    have hxq' : x = q := by
      have := congrArg (φ (-t₀)) hxq
      rwa [← hF.map_add, neg_add_cancel, hF.map_zero, hq.flow_center hF hXs] at this
    simp only [hxq', hq.flow_center hF hXs, tendsto_const_nhds_iff] at h1
    exact h1.symm
  -- the radial flow to the circle
  set θ := Complex.arg c
  set s := Real.log (‖c‖ / r)
  have hs' : Real.exp (-s) = r / ‖c‖ := by
    rw [Real.exp_neg, Real.exp_log (div_pos hc hr), inv_div]
  set w : EuclideanSpace ℝ (Fin 4) := !₂[r * Real.cos θ, r * Real.sin θ, 0, 0]
  have hw : linFlow 2 s y = w := by
    ext l
    fin_cases l <;> simp [w, morseSign, hy2, hy3, hs', θ]
    · rw [Complex.cos_arg (norm_pos_iff.1 hc)]
      simp only [c]; ring
    · rw [Complex.sin_arg]
      simp only [c]; ring
  have hwR : w ∈ coordBox Rq := fun l => by
    fin_cases l <;> simp [w, abs_mul, abs_of_pos hr]
    · exact (mul_le_of_le_one_right hr.le (Real.abs_cos_le_one _)).trans hrR.le
    · exact (mul_le_of_le_one_right hr.le (Real.abs_sin_le_one _)).trans hrR.le
    all_goals exact (hr.trans hrR).le
  have hxw : φ (s + t₀) x = χq.symm w := by
    rw [hF.map_add, hq.flow_eq hF hXs hRq hs hbox (hw.symm ▸ hwR), hw]
  rcases eq_or_ne θ 0 with hθ | hθ
  · obtain ⟨τ, hτ⟩ := hcen
    set P := χp.symm (lowerSection ρ 0)
    have hx : x = φ (τ - (s + t₀)) P := by
      rw [sub_eq_neg_add, hF.map_add, hτ, show !₂[r, 0, 0, 0] = w by simp [w, hθ], ← hxw,
        ← hF.map_add, neg_add_cancel, hF.map_zero]
    have hl : lowerSection ρ 0 ∈ coordBox Rp := fun l => by
      fin_cases l <;> simp [lowerSection, hρ.le, (abs_nonneg ρ).trans hρ.le]
    have hPp : Tendsto (fun t => φ t P) atBot (𝓝 p) :=
      (hp.tendsto_atBot_iff hF hXs ((abs_nonneg ρ).trans_lt hρ) hRp).2
        ⟨0, by
          rw [hF.map_zero, χp.right_inv (hRp hl)]
          exact ⟨χp.map_target (hRp hl), hl, fun l hl => by
            fin_cases l <;> simp [morseSign, lowerSection] at hl ⊢
            all_goals norm_num at hl⟩⟩
    refine ⟨tendsto_nhds_unique h1 ?_, _, hx⟩
    refine (hPp.comp (tendsto_atBot_add_const_right _ (τ - (s + t₀)) tendsto_id)).congr fun t => ?_
    rw [Function.comp_apply, hF.map_add, id, ← hx]
  · exfalso
    obtain ⟨τ, hτ⟩ := hlow θ (abs_pos.2 hθ) (Complex.abs_arg_le_pi c)
    rw [show χq.symm !₂[r * Real.cos θ, r * Real.sin θ, 0, 0] = φ (s + t₀) x from hxw.symm,
      ← hF.map_add] at hτ
    exact hzβ.not_ge (le_trans ((hX.monotone_height hF hf x).le_of_tendsto
      ((hf.continuous.tendsto z).comp h1) _) hτ)

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite
