/-
Framings that do not see a small disc.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Avoiding
import Canon.Lemmas.HeegaardFloer.SphereSplicing.Splice

/-!
# Framings that do not see a small disc

Every Fredholm operator on the strip has a framing whose vectors vanish near a given point and whose
equations are evaluations at other points.

## Main results

* `HeegaardFloer.SphereSplicing.exists_isOff`: such framings exist.
-/

open scoped Manifold ContDiff Topology
open Set Filter SingularInstanton FloerAnalysis.Orientation

noncomputable section

namespace HeegaardFloer.SphereSplicing

variable {d : ℕ} {D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ} {L : StripW d →L[ℝ] StripE d}

/-- The closed discs about a point are a basis of its neighbourhoods. -/
theorem nhds_basis_disc (c : ℝ × ℝ) :
    (𝓝 c).HasBasis (fun t : ℝ => 0 < t) fun t => {q | StripRep.distFrom c q ≤ t} := by
  rw [Complex.equivRealProdCLM.symm.toHomeomorph.nhds_eq_comap c]
  refine (Metric.nhds_basis_closedBall.comap _).to_hasBasis (fun t ht => ⟨t, ht, fun q hq => ?_⟩)
    fun t ht => ⟨t, ht, fun q hq => ?_⟩
  · exact mem_closedBall_iff_norm.2 hq
  · exact mem_closedBall_iff_norm.1 hq

/-- **A framing that does not see a small disc** about a point. -/
theorem exists_isOff (hL : (realisation d).Realises D L) (hL' : L.IsFredholm) (c : ℝ × ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ ρ' ∈ Ioc 0 ρ, ∃ b : StripBorder d,
      b.IsFraming D (stripSections d) (stripTargets d) (stripForms d) ∧ IsOff b c ρ' := by
  set R := realisation d
  obtain ⟨f, hf⟩ := (avoidingRealisation (finite_singleton c)).exists_framing
    (realises_avoiding _ hL) hL'
  obtain ⟨hf', q, ℓ, hq⟩ := exists_avoids_of_isFraming hf
  obtain ⟨ℓ', hℓ'⟩ := R.exists_borderForms hf'.2.1
  have hbij := (R.isFraming_iff hL hL' f hf'.1 hf'.2.1 ℓ' hℓ').1 hf'
  have hcont : Continuous fun e : Fin f.m → StripE d => bordered L e ℓ' f.M := by
    refine (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := StripW d × (Fin f.m → ℝ)) (F := StripE d)
      (G := Fin f.n → ℝ) ℝ).continuous.comp ((continuous_const.add
        (continuous_finsetSum _ fun j _ => ?_)).prodMk continuous_const)
    exact (ContinuousLinearMap.smulRightL ℝ (StripW d × (Fin f.m → ℝ)) (StripE d) _).continuous.comp
      (continuous_apply j)
  -- vectors near those of the framing, that vanish near the point
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 ((ContinuousLinearEquiv.isOpen (𝕜 := ℝ)
    (E := StripW d × (Fin f.m → ℝ)) (F := StripE d × (Fin f.n → ℝ))).preimage hcont)
    (fun j => R.tgt ⟨f.ψ j, hf'.1 j⟩) ⟨ContinuousLinearEquiv.ofBijective _
      (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2),
      ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  choose g hg0 _ hg using fun j => exists_target_vanishing_near (finite_singleton c)
    (R.tgt ⟨f.ψ j, hf'.1 j⟩) hη
  have hgb : (fun j => R.tgt (g j)) ∈ Metric.ball (fun j => R.tgt ⟨f.ψ j, hf'.1 j⟩) η :=
    Metric.mem_ball.2 ((dist_pi_lt_iff hη).2 fun j => (dist_comm _ _).trans_lt (hg j))
  obtain ⟨u, hu⟩ := hball hgb
  let b : StripBorder d := ⟨f.m, f.n, fun j => g j, f.Q, f.M⟩
  have hb : b.IsFraming D (stripSections d) (stripTargets d) (stripForms d) :=
    (R.isFraming_iff hL hL' b (fun j => (g j).2) hf'.2.1 ℓ' hℓ').2 (by
      rw [show bordered L (fun j => R.tgt ⟨b.ψ j, (g j).2⟩) ℓ' b.M = u from hu.symm]
      exact u.bijective)
  -- a disc that is small enough
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j q, StripRep.distFrom c q ≤ t →
      (g j : ℝ × ℝ → Fin d → ℂ) q = 0 := by
    refine eventually_all.2 fun j => ?_
    obtain ⟨t, ht, h⟩ := (nhds_basis_disc c).eventually_iff.1 (hg0 j c rfl)
    filter_upwards [Ioc_mem_nhdsGT ht] with s hs q hq using h (le_trans hq hs.2)
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, t < StripRep.distFrom c (q i) := by
    refine eventually_all.2 fun i => mem_of_superset (Ioo_mem_nhdsGT ?_) fun t ht => ht.2
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => (hq.mem i).2 ?_)
    exact Complex.equivRealProd.symm.injective h
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 ρ := Ioc_mem_nhdsGT hρ
  obtain ⟨t, ht1, ht2, ht3⟩ := (h1.and (h2.and h3)).exists
  refine ⟨t, ht3, b, hb, ht1, fun ξ ξ' hξ => funext fun i => ?_⟩
  exact (hq.eq ξ i).trans ((congrArg (ℓ i) (hξ _ (ht2 i))).trans (hq.eq ξ' i).symm)

end HeegaardFloer.SphereSplicing
