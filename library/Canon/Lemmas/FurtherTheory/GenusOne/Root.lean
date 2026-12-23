/-
The root at a ramification point of a spectral curve of genus one.
-/
import Canon.Lemmas.FurtherTheory.GenusOne.Arc
import Canon.Lemmas.FurtherTheory.GenusOne.Coordinate
import Canon.Lemmas.FurtherTheory.RamifiedRoot.Exists

/-!
# The root in genus one

On a spectral curve of genus one there is a root with the base point at each ramification point that
the involution moves.

## Main result

* `FurtherTheory.GenusOne.eventually_exists_isRamifiedRoot`: the root at the points near it.
-/

noncomputable section

open Filter Set TopologicalRecursion StableMappingClass.Moduli
open scoped Topology Manifold

namespace FurtherTheory.GenusOne

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {τ : ℂ} {p : ℂ → X}

/-- A function that is analytic at a point is an analytic function of each coordinate. -/
theorem analyticAt_comp_coordinate (h : IsTorusMap τ p) {φ : ℂ → ℂ} {u : ℂ} (hφ : AnalyticAt ℂ φ u)
    {f : X → ℂ} (hf : AnalyticAt ℂ (f ∘ (extChartAt 𝓘(ℂ) (p (φ u))).symm)
      (extChartAt 𝓘(ℂ) (p (φ u)) (p (φ u)))) : AnalyticAt ℂ (fun u => f (p (φ u))) u := by
  refine (AnalyticAt.comp (g := f ∘ (chartAt ℂ (p (φ u))).symm)
    (f := (chartAt ℂ (p (φ u)) ∘ p) ∘ φ) hf ((analyticAt_chart_comp h (φ u)).comp hφ)).congr ?_
  filter_upwards [(h.mdifferentiable.continuous.continuousAt.comp hφ.continuousAt).preimage_mem_nhds
    ((chartAt ℂ (p (φ u))).open_source.mem_nhds (mem_chart_source ℂ (p (φ u))))] with v hv
  exact congrArg f ((chartAt ℂ (p (φ u))).left_inv hv)

variable [CompactSpace X] [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ} {A B : Fin g → ℝ → X}
  {S : EynardOrantin.SpectralCurve x ℓ A B} {η : Fin g → X → ℂ} {T : Matrix (Fin g) (Fin g) ℂ}
  {σ : X → X} {vA vB : Fin g → ℝ → ℂ}

/-- At each point near a ramification point that the involution moves there is a root. -/
theorem eventually_exists_isRamifiedRoot (hg : Surface.genus X = 1) (hη : IsPeriodData A B η T)
    (hσ : IsInversion x ℓ σ) (hv : ∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i))
    {a : X} (ha : a ∈ S.ramification) (hσa : σ a ≠ a) :
    ∀ᶠ q in 𝓝[≠] a, ∃ (γ : ℝ → X) (v z : ℝ → ℂ), γ 0 = a ∧ γ 1 = q ∧ ∀ (μ : Fin g → ℂ) (ħ : ℂ),
      ∃ ν r T, IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T := by
  obtain ⟨τ, hτ, p, -, h⟩ := exists_isTorusMap_of_genus_eq_one hg a
  obtain ⟨L, hL⟩ := exists_periodPair h hτ.ne'
  obtain ⟨C, hC⟩ := exists_bergman_eq h hL S.isNormalised
  obtain ⟨φ, d, hφ, hφ0, rfl, hd, hdu⟩ := exists_coordinate S h ha
  obtain ⟨ψ, hψ, hψ0, hψφ⟩ := exists_lift h hσ.contMDiff hσ.involutive.injective hφ hφ0
  have hneg := eventually_nhdsWithin_iff.1 (eventually_du_eq_neg S h hσ hφ hφ0 hψ hψ0 hψφ)
  have hℓ := analyticAt_comp_coordinate h hφ (S.regular _ ha).1
  rw [eventually_nhdsWithin_iff, ← h.isLocalHomeomorph.map_nhds_eq,
    ← hφ.hasStrictDerivAt.map_nhds_eq hφ0, eventually_map, eventually_map]
  filter_upwards [eventually_nhdsWithin_iff.1 (eventually_exists_regularPart h hL hC hφ hφ0),
    eventually_nhdsWithin_iff.1 (eventually_exists_regularPart h hL hC hψ hψ0),
    eventually_exists_eq h hL hC hφ hψ (by rwa [hψφ.self_of_nhds]), eventually_contMDiff_arc h hφ,
    eventually_all.2 fun i => (eventually_continuousOn_formAlong_arc h hφ (hη.holomorphic i)).and
      (eventually_continuousOn_formAlong_arc h hψ (hη.holomorphic i)),
    eventually_forall_cutoff (hφ.eventually_analyticAt.and (hψ.eventually_analyticAt.and
      (hψφ.and (hdu.and hneg)))), eventually_forall_cutoff (hℓ.eventually_analyticAt.and
        (hℓ.continuousAt.eventually_ne (S.regular _ ha).2))] with ε hR hR' hM hγ hf hP hℓε hne
  have hε0 : ε ≠ 0 := fun h0 => hne (by rw [h0]; rfl)
  obtain ⟨R, hR, hR1⟩ := hR hε0
  obtain ⟨R', hR', hR1'⟩ := hR' hε0
  obtain ⟨M, hM, hM1⟩ := hM
  have hσγ : σ ∘ arc p φ ε = arc p ψ ε := funext fun t => (hP t).2.2.1.symm
  have hc : Continuous fun t : ℝ => ε * (cutoff t : ℂ) :=
    continuous_const.mul (Complex.continuous_ofReal.comp contDiff_cutoff.continuous)
  obtain ⟨v, hv'⟩ := exists_isLogBranch (ℓ := ℓ) (γ := arc p φ ε)
    (continuous_iff_continuousAt.2 fun t => (hℓε t).1.continuousAt.comp
      (f := fun t : ℝ => ε * (cutoff t : ℂ)) hc.continuousAt) fun t => (hℓε t).2
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, formAlong S.du (arc p φ ε) t = d * ε ^ 2 * t := fun t ht => by
    have h2 := hP t
    rw [cutoff_of_mem ht] at h2
    rw [formAlong_arc h _ ht h2.1, h2.2.2.2.1]
    ring
  obtain ⟨z, hz⟩ := exists_isRamifiedRoot_of_path (S := S) (hη := hη) (hσ := hσ) (R := R) (R' := R')
    (M := M) hv hv' hγ (fun s hs => by
      have h2 := hP s
      rw [cutoff_of_mem hs] at h2
      rw [arc, cutoff_of_mem hs]
      refine ⟨fun h3 => ?_, fun h3 => by simpa [h3] using ha⟩
      have h4 := (S.isDeckInvolution_conj _ h3).2.2.2.2.2.1
      rw [chartCoeff_self] at h4
      have h5 := h2.2.2.2.1
      rw [show S.du (p (φ (ε * s))) = 0 from h4, zero_mul, zero_mul] at h5
      simpa [hd, hε0] using h5.symm) (mul_ne_zero hd (pow_ne_zero 2 hε0)) h1 (hσγ ▸ fun t ht => by
      have h2 := hP t
      rw [cutoff_of_mem (Ioc_subset_Icc_self ht)] at h2
      rw [formAlong_arc h _ (Ioc_subset_Icc_self ht) h2.2.1, h2.2.2.2.2 (mul_ne_zero hε0
        (by exact_mod_cast ht.1.ne')), h2.2.2.2.1]
      ring) (hσγ ▸ hf) hR hR' hM hR1 (hσγ ▸ hR1') (hσγ ▸ hM1)
  refine ⟨arc p φ ε, v, z, ?_, ?_, fun μ ħ => ?_⟩
  · simp [arc, cutoff_of_mem]
  · simp [arc, cutoff_of_mem]
  · obtain ⟨ν, h2, h3⟩ := exists_theta_ne_zero (Marking.isSymm_and_posDef hη).2 μ _ _
    exact ⟨ν, hz μ ν ħ h2 h3⟩

end FurtherTheory.GenusOne

end
