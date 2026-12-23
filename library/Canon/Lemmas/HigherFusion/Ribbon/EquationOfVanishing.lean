/-
A map vanishing on a submanifold with onto derivative is a local equation of it.
-/
import Canon.Lemmas.Bordism.Higher.SignedCount

/-!
# Local equations from vanishing

If a submanifold is cut out near a point by `c` equations and a smooth map to `ℝ^c` with onto
derivative at the point vanishes on it, then that map cuts it out near the point as well: the two
maps have the same kernel there and, completed by the same projection, are injective near it.

## Main results

* `HigherBord.IsLocalEquation.of_eventually_eq_zero`
-/

open Filter Set
open scoped ContDiff Topology

namespace HigherBord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Set E}
  {x : E} {c : ℕ} {F H : E → Fin c → ℝ}

/-- A smooth map with onto derivative at a point of a set with a local equation of the same
number of components, which vanishes on the set near the point, is a local equation of it. -/
theorem IsLocalEquation.of_eventually_eq_zero (hF : IsLocalEquation M x F) (hx : x ∈ M)
    (hH : ContDiff ℝ ∞ H) (hsurj : Function.Surjective (fderiv ℝ H x))
    (h0 : ∀ᶠ y in 𝓝 x, y ∈ M → H y = 0) : IsLocalEquation M x H := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let K := LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ)
  have hle : K ≤ LinearMap.ker (fderiv ℝ H x : E →ₗ[ℝ] Fin c → ℝ) := fun v hv => by
    obtain ⟨γ, hγ, hγ0, hγM⟩ := hF.exists_curve hx (v := v) (by simpa [K] using hv)
    have h1 : HasDerivAt (fun t => H (γ t)) (fderiv ℝ H x v) 0 := by
      have h : HasFDerivAt H (fderiv ℝ H x) (γ 0) := by
        rw [hγ0]
        exact (hH.differentiable (by simp) x).hasFDerivAt
      exact h.comp_hasDerivAt 0 hγ
    have h2 : HasDerivAt (fun t => H (γ t)) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : Fin c → ℝ)).congr_of_eventuallyEq ?_
      have ht : Tendsto γ (𝓝 0) (𝓝 x) := hγ0 ▸ hγ.continuousAt.tendsto
      filter_upwards [ht.eventually h0, hγM] with t h hM using h hM
    simpa using h1.unique h2
  have hker : K = LinearMap.ker (fderiv ℝ H x : E →ₗ[ℝ] Fin c → ℝ) := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have h1 := hF.finrank_ker_add
    have h2 := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ H x : E →ₗ[ℝ] Fin c → ℝ)
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun] at h2
    simp only [K]
    omega
  obtain ⟨p, hp⟩ := K.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype K)
  let P : E →L[ℝ] K := p.toContinuousLinearMap
  have hP : ∀ v (hv : v ∈ K), P v = ⟨v, hv⟩ := fun v hv =>
    LinearMap.congr_fun hp ⟨v, hv⟩
  have hbij : ∀ G : E →L[ℝ] Fin c → ℝ, Function.Surjective G →
      LinearMap.ker (G : E →ₗ[ℝ] Fin c → ℝ) = K → Function.Bijective (G.prod P) := by
    intro G hG hk
    refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun w => ?_⟩
    · have hvK : v ∈ K := hk ▸ (congrArg Prod.fst hv :)
      have := (hP v hvK).symm.trans (congrArg Prod.snd hv)
      simpa using congrArg Subtype.val this
    · obtain ⟨u, hu⟩ := hG w.1
      have h0 : ∀ z : K, G z.1 = 0 := fun z => by
        have h : z.1 ∈ LinearMap.ker (G : E →ₗ[ℝ] Fin c → ℝ) := hk.symm ▸ z.2
        simpa using h
      have h1 : ∀ z : K, P z.1 = z := fun z => hP z.1 z.2
      refine ⟨u + (w.2 - P u : K).1, Prod.ext ?_ ?_⟩
      · simp [hu, h0]
      · simp [h1]
  obtain ⟨V, B, ψ, -, -, hB, hPB, hψx, hψ, hψM, -, -⟩ :=
    hF.exists_graph hx P (hbij _ hF.2.1 rfl)
  let Φ : E → (Fin c → ℝ) × K := fun e => (H e, P e)
  have hΦ : ContDiffAt ℝ 1 Φ x :=
    (hH.contDiffAt.of_le (by simp)).prodMk P.contDiff.contDiffAt
  have hbH := hbij _ hsurj hker.symm
  let A := ContinuousLinearEquiv.ofBijective ((fderiv ℝ H x).prod P)
    (LinearMap.ker_eq_bot.2 hbH.1) (LinearMap.range_eq_top.2 hbH.2)
  have hΦ' : HasFDerivAt Φ (A : E →L[ℝ] (Fin c → ℝ) × K) x := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact (hH.differentiable (by simp) x).hasFDerivAt.prodMk P.hasFDerivAt
  let e := hΦ.toOpenPartialHomeomorph Φ hΦ' one_ne_zero
  have hxe : e.source ∈ 𝓝 x :=
    e.open_source.mem_nhds (hΦ.mem_toOpenPartialHomeomorph_source hΦ' one_ne_zero)
  have hψt : Tendsto (fun y => ψ (P y)) (𝓝 x) (𝓝 x) := by
    have h := ((hψ.continuousOn.continuousAt (hB.mem_nhds hPB)).comp P.continuous.continuousAt)
    simpa [ContinuousAt, Function.comp_def, hψx] using h
  have hev : ∀ᶠ y in 𝓝 x, (y ∈ M → H y = 0) ∧ (H y = 0 → y ∈ M) := by
    filter_upwards [h0, hxe, P.continuous.continuousAt.preimage_mem_nhds (hB.mem_nhds hPB),
      hψt.eventually h0, hψt.eventually hxe] with y h1 h2 h3 h4 h5
    refine ⟨h1, fun hy => ?_⟩
    have hz := hψM (P y) h3
    have hΦeq : Φ (ψ (P y)) = Φ y := Prod.ext ((h4 hz.1.1).trans hy.symm) hz.2
    exact e.injOn h5 h2 hΦeq ▸ hz.1.1
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hev
  refine ⟨hH, hsurj, U, hUo, hxU, ?_⟩
  ext y
  exact ⟨fun h => ⟨(hU y h.2).1 h.1, h.2⟩, fun h => ⟨(hU y h.2).2 h.1, h.2⟩⟩

end HigherBord
