/-
Smooth left inverses of families of embeddings of a compact submanifold.
-/
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Lemmas.Manifold.SubmersionChart
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Retraction

/-!
# Left inverses of embeddings

A smooth map with injective derivative has a smooth left inverse near each point.  A smooth family
of maps that are injective and immersive on a compact submanifold has a smooth family of left
inverses there.  Near each of its points a submanifold has a smooth retraction.

## Main results

* `SeidelSmith.exists_local_leftInverse`
* `SeidelSmith.exists_leftInverse`
* `SeidelSmith.exists_retraction_of_isSubmanifold`
-/

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeidelSmith

variable {V V' P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **Local left inverse.**  A smooth map whose derivative at a point is injective has a smooth left
inverse near this point. -/
theorem exists_local_leftInverse {Ψ : V → V'} (hΨ : ContDiff ℝ ∞ Ψ) {x : V}
    (hd : Injective (fderiv ℝ Ψ x)) :
    ∃ (U : Set V') (σ : V' → V), IsOpen U ∧ Ψ x ∈ U ∧ ContDiffOn ℝ ∞ σ U ∧
      ∀ᶠ y in 𝓝 x, σ (Ψ y) = y := by
  obtain ⟨S, hS⟩ := (fderiv ℝ Ψ x : V →ₗ[ℝ] V').exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hd)
  let S' : V' →L[ℝ] V := S.toContinuousLinearMap
  have hS' : ∀ v, S' (fderiv ℝ Ψ x v) = v := LinearMap.congr_fun hS
  have hb : Bijective (fderiv ℝ ((fun y => S' (Ψ y)) ∘ (extChartAt 𝓘(ℝ, V) x).symm)
      (extChartAt 𝓘(ℝ, V) x x)) := by
    have h : fderiv ℝ (fun y => S' (Ψ y)) x = ContinuousLinearMap.id ℝ V := by
      ext v
      rw [fderiv_fun_comp x S'.differentiableAt (hΨ.differentiable (by simp) x), S'.fderiv]
      exact hS' v
    rw [extChartAt_model_space_eq_id]
    change Bijective (fderiv ℝ (fun y => S' (Ψ y)) x)
    rw [h]
    exact bijective_id
  obtain ⟨e, hxe, -, heS, -, he⟩ := Manifold.exists_openPartialHomeomorph_of_bijective_fderiv
    isOpen_univ (mem_univ x) (S'.contDiff.comp hΨ).contMDiff.contMDiffOn hb
  refine ⟨S' ⁻¹' e.target, fun z => e.symm (S' z), e.open_target.preimage S'.continuous, ?_,
    he.contDiffOn.comp S'.contDiff.contDiffOn fun z hz => hz, ?_⟩
  · have h := e.map_source hxe
    rwa [heS x hxe] at h
  · filter_upwards [e.open_source.mem_nhds hxe] with y hy
    have h := e.left_inv hy
    rwa [heS y hy] at h

/-- **Left inverses with parameters.**  A smooth family of maps that are injective on a compact
submanifold, with derivatives that are injective on its tangent spaces, has a smooth family of left
inverses on it. -/
theorem exists_leftInverse {d : ℕ} {L : Set V} (hL : IsCompact L)
    (hLd : HigherBord.IsSubmanifold d L) {A : Set P} (hA : IsClosed A) {f : P × V → V'}
    (hf : ContDiff ℝ ∞ f) (hi : ∀ p ∈ A, InjOn (fun x => f (p, x)) L)
    (hd : ∀ p ∈ A, ∀ x ∈ L, ∀ v ∈ tangentConeAt ℝ L x, fderiv ℝ f (p, x) (0, v) = 0 → v = 0) :
    ∃ ρ : P × V' → V, ContDiff ℝ ∞ ρ ∧ ∀ p ∈ A, ∀ x ∈ L, ρ (p, f (p, x)) = x := by
  have := FiniteDimensional.complete ℝ V
  have hc : ∀ q : P × V', Convex ℝ {y | ∀ x ∈ L, q.1 ∈ A → f (q.1, x) = q.2 → y = x} :=
    fun q y hy y' hy' a b _ _ hab x hx hq hfx => by
      rw [hy x hx hq hfx, hy' x hx hq hfx, ← add_smul, hab, one_smul]
  obtain ⟨ρ, hρ⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, P × V') (n := ⊤) hc
    fun q => by
      -- it suffices to treat the points of `L` near a given one
      suffices h : ∃ (U : Set (P × V')) (g : P × V' → V), U ∈ 𝓝 q ∧ ContDiffOn ℝ ∞ g U ∧
          ∀ x₁ ∈ L, q.1 ∈ A → f (q.1, x₁) = q.2 → ∀ᶠ z : (P × V') × V in 𝓝 (q, x₁),
            z.2 ∈ L → f (z.1.1, z.2) = z.1.2 → g z.1 = z.2 by
        obtain ⟨U, g, hU, hg, h⟩ := h
        have h1 : ∀ᶠ z in 𝓝 q, ∀ x ∈ L, x ∈ L → z.1 ∈ A → f (z.1, x) = z.2 → g z = x := by
          refine hL.eventually_forall_of_forall_eventually fun x₁ hx₁ => ?_
          by_cases hq : q.1 ∈ A
          · by_cases hfx : f (q.1, x₁) = q.2
            · exact (h x₁ hx₁ hq hfx).mono fun z hz h1 _ h2 => hz h1 h2
            · have h2 : Continuous fun z : (P × V') × V => f (z.1.1, z.2) :=
                hf.continuous.comp (by fun_prop)
              filter_upwards [(isOpen_ne_fun h2 (by fun_prop : Continuous fun z : (P × V') × V =>
                z.1.2)).mem_nhds hfx] with z hz _ _ h3 using (hz h3).elim
          · have h2 : Continuous fun z : (P × V') × V => z.1.1 := by fun_prop
            filter_upwards [(hA.isOpen_compl.preimage h2).mem_nhds hq] with z hz _ h3
              using (hz h3).elim
        exact ⟨U ∩ {z | ∀ x ∈ L, x ∈ L → z.1 ∈ A → f (z.1, x) = z.2 → g z = x},
          Filter.inter_mem hU h1, g, (hg.mono inter_subset_left).contMDiffOn,
          fun z hz x hx => hz.2 x hx hx⟩
      by_cases hq : ∃ x₀ ∈ L, q.1 ∈ A ∧ f (q.1, x₀) = q.2
      · obtain ⟨x₀, hx₀, hqA, hfx₀⟩ := hq
        obtain ⟨c, F, -, hF⟩ := hLd x₀ hx₀
        obtain ⟨hF1, -, N, hN, hxN, hLN⟩ := id hF
        have hFL : ∀ x ∈ N, x ∈ L → F x = 0 := fun x hx hxL =>
          (hLN.subset ⟨hxL, hx⟩).1
        let Ψ : P × V → P × V' × (Fin c → ℝ) := fun z => (z.1, f z, F z.2)
        have hΨ : ContDiff ℝ ∞ Ψ :=
          contDiff_fst.prodMk (hf.prodMk (hF1.comp contDiff_snd))
        have hΨd : Injective (fderiv ℝ Ψ (q.1, x₀)) := by
          have h1 : HasFDerivAt Ψ ((ContinuousLinearMap.fst ℝ P V).prod ((fderiv ℝ f (q.1, x₀)).prod
              ((fderiv ℝ F x₀).comp (ContinuousLinearMap.snd ℝ P V)))) (q.1, x₀) :=
            hasFDerivAt_fst.prodMk ((hf.differentiable (by simp) _).hasFDerivAt.prodMk
              ((hF1.differentiable (by simp) x₀).hasFDerivAt.comp (q.1, x₀) hasFDerivAt_snd))
          rw [h1.fderiv]
          refine (injective_iff_map_eq_zero _).2 fun ⟨a, v⟩ hv => ?_
          obtain ⟨rfl, hv1, hv2⟩ :
              a = 0 ∧ fderiv ℝ f (q.1, x₀) (a, v) = 0 ∧ fderiv ℝ F x₀ v = 0 := by
            simpa using hv
          rw [hd q.1 hqA x₀ hx₀ v (by
            rw [← HigherBord.coe_tangentSpace_eq_tangentConeAt hF hx₀,
              HigherBord.tangentSpace_eq_ker hF hx₀]
            exact hv2) hv1, Prod.mk_zero_zero]
        obtain ⟨U, σ, hU, hxU, hσ, hσΨ⟩ := exists_local_leftInverse hΨ hΨd
        have hι : ContDiff ℝ ∞ fun z : P × V' => (z.1, z.2, (0 : Fin c → ℝ)) := by fun_prop
        refine ⟨(fun z => (z.1, z.2, 0)) ⁻¹' U, fun z => (σ (z.1, z.2, 0)).2,
          (hU.preimage hι.continuous).mem_nhds ?_,
          contDiff_snd.comp_contDiffOn (hσ.comp hι.contDiffOn fun z hz => hz),
          fun x₁ hx₁ _ hfx₁ => ?_⟩
        · simpa [Ψ, hfx₀, hFL x₀ hxN hx₀] using hxU
        · obtain rfl := hi q.1 hqA hx₁ hx₀ (hfx₁.trans hfx₀.symm)
          have h2 : Continuous fun z : (P × V') × V => (z.1.1, z.2) := by fun_prop
          filter_upwards [h2.continuousAt.eventually hσΨ,
            (hN.preimage (continuous_snd (X := P × V'))).mem_nhds hxN] with z hz hzN hzL hfz
          have h3 : Ψ (z.1.1, z.2) = (z.1.1, z.1.2, 0) := by
            simp [Ψ, hfz, hFL z.2 hzN hzL]
          rw [← h3, hz]
      · exact ⟨univ, 0, Filter.univ_mem, contDiffOn_const, fun x₁ hx₁ hqA hfx₁ =>
          (hq ⟨x₁, hx₁, hqA, hfx₁⟩).elim⟩
  exact ⟨ρ, ρ.contMDiff.contDiff, fun p hp x hx => hρ (p, f (p, x)) x hx hp rfl⟩

/-- **Retraction.**  Near each of its points a submanifold has a smooth retraction. -/
theorem exists_retraction_of_isSubmanifold {d : ℕ} {L : Set V} (hL : HigherBord.IsSubmanifold d L)
    {x : V} (hx : x ∈ L) :
    ∃ (U : Set V) (q : V → V), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ q U ∧ MapsTo q U L ∧
      ∀ y ∈ U, y ∈ L → q y = y := by
  have := FiniteDimensional.complete ℝ V
  obtain ⟨c, F, -, hF, hFx, N, hN, hxN, hLN⟩ := hL x hx
  obtain ⟨R, hR⟩ := (fderiv ℝ F x : V →ₗ[ℝ] Fin c → ℝ).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hFx)
  have hF0 : ∀ y ∈ N, y ∈ L → F y = 0 := fun y hy hyL => (hLN.subset ⟨hyL, hy⟩).1
  obtain ⟨U, q, hU, hxU, hq, hq0, hq1, -⟩ := exists_localRetraction hF (hF0 x hxN hx)
    (R := R.toContinuousLinearMap) (LinearMap.congr_fun hR)
  refine ⟨U ∩ q ⁻¹' N ∩ N, q, (hq.continuousOn.isOpen_inter_preimage hU hN).inter hN,
    ⟨⟨hxU, ?_⟩, hxN⟩, hq.mono fun y hy => hy.1.1, fun y hy => (hLN.superset ⟨hq0 y hy.1.1,
      hy.1.2⟩).1, fun y hy hyL => hq1 y hy.1.1 (hF0 y hy.2 hyL)⟩
  rwa [mem_preimage, hq1 x hxU (hF0 x hxN hx)]

end SeidelSmith
