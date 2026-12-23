/-
The values of discs near the point where their pole vanishes.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.Convergence
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.StripDiscs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleDiscs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleRow
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.RegularSections
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalBlowDown

/-!
# The values near a vanishing pole

Discs over the bigon with one pole, whose residues tend to zero, converge off one point only.  But
the first row of the matrices and the coordinates of the planes have no poles, so they converge at
this point, too.

## Main results

* `SeidelSmith.TendstoOff.tendsto_planeForm`: holomorphic functions of the discs converge.
* `SeidelSmith.IsOverBigon.tendsto_time`: the times of discs over the bigon converge.
* `SymplecticKhovanov.IsFirstRow.exists_forall_withPlanes_mem`: near the point the first rows of
  late discs are near that of the limit.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis EmbeddedKahler SeidelSmith
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace SymplecticKhovanov

/-- **The maximum principle.**  Functions without poles of discs that converge off a point converge
at this point, too. -/
theorem _root_.SeidelSmith.TendstoOff.tendsto_planeForm {X W : Type*} [TopologicalSpace X]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {u : ℕ → C(closedBall (0 : ℂ) 1, X)}
    {v : C(closedBall (0 : ℂ) 1, X)} {t : ℝ × I} (h : TendstoOff u v (StripPath.stripPoint t))
    (ht : (t.2 : ℝ) ∈ Ioo 0 1) {ψ : X → W} (hψ : Continuous ψ)
    (hd : ∀ᶠ a : ℕ × ℂ in atTop ×ˢ 𝓝 (StripPath.stripPair t),
      DifferentiableAt ℂ (planeForm ψ (stripForm (u a.1))) a.2) :
    Tendsto (fun a : ℕ × ℂ => planeForm ψ (stripForm (u a.1)) a.2)
      (atTop ×ˢ 𝓝 (StripPath.stripPair t))
      (𝓝 (planeForm ψ (stripForm v) (StripPath.stripPair t))) := by
  set c := StripPath.stripPair t
  have hre : c.re ∈ Ioo (0 : ℝ) 1 := (StripPath.re_stripPair t).symm ▸ ht
  refine nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ?_
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hd
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem (inter_mem hpb
    ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hre))
      ((hψ.continuousAt.comp (continuousAt_stripForm v hre)).preimage_mem_nhds
        (ball_mem_nhds _ hε)))
  have hK : IsCompact (Complex.equivRealProdCLM '' sphere c r) :=
    (isCompact_sphere c r).image Complex.equivRealProdCLM.continuous
  have h1 := h.eventually_forall hK
    (P := fun _ x => dist (ψ x) (planeForm ψ (stripForm v) c) < ε) (by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨Ioo_subset_Icc_self (hball (sphere_subset_closedBall hz)).1.2, mem_univ _⟩) (by
      rintro ⟨z, hz, hzt⟩
      obtain rfl : z = c := Complex.equivRealProdCLM.injective (hzt.trans (Prod.ext
        (StripPath.re_stripPair t).symm (StripPath.im_stripPair t).symm))
      exact hr.ne (by simpa using hz)) (by
      rintro _ ⟨z, hz, rfl⟩
      exact (((hψ.comp continuous_snd).dist continuous_const).tendsto _).eventually_lt_const
        (hball (sphere_subset_closedBall hz)).2)
  refine eventually_prod_iff.2 ⟨_, hpa.and h1, _, closedBall_mem_nhds c hr, fun {n} hn {z} hz => ?_⟩
  have h2 := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (C := ε)
    (f := fun z => planeForm ψ (stripForm (u n)) z - planeForm ψ (stripForm v) c) (U := ball c r)
    (DifferentiableOn.diffContOnCl fun z hz => by
      rw [closure_ball c hr.ne'] at hz
      exact ((hab hn.1 (hball hz).1.1).sub_const _).differentiableWithinAt) (fun z hz => by
        rw [frontier_ball c hr.ne'] at hz
        exact (dist_eq_norm _ _).symm.trans_le (hn.2 _ (mem_image_of_mem _ hz)).le) (z := z) (by
          rwa [closure_ball c hr.ne'])
  rwa [← dist_eq_norm] at h2

section Bigon

variable {X : Type*} [TopologicalSpace X] {u : ℕ → C(closedBall (0 : ℂ) 1, X × PlanePair)}
  {v : C(closedBall (0 : ℂ) 1, X × PlanePair)} {θ : ℕ → ℝ} {θ₀ : ℝ}

/-- The times of discs over the bigon that converge off a point converge. -/
theorem _root_.SeidelSmith.IsOverBigon.tendsto_time (hu : ∀ n, IsOverBigon (θ n) (u n))
    (hv : IsOverBigon θ₀ v) {b : closedBall (0 : ℂ) 1} (h : TendstoOff u v b) :
    Tendsto θ atTop (𝓝 θ₀) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ × I, StripPath.stripPoint t ≠ b := by
    by_contra! h0
    simpa using StripPath.stripPoint_injective ((h0 (0, 0)).trans (h0 (1, 0)).symm)
  have hq : ((t.2 : ℝ), t.1) ∈ HeegaardFloer.strip := ⟨t.2.2, mem_univ _⟩
  have h1 : Tendsto (fun n => stripForm (u n) (t.2, t.1)) atTop (𝓝 (stripForm v (t.2, t.1))) := by
    simp only [← StripPath.stripArc_eq_stripForm]
    exact ((continuous_eval_const (⟨StripPath.stripPoint t, rfl⟩ :
      ({StripPath.stripPoint t} : Set (closedBall (0 : ℂ) 1)))).tendsto _).comp
        (h {StripPath.stripPoint t} isCompact_singleton (Ne.symm ht))
  have h2 : ContinuousAt bigonPlace (stripForm v (t.2, t.1)) :=
    ContinuousAt.comp (f := fun p : X × PlanePair => p.2.2)
      (contMDiffOn_bigonCoordinate.continuousOn.continuousAt
        (isOpen_bigonDomain.mem_nhds (hv.bigonPlace_eq hq).1))
      (continuous_snd.comp continuous_snd).continuousAt
  have h3 := ((Complex.continuous_im.tendsto _).comp (h2.tendsto.comp h1)).sub_const t.1
  simpa [Function.comp_def, fun n => ((hu n).bigonPlace_eq hq).2, (hv.bigonPlace_eq hq).2] using h3

/-- So the places of the discs in the planes converge everywhere. -/
theorem _root_.SeidelSmith.IsOverBigon.tendsto_planes (hu : ∀ n, IsOverBigon (θ n) (u n))
    (hθ : Tendsto θ atTop (𝓝 θ₀)) {c : ℂ} (hc : c.re ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun a : ℕ × ℂ => (stripForm (u a.1) (Complex.equivRealProdCLM a.2)).2) (atTop ×ˢ 𝓝 c)
      (𝓝 (rightCorner, stripForm planeBigon (c.re, c.im + θ₀))) := by
  have h1 : Tendsto (fun a : ℕ × ℂ => a.2 + θ a.1 * Complex.I) (atTop ×ˢ 𝓝 c)
      (𝓝 (c + θ₀ * Complex.I)) := Filter.tendsto_snd.add
    (((Complex.continuous_ofReal.tendsto θ₀).comp (hθ.comp tendsto_fst)).mul_const _)
  have h2 := (continuousAt_stripForm planeBigon (by simpa)).tendsto.comp h1
  refine (tendsto_const_nhds.prodMk_nhds (by simpa using h2)).congr' ?_
  filter_upwards [((isOpen_Ioo.preimage Complex.continuous_re).eventually_mem hc).prod_inr atTop]
    with a ha
  simpa [Function.comp_def] using
    (hu a.1 (Complex.equivRealProdCLM a.2) ⟨Ioo_subset_Icc_self ha, mem_univ _⟩).symm

end Bigon

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-- **Near the point where their poles vanish** discs over the bigon have nearly the first row and
the planes of their limit, if the structures are multiplication by `i` there. -/
theorem IsFirstRow.exists_forall_withPlanes_mem {n N : ℕ} {M P X : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin (2 * n) → ℂ) M] [TopologicalSpace P] [ChartedSpace (Fin (2 * n) → ℂ) P]
    [TopologicalSpace X] [ChartedSpace (Fin (2 * n) → ℂ) X] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X]
    {ι : M → Slice n} {κ : P → Slice n} {j : M → X} {i : P → X} {r : X → Fin 2 → Fin n → ℂ}
    (hr : IsFirstRow ι κ j i r) (h : IsPoleTarget ι κ j i) (hι : IsKahlerEmbedding (d := 2 * n) ι)
    (hκ : IsKahlerEmbedding (d := 2 * n) κ)
    {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin (2 * n + N) → ℂ) (X × (Fin N → ℂ))}
    {O : Set ((X × (Fin N → ℂ)) × PlanePair)}
    {A : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
    (hA : IsSuspension K O A) {R : Set (ℝ × PlanePair)} (hR : IsOpen R)
    (hAR : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : (X × (Fin N → ℂ)) × PlanePair, (s, p.2) ∈ R →
      A s p = complexStructurePath (d := 2 * n + N + (1 + 1)) _ s p)
    {L₀ L₁ : Set (X × (Fin N → ℂ))} {F : ℝ → X × (Fin N → ℂ) → X × (Fin N → ℂ)}
    {x y : (X × (Fin N → ℂ)) × PlanePair} (hx : x.2 = corners (true, false))
    (hy : y.2 = corners (true, true))
    {v : C(closedBall (0 : ℂ) 1, (X × (Fin N → ℂ)) × PlanePair)}
    (hv : IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y v) {t : I}
    (ht : (t : ℝ) ∈ Ioo 0 1) {τ : ℝ}
    (htR : ((t : ℝ), rightCorner, stripForm planeBigon (t, τ + bigonTime v)) ∈ R)
    {V : Set (((Fin 2 → Fin n → ℂ) × (Fin N → ℂ)) × (Fin 1 → ℂ) × (Fin 1 → ℂ))}
    (hV : V ∈ 𝓝 (SeidelSmith.withPlanes N r (stripForm v (t, τ))))
    {u : ℕ → C(closedBall (0 : ℂ) 1, (X × (Fin N → ℂ)) × PlanePair)}
    (hu : ∀ k, IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y (u k))
    (hlim : TendstoOff u v (StripPath.stripPoint (τ, t))) :
    ∃ ε > 0, ∀ᶠ k in atTop, ∀ q, StripRep.distFrom (t, τ) q ≤ ε →
      SeidelSmith.withPlanes N r (stripForm (u k) q) ∈ V := by
  set c := StripPath.stripPair (τ, t)
  have hre : c.re = t := StripPath.re_stripPair _
  have him : c.im = τ := StripPath.im_stripPair _
  have hcq : Complex.equivRealProdCLM c = ((t : ℝ), τ) := Prod.ext hre him
  have hψ : ContMDiff 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) _ ∞ (SeidelSmith.withPlanes N r) :=
    contMDiff_prodMap_joined (contMDiff_prodMap_joined hr.contMDiff contMDiff_id)
      (contMDiff_prodMap_joined contMDiff_subtype_val contMDiff_subtype_val)
  have hb := fun k => hA.isOverBigon (hu k) hx hy
  have hθ := IsOverBigon.tendsto_time hb (hA.isOverBigon hv hx hy) hlim
  have h1 := IsOverBigon.tendsto_planes hb hθ (c := c) (by rwa [hre])
  have h2 : ∀ᶠ a : ℕ × ℂ in atTop ×ˢ 𝓝 c,
      DifferentiableAt ℂ (planeForm (SeidelSmith.withPlanes N r) (stripForm (u a.1))) a.2 := by
    have h3 := ((Complex.continuous_re.tendsto c).comp tendsto_snd).prodMk_nhds h1
    filter_upwards [h3.eventually (hR.mem_nhds (by rwa [hre, him])),
      ((isOpen_Ioo.preimage Complex.continuous_re).eventually_mem
        (hre ▸ ht : c.re ∈ Ioo (0 : ℝ) 1)).prod_inr atTop] with a ha hz
    exact (isComplexAt_stripForm hA.isAlmostComplexPath.1 (hu a.1).isHolomorphicDisk hz
      (hAR _ (Ioo_subset_Icc_self hz) _ ha)).differentiableAt
        (mdifferentiableAt_stripForm (hu a.1).isHolomorphicDisk hz)
        (hψ.mdifferentiableAt (by simp)) (derivAt_withPlanes_smul hr.contMDiff
          (hr.derivAt_complexStructurePath h hι hκ (Ioo_subset_Icc_self hz) _))
  rw [← hcq] at hV ⊢
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1
    ((hlim.tendsto_planeForm ht hψ.continuous h2).eventually_mem hV)
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.1 hpb
  refine ⟨ε, hε, hpa.mono fun k hk q hq => ?_⟩
  rw [distFrom_eq_dist, ContinuousLinearEquiv.symm_apply_apply] at hq
  simpa only [planeForm, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using
    hab hk (hball (mem_closedBall.2 hq))

end SymplecticKhovanov
