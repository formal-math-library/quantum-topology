/-
Bifolds in normal coordinates along a seam.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoamStrata
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FreePoints
import Canon.Lemmas.FurtherProofs.ConicalBifolds.LineInverse
import Canon.Lemmas.FurtherProofs.ConicalBifolds.SeamFamily
import Canon.Lemmas.FurtherProofs.ConicalBifolds.SeamLift

/-!
# Bifolds along a seam are quotients by sign changes of three axes

Near a seam a bifold in normal coordinates is the quotient of space-time by the even sign changes of
the three coordinates of space, in coordinates in which the foam consists of three families of rays.

## Main result

* `FoamBifolds.exists_isFoldedAt`
-/

open scoped ContDiff Topology Manifold RealInnerProductSpace
open Set Filter InstantonWeb InstantonWeb.FlatModel GaugeAnalysis.WebAtlas

noncomputable section

namespace FoamBifolds

/-- A local diffeomorphism which keeps the line `0` keeps nothing else on it. -/
theorem eventually_snd_eq_zero {f : SpaceTime → SpaceTime}
    (hf : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ f 0)
    (h : ∀ᶠ s : ℝ in 𝓝 0, (f (s, 0)).2 = 0) : ∀ᶠ x in 𝓝 0, (f x).2 = 0 → x.2 = 0 := by
  obtain ⟨k, hk, -⟩ := exists_inverse_of_isLocalDiffeomorphAt hf
  have hs : Tendsto (fun s : ℝ => (s, (0 : Space))) (𝓝 0) (𝓝 0) :=
    (Continuous.prodMk_left (0 : Space)).tendsto' _ _ rfl
  obtain ⟨h1, -, -, h2⟩ := hk.self_of_nhds
  have h3 := (h1.hasStrictFDerivAt (by simp)).comp_hasStrictDerivAt_of_eq (0 : ℝ)
    ((hasStrictDerivAt_id (0 : ℝ)).prodMk (hasStrictDerivAt_const (0 : ℝ) (0 : Space))) rfl
  have h4 : (fderiv ℝ f 0 (1, 0)).2 = 0 :=
    ((ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3.hasDerivAt).unique
      ((hasDerivAt_const (0 : ℝ) (0 : Space)).congr_of_eventuallyEq h)
  have h5 : (fderiv ℝ f 0 (1, 0)).1 ≠ 0 := fun h5 => by
    have h6 := h2 (1, 0)
    rw [show fderiv ℝ f 0 (1, 0) = 0 from Prod.ext h5 h4, map_zero] at h6
    exact zero_ne_one (congrArg Prod.fst h6)
  have h6 := ((ContinuousLinearMap.fst ℝ ℝ Space).hasStrictFDerivAt.comp_hasStrictDerivAt (0 : ℝ)
    h3).map_nhds_eq h5
  have h7 : ∀ᶠ t in 𝓝 (f 0).1, ∃ s : ℝ, ((f (s, 0)).2 = 0 ∧ k (f (s, 0)) = (s, 0)) ∧
      (f (s, 0)).1 = t := by
    refine (le_of_eq h6.symm) (image_mem_map (h.and ?_))
    exact hs.eventually (hk.mono fun x hx => hx.2.2.1)
  filter_upwards [hk, (continuous_fst.continuousAt.comp h1.continuousAt).eventually h7] with x h8 h9
    h10
  obtain ⟨s, ⟨h11, h12⟩, h13⟩ := h9
  rw [← h8.2.2.1, ← show f (s, 0) = f x from Prod.ext h13 (h11.trans h10.symm), h12]

/-- Families of linear automorphisms of space are local diffeomorphisms of space-time. -/
theorem isLocalDiffeomorphAt_family {B : ℝ → Space →L[ℝ] Space}
    (hB : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ B s) (hi : Function.Injective (B 0)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞
      (fun q : SpaceTime => (q.1, B q.1 q.2)) 0 := by
  have h1 : ∀ᶠ q : SpaceTime in 𝓝 0, ContDiffAt ℝ ∞ (fun q : SpaceTime => (q.1, B q.1 q.2)) q := by
    filter_upwards [(continuous_fst.tendsto (0 : SpaceTime)).eventually hB] with q hq
    exact contDiffAt_fst.prodMk ((hq.comp q contDiffAt_fst).clm_apply contDiffAt_snd)
  refine isLocalDiffeomorphAt_of_apply_zero (c := 0) h1 (.of_forall fun s => by simp) fun v hv => ?_
  have h2 := HasFDerivAt.comp (f := fun y : Space => ((0 : ℝ), y)) (0 : Space)
    (h1.self_of_nhds.differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_right 0 0)
  have h3 := DFunLike.congr_fun (h2.unique ((hasFDerivAt_const (0 : ℝ) (0 : Space)).prodMk
    (B 0).hasFDerivAt)) v
  exact (injective_iff_map_eq_zero _).1 hi v ((congrArg Prod.snd h3).symm.trans hv)

variable {S Z : Set SpaceTime} {z : SpaceTime} {A : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime S}
  {i : A.Index} {θ : SpaceTime → Coord 4} {ψ : SpaceTime → SpaceTime} {m : ℝ → Fin 3 → Space}

/-- Free points of a chart and of the quotient map. -/
theorem eventually_isFree_chart_iff (h0 : θ 0 ∈ A.domain i)
    (hθ : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, Coord 4) ∞ θ 0)
    (hψ : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ ψ 0)
    (hc : ∀ᶠ q in 𝓝 0, A.chart i (θ q) = seamChart ψ m q)
    (hm : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ m s ∧ (∀ i, ‖m s i‖ = 1) ∧ ∀ i j, i ≠ j → m s i ≠ m s j) :
    ∀ᶠ x in 𝓝 0, IsFree (A.axes i) (θ x) ↔ IsFree (Finset.univ : Finset (Fin 3)) x.2 := by
  obtain ⟨k, hk, -⟩ := exists_inverse_of_isLocalDiffeomorphAt hψ
  obtain ⟨l, hl, -⟩ := exists_inverse_of_isLocalDiffeomorphAt hθ
  have h1 : ∀ᶠ q : SpaceTime in 𝓝 0, θ q ∈ A.domain i ∧ l (θ q) = q ∧
      A.chart i (θ q) = ψ (q.1, fold (m q.1) q.2) ∧
      k (A.chart i (θ q)) = (q.1, fold (m q.1) q.2) ∧
        (∀ i, ‖m q.1 i‖ = 1) ∧ ∀ i j, i ≠ j → m q.1 i ≠ m q.1 j := by
    filter_upwards [hθ.contMDiffAt.continuousAt.eventually ((A.isOpen_domain i).mem_nhds h0), hl,
      hc, (tendsto_seamChart hm).eventually hk,
      (continuous_fst.tendsto (0 : SpaceTime)).eventually hm] with q h2 h3 h4 h5 h6
    exact ⟨h2, h3.2.2.1, h4, by rw [h4]; exact h5.2.2.1, h6.2⟩
  filter_upwards [h1.eventually_nhds, isLocalDiffeomorphAt_eventually hθ] with x h2 h3
  have h4 : ∀ᶠ p : SpaceTime × SpaceTime in 𝓝 (x, x),
      ((∃ σ ∈ signGroup (A.axes i), θ p.2 = signAct σ (θ p.1)) → θ p.1 = θ p.2) ↔
        (p.1.1 = p.2.1 ∧ ∃ g ∈ signGroup (Finset.univ : Finset (Fin 3)), p.2.2 = signAct g p.1.2) →
          p.1 = p.2 := by
    filter_upwards [(continuous_fst.tendsto (x, x)).eventually h2,
      (continuous_snd.tendsto (x, x)).eventually h2] with p ⟨h5, h6, h7, h8, h9, h10⟩
      ⟨h11, h12, h13, h14, _⟩
    rw [← A.chart_eq_iff i _ h5 _ h11, ← fold_eq_iff h9 h10]
    refine imp_congr ⟨fun e => ?_, fun e => ?_⟩ ⟨fun e => ?_, congrArg θ⟩
    · obtain ⟨e1, e2⟩ := Prod.mk.inj (h8.symm.trans ((congrArg k e).trans h14))
      exact ⟨e1, by rw [e2, e1]⟩
    · rw [h7, h13, e.2, e.1]
    · rw [← h6, e, h12]
  have h5 : 𝓝 (θ x, θ x) = map (Prod.map θ θ) (𝓝 (x, x)) := by
    rw [nhds_prod_eq, nhds_prod_eq, ← h3.map_nhds_eq', prod_map_map_eq]
    rfl
  have h6 : Continuous fun p : Space × Space => ((x.1, p.1), (x.1, p.2)) := by fun_prop
  have h7 : Continuous fun p : SpaceTime × SpaceTime => (p.1.2, p.2.2) := by fun_prop
  rw [isFree_iff_eventually, h5, eventually_map]
  refine (eventually_congr h4).trans
    (Iff.trans ⟨fun h => ?_, fun h => ?_⟩ isFree_iff_eventually.symm)
  · filter_upwards [h6.continuousAt.eventually h] with p hp e
    exact congrArg Prod.snd (hp ⟨rfl, e⟩)
  · filter_upwards [h7.continuousAt.eventually h] with p hp e
    exact Prod.ext e.1 (hp e.2)

/-- **Near a seam a bifold in normal coordinates is a quotient by sign changes of three axes.** -/
theorem exists_isFoldedAt (hz : IsSeamAt S Z z) (hA : A.IsConicalAt z) :
    ∃ ψ m, ψ 0 = z ∧ IsSeamFrame S Z ψ m ∧ IsFoldedAt A ψ m := by
  obtain ⟨i, a, φ, ψ, Q, h0, ha, hφ, hφz, hψ, hc, hQs, hQn, hQd⟩ := exists_family hz hA
  obtain ⟨B, m, hB⟩ := exists_eq_fold h0 ha hφ hψ hc hQs hQn hQd
  have hT := isLocalDiffeomorphAt_family (hB.mono fun s hs => hs.2.1) hB.self_of_nhds.2.2.1
  have hT0 : ((0 : SpaceTime).1, B (0 : SpaceTime).1 (0 : SpaceTime).2) = 0 :=
    Prod.ext rfl (map_zero _)
  let θ (q : SpaceTime) : Coord 4 := φ (q.1, B q.1 q.2)
  have hθ0 : θ 0 = φ 0 := congrArg φ hT0
  have hθ : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, Coord 4) ∞ θ 0 :=
    hT.comp (g := φ) _ _ (by rwa [hT0])
  have ht : Tendsto (Prod.fst : SpaceTime → ℝ) (𝓝 0) (𝓝 0) := continuous_fst.tendsto 0
  have hθc : ∀ᶠ q in 𝓝 0, A.chart i (θ q) = seamChart ψ m q := by
    have h1 := hT.contMDiffAt.continuousAt
    rw [ContinuousAt, hT0] at h1
    filter_upwards [h1.eventually hc, ht.eventually hB] with q h2 ⟨_, _, _, _, _, _, h3⟩
    rw [h2, h3]
    rfl
  have hψz : ψ 0 = z := by rw [← seamChart_zero (ψ := ψ) (m := m), ← hθc.self_of_nhds, hθ0, hφz]
  have hm : ∀ᶠ s in 𝓝 0,
      ContDiffAt ℝ ∞ m s ∧ (∀ i, ‖m s i‖ = 1) ∧ ∀ i j, i ≠ j → m s i ≠ m s j :=
    hB.mono fun s hs => ⟨hs.2.2.2.1, hs.2.2.2.2.imp_right And.left⟩
  obtain ⟨r, hr, hr'⟩ := exists_tendsto_seamChart_eq hm
  have h0' : θ 0 ∈ A.domain i := hθ0 ▸ h0
  have hθd := hθ.contMDiffAt.continuousAt.eventually ((A.isOpen_domain i).mem_nhds h0')
  -- the surface
  have hS : ∀ᶠ q in 𝓝 0, ψ q ∈ S ↔ q.2 ∈ rays (m q.1) := by
    filter_upwards [hr', hr.eventually ((hθd.and hθc).and ((ht.eventually hm).and
      (eventually_isFree_chart_iff h0' hθ hψ hθc hm)))] with q h1 ⟨⟨h2, h3⟩, h4, h5⟩
    rw [← h1]
    refine Iff.trans ?_ (fold_mem_rays_iff h4.2.1 h4.2.2 _).symm
    rw [← h5, ← A.chart_mem_iff i _ h2, h3]
    rfl
  -- the seam
  have hψc : Tendsto ψ (𝓝 0) (𝓝 z) := hψz ▸ hψ.contMDiffAt.continuousAt
  have hZ : ∀ᶠ q in 𝓝 0, ψ q ∈ Z → q.2 = 0 := by
    have h1 : ∀ᶠ s : ℝ in 𝓝 0, ((axisFrame a).symm (θ (s, 0))).2 = 0 := by
      filter_upwards [hB] with s hs
      refine coord_ext fun j => ?_
      simpa [axisFrame_symm_apply, θ] using hs.1 _ (Fin.succAbove_ne a j)
    have h2 := eventually_snd_eq_zero (hθ.comp (g := (axisFrame a).symm) _ _
      ((axisFrame a).symm.toDiffeomorph.isLocalDiffeomorph _)) h1
    filter_upwards [hr', hψc.eventually hz.eventually, hr.eventually ((hθd.and hθc).and
      ((eventually_ne_axis (hθ0 ▸ ha) hθ.contMDiffAt.continuousAt).and h2))]
      with q h3 h4 ⟨⟨h5, h6⟩, h7, h8⟩ h9
    have h10 : A.chart i (θ (r q)) = ψ q := h6.trans (congrArg ψ h3)
    have h11 := Finset.eq_of_subset_of_card_le (s := {k ∈ A.axes i | θ (r q) k = 0})
      (t := Finset.univ.erase a) (fun k hk => by
        rw [Finset.mem_filter] at hk
        simpa using h7 k hk.1 hk.2) (by rw [card_eq_three (h4 h9) h5 h10]; simp)
    have h12 : (r q).2 = 0 := h8 (coord_ext fun j => by
      have h12 : a.succAbove j ∈ {k ∈ A.axes i | θ (r q) k = 0} := by simp [h11]
      exact (Finset.mem_filter.1 h12).2)
    rw [← h3]
    exact (congrArg (fold _) h12).trans (fold_zero _)
  have hZ' : ∀ᶠ q in 𝓝 0, q.2 = 0 → ψ q ∈ Z := by
    obtain ⟨κ, d, hκz, -, -, hκ, hκZ⟩ := id hz
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ (κ ∘ ψ) 0 :=
      hψ.comp (g := κ) _ _ (hψz.symm ▸ hκ)
    have h2 : (κ ∘ ψ) 0 = 0 := (congrArg κ hψz).trans hκz
    have h3 : Tendsto (κ ∘ ψ) (𝓝 0) (𝓝 0) := by simpa only [ContinuousAt, h2] using
      h1.contMDiffAt.continuousAt
    have h4 := h1.localInverse_isLocalDiffeomorphAt
    have h5 := h1.localInverse_eventuallyEq_right
    have h6 : h1.localInverse 0 = 0 := by
      simpa only [h2] using h1.localInverse_left_inv h1.localInverse_mem_target
    rw [h2] at h4 h5
    have h7 := h4.contMDiffAt.continuousAt.tendsto
    rw [h6] at h7
    have hs : Tendsto (fun s : ℝ => (s, (0 : Space))) (𝓝 0) (𝓝 0) :=
      (Continuous.prodMk_left (0 : Space)).tendsto' _ _ rfl
    filter_upwards [h3.eventually (eventually_snd_eq_zero h4 (by
      filter_upwards [hs.eventually (h7.eventually ((hψc.eventually hκZ).and hZ)), hs.eventually h5]
        with t h8 h9
      exact h8.2 (h8.1.2.2 (congrArg Prod.snd h9)))), h1.localInverse_eventuallyEq_left,
        hψc.eventually hκZ] with q h8 h9 h10 h11
    exact h10.2.2 (h8 ((congrArg Prod.snd h9).trans h11))
  refine ⟨ψ, m, hψz, ⟨hψ, hm, ?_⟩, i, θ, h0', hθ, hθc⟩
  filter_upwards [hS, hZ, hZ'] with q h1 h2 h3 using ⟨h1, h2, h3⟩

end FoamBifolds
