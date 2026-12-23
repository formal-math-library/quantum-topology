/-
Sections of a flow across a side as cross-sections of its field.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Centring.SheetFoot
import Canon.Lemmas.Links3.Dynamics.Trajectory
import Canon.Lemmas.Links3.Proofs.Dynamics.StableSet
import Canon.Lemmas.Manifold.FrameStokes
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Published3.Dynamics.CrossSection
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Sections of a flow across a side

A section of a flow across a side is a piece of surface that the field crosses and that no orbit
meets twice inside the side; it lies off the orbits into the zeros of index one and off those out of
the zeros of index two.  It is the same as a cross-section of the field in the open side that is
disjoint from the stable sets of the first zeros and the unstable sets of the second ones.

The two notions describe the surface by functions in different ways.  A section contains the zeros
of the function near the point; as no orbit meets it twice, nothing else of it is near.  The
function of a cross-section is smooth at the point alone; the time after which an orbit reaches the
surface is smooth near the point, and so agrees there with a smooth function on the manifold.

## Main results

* `Published3.Links.SideSection.isSection_iff`: the two notions agree.
* `Published3.Links.SideSection.exists_contMDiff`: a transversal section of a smooth field is
  locally the zero set of a smooth function on the manifold.
-/

noncomputable section

open Filter Function Set
open scoped Manifold Topology ContDiff

namespace Published3.Links.SideSection

open Published3.Dynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {v : ∀ x : M, TangentSpace 𝓘(ℝ, E) x} {S : Set M} {Θ : ℝ → M → M}

/-- The time after which a trajectory reaches the zero set of a function that changes along the
field is a function, smooth at the starting point. -/
theorem exists_hittingTime (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
    fun p : ℝ × M => Θ p.1 p.2) (hv : ∀ x, IsMIntegralCurve (fun t => Θ t x) v) {g : M → ℝ}
    {x : M} {t : ℝ} (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g (Θ t x))
    (hgv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g (Θ t x) (v (Θ t x)) ≠ (0 : ℝ)) (hx : g (Θ t x) = 0) :
    ∃ ψ : M → ℝ, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ x ∧ ψ x = t ∧
      ∀ᶠ q : M × ℝ in 𝓝 (x, t), g (Θ q.2 q.1) = 0 ↔ ψ q.1 = q.2 := by
  have := FiniteDimensional.complete ℝ E
  set e := extChartAt 𝓘(ℝ, E) x
  set Φ : E × ℝ → ℝ := fun w => g (Θ w.2 (e.symm w.1))
  have hex : e.symm (e x) = x := extChartAt_to_inv x
  have hsymm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm (e x) :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt (extChartAt_target_mem_nhds x)
  have hΦ : ContDiffAt ℝ ∞ Φ (e x, t) := by
    have h1 : ContMDiffAt 𝓘(ℝ, E × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
        (fun w : E × ℝ => (w.2, e.symm w.1)) (e x, t) :=
      contDiff_snd.contMDiff.contMDiffAt.prodMk
        (ContMDiffAt.comp (e x, t) hsymm contDiff_fst.contMDiff.contMDiffAt)
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g (Θ t (e.symm (e x))) := by rwa [hex]
    exact (ContMDiffAt.comp (e x, t) h2 (hΘ.contMDiffAt.comp (e x, t) h1)).contDiffAt
  have hd : HasDerivAt (fun s => Φ (e x, s))
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g (Θ t x) (v (Θ t x))) t := by
    simp only [Φ, hex]
    exact hasDerivAt_comp_trajectory (hg.mdifferentiableAt (by simp)) ((hv x).isMIntegralCurveAt t)
  have hinv : (fderiv ℝ Φ (e x, t) ∘L .inr ℝ E ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hgv),
      ContinuousLinearMap.ext_ring ?_⟩
    have h := (hΦ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t (e x)).prodMk (hasDerivAt_id t))
    exact (one_mul _).trans (hd.unique h)
  have h0 : Φ (e x, t) = 0 := by
    simp only [Φ, hex, hx]
  have hec : ContinuousAt (fun q : M × ℝ => (e q.1, q.2)) (x, t) :=
    (ContinuousAt.comp (f := Prod.fst) (g := e) (x := (x, t)) (continuousAt_extChartAt x)
      continuousAt_fst).prodMk continuousAt_snd
  refine ⟨hΦ.implicitFunction (by simp) hinv ∘ e, ?_, ?_, ?_⟩
  · exact ContMDiffAt.comp x (hΦ.contDiffAt_implicitFunction (by simp) hinv).contMDiffAt
      contMDiffAt_extChartAt
  · exact hΦ.implicitFunction_apply_self (by simp) hinv
  · filter_upwards [continuousAt_fst.eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x),
      hec.eventually (hΦ.eventually_apply_eq_iff_implicitFunction (by simp) hinv)] with q h1 h2
    rw [comp_apply, ← h2, h0]
    simp only [Φ]
    rw [(extChartAt 𝓘(ℝ, E) x).left_inv h1]

/-- The time after which a trajectory reaches a transversal section is a function, smooth at the
starting point. -/
theorem exists_hittingTime_section (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
    fun p : ℝ × M => Θ p.1 p.2) (hv : ∀ x, IsMIntegralCurve (fun t => Θ t x) v)
    (hS : IsTransversalSection v S) {x : M} {t : ℝ} (hx : Θ t x ∈ S) :
    ∃ ψ : M → ℝ, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ x ∧ ψ x = t ∧
      ∀ᶠ q : M × ℝ in 𝓝 (x, t), Θ q.2 q.1 ∈ S ↔ ψ q.1 = q.2 := by
  obtain ⟨g, hg, hgv, hgS⟩ := hS _ hx
  obtain ⟨ψ, hψ, hψt, h⟩ := exists_hittingTime hΘ hv hg hgv (hgS.self_of_nhds.1 hx)
  refine ⟨ψ, hψ, hψt, ?_⟩
  have hcont : ContinuousAt (fun q : M × ℝ => Θ q.2 q.1) (x, t) :=
    (hΘ.continuous.comp continuous_swap).continuousAt
  filter_upwards [h, hcont.eventually hgS] with q h1 h2
  rw [h2, h1]

/-- The time after which a trajectory reaches a transversal section is smooth near the section. -/
theorem exists_smooth_hittingTime (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
    fun p : ℝ × M => Θ p.1 p.2) (hv : ∀ x, IsMIntegralCurve (fun t => Θ t x) v)
    (h0 : ∀ x, Θ 0 x = x) (hS : IsTransversalSection v S) {x : M} (hx : x ∈ S) :
    ∃ ψ : M → ℝ, (∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ y) ∧ ψ x = 0 ∧
      ∀ᶠ q : M × ℝ in 𝓝 (x, 0), Θ q.2 q.1 ∈ S ↔ ψ q.1 = q.2 := by
  obtain ⟨ψ, hψ, hψ0, hψS⟩ := exists_hittingTime_section hΘ hv hS (x := x) (t := 0) (by rwa [h0])
  refine ⟨ψ, ?_, hψ0, hψS⟩
  have hc : Tendsto (fun y => (y, ψ y)) (𝓝 x) (𝓝 (x, 0)) := by
    have := (continuousAt_id.prodMk hψ.continuousAt).tendsto
    rwa [hψ0] at this
  filter_upwards [hc.eventually hψS.eventually_nhds] with y hy
  obtain ⟨χ, hχ, hχ0, hχS⟩ := exists_hittingTime_section hΘ hv hS (hy.self_of_nhds.2 rfl)
  have hc' : Tendsto (fun z => (z, χ z)) (𝓝 y) (𝓝 (y, ψ y)) := by
    have := (continuousAt_id.prodMk hχ.continuousAt).tendsto
    rwa [hχ0] at this
  refine hχ.congr_of_eventuallyEq ?_
  filter_upwards [hc'.eventually hy, hc'.eventually hχS] with z h1 h2
  exact h1.1 (h2.2 rfl)

variable [T2Space M] [CompactSpace M]

/-- Near each of its points a transversal section is the zero set of a smooth function on the whole
manifold. -/
theorem exists_contMDiff (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
    fun x => (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) M)) (hS : IsTransversalSection v S) {x : M}
    (hx : x ∈ S) : ∃ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f ∧
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x (v x) ≠ (0 : ℝ) ∧ ∀ᶠ y in 𝓝 x, y ∈ S ↔ f y = 0 := by
  obtain ⟨Θ, hΘ, h0, hc, hadd, -⟩ := Manifold.exists_contMDiff_flow hv isCompact_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  obtain ⟨ψ, hψ, hψ0, hψS⟩ := exists_smooth_hittingTime hΘ hc h0 hS hx
  obtain ⟨f, hf, hfψ⟩ := Manifold.exists_contMDiff_eventuallyEq hψ
  have hcx : Tendsto (fun s => Θ s x) (𝓝 0) (𝓝 x) := by
    have := (hc x).continuous.tendsto 0
    rwa [h0] at this
  refine ⟨f, hf, fun hd => ?_, ?_⟩
  · have h1 := hasDerivAt_comp_trajectory (hf.mdifferentiableAt (by simp) (x := Θ 0 x))
      ((hc x).isMIntegralCurveAt 0)
    have h2 : HasDerivAt (fun s => f (Θ s x)) (-1) 0 := by
      refine (hasDerivAt_neg (0 : ℝ)).congr_of_eventuallyEq ?_
      have h3 : Tendsto (fun s => (Θ s x, -s)) (𝓝 0) (𝓝 (x, 0)) := by
        simpa using hcx.prodMk_nhds (continuous_neg.tendsto (0 : ℝ))
      filter_upwards [hcx.eventually hfψ, h3.eventually hψS] with s h4 h5
      rw [h4]
      exact h5.1 (by rwa [← hadd, neg_add_cancel, h0])
    rw [h0] at h1
    exact absurd (h2.unique (h1.congr_deriv hd)) (by norm_num)
  · have h1 : Tendsto (fun y : M => (y, (0 : ℝ))) (𝓝 x) (𝓝 (x, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto x
    filter_upwards [hfψ, h1.eventually hψS] with y h2 h3
    rw [h2, ← h3, h0]

/-- A piece of surface that the field crosses is a transversal section if no trajectory meets it
twice: nothing else of the set is near. -/
theorem isTransversalSection_of_once (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
    fun x => (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) M)) {U : Set M} (hU : IsOpen U) (hSU : S ⊆ U)
    (h : ∀ x ∈ S, ∃ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f ∧ f x = 0 ∧
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x (v x) ≠ (0 : ℝ) ∧ ∀ᶠ y in 𝓝 x, f y = 0 → y ∈ S)
    (honce : ∀ (c : ℝ → M) (t : ℝ), 0 < t → IsMIntegralCurveOn c v (Icc 0 t) →
      (∀ u ∈ Icc 0 t, c u ∈ U) → c 0 ∈ S → c t ∉ S) : IsTransversalSection v S := by
  intro x hx
  obtain ⟨f, hf, hfx, hfv, hfS⟩ := h x hx
  refine ⟨f, hf x, hfv, ?_⟩
  obtain ⟨Θ, hΘ, h0, hc, hadd, -⟩ := Manifold.exists_contMDiff_flow hv isCompact_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  obtain ⟨ψ, hψ, hψ0, hψf⟩ := exists_hittingTime hΘ hc (x := x) (t := 0) (hf _)
    (by rwa [h0]) (by rwa [h0])
  have hcont : Tendsto (fun q : M × ℝ => Θ q.2 q.1) (𝓝 (x, 0)) (𝓝 x) := by
    have := (hΘ.continuous.comp continuous_swap).tendsto (x, (0 : ℝ))
    rwa [comp_apply, Prod.swap_prod_mk, h0] at this
  have hy0 : Tendsto (fun y : M => (y, (0 : ℝ))) (𝓝 x) (𝓝 (x, 0)) :=
    (continuous_id.prodMk continuous_const).tendsto x
  have hyψ : Tendsto (fun y => (y, ψ y)) (𝓝 x) (𝓝 (x, 0)) := by
    have := (continuousAt_id.prodMk hψ.continuousAt).tendsto
    rwa [hψ0] at this
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1
    (nhds_prod_eq (x := x) (y := (0 : ℝ)) ▸ hcont.eventually (hU.mem_nhds (hSU hx)))
  obtain ⟨ε, hε, hεQ⟩ := Metric.eventually_nhds_iff.1 hQ
  have hψε : ∀ᶠ y in 𝓝 x, |ψ y| < ε := by
    have := hψ.continuousAt.tendsto.abs
    rw [hψ0, abs_zero] at this
    exact this.eventually_lt_const hε
  filter_upwards [hfS, hy0.eventually hψf, hyψ.eventually hψf,
    (hcont.comp hyψ).eventually hfS, hP, hψε] with y h1 h2 h3 h4 h5 h6
  refine ⟨fun hy => ?_, h1⟩
  have hyS : Θ (ψ y) y ∈ S := h4 (h3.2 rfl)
  have hyU : ∀ u, |u| ≤ |ψ y| → Θ u y ∈ U := fun u hu =>
    hPQ h5 (hεQ (by simpa using hu.trans_lt h6))
  rw [← h0 y, h2]
  rcases lt_trichotomy (ψ y) 0 with h | h | h
  · refine absurd ?_ (honce (fun u => Θ u (Θ (ψ y) y)) (-ψ y) (neg_pos.2 h)
      ((hc _).isMIntegralCurveOn _) (fun u hu => ?_) (by rwa [h0]))
    · rwa [← hadd, neg_add_cancel, h0]
    · rw [← hadd]
      exact hyU _ (by rw [abs_of_neg h, abs_le]; constructor <;> linarith [hu.1, hu.2])
  · exact h
  · refine absurd hyS (honce (fun u => Θ u y) (ψ y) h ((hc y).isMIntegralCurveOn _)
      (fun u hu => hyU u ?_) (by rwa [h0]))
    rw [abs_of_nonneg hu.1, abs_of_pos h]
    exact hu.2

section Side

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
  {o : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} {S : Set N}

/-- A section of a flow across a side is a cross-section of its field in the open side that lies off
the orbits into the zeros of index one and off those out of the zeros of index two. -/
theorem isSection_iff (hh : Continuous h) (F : Canon.Sutured.SideFlow o h s) :
    F.IsSection S ↔ IsCrossSection F.field {p | 0 < h p} S ∧
      Disjoint S (⋃ i, stableSet (I := 𝓡 3) F.field {p | 0 < h p} (F.low i)) ∧
      Disjoint S (⋃ j, unstableSet (I := 𝓡 3) F.field {p | 0 < h p} (F.high j)) := by
  simp only [disjoint_left, mem_iUnion, not_exists, ← StableSet.stableIn_eq,
    ← StableSet.unstableIn_eq]
  refine ⟨fun hS => ⟨⟨?_, hS.pos, ?_⟩, fun p hp => hS.notMem_stableIn p hp,
    fun p hp => hS.notMem_unstableIn p hp⟩, fun ⟨hS, h1, h2⟩ => ⟨hS.subset, fun p hp => h1 hp,
      fun p hp => h2 hp, fun p hp => ?_, fun c t ht hc hu h0 hct => ?_⟩⟩
  · exact isTransversalSection_of_once F.contMDiff_field (isOpen_lt continuous_const hh) hS.pos
      hS.transverse hS.once
  · intro γ a b hab hγ hU ha hb
    by_contra hne
    refine hS.once (γ ∘ (· + a)) (b - a) (sub_pos.2 (hab.lt_of_ne hne))
      ((hγ.comp_add a).mono fun u hu => ?_) (fun u hu => hU _ ?_) (by simpa) (by simpa)
    all_goals exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · obtain ⟨f, hf, hfp, hfS⟩ := exists_contMDiff F.contMDiff_field hS.isTransversalSection hp
    exact ⟨f, hf, hfS.self_of_nhds.1 hp, hfp, hfS.mono fun x hx => hx.2⟩
  · exact ht.ne (hS.eq_of_mem c 0 t ht.le hc hu h0 hct)

end Side

end Published3.Links.SideSection
