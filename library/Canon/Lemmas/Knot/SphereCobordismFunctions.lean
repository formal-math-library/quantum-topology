/-
Smooth functions on the compact surface of a knot cobordism.
-/
import Canon.Knot.SphereCobordism
import Canon.Lemmas.Knot.HalfSolvable.Slice.BandExistence
import Canon.Lemmas.Knot.RunsAlong
import Canon.Lemmas.Knot.SphereConcordanceSurface
import Canon.Lemmas.Links3.Knot.TimeHessian

/-!
# Functions on a knot cobordism

The compact surface of a knot cobordism is prolonged by cylinders over the two knots.

## Main results

* `Knot.SphereCobordism.exists_contDiffOn_eqOn_surface`: a function that is smooth on the compact
  surface, up to its boundary, extends to one that is smooth along the prolonged surface.
* `Knot.SphereCobordism.isMorse_iff_of_eqOn_surface`: whether the extension is a Morse function on
  the bordism depends only on the function on the compact surface.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace Knot

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C A : Set E}
  {c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} {g : E → ℝ}

/-- A function on the part `A` of a surface `C` that is smooth in the parametrized pieces is smooth
along every smooth map into the surface, within a set that is sent to `A`. -/
private theorem contDiffWithinAt_comp_of_charts
    (hC : ∀ p ∈ C, ∃ V φ, IsPositiveChart C c V φ ∧ p ∈ φ '' V)
    (hg : ∀ V φ, IsPositiveChart C c V φ → ContDiffOn ℝ ∞ (fun r => g (φ r)) (V ∩ φ ⁻¹' A))
    {m : ℝ × ℝ → E} {z : ℝ × ℝ} {B : Set (ℝ × ℝ)} (hm : ContDiffAt ℝ ∞ m z)
    (hmC : ∀ᶠ r in 𝓝 z, m r ∈ C) (hz : z ∈ B) (hB : ∀ᶠ r in 𝓝 z, r ∈ B → m r ∈ A) :
    ContDiffWithinAt ℝ ∞ (fun r => g (m r)) B z := by
  obtain ⟨V, φ, hφ, q, hq, hqz⟩ := hC _ hmC.self_of_nhds
  obtain ⟨ψ, hψ, hψz, hmψ⟩ := hφ.exists_eventuallyEq_comp hq hm hmC hqz.symm
  have hV : ∀ᶠ r in 𝓝 z, ψ r ∈ V :=
    hψ.continuousAt.eventually (hψz ▸ hφ.isOpen.mem_nhds hq)
  obtain ⟨N, hN, hNo, hzN⟩ := _root_.eventually_nhds_iff.1 (hmψ.and (hV.and hB))
  have hqA : φ q ∈ A := by rw [hqz]; exact (hN z hzN).2.2 hz
  have h1 : ContDiffWithinAt ℝ ∞ (fun r => g (φ r)) (V ∩ φ ⁻¹' A) (ψ z) :=
    hg V φ hφ _ ⟨(hN z hzN).2.1, by rw [hψz]; exact hqA⟩
  have h2 : ContDiffWithinAt ℝ ∞ (fun r => g (φ (ψ r))) (B ∩ N) z :=
    h1.comp z hψ.contDiffWithinAt fun r hr =>
      ⟨(hN r hr.2).2.1, by
        have := (hN r hr.2).2.2 hr.1
        rwa [(hN r hr.2).1] at this⟩
  refine (h2.congr (fun r hr => congrArg g (hN r hr.2).1)
    (congrArg g (hN z hzN).1)).mono_of_mem_nhdsWithin ?_
  exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hNo.mem_nhds hzN))

/-- A function along a surface which near a point only depends on the parameter of a link and on
the height is smooth there. -/
private theorem contDiffAt_comp_of_parameter {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : Link 𝓘(ℝ, F) F 1) {f : F × ℝ → ℝ} {G : ℝ × ℝ → ℝ} {θ : ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    (hθ : ContDiff ℝ ∞ θ) {φ : ℝ × ℝ → F × ℝ} {q : ℝ × ℝ} (hφ : ContDiffAt ℝ ∞ φ q)
    (h : ∀ᶠ r in 𝓝 q, (φ r).1 ∈ k.carrier ∧
      ∀ s, k 0 s = (φ r).1 → f (φ r) = G (θ (φ r).2, s)) :
    ContDiffAt ℝ ∞ (fun r => f (φ r)) q := by
  obtain ⟨s, hs⟩ : ∃ s, k 0 s = (φ q).1 := by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 h.self_of_nhds.1
    exact ⟨s, by rw [← hs, Subsingleton.elim i 0]⟩
  obtain ⟨σ, hσ, -, hσk⟩ := k.exists_smoothParameter 0 s
  rw [hs] at hσ hσk
  have h1 : ContDiffAt ℝ ∞ (fun r => (φ r).1) q := contDiffAt_fst.comp q hφ
  have h2 : ContDiffAt ℝ ∞ (fun r => (φ r).2) q := contDiffAt_snd.comp q hφ
  have hσ' : ContDiffAt ℝ ∞ (fun r => σ (φ r).1) q := (contMDiffAt_iff_contDiffAt.1 hσ).comp q h1
  refine (hG.contDiffAt.comp q ((hθ.contDiffAt.comp q h2).prodMk hσ')).congr_of_eventuallyEq ?_
  filter_upwards [h, h1.continuousAt.eventually hσk] with r hr hr'
  exact hr.2 _ (hr' hr.1)

end

namespace SphereCobordism

variable {K₀ K₁ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The extension of a function beyond one end of the surface. -/
private theorem exists_extension_end (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
    (EuclideanSpace ℝ (Fin 4)) 1) {ε : ℝ} (hε : 0 < ε) {G : ℝ × ℝ → ℝ}
    (hG : ContDiffOn ℝ ∞ G (Ico 0 ε ×ˢ univ)) (hper : ∀ t s, G (t, s + 2 * Real.pi) = G (t, s)) :
    ∃ F : ℝ × ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ t s s', k 0 s = k 0 s' → F (t, s) = F (t, s')) ∧
      ∀ t s, 0 ≤ t → t ≤ ε / 2 → F (t, s) = G (t, s) := by
  obtain ⟨C, hC, hCp, hCG⟩ := SliceBand.exists_periodic_extension hε
    (c := fun p => G p • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (hG.smul contDiffOn_const)
    (fun s t => by rw [hper])
  refine ⟨fun p => C p 0, ?_, fun t s s' h => ?_, fun t s h0 h1 => ?_⟩
  · fun_prop
  · obtain ⟨-, n, hn⟩ := k.injective' 0 0 s s' h
    have : Function.Periodic (fun s => C (t, s)) (2 * Real.pi) := fun s => hCp t s
    have := (this.int_mul n) s'
    rw [show s = s' + n * (2 * Real.pi) by linarith]
    exact congrArg (· 0) this
  · simp [hCG t s h0 h1]

/-- **Smooth functions on the compact surface.** A function on the compact surface of a knot
cobordism which is smooth in every parametrized piece, up to the boundary of the surface, extends to
a function that is smooth along the surface prolonged by the cylinders over the two knots. -/
theorem exists_contDiffOn_eqOn_surface (S : SphereCobordism K₀ K₁)
    {g : EuclideanSpace ℝ (Fin 4) × ℝ → ℝ}
    (hg : ∀ V φ, IsPositiveChart S.carrier S.coframe V φ →
      ContDiffOn ℝ ∞ (fun r => g (φ r)) (V ∩ φ ⁻¹' S.surface)) :
    ∃ f : EuclideanSpace ℝ (Fin 4) × ℝ → ℝ, EqOn f g S.surface ∧
      ∀ V φ, IsPositiveChart S.carrier S.coframe V φ → ContDiffOn ℝ ∞ (fun r => f (φ r)) V := by
  set k₀ := K₀.coeSphere with hk₀
  set k₁ := K₁.coeSphere with hk₁
  obtain ⟨ε₀, hε₀, hb⟩ := S.bottom'
  obtain ⟨ε₁, hε₁, ht⟩ := S.top'
  have hb' : ∀ t < ε₀, ∀ x, (x, t) ∈ S.carrier ↔ x ∈ k₀.carrier := fun t h x =>
    ((hb t h).1 x).trans (by rw [hk₀, Link.carrier_coeSphere])
  have ht' : ∀ t > 1 - ε₁, ∀ x, (x, t) ∈ S.carrier ↔ x ∈ k₁.carrier := fun t h x =>
    ((ht t h).1 x).trans (by rw [hk₁, Link.carrier_coeSphere])
  have hmem : ∀ (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) 1) s,
      k 0 s ∈ k.carrier := fun k s => mem_iUnion.2 ⟨0, s, rfl⟩
  have hd : ∀ (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) 1)
      {θ : ℝ → ℝ}, ContDiff ℝ ∞ θ → ContDiff ℝ ∞ fun p : ℝ × ℝ => (k 0 p.2, θ p.1) :=
    fun k θ hθ => ((k.contMDiff' 0).contDiff.comp contDiff_snd).prodMk (hθ.comp contDiff_fst)
  -- near each end the function extends in the coordinates of the collar
  obtain ⟨F₀, hF₀, hp₀, hFg₀⟩ := exists_extension_end k₀ (lt_min hε₀ one_pos)
    (G := fun p => g (k₀ 0 p.2, p.1)) (fun z hz => by
      have hz1 : ∀ᶠ r in 𝓝 z, r.1 < min ε₀ 1 :=
        continuous_fst.continuousAt.eventually_lt continuousAt_const hz.1.2
      refine contDiffWithinAt_comp_of_charts (m := fun p => (k₀ 0 p.2, p.1)) S.exists_chart' hg
        (hd k₀ contDiff_id).contDiffAt ?_ hz ?_
      · filter_upwards [hz1] with r hr
        exact (hb' _ (hr.trans_le (min_le_left _ _)) _).2 (hmem k₀ _)
      · filter_upwards [hz1] with r hr hrB
        exact ⟨(hb' _ (hr.trans_le (min_le_left _ _)) _).2 (hmem k₀ _), hrB.1.1,
          (hr.trans_le (min_le_right _ _)).le⟩)
    (fun t s => by rw [k₀.periodic' 0 s])
  obtain ⟨F₁, hF₁, hp₁, hFg₁⟩ := exists_extension_end k₁ (lt_min hε₁ one_pos)
    (G := fun p => g (k₁ 0 p.2, 1 - p.1)) (fun z hz => by
      have hz1 : ∀ᶠ r in 𝓝 z, r.1 < min ε₁ 1 :=
        continuous_fst.continuousAt.eventually_lt continuousAt_const hz.1.2
      refine contDiffWithinAt_comp_of_charts (m := fun p => (k₁ 0 p.2, 1 - p.1)) S.exists_chart' hg
        (hd k₁ (contDiff_const.sub contDiff_id)).contDiffAt ?_ hz ?_
      · filter_upwards [hz1] with r hr
        exact (ht' _ (by linarith [hr.trans_le (min_le_left _ _)]) _).2 (hmem k₁ _)
      · filter_upwards [hz1] with r hr hrB
        exact ⟨(ht' _ (by linarith [hr.trans_le (min_le_left _ _)]) _).2 (hmem k₁ _),
          by linarith [hr.trans_le (min_le_right _ _)], by linarith [hrB.1.1]⟩)
    (fun t s => by rw [k₁.periodic' 0 s])
  let σ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) 1 →
    EuclideanSpace ℝ (Fin 4) → ℝ := fun k x => Classical.epsilon fun s => k 0 s = x
  have hσ : ∀ (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) 1) {s x},
      k 0 s = x → k 0 (σ k x) = k 0 s := fun k s x h =>
    (Classical.epsilon_spec (p := fun s => k 0 s = x) ⟨s, h⟩).trans h.symm
  let f : EuclideanSpace ℝ (Fin 4) × ℝ → ℝ := fun p => if p.2 < 0 then F₀ (p.2, σ k₀ p.1) else
    if 1 < p.2 then F₁ (1 - p.2, σ k₁ p.1) else g p
  have hfg : ∀ p : EuclideanSpace ℝ (Fin 4) × ℝ, 0 ≤ p.2 → p.2 ≤ 1 → f p = g p := fun p h0 h1 => by
    simp only [f, if_neg h0.not_gt, if_neg h1.not_gt]
  refine ⟨f, fun p hp => hfg p hp.2.1 hp.2.2, fun V φ hφ q hq => ContDiffAt.contDiffWithinAt ?_⟩
  have hφq : ContDiffAt ℝ ∞ φ q := hφ.contDiffOn.contDiffAt (hφ.isOpen.mem_nhds hq)
  have hVq : ∀ᶠ r in 𝓝 q, φ r ∈ S.carrier := by
    filter_upwards [hφ.isOpen.mem_nhds hq] with r hr using hφ.mapsTo hr
  have h2 : ContinuousAt (fun r => (φ r).2) q := continuous_snd.continuousAt.comp hφq.continuousAt
  rcases le_or_gt (φ q).2 0 with h0 | h0
  · refine contDiffAt_comp_of_parameter k₀ hF₀ contDiff_id hφq ?_
    filter_upwards [hVq, h2.eventually_lt continuousAt_const
      (h0.trans_lt (half_pos (lt_min hε₀ one_pos)))] with r hr hlt
    have hlt' : (φ r).2 < min ε₀ 1 := hlt.trans (half_lt_self (lt_min hε₀ one_pos))
    refine ⟨(hb' _ (hlt'.trans_le (min_le_left _ _)) _).1 hr, fun s hs => ?_⟩
    rcases lt_or_ge (φ r).2 0 with hneg | hpos
    · simp only [f, if_pos hneg]
      exact hp₀ _ _ _ (hσ k₀ hs)
    · rw [hfg _ hpos (hlt'.trans_le (min_le_right _ _)).le]
      refine Eq.trans ?_ (hFg₀ _ _ hpos hlt.le).symm
      simp only [hs]
  rcases le_or_gt 1 (φ q).2 with h1 | h1
  · refine contDiffAt_comp_of_parameter k₁ hF₁ (θ := fun t => 1 - t)
      (contDiff_const.sub contDiff_id) hφq ?_
    filter_upwards [hVq, continuousAt_const.eventually_lt h2
      (show 1 - min ε₁ 1 / 2 < (φ q).2 by linarith [half_pos (lt_min hε₁ one_pos)])] with r hr hlt
    have hlt' : 1 - min ε₁ 1 < (φ r).2 := by linarith [half_pos (lt_min hε₁ one_pos)]
    refine ⟨(ht' _ (by linarith [min_le_left ε₁ 1]) _).1 hr, fun s hs => ?_⟩
    rcases lt_or_ge 1 (φ r).2 with hgt | hle
    · simp only [f, if_neg (zero_le_one.trans hgt.le).not_gt, if_pos hgt]
      exact hp₁ _ _ _ (hσ k₁ hs)
    · rw [hfg _ (by linarith [min_le_right ε₁ 1]) hle]
      refine Eq.trans ?_ (hFg₁ _ _ (by linarith) (by linarith)).symm
      simp only [hs, sub_sub_cancel]
  · have hA : V ∩ φ ⁻¹' S.surface ∈ 𝓝 q := by
      filter_upwards [hφ.isOpen.mem_nhds hq, hVq, continuousAt_const.eventually_lt h2 h0,
        h2.eventually_lt continuousAt_const h1] with r hr hr' h0 h1 using ⟨hr, hr', h0.le, h1.le⟩
    refine ((hg V φ hφ q (mem_of_mem_nhds hA)).contDiffAt hA).congr_of_eventuallyEq ?_
    filter_upwards [hA] with r hr using hfg _ hr.2.2.1 hr.2.2.2

/-- Every point of the compact surface is a limit of points strictly between the two ends. -/
private theorem mem_closure_between (S : SphereCobordism K₀ K₁) {V : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × ℝ} (hφ : IsPositiveChart S.carrier S.coframe V φ)
    {q : ℝ × ℝ} (hq : q ∈ V) (hs : φ q ∈ S.surface) :
    q ∈ closure {r ∈ V | (φ r).2 ∈ Ioo 0 1} := by
  -- the vertical segment from a point of a cylinder, read in the chart
  have key : ∀ {θ : ℝ → ℝ}, ContDiff ℝ ∞ θ → θ 0 = (φ q).2 → (∀ t ∈ Ioo (0 : ℝ) 1, θ t ∈ Ioo 0 1) →
      (∀ᶠ t in 𝓝 0, ((φ q).1, θ t) ∈ S.carrier) → q ∈ closure {r ∈ V | (φ r).2 ∈ Ioo 0 1} := by
    intro θ hθ h0 h01 hC
    have hC' : ∀ᶠ r : ℝ × ℝ in 𝓝 (0, 0), ((φ q).1, θ r.1) ∈ S.carrier :=
      (continuous_fst.tendsto ((0 : ℝ), (0 : ℝ))).eventually hC
    obtain ⟨ψ, hψ, hψ0, hψφ⟩ := hφ.exists_eventuallyEq_comp hq (q' := (0, 0))
      (g := fun r => ((φ q).1, θ r.1)) (contDiff_const.prodMk (hθ.comp contDiff_fst)).contDiffAt
      hC' (Prod.ext rfl h0)
    have hl : Tendsto (fun t : ℝ => (t, (0 : ℝ))) (𝓝[>] 0) (𝓝 (0, 0)) :=
      (continuous_id.prodMk continuous_const).continuousAt.mono_left nhdsWithin_le_nhds
    have hψl : Tendsto (fun t : ℝ => ψ (t, 0)) (𝓝[>] 0) (𝓝 q) :=
      (hψ0 ▸ hψ.continuousAt.tendsto).comp hl
    refine mem_closure_of_tendsto hψl ?_
    filter_upwards [hl.eventually hψφ, hψl.eventually (hφ.isOpen.mem_nhds hq),
      Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht htV ht01
    refine ⟨htV, ?_⟩
    rw [← Function.comp_apply (f := φ) (g := ψ), ← ht]
    exact h01 t ht01
  rcases hs.2.1.eq_or_lt with h0 | h0
  · obtain ⟨ε, hε, hb⟩ := S.bottom'
    refine key contDiff_id h0 (fun t ht => ht) ?_
    filter_upwards [Iio_mem_nhds hε] with t ht
    exact ((hb t ht).1 _).2 (((hb _ (h0 ▸ hε)).1 _).1 hs.1)
  rcases hs.2.2.eq_or_lt with h1 | h1
  · obtain ⟨ε, hε, ht⟩ := S.top'
    refine key (θ := fun t => 1 - t) (contDiff_const.sub contDiff_id) ((sub_zero 1).trans h1.symm)
      (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩) ?_
    filter_upwards [Iio_mem_nhds hε] with t htε
    exact ((ht _ (by linarith [mem_Iio.1 htε])).1 _).2
      (((ht _ (by rw [h1]; linarith)).1 _).1 hs.1)
  · exact subset_closure ⟨hq, h0, h1⟩

/-- **The Morse functions of the compact surface.** Whether a function that is smooth along the
prolonged surface is a Morse function on the bordism depends only on its values on the compact
surface. -/
theorem isMorse_iff_of_eqOn_surface (S : SphereCobordism K₀ K₁)
    {f f' : EuclideanSpace ℝ (Fin 4) × ℝ → ℝ} (hff' : EqOn f f' S.surface)
    (hf : ∀ V φ, IsPositiveChart S.carrier S.coframe V φ → ContDiffOn ℝ ∞ (fun r => f (φ r)) V)
    (hf' : ∀ V φ, IsPositiveChart S.carrier S.coframe V φ → ContDiffOn ℝ ∞ (fun r => f' (φ r)) V) :
    S.IsMorse f ↔ S.IsMorse f' := by
  -- the derivatives agree between the two ends, and so on the whole surface
  have hd : ∀ {V φ}, IsPositiveChart S.carrier S.coframe V φ → ∀ {q}, q ∈ V → φ q ∈ S.surface →
      fderiv ℝ (fun r => f (φ r)) q = fderiv ℝ (fun r => f' (φ r)) q ∧
        fderiv ℝ (fderiv ℝ fun r => f (φ r)) q = fderiv ℝ (fderiv ℝ fun r => f' (φ r)) q := by
    intro V φ hφ q hq hs
    have hV := hφ.isOpen.mem_nhds hq
    have hO : IsOpen {r ∈ V | (φ r).2 ∈ Ioo 0 1} :=
      hφ.contDiffOn.continuousOn.isOpen_inter_preimage hφ.isOpen
        (isOpen_Ioo.preimage continuous_snd)
    have he : ∀ r ∈ {r ∈ V | (φ r).2 ∈ Ioo 0 1},
        (fun r => f (φ r)) =ᶠ[𝓝 r] fun r => f' (φ r) := fun r hr => by
      filter_upwards [hO.mem_nhds hr] with x hx
      exact hff' ⟨hφ.mapsTo hx.1, hx.2.1.le, hx.2.2.le⟩
    have hq' := mem_closure_iff_frequently.1 (S.mem_closure_between hφ hq hs)
    have h1 : ∀ {f : EuclideanSpace ℝ (Fin 4) × ℝ → ℝ}, ContDiffOn ℝ ∞ (fun r => f (φ r)) V →
        ContDiffAt ℝ ∞ (fderiv ℝ fun r => f (φ r)) q := fun h =>
      (h.contDiffAt hV).fderiv_right (m := ∞) (by simp)
    refine ⟨tendsto_nhds_unique_of_frequently_eq (h1 (hf V φ hφ)).continuousAt
        (h1 (hf' V φ hφ)).continuousAt (hq'.mono fun r hr => (he r hr).fderiv_eq),
      tendsto_nhds_unique_of_frequently_eq
        ((h1 (hf V φ hφ)).fderiv_right (m := ∞) (by simp)).continuousAt
        ((h1 (hf' V φ hφ)).fderiv_right (m := ∞) (by simp)).continuousAt
        (hq'.mono fun r hr => (he r hr).fderiv.fderiv_eq)⟩
  suffices h : ∀ {f f' : EuclideanSpace ℝ (Fin 4) × ℝ → ℝ}, EqOn f f' S.surface →
      (∀ V φ, IsPositiveChart S.carrier S.coframe V φ → ContDiffOn ℝ ∞ (fun r => f' (φ r)) V) →
      (∀ {V φ}, IsPositiveChart S.carrier S.coframe V φ → ∀ {q}, q ∈ V → φ q ∈ S.surface →
        fderiv ℝ (fun r => f (φ r)) q = fderiv ℝ (fun r => f' (φ r)) q ∧
          fderiv ℝ (fderiv ℝ fun r => f (φ r)) q = fderiv ℝ (fderiv ℝ fun r => f' (φ r)) q) →
      S.IsMorse f → S.IsMorse f' from
    ⟨h hff' hf' hd, h hff'.symm hf fun hφ _ hq hs => ⟨(hd hφ hq hs).1.symm, (hd hφ hq hs).2.symm⟩⟩
  intro f f' hff' hf' hd h
  have hcrit : ∀ p ∈ S.surface, S.IsCriticalPoint f' p → S.IsCriticalPoint f p := by
    rintro _ hp ⟨V, φ, hφ, q, hq, rfl, h0⟩
    exact ⟨V, φ, hφ, q, hq, rfl, (hd hφ hq hp).1.trans h0⟩
  obtain ⟨t₀, t₁, ht, hmaps, h₀, h₁, hreg⟩ := h.exists_levels'
  refine ⟨hf', ⟨t₀, t₁, ht, fun p hp => hff' hp ▸ hmaps hp, ?_, ?_, fun p hp hpt hc => ?_⟩,
    h.finite'.subset fun p hp => ⟨hp.1, hcrit p hp.1 hp.2⟩, fun V φ hφ q hq hs h0 => ?_⟩
  · rw [← h₀]
    exact (hff'.inter_preimage_eq _).symm
  · rw [← h₁]
    exact (hff'.inter_preimage_eq _).symm
  · exact hreg p hp (by rwa [hff' hp]) (hcrit p hp hc)
  · rw [← (hd hφ hq hs).2]
    exact h.nondegenerate' V φ hφ q hq hs ((hd hφ hq hs).1.trans h0)

end SphereCobordism

end Knot

end
