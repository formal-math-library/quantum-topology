/-
Compactness of holomorphic strips with one pole.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Compactness.BoundedDiscs
import Canon.Lemmas.FloerAnalysis.TR.PiecesCompact
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.HalfStrips
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PartBounds
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleStrips

/-!
# Compactness of strips with one pole

Let a pair of subsets be exact and the structure tamed everywhere.  Solutions of Floer's equation
with one simple pole, which are bounded off the pole and have bounded energy there, subconverge to
such a solution, with their residues.  So long strips with one pole are, before the pole, near one
of the common points from which such solutions come.

## Main definitions

* `SymplecticKhovanov.IsPoleStrip`: the solutions with one pole.

## Main results

* `SymplecticKhovanov.exists_subseq_isPoleStrip`: **compactness**.
* `SymplecticKhovanov.IsPoleStrip.exists_end`: the ends are common points.
* `SymplecticKhovanov.exists_slice_near`: the slices before the pole.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis SeidelSmith MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

/-- **Fatou's lemma on exhausting sets.** -/
theorem setLIntegral_le_of_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ENNReal} {g : α → ENNReal} {B : ℕ → Set α} {B' : Set α}
    (hf : ∀ n, Measurable (f n))
    (hB : ∀ n, MeasurableSet (B n)) (hB' : MeasurableSet B')
    (hmem : ∀ z ∈ B', ∀ᶠ n in atTop, z ∈ B n)
    (hlim : ∀ z ∈ B', Tendsto (fun n => f n z) atTop (𝓝 (g z))) {A : ENNReal}
    (hA : ∀ n, ∫⁻ z in B n, f n z ∂μ ≤ A) : ∫⁻ z in B', g z ∂μ ≤ A := by
  rw [← lintegral_indicator hB']
  refine le_trans (lintegral_mono fun z => ?_) ((lintegral_liminf_le (u := atTop) (μ := μ)
    fun n => (hf n).indicator (hB n)).trans (liminf_le_of_frequently_le'
      (Frequently.of_forall fun n => ?_)))
  · by_cases hz : z ∈ B'
    · rw [indicator_of_mem hz]
      refine ((hlim z hz).congr' ?_).liminf_eq.ge
      filter_upwards [hmem z hz] with n hn
      exact (indicator_of_mem hn _).symm
    · simp [indicator_of_notMem hz]
  · rw [lintegral_indicator (hB n)]
    exact hA n

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {W F : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The map `v` solves Floer's equation on the part of the strip over `I` without the point `a` of
the middle line: there it has at most a simple pole, with the residue `r` and the regular value `b`,
and it is holomorphic near it, up to the distance `ρ`; its norm, times the distance to the pole, is
at most `R`, and its energy at distance one from the middle line at most `A`. -/
structure IsPoleStrip (Tα Tβ : Set X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (e : X → W)
    (ℓ : W →L[ℂ] F) (ρ R A : ℝ) (I : Set ℝ) (a : ℝ) (r : W) (b : F) (v : ℝ × ℝ → X) : Prop where
  isStripSolution : IsStripSolution Tβ Tα (fun z => J z.1) (univ ×ˢ I \ {(a, 0)}) v
  norm_le : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ I, min 1 (dist z (a, 0)) * ‖e (v z)‖ ≤ R
  energy_le : dirichletIntegral (e ∘ v) (I ∩ {s | 1 < |s|}) ≤ ENNReal.ofReal A
  differentiableOn : DifferentiableOn ℂ (planeForm e v)
    ((ball (a : ℂ) ρ ∩ Complex.re ⁻¹' Ioo 0 1) \ {(a : ℂ)})
  hasSimplePole : HasSimplePole ℓ (planeForm e v) a r b

variable {Tα Tβ K : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {e : X → W}
  {θ : W → W →L[ℝ] ℝ} {gα gβ : W → ℝ} {ℓ : W →L[ℂ] F} {ρ R A : ℝ}

theorem IsPoleStrip.isOpen {I : Set ℝ} {a : ℝ} {r : W} {b : F} {v : ℝ × ℝ → X}
    (h : IsPoleStrip Tα Tβ J e ℓ ρ R A I a r b v) : IsOpen I := by
  convert h.isStripSolution.isOpen.preimage (f := fun s : ℝ => (a + 1, s)) (by fun_prop) using 1
  ext s
  simp

/-- Off the pole the derivatives of strips with one pole are bounded, uniformly in the strips. -/
theorem exists_deriv_bound_off_pole [FiniteDimensional ℝ W] (h : IsConfinedPair Tα Tβ J e θ gα gβ K)
    (htame : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (a : TangentSpace 𝓘(ℝ, Fin d → ℂ) x), a ≠ 0 →
      0 < taming e θ (J s x) a) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ C : ℝ, ∀ I a r b v, IsPoleStrip Tα Tβ J e ℓ ρ R A I a r b v →
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), Icc (z.2 - δ) (z.2 + δ) ⊆ I → 2 * δ < dist z (a, 0) →
        ‖iteratedFDerivWithin ℝ k (e ∘ v) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C := by
  have hK : IsCompact (e ⁻¹' closedBall 0 (R / min 1 δ)) :=
    h.isClosedEmbedding.isCompact_preimage (isCompact_closedBall _ _)
  obtain ⟨C, hC, htaming⟩ := exists_taming_le h.contMDiff (h.contDiff_form.of_le (by simp))
    h.tamedPath.1 hK fun s hs x _ => htame s hs x
  let ι := {p : Set ℝ × ℝ × W × F × (ℝ × ℝ → X) //
    IsPoleStrip Tα Tβ J e ℓ ρ R A p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2}
  let D : ι → Set (ℝ × ℝ) := fun i => (univ ×ˢ interior i.1.1) \ closedBall (i.1.2.1, 0) δ
  have hDK (i : ι) (z : ℝ × ℝ) (hz : z ∈ D i ∩ Icc (0 : ℝ) 1 ×ˢ univ) :
      i.1.2.2.2.2 z ∈ e ⁻¹' closedBall 0 (R / min 1 δ) := by
    have h1 := i.2.norm_le z ⟨hz.2.1, interior_subset hz.1.1.2⟩
    have h2 : min 1 δ ≤ min 1 (dist z (i.1.2.1, 0)) :=
      min_le_min_left _ (not_le.1 fun h => hz.1.2 (mem_closedBall.2 h)).le
    rw [mem_preimage, mem_closedBall_zero_iff, le_div_iff₀ (lt_min one_pos hδ), mul_comm]
    exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans h1
  obtain ⟨B, hB⟩ := exists_deriv_bound_on_parts h.isStripTarget (h.contDiff_form.of_le (by simp))
    (h.contDiff_snd.of_le (WithTop.coe_le_coe.2 le_top))
    (h.contDiff_fst.of_le (WithTop.coe_le_coe.2 le_top)) h.isPrimitiveOn_snd h.isPrimitiveOn_fst
    ((h.straight.isStructureFamily (J := fun _ => J) (fun _ => h.tamedPath) h.tamedPath
      tendsto_const_nhds).comp fun _ : ι => 0) hK hC (fun i z hz x hx => htaming z.1 hz.1 x hx)
    (D := D) (v := fun i => i.1.2.2.2.2) (fun i => i.2.isStripSolution.mono
      ((isOpen_univ.prod isOpen_interior).sdiff isClosed_closedBall) fun z hz =>
        ⟨⟨hz.1.1, interior_subset hz.1.2⟩, fun h => hz.2 (h ▸ mem_closedBall_self hδ.le)⟩)
    hDK (half_pos hδ) k
  refine ⟨B, fun I a r b v hv z hz hI hza => hB ⟨(I, a, r, b, v), hv⟩ z hz fun w hw => ?_⟩
  rw [mem_closedBall] at hw
  refine ⟨⟨mem_univ _, mem_interior.2 ⟨Ioo (z.2 - δ) (z.2 + δ), Ioo_subset_Icc_self.trans hI,
    isOpen_Ioo, ?_⟩⟩, fun h => ?_⟩
  · have := abs_le.1 ((le_max_right _ _).trans (Prod.dist_eq.symm.trans_le hw))
    constructor <;> linarith [this.1, this.2]
  · linarith [dist_triangle_left z (a, 0) w, mem_closedBall.1 h]

/-- **Compactness of strips with one pole.**  Strips with one pole on exhausting parts of the strip,
with common bounds, have a subsequence that converges off the limit of their poles to a strip with
one pole, together with the residues and the regular values. -/
theorem exists_subseq_isPoleStrip [FiniteDimensional ℝ W] [CompleteSpace F]
    (h : IsConfinedPair Tα Tβ J e θ gα gβ K)
    (htame : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (a : TangentSpace 𝓘(ℝ, Fin d → ℂ) x), a ≠ 0 →
      0 < taming e θ (J s x) a) (hρ : 0 < ρ) {I : ℕ → Set ℝ}
    (hI : ∀ N : ℝ, ∀ᶠ n in atTop, Icc (-N) N ⊆ I n) {a : ℕ → ℝ} {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (ha : Tendsto a atTop (𝓝 c)) {r : ℕ → W} {b : ℕ → F} {v : ℕ → ℝ × ℝ → X}
    (hv : ∀ n, IsPoleStrip Tα Tβ J e ℓ ρ R A (I n) (a n) (r n) (b n) (v n)) :
    ∃ (ψ : ℕ → ℕ) (w : ℝ × ℝ → X) (r' : W) (b' : F), StrictMono ψ ∧
      IsPoleStrip Tα Tβ J e ℓ ρ R A univ c r' b' w ∧
      TendstoLocallyUniformlyOn (fun n p => e (v (ψ n) p)) (fun p => e (w p)) atTop
        ({(c, 0)}ᶜ ∩ Icc (0 : ℝ) 1 ×ˢ univ) ∧
      Tendsto (r ∘ ψ) atTop (𝓝 r') ∧ Tendsto (b ∘ ψ) atTop (𝓝 b') := by
  have hc' : Complex.equivRealProdCLM (c : ℂ) = (c, 0) := by simp
  have haC : Tendsto (fun n => (a n : ℂ)) atTop (𝓝 (c : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ha
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hre {z : ℂ} (hz : z ∈ ball (c : ℂ) (min (ρ / 2) (min c (1 - c)))) :
      z.re ∈ Ioo (0 : ℝ) 1 := by
    have h1 := (Complex.abs_re_le_norm (z - c)).trans_lt ((mem_ball_iff_norm.1 hz).trans_le
      (min_le_right _ _))
    rw [Complex.sub_re, Complex.ofReal_re] at h1
    have h2 := abs_lt.1 (h1.trans_le (min_le_left _ _))
    have h3 := abs_lt.1 (h1.trans_le (min_le_right _ _))
    constructor <;> linarith
  have hnear {z : ℝ × ℝ} (hz : z ≠ (c, 0)) : ∃ δ > 0, ∀ᶠ n in atTop, ∀ w ∈ ball z δ,
      Icc (w.2 - δ) (w.2 + δ) ⊆ I n ∧ 2 * δ < dist w (a n, 0) := by
    have hd : 0 < dist z (c, 0) := dist_pos.2 hz
    refine ⟨dist z (c, 0) / 5, by positivity, ?_⟩
    filter_upwards [hI (|z.2| + dist z (c, 0)), Metric.tendsto_nhds.1 ha _ (by positivity :
      0 < dist z (c, 0) / 5)] with n hn hna w hw
    have h1 : dist (a n, (0 : ℝ)) (c, 0) < dist z (c, 0) / 5 := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hna
    have h2 := (le_max_right _ _).trans_lt (Prod.dist_eq.symm.trans_lt hw)
    have h3 := abs_lt.1 h2
    have h4 := abs_le.1 (le_refl |z.2|)
    refine ⟨fun s hs => hn ⟨?_, ?_⟩, ?_⟩
    · linarith [hs.1]
    · linarith [hs.2]
    · linarith [dist_triangle4 z w (a n, (0 : ℝ)) (c, 0), dist_comm z w, mem_ball.1 hw]
  obtain ⟨ψ, w, r', b', hψ, hw, hval, hder, hpole, hr, hb⟩ := exists_subseq_hasSimplePole
    h.isStripTarget (fun x z hz y hy => tendsto_chartCoeff_of_tendsto (fun _ => h.tamedPath.1)
      h.tamedPath.1 tendsto_const_nhds x hz hy) (fun n => (hv n).isStripSolution) haC
    (fun z hz hzc => by
      obtain ⟨δ, hδ, hev⟩ := hnear (hc' ▸ hzc)
      refine ⟨δ, hδ, hev.mono fun n hn p hp =>
        ⟨⟨mem_univ _, (hn p hp).1 (by constructor <;> linarith)⟩,
        fun h => ?_⟩, fun k => ?_⟩
      · have := (hn p hp).2
        rw [mem_singleton_iff.1 h, dist_self] at this
        linarith
      · obtain ⟨C, hC⟩ := exists_deriv_bound_off_pole (ℓ := ℓ) (ρ := ρ) (R := R) (A := A) h htame
          hδ k
        exact ⟨C, hev.mono fun n hn p hp => hC _ _ _ _ _ (hv n) p hp.1 (hn p hp.2).1 (hn p hp.2).2⟩)
    (ρ := min (ρ / 2) (min c (1 - c))) (lt_min (half_pos hρ) (lt_min hc.1 (sub_pos.2 hc.2)))
    (fun z hz => ⟨Ioo_subset_Icc_self (hre hz), mem_univ _⟩)
    (by
      filter_upwards [Metric.tendsto_nhds.1 haC _ (half_pos hρ)] with n hn
      refine (hv n).differentiableOn.mono fun z hz => ⟨⟨?_, hre hz.1⟩, hz.2⟩
      have := (mem_ball.1 hz.1).trans_le (min_le_left _ _)
      rw [mem_ball]
      linarith [dist_triangle_right z (a n : ℂ) c]) ℓ fun n => (hv n).hasSimplePole
  rw [hc'] at hw hval hder
  have hR : 0 ≤ R := by
    obtain ⟨n, hn⟩ := (hI 0).exists
    exact le_trans (by positivity) ((hv n).norm_le (0, 0) ⟨by simp, hn (by simp)⟩)
  refine ⟨ψ, w, r', b', hψ, ⟨by simpa [compl_eq_univ_sdiff] using hw, fun z hz => ?_, ?_,
    fun z hz => DifferentiableAt.differentiableWithinAt ?_, hpole⟩, hval, hr, hb⟩
  · rcases eq_or_ne z (c, 0) with rfl | hzc
    · simpa using hR
    have h1 : Tendsto (fun n => min 1 (dist z (a (ψ n), 0)) * ‖e (v (ψ n) z)‖) atTop
        (𝓝 (min 1 (dist z (c, 0)) * ‖e (w z)‖)) := by
      refine (tendsto_const_nhds.min (tendsto_const_nhds.dist
        ((ha.comp hψ.tendsto_atTop).prodMk_nhds tendsto_const_nhds))).mul ?_
      exact (hval.tendsto_at ⟨hzc, hz.1, mem_univ _⟩).norm
    refine le_of_tendsto h1 ?_
    filter_upwards [hψ.tendsto_atTop.eventually (hI |z.2|)] with n hn
    exact (hv (ψ n)).norm_le z ⟨hz.1, hn (abs_le.1 le_rfl)⟩
  · refine setLIntegral_le_of_tendsto (B := fun n => Ioo (0 : ℝ) 1 ×ˢ (I (ψ n) ∩ {s | 1 < |s|}))
      (f := fun n z => ENNReal.ofReal (‖fderiv ℝ (e ∘ v (ψ n)) z‖ ^ 2)) (fun n => ?_)
      (fun n => ?_) ?_ (fun z hz => ?_) (fun z hz => ?_) fun n => (hv (ψ n)).energy_le
    · exact ENNReal.measurable_ofReal.comp ((measurable_fderiv ℝ _).norm.pow_const 2)
    · exact measurableSet_Ioo.prod ((hv _).isOpen.measurableSet.inter
        (isOpen_lt continuous_const continuous_abs).measurableSet)
    · exact measurableSet_Ioo.prod (MeasurableSet.univ.inter
        (isOpen_lt continuous_const continuous_abs).measurableSet)
    · filter_upwards [hψ.tendsto_atTop.eventually (hI |z.2|)] with n hn
      exact ⟨hz.1, hn (abs_le.1 le_rfl), hz.2.2⟩
    · have hz1 : z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hz.1, mem_univ _⟩
      have hzS : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨Ioo_subset_Icc_self hz.1, mem_univ _⟩
      have hzc : z ≠ (c, 0) := by
        rintro rfl
        have h1 : (1 : ℝ) < |(0 : ℝ)| := hz.2.2
        simp at h1
        linarith
      have hone (f : ℝ × ℝ → W) : fderiv ℝ f z = continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) W
          (iteratedFDerivWithin ℝ 1 f (Icc (0 : ℝ) 1 ×ˢ univ) z) := by
        ext <;> simp [iteratedFDerivWithin_one_apply (uniqueDiffOn_Icc_prod_univ z hzS),
          fderivWithin_of_mem_nhds (Icc_prod_univ_mem_nhds hz1)]
      refine (ENNReal.continuous_ofReal.tendsto _).comp (Tendsto.pow (Tendsto.norm ?_) 2)
      simp only [hone]
      exact ((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) W).continuous.tendsto _).comp
        ((hder 1).tendsto_at ⟨hzc, hzS⟩)
  · have hopen : IsOpen {p : ℂ × ℂ | (dist p.1 p.2 < ρ ∧ p.1.re ∈ Ioo (0 : ℝ) 1) ∧ p.1 ≠ p.2} :=
      ((isOpen_lt continuous_dist continuous_const).inter (isOpen_Ioo.preimage
        (Complex.continuous_re.comp continuous_fst))).inter
        (isOpen_ne_fun continuous_fst continuous_snd)
    obtain ⟨U, V, hU, hV, hzU, hcV, hUV⟩ := isOpen_prod_iff.1 hopen z c hz
    have hmaps : MapsTo Complex.equivRealProdCLM U ({(c, 0)}ᶜ ∩ Icc (0 : ℝ) 1 ×ˢ univ) :=
      fun y hy => by
        have h1 := hUV (mk_mem_prod hy hcV)
        exact ⟨fun h => h1.2 (Complex.equivRealProdCLM.injective (h.trans hc'.symm)),
          Ioo_subset_Icc_self h1.1.2, mem_univ _⟩
    have hlim : TendstoLocallyUniformlyOn (fun n => planeForm e (v (ψ n))) (planeForm e w)
        atTop U :=
      hval.comp _ hmaps Complex.equivRealProdCLM.continuous.continuousOn
    refine (hlim.differentiableOn ?_ hU).differentiableAt (hU.mem_nhds hzU)
    filter_upwards [(haC.comp hψ.tendsto_atTop).eventually (hV.mem_nhds hcV)] with n hn
    exact (hv (ψ n)).differentiableOn.mono fun y hy => hUV (mk_mem_prod hy hn)

/-- The ends of a strip with one pole are common points. -/
theorem IsPoleStrip.exists_end [FiniteDimensional ℝ W] (h : IsConfinedPair Tα Tβ J e θ gα gβ K)
    (htame : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (a : TangentSpace 𝓘(ℝ, Fin d → ℂ) x), a ≠ 0 →
      0 < taming e θ (J s x) a) {a : ℝ} {r : W} {b : F} {v : ℝ × ℝ → X}
    (hv : IsPoleStrip Tα Tβ J e ℓ ρ R A univ a r b v) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ q ∈ Tα ∩ Tβ, ∀ ε > 0, ∃ T, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ T, dist (e (v z)) (e q) < ε := by
  have habs {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ 2) : 2 ≤ |z.2| := by
    have h1 : 2 ≤ σ * z.2 := hz.2
    rcases hσ with rfl | rfl
    · exact h1.trans ((one_mul z.2).le.trans (le_abs_self _))
    · exact h1.trans ((neg_one_mul z.2).le.trans (neg_le_abs _))
  have hdist {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ 2) : 2 ≤ dist z (a, 0) := by
    have h1 := habs hz
    rw [Prod.dist_eq]
    refine h1.trans (le_trans ?_ (le_max_right _ _))
    simp
  have hK : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ 2, v z ∈ e ⁻¹' closedBall 0 R := fun z hz => by
    have h1 := hv.norm_le z ⟨hz.1, mem_univ _⟩
    rw [min_eq_left (one_le_two.trans (hdist hz)), one_mul] at h1
    exact mem_closedBall_zero_iff.2 h1
  have hsub : halfLine σ 2 ⊆ univ ∩ {s | 1 < |s|} := fun t ht =>
    ⟨mem_univ t, one_lt_two.trans_le (habs (z := (0, t)) ⟨by simp, ht⟩)⟩
  have hfin : dirichletIntegral (e ∘ v) (halfLine σ 2) ≠ ⊤ :=
    (((lintegral_mono_set (prod_mono subset_rfl hsub)).trans hv.energy_le).trans_lt
      ENNReal.ofReal_lt_top).ne
  obtain ⟨q, hq, hlim⟩ := exists_end_of_mem h.isStripTarget
    (h.isClosedEmbedding.isCompact_preimage (isCompact_closedBall 0 R)) hv.isStripSolution hσ
    (R := 2)
    (fun z hz => ⟨⟨mem_univ _, mem_univ _⟩, fun h => by
      have := hdist hz
      rw [mem_singleton_iff.1 h, dist_self] at this
      linarith⟩) hK (fun k => by
      obtain ⟨C, hC⟩ := exists_deriv_bound_off_pole (ℓ := ℓ) (ρ := ρ) (R := R) (A := A) h htame
        (δ := 1 / 2) (by norm_num) k
      exact ⟨C, fun z hz => hC _ _ _ _ _ hv z ⟨hz.1, mem_univ _⟩ (subset_univ _)
        (by linarith [hdist hz])⟩) hfin
  exact ⟨q, hq.symm, hlim⟩

/-- **The slices before a pole.**  If the strips with one pole come from common points in `Q`, for
given parameters, of which the second one is the place of the pole, then for near parameters long
strips with one pole are near such a point at some time before `-τ`.  The residues and the regular
values are restricted to a closed set. -/
theorem exists_slice_near [FiniteDimensional ℝ W] [CompleteSpace F]
    (h : IsConfinedPair Tα Tβ J e θ gα gβ K)
    (htame : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (a : TangentSpace 𝓘(ℝ, Fin d → ℂ) x), a ≠ 0 →
      0 < taming e θ (J s x) a) (hρ : 0 < ρ) {a : ℝ × ℝ} (ha : a.2 ∈ Ioo (0 : ℝ) 1)
    {S : Set ((ℝ × ℝ) × W × F)} (hS : IsClosed S) {Q : Set X}
    (hQ : ∀ r b v, IsPoleStrip Tα Tβ J e ℓ ρ R A univ a.2 r b v → (a, r, b) ∈ S →
      ∀ q ∈ Tα ∩ Tβ, (∀ ε > 0, ∃ T, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-T),
        dist (e (v z)) (e q) < ε) → q ∈ Q)
    (τ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ᶠ a' in 𝓝 a, ∀ I r b v, IsPoleStrip Tα Tβ J e ℓ ρ R A I a'.2 r b v →
      (a', r, b) ∈ S → Icc (-T) T ⊆ I →
        ∃ s ∈ Ioo (-T) (-τ), ∃ q ∈ Q, ∀ t ∈ Icc (0 : ℝ) 1, dist (e (v (t, s))) (e q) < ε := by
  by_contra! H
  have H' (n : ℕ) := ((H n).and_eventually
    (ball_mem_nhds a (Nat.one_div_pos_of_nat (α := ℝ) (n := n)))).exists
  choose a' ha' hnear using H'
  choose I r b v hv hrb hI hfar using ha'
  have ha'' : Tendsto a' atTop (𝓝 a) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun n => (mem_ball.1 (hnear n)).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hexh (N : ℝ) : ∀ᶠ n : ℕ in atTop, Icc (-N) N ⊆ I n :=
    (eventually_ge_atTop ⌈N⌉₊).mono fun n hn =>
      (Icc_subset_Icc (neg_le_neg (Nat.ceil_le.1 hn)) (Nat.ceil_le.1 hn)).trans (hI n)
  obtain ⟨ψ, w, r', b', hψ, hw, hval, hr, hb⟩ := exists_subseq_isPoleStrip h htame hρ
    (a := fun n => (a' n).2) hexh ha ((continuous_snd.tendsto a).comp ha'') hv
  obtain ⟨q, hq, hlim⟩ := hw.exists_end h htame (σ := -1) (Or.inr rfl)
  have hqQ : q ∈ Q := hQ r' b' w hw
    (hS.mem_of_tendsto ((ha''.comp hψ.tendsto_atTop).prodMk_nhds (hr.prodMk_nhds hb))
      (Eventually.of_forall fun n => hrb (ψ n))) q hq
    fun ε hε => (hlim ε hε).imp fun T hT z hz => hT z ⟨hz.1, show T ≤ -1 * z.2 by
      linarith [show z.2 ≤ -T from hz.2]⟩
  obtain ⟨T, hT⟩ := hlim (ε / 2) (half_pos hε)
  set s : ℝ := -(|T| + |τ| + 1) with hs
  have hs0 : s < 0 := by linarith [abs_nonneg T, abs_nonneg τ]
  have hsτ : s < -τ := by linarith [abs_nonneg T, le_abs_self τ]
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ {s}) := isCompact_Icc.prod isCompact_singleton
  have hunif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hcomp).1
    (hval.mono fun z hz =>
      ⟨fun h => hs0.ne (by rw [← hz.2, mem_singleton_iff.1 h]), hz.1, mem_univ _⟩)
  obtain ⟨n, hn1, hn2⟩ := ((Metric.tendstoUniformlyOn_iff.1 hunif _ (half_pos hε)).and
    (hψ.tendsto_atTop.eventually (eventually_gt_atTop ⌈-s⌉₊))).exists
  obtain ⟨t, ht, hfar'⟩ := hfar (ψ n) s ⟨by linarith [Nat.lt_of_ceil_lt hn2], hsτ⟩ q hqQ
  have h1 := hn1 (t, s) ⟨ht, rfl⟩
  have h2 := hT (t, s) ⟨ht, show T ≤ -1 * s by linarith [le_abs_self T, abs_nonneg τ]⟩
  linarith [dist_triangle_left (e (v (ψ n) (t, s))) (e q) (e (w (t, s)))]

end SymplecticKhovanov
