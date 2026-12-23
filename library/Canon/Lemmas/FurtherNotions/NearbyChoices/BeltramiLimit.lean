/-
The Beltrami coefficients of converging complex structures.
-/
import Canon.Lemmas.FurtherNotions.NearbyChoices.StructureField

/-!
# Beltrami coefficients of converging complex structures

When the complex structures of marked surfaces of `S` converge to that of `S`, their Beltrami
coefficients tend to zero in every chart, with all derivatives.

## Main result

* `FurtherNotions.exists_coefficients`: the coefficients, cut off in a chart.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
  FloerAnalysis.Beltrami FloerAnalysis.PathSpace FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherNotions

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {X : ℕ → MarkedSurface S} {j : ℕ → EndomorphismField 𝓘(ℝ, ℂ) S}

/-- If complex structures tend to that of the surface, their Beltrami coefficients in a chart tend
to zero with all derivatives, after a cut-off. -/
theorem exists_coefficients (hj : ∀ n, IsStructure (X n) (j n))
    (hlim : Tendsto j atTop (𝓝 fun _ => Complex.I • ContinuousLinearMap.id ℝ ℂ)) (p₀ : S) {r : ℝ}
    (hr : 0 < r) (hrt : closedBall (chartAt ℂ p₀ p₀) (2 * r) ⊆ (chartAt ℂ p₀).target) :
    ∃ u : ℕ → ℂ → ℂ, (∀ n, ContDiff ℝ ∞ (u n)) ∧
      (∀ n, ∀ z ∈ closedBall (chartAt ℂ p₀ p₀) r, ‖u n z‖ < 1 ∧
        dbarMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((X n).map ∘ (chartAt ℂ p₀).symm) z) =
          u n z * dzMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((X n).map ∘ (chartAt ℂ p₀).symm) z)) ∧
      ∀ k : ℕ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, ‖iteratedFDeriv ℝ k (u n) z‖ ≤ ε := by
  set c := chartAt ℂ p₀ p₀ with hc
  set T := (chartAt ℂ p₀).target with hT
  have hTo : IsOpen T := (chartAt ℂ p₀).open_target
  have hText : (extChartAt 𝓘(ℝ, ℂ) p₀).target = T := by simp [hT]
  let ρ : ContDiffBump c := ⟨r, 2 * r, hr, by linarith⟩
  let A : ℕ → ℂ → ℂ →L[ℝ] ℂ := fun n z => coefficients (fun _ => j n) p₀ (0, z)
  let A₀ : ℂ → ℂ →L[ℝ] ℂ := fun z =>
    coefficients (X := S) (fun _ _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) p₀ (0, z)
  let G : ℂ × (ℂ →L[ℝ] ℂ) → ℂ := fun q =>
    (ρ q.1 : ℂ) * ((Complex.I - q.2 1) * (conj (q.2 1) - Complex.I)⁻¹)
  let t : Set (ℂ × (ℂ →L[ℝ] ℂ)) := {q | conj (q.2 1) - Complex.I ≠ 0}
  have hev : ContDiff ℝ ∞ fun q : ℂ × (ℂ →L[ℝ] ℂ) => q.2 1 := contDiff_snd.clm_apply contDiff_const
  have hev' : ContDiff ℝ ∞ fun q : ℂ × (ℂ →L[ℝ] ℂ) => conj (q.2 1) - Complex.I :=
    (Complex.conjCLE.contDiff.comp hev).sub contDiff_const
  have ht : IsOpen t := isOpen_ne_fun hev'.continuous continuous_const
  have hG : ContDiffOn ℝ ∞ G t :=
    (Complex.ofRealCLM.contDiff.comp (ρ.contDiff.comp contDiff_fst)).contDiffOn.mul
      ((contDiff_const.sub hev).contDiffOn.mul (hev'.contDiffOn.inv fun q hq => hq))
  have hsl : ContDiffOn ℝ ∞ (fun z : ℂ => ((0 : ℝ), z)) T :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have hslm : MapsTo (fun z : ℂ => ((0 : ℝ), z)) T (chartDomain ℂ p₀) := fun z hz =>
    ⟨⟨le_rfl, zero_le_one⟩, hText ▸ hz⟩
  have hA : ∀ n, ContDiffOn ℝ ∞ (A n) T := fun n =>
    ((hj n).contDiffOn_coefficients p₀).comp hsl hslm
  have hA₀ : ContDiffOn ℝ ∞ A₀ T := (isStructure_refl.contDiffOn_coefficients p₀).comp hsl hslm
  have hbel : ∀ n, ∀ z ∈ T, conj (A n z 1) - Complex.I ≠ 0 ∧
      dbarMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((X n).map ∘ (chartAt ℂ p₀).symm) z) =
        (Complex.I - A n z 1) / (conj (A n z 1) - Complex.I) *
          dzMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((X n).map ∘ (chartAt ℂ p₀).symm) z) ∧
      ‖(Complex.I - A n z 1) / (conj (A n z 1) - Complex.I)‖ < 1 := fun n z hz => by
    have hdet := (IsSurfaceFamily.det_mfderiv_comp_symm_pos (h := fun _ : Unit => (X n).map)
      (b := ()) (fun p => (X n).isOrientationPreservingOn p (mem_univ p)) p₀ hz).2
    obtain ⟨h1, h2⟩ := dbarMap_eq_of_map_eq hdet ((hj n).mfderiv_coefficients p₀ hz 0 1)
    refine ⟨h1, h2, ?_⟩
    have hlt := norm_dbarMap_lt hdet
    have hne := norm_pos_iff.1 ((norm_nonneg _).trans_lt hlt)
    rw [h2, norm_mul] at hlt
    exact (mul_lt_iff_lt_one_left (norm_pos_iff.2 hne)).1 hlt
  have hA₀1 : ∀ z ∈ T, A₀ z 1 = Complex.I := fun z hz =>
    (coefficients_I p₀ hz 0 1).trans (mul_one _)
  have hA₀m : ∀ z ∈ T, conj (A₀ z 1) - Complex.I ≠ 0 := fun z hz h => by
    rw [hA₀1 z hz, Complex.conj_I] at h
    have := congrArg Complex.im h
    norm_num at this
  let u : ℕ → ℂ → ℂ := fun n z => G (z, A n z)
  have hoff : ∀ n, ∀ z ∉ closedBall c (2 * r), u n =ᶠ[𝓝 z] 0 := fun n z hz => by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
    have h0 : ρ w = 0 := ρ.zero_of_le_dist (not_le.1 fun h => hw (mem_closedBall.2 h)).le
    show (ρ w : ℂ) * _ = 0
    rw [h0, Complex.ofReal_zero, zero_mul]
  have hus : ∀ n, ContDiffOn ℝ ∞ (u n) T := fun n =>
    hG.comp (contDiffOn_id.prodMk (hA n)) fun z hz => (hbel n z hz).1
  refine ⟨u, fun n => contDiff_iff_contDiffAt.2 fun z => ?_, fun n z hz => ?_, fun k ε hε => ?_⟩
  · by_cases hz : z ∈ closedBall c (2 * r)
    · exact (hus n).contDiffAt (hTo.mem_nhds (hrt hz))
    · exact contDiffAt_const.congr_of_eventuallyEq (hoff n z hz)
  · have hz2 : z ∈ T := hrt (closedBall_subset_closedBall (by linarith) hz)
    have h1 : ρ z = 1 := ρ.one_of_mem_closedBall hz
    have h2 : u n z = (Complex.I - A n z 1) / (conj (A n z 1) - Complex.I) := by
      show (ρ z : ℂ) * _ = _
      rw [h1, Complex.ofReal_one, one_mul, div_eq_mul_inv]
    rw [h2]
    exact ⟨(hbel n z hz2).2.2, (hbel n z hz2).2.1⟩
  · have hu0 : ∀ x ∈ T, Tendsto (fun p : ℕ × ℂ => iteratedFDerivWithin ℝ k (u p.1) T p.2)
        (atTop ×ˢ 𝓝[T] x) (𝓝 0) := fun x hx => by
      have hzero : iteratedFDerivWithin ℝ k (G ∘ fun z => (z, A₀ z)) T x = 0 := by
        rw [iteratedFDerivWithin_congr (f := fun _ => 0) (fun z hz => ?_) hx]
        · simp
        · show (ρ z : ℂ) * ((Complex.I - A₀ z 1) * _) = 0
          rw [hA₀1 z hz, sub_self, zero_mul, mul_zero]
      rw [← hzero]
      refine tendsto_iteratedFDerivWithin_comp (f := fun n z => (z, A n z)) (g := fun _ => G)
        hTo.uniqueDiffOn ht.uniqueDiffOn (fun n => contDiffOn_id.prodMk (hA n))
        (contDiffOn_id.prodMk hA₀) (fun _ => hG) hG (fun n z hz => (hbel n z hz).1)
        (fun z hz => hA₀m z hz) hx (fun m => ?_)
        (tendsto_iteratedFDerivWithin_self ht.uniqueDiffOn hG (hA₀m x hx)) k
      refine tendsto_iteratedFDerivWithin_prodMk hTo.uniqueDiffOn (fun _ => contDiffOn_id)
        contDiffOn_id hA hA₀ hx (tendsto_iteratedFDerivWithin_self hTo.uniqueDiffOn contDiffOn_id
          hx m) ?_
      have h := tendsto_iteratedFDerivWithin_coefficients hlim
        (fun n => (hj n).contDiffOn_coefficients) isStructure_refl.contDiffOn_coefficients p₀
        (hText.symm ▸ hx) m
      rw [hText] at h
      exact h
    have hunif : TendstoUniformlyOn (fun n => iteratedFDerivWithin ℝ k (u n) T)
        (fun _ => 0) atTop (closedBall c (2 * r)) :=
      tendstoUniformlyOn_of_tendsto_prod_nhdsWithin (isCompact_closedBall c (2 * r)) hrt
        continuousOn_const fun x hx => hu0 x (hrt hx)
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif ε hε] with n hn z
    by_cases hz : z ∈ closedBall c (2 * r)
    · rw [← iteratedFDerivWithin_of_isOpen k hTo (hrt hz)]
      simpa using (hn z hz).le
    · rw [(Filter.EventuallyEq.iteratedFDeriv ℝ (hoff n z hz) k).eq_of_nhds]
      simpa using hε.le

end FurtherNotions
