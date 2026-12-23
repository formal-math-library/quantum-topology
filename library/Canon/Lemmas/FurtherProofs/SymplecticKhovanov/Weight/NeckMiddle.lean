/-
The middle of long necks without a pole.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.DiscsInSubmanifold
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Blocks
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.LowPoles
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckBounds
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.OuterEnergy
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PlainNeck

/-!
# The middle of a long neck

The structures of a neck are regular, so no disc that is not constant starts at a common point of
lowest degree.  A solution without pole on a long neck is near this point in the middle, if the
values of the Hamiltonian on its first segment are less than those at the other common points.

## Main results

* `SymplecticKhovanov.IsRegularPush.eq_of_isDiscBetween`: no disc starts at the lowest point.
* `SymplecticKhovanov.exists_forall_dist_lt`: **the middle of long necks**.
-/

open Set Function HeegaardFloer EmbeddedKahler FloerAnalysis SeidelSmith MeasureTheory
open Metric (closedBall)
open Manifold.IsChartExtension (restrictPath)
open Topology (IsClosedEmbedding)
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

namespace SymplecticKhovanov

/-- The complex structure is smooth if it is a member of a smooth path. -/
theorem isAlmostComplexPath_complexStructurePath_of_eq {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hK : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) K) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : K t = complexStructurePath (d := d) X t) :
    IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X) := by
  obtain ⟨h1, h2⟩ := isAlmostComplexPath_iff_contDiffOn_coefficients.1 hK
  refine isAlmostComplexPath_iff_contDiffOn_coefficients.2 ⟨fun s _ x v => ?_, fun x₀ =>
    ((h2 x₀).comp (contDiff_const.prodMk contDiff_snd).contDiffOn fun q hq => ⟨ht, hq.2⟩).congr
      fun q _ => ?_⟩
  · exact h ▸ h1 t ht x v
  · simp only [HeegaardFloer.PathCoefficients.coefficients, comp_apply, h]
    rfl

variable {n N : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [TopologicalSpace X] [ChartedSpace (Fin (2 * n) → ℂ) X] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X] {ι : M → Slice n} {j : M → X} {s : ℝ} {hs : 0 < s}
  {hι : IsKahlerEmbedding (d := 2 * n) ι} {V : Set (M × (Fin N → ℂ))}
  {F : ℝ → M × (Fin N → ℂ) → M × (Fin N → ℂ)} {deg : M × (Fin N → ℂ) → ℤ} {q₀ : M × (Fin N → ℂ)}

/-- **No disc starts at a common point of lowest degree**, except the constant one. -/
theorem IsRegularPush.eq_of_isDiscBetween [T2Space X] {c σ : ℝ}
    {K : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N) → ℂ) (X × (Fin N → ℂ))}
    (h : IsRegularPush hs hι j c V F σ deg K)
    (hj : Manifold.IsChartExtension (Fin (2 * n) → ℂ) j)
    (hmin : ∀ q ∈ F (-σ) '' V ∩ V, deg q₀ ≤ deg q) {q : M × (Fin N → ℂ)}
    {u : C(closedBall (0 : ℂ) 1, M × (Fin N → ℂ))}
    (hu : IsDiscBetween (d := 2 * n + N) (F (-σ) '' V) V (restrictPath (Prod.map j id) K) q₀ q u)
    (z : closedBall (0 : ℂ) 1) : u z = q₀ := by
  have hj' := isChartExtension_prodMap (n := N) (B := Fin N → ℂ) hj
  obtain ⟨C, hC⟩ := h.exists_isNeckPath
  obtain ⟨gα, gβ, hν, hdeg⟩ := h.exists_hasDegrees
  have hI := isAlmostComplexPath_complexStructurePath_of_eq hC.isTamedPath.1 (t := 0) (by simp)
    (hC.eq_of_notMem_times 0 (by simp) fun h => absurd h.1 (by norm_num))
  obtain ⟨i, hi⟩ : ∃ i : C(M × (Fin N → ℂ), X × (Fin N → ℂ)), ⇑i = Prod.map j id :=
    ⟨⟨_, hj'.isOpenEmbedding.continuous⟩, rfl⟩
  rw [← hi] at hj' hC hu
  have hinj := hj'.isOpenEmbedding.injective
  have hw : IsDiscBetween (i '' (F (-σ) '' V)) (i '' V) K (i q₀) (i q) (i.comp u) := by
    refine isDiscBetween_of_isWhitneyDisk ((isWhitneyDisk_comp_iff hinj).2 ?_)
      ((isHolomorphicDisk_comp_iff hj'.isSmoothEmbedding hj'.intertwinesPaths_restrictPath).2
        hu.isHolomorphicDisk)
    rw [preimage_image_eq _ hinj, preimage_image_eq _ hinj]
    exact hu.isWhitneyDisk
  by_contra hz
  have hne : ∃ z z', i.comp u z ≠ i.comp u z' := ⟨z, ⟨-Complex.I, by simp⟩, fun h =>
    hz ((hinj h).trans (hu.isWhitneyDisk.1 _ rfl))⟩
  have hP : StripIndex.HasPoles (range i)ᶜ (extend i (pullbackVolume
      (isKahlerEmbedding_planesEmbedding (N := N) hs hι) (planeVolume N (fibreVolume n))) 0)
      (stripForm (i.comp u)) ∅ := by
    refine ⟨by simp, fun z _ hz => absurd ?_ hz, by simp⟩
    rw [stripForm, diskExtension]
    split_ifs <;> exact mem_range_self _
  obtain ⟨m, hm, hm'⟩ := exists_isRegularOfIndex_image hj' h.isStraightPair hC.isTamedPath hI hν
    hdeg hu.left_mem hu.right_mem hP (by norm_num) (by norm_num) hw (hC.isRegularDisc _ _ _ hw hne)
  have hT := hj'.isStraightPair_image h.isStraightPair
  have h1 := hT.pos_of_isRegularOfIndex hC.isTamedPath (by norm_num) (by norm_num)
    (hT.hasFredholmDiscs hC.isTamedPath (by norm_num) (by norm_num) hI fun z hz =>
      hT.exists_isEndBasis hC.isTamedPath hz) hw hm' hne
  have h2 := hmin q ⟨hu.right_mem.1, hu.right_mem.2⟩
  rw [Multiset.empty_eq_zero, Multiset.card_zero] at hm
  omega

variable {H : M × (Fin N → ℂ) → ℝ}
  {Y : ∀ p : M × (Fin N → ℂ), TangentSpace 𝓘(ℝ, Fin (2 * n + N) → ℂ) p} {χ : ℝ → ℝ}

/-- **In the middle of a long neck** the solutions without pole are near the lowest point. -/
theorem exists_forall_dist_lt [T2Space X] (hj : Manifold.IsChartExtension (Fin (2 * n) → ℂ) j)
    (hι : IsKahlerEmbedding (d := 2 * n) ι) (hs : 0 < s)
    (hV : IsExactSubset (d := 2 * n + N) (planesEmbedding s N ι) V)
    (hVf : GLUB.IsFlattened (d := 2 * n + N) V) (hVc : IsClosed V)
    (hH : ContMDiff 𝓘(ℝ, Fin (2 * n + N) → ℂ) 𝓘(ℝ, ℝ) ∞ H)
    (hF : IsSymplecticFlow (d := 2 * n + N) (planesEmbedding s N ι) F)
    (hFY : ∀ t p, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (2 * n + N) → ℂ) (fun t => F t p) t
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (Y (F t p))))
    (hYH : ∀ p (a : TangentSpace 𝓘(ℝ, Fin (2 * n + N) → ℂ) p), symplecticForm
      (derivAt (planesEmbedding s N ι) p (Y p)) (derivAt (planesEmbedding s N ι) p a) =
        derivAt H p a)
    (hχ : ContDiff ℝ ∞ χ) (hχ' : MonotoneOn χ (Icc 0 1)) (hχ0 : χ 0 = 0) (hχ1 : χ 1 = 1)
    (R c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ κ₀ > 0, ∀ σ ∈ Ioc 0 κ₀, ∀ S, 0 ≤ S → S * σ ≤ κ₀ → ∀ {c' K},
      IsRegularPush hs hι j c' V F σ deg K → (∀ q ∈ F (-σ) '' V ∩ V, Y q = 0 ∧ deg q₀ ≤ deg q) →
      ∀ {ε : ℝ}, 0 < ε → ∃ T₀ > 0, ∀ v m T p,
        IsNeckSolution V (restrictPath (Prod.map j id) K) (planesEmbedding s N ι) Y F χ c σ R S T p
          v → S + 2 * T₀ ≤ T → p.2 ≤ -1 →
        (∀ t ∈ Icc (0 : ℝ) 1, H (v (t, 0)) ≤ m ∧ ‖fderivWithin ℝ (fun z =>
          planesEmbedding s N ι (v z)) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) (1, 0)‖ ^ 2 ≤ κ₀) →
        (∀ q ∈ F (-σ) '' V ∩ V, q ≠ q₀ → m + δ < H q) →
        ∀ z ∈ timeRect (S + T₀) (T - T₀),
          dist (planesEmbedding s N ι (v z)) (planesEmbedding s N ι q₀) < ε := by
  set e := planesEmbedding s N ι
  have he : IsKahlerEmbedding (d := 2 * n + N) e := isKahlerEmbedding_planesEmbedding hs hι
  have hemb : IsClosedEmbedding e := ⟨he.1.isEmbedding, he.2.1⟩
  have : FiniteDimensional ℝ (PlaneSpace (Slice n) N) := FiniteDimensional.complexToReal _
  obtain ⟨c₁, hc₁, hcc, ⟨k, hk⟩, hχc, hHc⟩ := exists_neck_constant he hV hVf hVc hH hYH hχ c R
  obtain ⟨κ₀, hκ₀, hplain⟩ := exists_forall_plain_neck he.1.contMDiff hH hYH hF.contMDiff hF.zero
    hF.add (fun a x => (DFunLike.congr_fun (hFY a x).mfderiv 1).trans (one_smul ℝ _)) hχ hχ0 hχ1 hk
    hc₁ hδ
  refine ⟨κ₀ / 3, by positivity, fun σ hσ S hS hSσ c' K hK hQ ε hε => ?_⟩
  obtain ⟨ϑ, gα, gβ, B, hconf, htame⟩ := hK.exists_isConfinedPair
  -- the solutions carried back stay in a compact set
  obtain ⟨R', hR'⟩ : ∃ R', ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖e x‖ ≤ R →
      ‖e (F (-(σ * χ t)) x)‖ ≤ R' := by
    have h1 : Continuous fun p : ℝ × (M × (Fin N → ℂ)) => e (F (-(σ * χ p.1)) p.2) :=
      hemb.continuous.comp (hF.contMDiff.continuous.comp
        ((continuous_const.mul (hχ.continuous.comp continuous_fst)).neg.prodMk continuous_snd))
    obtain ⟨R', hR'⟩ := (isCompact_Icc.prod (hemb.isCompact_preimage
      (ProperSpace.isCompact_closedBall (0 : PlaneSpace (Slice n) N) R))
        : IsCompact (Icc (0 : ℝ) 1 ×ˢ _)).exists_bound_of_continuousOn h1.continuousOn
    exact ⟨R', fun t ht x hx => hR' (t, x) ⟨ht, mem_closedBall_zero_iff.2 hx⟩⟩
  obtain ⟨A, hA⟩ := hconf.exists_pole_energy_le htame R'
  obtain ⟨T₀, hT₀, hmain⟩ := hplain σ ⟨hσ.1, hσ.2.trans (by linarith)⟩ (S + 2) (by linarith)
    (by linarith [hσ.2]) hconf htame (fun q hq => (hQ q hq).1)
    (fun q u hu => hK.eq_of_isDiscBetween hj (fun q hq => (hQ q hq).2) hu) R' A hε
  refine ⟨T₀ + 2, by linarith, fun v m T p hv hT hp h0 hlow z hz => ?_⟩
  have hdist (y : ℝ × ℝ) (hy : 0 ≤ y.2) : 1 ≤ dist y p :=
    le_trans (by linarith) ((le_abs_self _).trans (le_max_right _ _ : |y.2 - p.2| ≤ dist y p))
  obtain ⟨J, κ, U, hvU, hU, hvB, hbd, hκ⟩ := hv.exists_bounds (T₁ := T - 2) hσ.1 (by linarith)
    (fun y hy => hdist y hy.2.1) hcc hχc hHc
  have hU0 : ∀ t ∈ Icc (0 : ℝ) 1, (t, 0) ∈ U := fun t ht => hU ⟨ht, le_rfl, by linarith⟩
  have h1 := hvU.integral_rectDeriv_le hU0 he.1.contMDiff (T := T - 2) (by linarith)
    fun t ht => (h0 t ht).2
  have h2 := hvU.integral_mul_le hU0 hH.continuous hχ hχ' hχ0 hχ1 fun t ht => (h0 t ht).1
  have hsol : IsStripSolution V (F (-σ) '' V) (fun z => restrictPath (Prod.map j id) K z.1)
      (univ ×ˢ Ioo S T) fun z => F (-(σ * χ z.1)) (v z) :=
    hv.isStripSolution.mono (isOpen_univ.prod isOpen_Ioo) fun y hy => ⟨hy, fun h => by
      have := hy.2.1
      rw [mem_singleton_iff.1 h] at this
      linarith⟩
  have hvR (y : ℝ × ℝ) (hy : y ∈ timeRect 0 T) : ‖e (F (-(σ * χ y.1)) (v y))‖ ≤ R' :=
    hR' y.1 hy.1 _ (by simpa [min_eq_left (hdist y hy.2.1)] using hv.norm_le y hy)
  refine hmain hvU (by linarith) hU hvB hbd
    (fun y hy => hκ y ⟨hy.1, Ici_subset_Ici.2 (by linarith) hy.2⟩)
    (hsol.mono (isOpen_univ.prod isOpen_Ioo)
      (prod_mono_right (Ioo_subset_Ioo (by linarith) (by linarith))))
    (fun y hy => hvR y ⟨hy.1, by linarith [hy.2.1], by linarith [hy.2.2]⟩) ?_
    (h1.trans (by linarith)) (fun q hq hne => by linarith [hlow q hq hne]) z
    ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  refine (lintegral_mono_set (prod_mono_right ?_)).trans (hA (Ioo S T) 0 _
    (hsol.mono ((isOpen_univ.prod isOpen_Ioo).sdiff isClosed_singleton) sdiff_subset)
    (fun y hy => (mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)).trans
      (hvR y ⟨hy.1, by linarith [hy.2.1], hy.2.2.le⟩)) (S + 2) (T - 2)
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  exact fun t ht => ⟨ht, lt_of_lt_of_le (by linarith [ht.1]) (le_abs_self t)⟩

end SymplecticKhovanov
