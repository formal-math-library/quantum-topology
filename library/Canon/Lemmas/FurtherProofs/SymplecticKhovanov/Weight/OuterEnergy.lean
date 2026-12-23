/-
The energy of strips off two points of the edges and off a pole.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.CutoffEnergy
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.OuterStrips

/-!
# Energy off two points and off a pole

The energy of solutions off squares about two points of the edges is bounded, with one bound for all
radii and all solutions with values in one compact set.  The energy of solutions with one pole on
the middle line is bounded off the neighbourhood of this line, with one bound for all intervals of
time.  Nothing is assumed about their ends.

## Main results

* `SeidelSmith.IsConfinedPair.exists_outer_energy_le`: the bound off two points.
* `SeidelSmith.IsConfinedPair.exists_isStripIn_outer`: such solutions, changed near the two points,
  have bounded energy.
* `SeidelSmith.IsConfinedPair.exists_pole_energy_le`: the bound off a pole.
-/

open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {Tα Tβ K : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {e : X → W} {θ : W → W →L[ℝ] ℝ}
  {gα gβ : W → ℝ}

namespace IsConfinedPair

variable (h : IsConfinedPair Tα Tβ J e θ gα gβ K)

include h

/-- **The energy off two points of the edges** is bounded, uniformly in the radii, the solutions and
the structures near the limit. -/
theorem exists_outer_energy_le {J' : ℕ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ' : ∀ n, IsTamedPath Tα Tβ (J' n)) (hlim : Tendsto J' atTop (𝓝 J)) :
    ∃ A : ℝ, ∀ᶠ n in atTop, ∀ r > 0, ∀ v,
      IsStripSolution Tβ Tα (fun z => J' n z.1) (outerPart r) v →
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ outerPart r, v z ∈ K) →
      ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ ∩ outerPart (2 * r), ENNReal.ofReal (‖fderiv ℝ (e ∘ v) z‖ ^ 2) ≤
        ENNReal.ofReal A := by
  obtain ⟨C, hC, hCJ⟩ := h.isExactPair.exists_eventually_taming_le hJ' hlim
  obtain ⟨A, hA, hmain⟩ := exists_cutoff_energy_le h.contMDiff (h.contDiff_form.of_le (by simp))
    (h.contDiff_snd.of_le (by simp)) (h.contDiff_fst.of_le (by simp)) h.isPrimitiveOn_snd
    h.isPrimitiveOn_fst h.isCompact hC
  obtain ⟨M, hM, hheight⟩ := exists_isCutoff_height
  obtain ⟨N, hN, hpoint⟩ := exists_isCutoff_point
  set B : ℝ≥0∞ := ENNReal.ofReal A * (2 * M + 2 * (2 * N + 2 * N)) with hB
  have hBt : B ≠ ⊤ := by finiteness
  refine ⟨B.toReal, hCJ.mono fun n hn r hr v hv hvK => ?_⟩
  rw [ENNReal.ofReal_toReal hBt]
  obtain ⟨χ₀, hχ₀, hχ₀0, hχ₀1⟩ := hpoint (0, 0) r hr
  obtain ⟨χ₁, hχ₁, hχ₁0, hχ₁1⟩ := hpoint (1, 0) r hr
  set S : ℕ → Set (ℝ × ℝ) := fun m =>
    (Ioo (0 : ℝ) 1 ×ˢ univ ∩ outerPart (2 * r)) ∩ {z | |z.2| ≤ m + 1} with hS
  have hSu : (Ioo (0 : ℝ) 1 ×ˢ univ ∩ outerPart (2 * r)) = ⋃ m, S m := by
    refine subset_antisymm (fun z hz => ?_) (iUnion_subset fun m => inter_subset_left)
    obtain ⟨m, hm⟩ := exists_nat_ge |z.2|
    exact mem_iUnion.2 ⟨m, hz, show |z.2| ≤ (m : ℝ) + 1 by linarith⟩
  have hmono : Monotone S := fun i j hij => inter_subset_inter_right _ fun z hz => by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact (show |z.2| ≤ (i : ℝ) + 1 from hz).trans (by linarith)
  rw [hSu, setLIntegral_iUnion_of_directed _ hmono.directed_le]
  refine iSup_le fun m => ?_
  obtain ⟨η, hη, hη1, hη0⟩ := hheight (m + 1) (by linarith [m.cast_nonneg (α := ℝ)])
  have hcut := hη.mul (hχ₀.mul hχ₁)
  have hms : MeasurableSet (S m) := ((measurableSet_Ioo.prod .univ).inter
    (isOpen_outerPart _).measurableSet).inter
      (measurableSet_le continuous_snd.abs.measurable measurable_const)
  have hsupp : tsupport (η * (χ₀ * χ₁)) ⊆ outerPart r := by
    have h1 : tsupport (η * (χ₀ * χ₁)) ⊆
        (ball ((0 : ℝ), (0 : ℝ)) (3 / 2 * r) ∪ ball ((1 : ℝ), (0 : ℝ)) (3 / 2 * r))ᶜ := by
      refine closure_minimal (fun z hz hzb => hz ?_) (isOpen_ball.union isOpen_ball).isClosed_compl
      rcases hzb with hzb | hzb
      · simp [hχ₀0 z (ball_subset_closedBall hzb)]
      · simp [hχ₁0 z (ball_subset_closedBall hzb)]
    refine h1.trans (compl_subset_compl.2 (union_subset_union ?_ ?_)) <;>
      exact closedBall_subset_ball (by linarith)
  calc ∫⁻ z in S m, ENNReal.ofReal (‖fderiv ℝ (e ∘ v) z‖ ^ 2)
      = ∫⁻ z in S m, ENNReal.ofReal ((η * (χ₀ * χ₁)) z ^ 2 * ‖fderiv ℝ (e ∘ v) z‖ ^ 2) :=
        setLIntegral_congr_fun hms fun z hz => by
          have h0 : z ∉ ball ((0 : ℝ), (0 : ℝ)) (2 * r) := fun h0 =>
            hz.1.2 (Or.inl (ball_subset_closedBall h0))
          have h1 : z ∉ ball ((1 : ℝ), (0 : ℝ)) (2 * r) := fun h0 =>
            hz.1.2 (Or.inr (ball_subset_closedBall h0))
          simp [hη1 z hz.2, hχ₀1 z h0, hχ₁1 z h1]
    _ ≤ ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ,
          ENNReal.ofReal ((η * (χ₀ * χ₁)) z ^ 2 * ‖fderiv ℝ (e ∘ v) z‖ ^ 2) :=
        lintegral_mono_set fun z hz => hz.1.1
    _ ≤ _ := hmain hv (fun z hz a => (hJ' n).1.1 z.1 hz.1 _ a) hvK
        (fun z hz a => hn z.1 hz.1.1 _ (hvK z hz) a) hcut (L := 2 * (m + 1))
        (fun z hz => by simp [hη0 z hz]) (inter_subset_left.trans hsupp)

/-- Solutions off two points of the edges, changed near the points, have bounded energy. -/
theorem exists_isStripIn_outer {J' : ℕ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ' : ∀ n, IsTamedPath Tα Tβ (J' n)) (hlim : Tendsto J' atTop (𝓝 J)) :
    ∃ A : ℝ, ∀ᶠ n in atTop, ∀ r > 0, ∀ v,
      IsStripSolution Tβ Tα (fun z => J' n z.1) (outerPart r) v →
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ outerPart r, v z ∈ K) →
      ∃ v', EqOn v' v (outerPart (2 * r)) ∧
        IsStripIn Tα Tβ K (J' n) e A (outerPart (2 * r)) v' := by
  obtain ⟨A, hA⟩ := h.exists_outer_energy_le hJ' hlim
  refine ⟨A, hA.mono fun n hn r hr v hv hvK => ?_⟩
  have hsub : outerPart (2 * r) ⊆ outerPart r := compl_subset_compl.2 (union_subset_union
    (closedBall_subset_closedBall (by linarith)) (closedBall_subset_closedBall (by linarith)))
  have hfar : ((0 : ℝ), |r| + 1) ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ outerPart r := by
    refine ⟨by simp, ?_⟩
    have h1 : r < |(|r| + 1)| := (le_abs_self r).trans_lt ((lt_add_one _).trans_le (le_abs_self _))
    rintro (h0 | h0) <;>
      exact absurd ((le_max_right _ _).trans (mem_closedBall.1 h0))
        (by simpa [Real.dist_eq] using h1)
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  refine exists_isStripIn (isOpen_outerPart _) (measure_mono_null ?_ (measure_union_null
    (Measure.addHaar_sphere volume ((0 : ℝ), (0 : ℝ)) (2 * r))
      (Measure.addHaar_sphere volume ((1 : ℝ), (0 : ℝ)) (2 * r)))) hsub hv hvK hfar
    (hn r hr v hv hvK)
  rw [outerPart, frontier_compl]
  exact (frontier_union_subset _ _).trans (union_subset_union
    (inter_subset_left.trans frontier_closedBall_subset_sphere)
    (inter_subset_right.trans frontier_closedBall_subset_sphere))

/-- **The energy off a pole** on the middle line is bounded, uniformly in the solutions and the
intervals of time. -/
theorem exists_pole_energy_le [FiniteDimensional ℝ W]
    (htame : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (a : TangentSpace 𝓘(ℝ, Fin d → ℂ) x), a ≠ 0 →
      0 < taming e θ (J s x) a) (R : ℝ) :
    ∃ A : ℝ, ∀ (I : Set ℝ) (a : ℝ) (v : ℝ × ℝ → X),
      IsStripSolution Tβ Tα (fun z => J z.1) (univ ×ˢ I \ {(a, 0)}) v →
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ I, min 1 (dist z (a, 0)) * ‖e (v z)‖ ≤ R) →
      ∀ p q, Icc (p - 1) (q + 1) ⊆ I →
        dirichletIntegral (e ∘ v) (Ioo p q ∩ {s | 1 < |s|}) ≤ ENNReal.ofReal A := by
  have hK : IsCompact (e ⁻¹' closedBall 0 (4 * R)) :=
    h.isClosedEmbedding.isCompact_preimage (isCompact_closedBall _ _)
  obtain ⟨C, hC, hCJ⟩ := exists_taming_le h.contMDiff (h.contDiff_form.of_le (by simp))
    h.tamedPath.1 hK fun s hs x _ => htame s hs x
  obtain ⟨A, hA, hmain⟩ := exists_cutoff_energy_le h.contMDiff (h.contDiff_form.of_le (by simp))
    (h.contDiff_snd.of_le (by simp)) (h.contDiff_fst.of_le (by simp)) h.isPrimitiveOn_snd
    h.isPrimitiveOn_fst hK hC
  obtain ⟨M, hM, hheight⟩ := exists_isCutoff_height
  obtain ⟨N, hN, hstep⟩ := exists_isCutoff_step
  set B : ℝ≥0∞ := ENNReal.ofReal A * (2 * M + 2 * (2 * N + 2 * N)) with hB
  have hBt : B ≠ ⊤ := by finiteness
  refine ⟨B.toReal, fun I a v hv hvR p q hI => ?_⟩
  rw [ENNReal.ofReal_toReal hBt]
  obtain ⟨η, hη, hη1, hη0⟩ := hheight (1 / 2) le_rfl
  obtain ⟨σ, hσ, hσ1, hσ0⟩ := hstep p 1 (by simp)
  obtain ⟨τ, hτ, hτ1, hτ0⟩ := hstep q (-1) (by simp)
  set χ : ℝ × ℝ → ℝ := (fun z => 1 - η z) * (σ * τ) with hχ
  have hcut : IsCutoff _ χ := hη.one_sub.mul (hσ.mul hτ)
  set D : Set (ℝ × ℝ) := univ ×ˢ (Ioo (p - 1) (q + 1) ∩ {s | 1 / 4 < |s|}) with hD
  have hDo : IsOpen D :=
    isOpen_univ.prod (isOpen_Ioo.inter (isOpen_lt continuous_const continuous_abs))
  have hsolD : IsStripSolution Tβ Tα (fun z => J z.1) D v := hv.mono hDo fun z hz =>
    ⟨⟨mem_univ _, hI (Ioo_subset_Icc_self hz.2.1)⟩, fun h0 => by
      have h1 : 1 / 4 < |z.2| := hz.2.2
      rw [mem_singleton_iff.1 h0, abs_zero] at h1
      linarith⟩
  have hsupp : tsupport χ ⊆ D := by
    have h1 : tsupport χ ⊆ univ ×ˢ (Icc (p - 3 / 4) (q + 3 / 4) ∩ {s | 1 / 2 ≤ |s|}) := by
      refine closure_minimal (fun z hz => ?_) (isClosed_univ.prod (isClosed_Icc.inter
        (isClosed_le continuous_const continuous_abs)))
      by_contra h0
      refine hz ?_
      have h2 : z.2 < p - 3 / 4 ∨ q + 3 / 4 < z.2 ∨ |z.2| < 1 / 2 := by
        by_contra! h3
        exact h0 ⟨mem_univ _, ⟨h3.1, h3.2.1⟩, h3.2.2⟩
      rcases h2 with h2 | h2 | h2
      · simp [hχ, hσ0 z (by linarith)]
      · simp [hχ, hτ0 z (by linarith)]
      · simp [hχ, hη1 z h2.le]
    refine h1.trans (prod_mono subset_rfl fun s hs =>
      ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩, ?_⟩)
    have h2 : 1 / 2 ≤ |s| := hs.2
    exact show 1 / 4 < |s| by linarith
  have hvK (z : ℝ × ℝ) (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ D) : v z ∈ e ⁻¹' closedBall 0 (4 * R) := by
    have h1 := hvR z ⟨hz.1.1, hI (Ioo_subset_Icc_self hz.2.2.1)⟩
    have h2 : 1 / 4 ≤ min 1 (dist z (a, 0)) := by
      refine le_min (by norm_num) ((show 1 / 4 < |z.2| from hz.2.2.2).le.trans ?_)
      refine le_trans (le_of_eq ?_) (le_max_right _ _)
      simp
    rw [mem_preimage, mem_closedBall_zero_iff]
    linarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (e (v z)))]
  have hms : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ (Ioo p q ∩ {s : ℝ | 1 < |s|})) :=
    measurableSet_Ioo.prod
      (measurableSet_Ioo.inter (measurableSet_lt measurable_const measurable_abs))
  calc dirichletIntegral (e ∘ v) (Ioo p q ∩ {s | 1 < |s|})
      = ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ (Ioo p q ∩ {s | 1 < |s|}),
          ENNReal.ofReal (χ z ^ 2 * ‖fderiv ℝ (e ∘ v) z‖ ^ 2) :=
        setLIntegral_congr_fun hms fun z hz => by
          have h1 : 1 < |z.2| := hz.2.2
          have h2 := hz.2.1
          simp [hχ, hη0 z (by linarith), hσ1 z (by linarith [h2.1]), hτ1 z (by linarith [h2.2])]
    _ ≤ ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ, ENNReal.ofReal (χ z ^ 2 * ‖fderiv ℝ (e ∘ v) z‖ ^ 2) :=
        lintegral_mono_set (prod_mono subset_rfl (subset_univ _))
    _ ≤ _ := hmain hsolD (fun z hz a => h.tamedPath.1.1 z.1 hz.1 _ a) hvK
        (fun z hz a => hCJ z.1 hz.1.1 _ (hvK z hz) a) hcut (L := |p| + |q| + 1) (fun z hz => ?_)
          (inter_subset_left.trans hsupp)
  rcases le_abs.1 hz with h1 | h1
  · simp [hχ, hτ0 z (by linarith [le_abs_self q, abs_nonneg p])]
  · simp [hχ, hσ0 z (by linarith [neg_abs_le p, abs_nonneg q])]

end IsConfinedPair

end SeidelSmith
