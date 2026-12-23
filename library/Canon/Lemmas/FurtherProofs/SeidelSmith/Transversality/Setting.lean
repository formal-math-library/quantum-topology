/-
Tamed paths along two subsets that are straight in smooth charts.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.DiscChartExists
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Representatives
import Canon.Lemmas.FloerAnalysis.REG.DiscAssembly

/-!
# Strips with edges in two straight subsets

Let two subsets of a manifold be `ℝ^d` in smooth charts, and `ℝ^d` and `iℝ^d` in one chart near a
common point, as two transverse submanifolds of half the dimension are.  For a path of almost
complex structures that is tamed, with both subsets isotropic, these charts are straightening
coordinates.  So holomorphic discs between common points are smooth up to the boundary, converge
exponentially at their ends, and are sections of chart families.

## Main definitions and results

* `SeidelSmith.IsStraightPair Tα Tβ`: the two subsets.
* `SeidelSmith.IsStraightPair.exists_straightening_fst`, `_snd`, `_inter`: the coordinates.
* `SeidelSmith.IsStraightPair.smooth_disc`: smoothness and exponential ends.
* `SeidelSmith.IsStraightPair.exists_sectionChart`: a chart family along a disc.
* `SeidelSmith.IsStraightPair.isStripCoeff`: families of paths in a chart family.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TorusChart (IsStraightening coordIm coordRe changeCoords)

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- Near each of its points each of the two subsets is `ℝ^d` in some smooth chart, and near a
common point one chart makes `Tα` the real and `Tβ` the imaginary vectors. -/
structure IsStraightPair (Tα Tβ : Set X) : Prop where
  flattened_fst : GLUB.IsFlattened (d := d) Tα
  flattened_snd : GLUB.IsFlattened (d := d) Tβ
  exists_chart : ∀ x ∈ Tα ∩ Tβ, ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) (∞ : ℕ∞ω) X,
    x ∈ c.source ∧ c x = 0 ∧ ∀ z ∈ c.source,
      (z ∈ Tα ↔ c z ∈ realVectors d) ∧ (z ∈ Tβ ↔ Complex.I • c z ∈ realVectors d)

/-- The change from the coordinates of the chart `c` to those of the preferred chart at `x`. -/
def chartChange (x : X) (c : OpenPartialHomeomorph X (Fin d → ℂ)) :
    OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ) :=
  c.symm ≫ₕ chartAt (Fin d → ℂ) x

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {x : X} {c : OpenPartialHomeomorph X (Fin d → ℂ)}

/-- A change of coordinates is smooth in both directions. -/
theorem contDiffOn_chartChange
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) (∞ : ℕ∞ω) X) (x : X) :
    ContDiffOn ℝ ∞ (chartChange x c) (chartChange x c).source ∧
      ContDiffOn ℝ ∞ (chartChange x c).symm (chartChange x c).target := by
  refine ⟨contMDiffOn_iff_contDiffOn.1 ?_, contMDiffOn_iff_contDiffOn.1 ?_⟩
  · exact (contMDiffOn_chart (I := 𝓘(ℝ, Fin d → ℂ))).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hc).mono fun z hz => hz.1) fun z hz => hz.2
  · exact (contMDiffOn_of_mem_maximalAtlas hc).comp
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Fin d → ℂ))).mono fun z hz => hz.1) fun z hz => hz.2

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The centre of a chart and the points of the manifold in a change of coordinates. -/
theorem chartChange_centre (hx : x ∈ c.source) (h0 : c x = 0) :
    (0 : Fin d → ℂ) ∈ (chartChange x c).source ∧
      chartChange x c 0 = extChartAt 𝓘(ℝ, Fin d → ℂ) x x ∧
      (chartChange x c).target ⊆ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).target ∧
      ∀ z ∈ (chartChange x c).source,
        (extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm (chartChange x c z) = c.symm z := by
  have hs : c.symm 0 = x := by rw [← h0, c.left_inv hx]
  refine ⟨⟨h0 ▸ c.map_source hx, ?_⟩, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · show c.symm 0 ∈ (chartAt (Fin d → ℂ) x).source
    rw [hs]
    exact mem_chart_source _ x
  · show chartAt (Fin d → ℂ) x (c.symm 0) = _
    rw [hs]
    simp
  · simpa using hz.1
  · show (extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm (chartAt (Fin d → ℂ) x (c.symm z)) = _
    simpa using (chartAt (Fin d → ℂ) x).left_inv hz.2

/-- In a chart in which a subset is a linear subspace, the vectors of this subspace are tangent
to the subset. -/
theorem fderiv_chartChange_mem_tangentVectors {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) (∞ : ℕ∞ω) X) (hx : x ∈ c.source)
    (h0 : c x = 0) {T : Set X} {P : (Fin d → ℂ) →L[ℝ] F}
    (hT : ∀ z ∈ c.source, z ∈ T ↔ P (c z) = 0) {v : Fin d → ℂ} (hv : P v = 0) :
    fderiv ℝ (chartChange x c) 0 v ∈ tangentVectors T x := by
  obtain ⟨hmem, -, -, -⟩ := chartChange_centre (d := d) hx h0
  have htgt : (0 : Fin d → ℂ) ∈ c.target := h0 ▸ c.map_source hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 c.open_target 0 htgt
  set δ : ℝ := ε / (‖v‖ + 1) with hδ
  have hv1 : 0 < ‖v‖ + 1 := by positivity
  have hδ0 : 0 < δ := div_pos hε hv1
  set θ : ℝ → ℝ := fun t => δ * Real.sin (t / δ) with hθ
  have hθs : ContDiff ℝ ∞ θ :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const δ))
  have hin : ∀ t, θ t • v ∈ c.target := fun t => hball (by
    rw [mem_ball_zero_iff, norm_smul]
    calc ‖θ t‖ * ‖v‖ ≤ δ * ‖v‖ := by
          gcongr
          rw [hθ, Real.norm_eq_abs, abs_mul, abs_of_pos hδ0]
          exact mul_le_of_le_one_right hδ0.le (Real.abs_sin_le_one _)
      _ < δ * (‖v‖ + 1) := by gcongr; exact lt_add_one _
      _ = ε := by rw [hδ]; field_simp)
  have hcurve : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ fun t : ℝ => c.symm (θ t • v) :=
    contMDiffOn_univ.1 ((contMDiffOn_symm_of_mem_maximalAtlas hc).comp
      (hθs.smul contDiff_const).contMDiff.contMDiffOn fun t _ => hin t)
  have hθ0 : θ 0 = 0 := by simp [hθ]
  have hcx : c.symm (θ 0 • v) = x := by rw [hθ0, zero_smul, ← h0, c.left_inv hx]
  have hθd : HasDerivAt θ 1 0 := by
    have h := ((Real.hasDerivAt_sin (0 / δ)).comp 0
      ((hasDerivAt_id (0 : ℝ)).div_const δ)).const_mul δ
    refine h.congr_deriv ?_
    simp [hδ0.ne']
  refine ⟨fun t => c.symm (θ t • v), hcurve, ?_, hcx, ?_⟩
  · rintro _ ⟨t, rfl⟩
    refine (hT _ (c.map_target (hin t))).2 ?_
    rw [c.right_inv (hin t), map_smul, hv, smul_zero]
  · have hG : DifferentiableAt ℝ (chartChange x c) 0 :=
      ((contDiffOn_chartChange hc x).1.contDiffAt
        ((chartChange x c).open_source.mem_nhds hmem)).differentiableAt (by simp)
    have h1 : HasFDerivAt (fun t : ℝ => chartChange x c (θ t • v))
        ((fderiv ℝ (chartChange x c) 0).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight v)) 0 := by
      refine HasFDerivAt.comp (0 : ℝ) (g := chartChange x c) ?_ ?_
      · rw [hθ0, zero_smul]
        exact hG.hasFDerivAt
      · exact (hθd.smul_const v).hasFDerivAt.congr_fderiv (by ext; simp)
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) (fun t : ℝ => c.symm (θ t • v)) 0 :=
      hcurve.mdifferentiableAt (by simp)
    rw [hmd.mfderiv]
    have hw : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) (0 : ℝ) (fun t : ℝ => c.symm (θ t • v)) =
        fun t : ℝ => chartChange x c (θ t • v) := by
      funext t
      simp only [writtenInExtChartAt, hcx]
      rfl
    rw [hw]
    simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rw [show extChartAt 𝓘(ℝ, ℝ) (0 : ℝ) (0 : ℝ) = 0 from rfl, h1.fderiv]
    exact congrArg (fderiv ℝ (chartChange x c) 0) (one_smul ℝ v)

/-- In a centred chart a constant form tames a tamed path at the centre, and it vanishes on pairs
of tangent vectors of each of the two subsets. -/
theorem exists_form_of_isTamedPath {Tα Tβ : Set X}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : IsTamedPath Tα Tβ J)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) (∞ : ℕ∞ω) X) (hx : x ∈ c.source)
    (h0 : c x = 0) :
    ∃ w : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ, (∀ v v', w v v' = -w v' v) ∧
      (x ∈ Tα → ∀ v v', fderiv ℝ (chartChange x c) 0 v ∈ tangentVectors Tα x →
        fderiv ℝ (chartChange x c) 0 v' ∈ tangentVectors Tα x → w v v' = 0) ∧
      (x ∈ Tβ → ∀ v v', fderiv ℝ (chartChange x c) 0 v ∈ tangentVectors Tβ x →
        fderiv ℝ (chartChange x c) 0 v' ∈ tangentVectors Tβ x → w v v' = 0) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : Fin d → ℂ, v ≠ 0 →
        0 < w v (changeCoords (coefficients J x) (chartChange x c) (s, 0) v) := by
  obtain ⟨hmem, hG0, -, -⟩ := chartChange_centre (d := d) hx h0
  obtain ⟨hs, hs'⟩ := contDiffOn_chartChange hc x
  obtain ⟨β, hβ, hpos, hα, hβ'⟩ := hJ.2 x
  set D := fderiv ℝ (chartChange x c) 0 with hD
  refine ⟨β.bilinearComp D D, fun v v' => hβ.skew _ _, fun hx v v' hv hv' => hα hx _ hv _ hv',
    fun hx v v' hv hv' => hβ' hx _ hv _ hv', fun s hs₀ v hv => ?_⟩
  have hDv : D v ≠ 0 := fun h => hv (by
    have h1 := TorusChart.fderiv_symm_apply_fderiv hs hs' hmem v
    rw [← hD, h, map_zero] at h1
    exact h1.symm)
  have hA : D (changeCoords (coefficients J x) (chartChange x c) (s, 0) v) =
      GLUB.flatPath J s x (D v) := by
    simp only [changeCoords, ContinuousLinearMap.comp_apply]
    rw [hD, TorusChart.fderiv_apply_fderiv_symm hs hs' hmem, hG0,
      Orientation.coefficients_self]
  rw [ContinuousLinearMap.bilinearComp_apply, hA]
  exact hpos s hs₀ _ hDv

/-- A smooth chart can be translated so that it vanishes at a given point. -/
theorem exists_centred_chart {T : Set X} (hT : GLUB.IsFlattened (d := d) T) (hx : x ∈ T) :
    ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) (∞ : ℕ∞ω) X, x ∈ c.source ∧ c x = 0 ∧
      ∀ z ∈ c.source, z ∈ T ↔ coordIm d (c z) = 0 := by
  obtain ⟨φ, hφ, hxφ, hφT⟩ := hT x hx
  set τ : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ) :=
    (Homeomorph.subRight (φ x)).toOpenPartialHomeomorph
  refine ⟨φ ≫ₕ τ, ?_, by simpa [τ] using hxφ, by simp [τ], fun z hz => ?_⟩
  · refine (φ ≫ₕ τ).mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact (contDiff_id.sub contDiff_const).contMDiff.comp_contMDiffOn
        ((contMDiffOn_of_mem_maximalAtlas hφ).mono fun z hz => hz.1)
    · exact (contMDiffOn_symm_of_mem_maximalAtlas hφ).comp
        (contDiff_id.add contDiff_const).contMDiff.contMDiffOn fun z hz => hz.2
  · have h1 := (hφT x hxφ).1 hx
    rw [hφT z hz.1, TorusChart.coordIm_eq_zero_iff]
    exact forall_congr' fun k => by simp [τ, h1 k]

variable {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- A centred chart in which the subset is the kernel of `P`, restricted to small neighbourhoods of
the centre, gives straightening coordinates, when a form that vanishes on this kernel tames the
path at the centre. -/
theorem exists_straightening_of_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) (∞ : ℕ∞ω) X) (hx : x ∈ c.source)
    (h0 : c x = 0) {T : Set X} {P : (Fin d → ℂ) →L[ℝ] F}
    (hT : ∀ z ∈ c.source, z ∈ T ↔ P (c z) = 0) {w : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ}
    (hw : ∀ v v', P v = 0 → P v' = 0 → w v v' = 0)
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : Fin d → ℂ, v ≠ 0 →
      0 < w v (changeCoords (coefficients J x) (chartChange x c) (s, 0) v)) :
    ∃ N : Set (Fin d → ℂ), IsOpen N ∧ (0 : Fin d → ℂ) ∈ N ∧ ∃ κ > 0,
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ N, ∀ v, κ * ‖v‖ ^ 2 ≤
        w v (changeCoords (coefficients J x) (chartChange x c) (s, z) v)) ∧
      ∀ (N' : Set (Fin d → ℂ)) (hN' : IsOpen N'), N' ⊆ N → (0 : Fin d → ℂ) ∈ N' →
        IsStraightening J x T P ((chartChange x c).restrOpen N' hN') := by
  obtain ⟨hmem, hG0, hGt, hGs⟩ := chartChange_centre (d := d) hx h0
  obtain ⟨hs, hs'⟩ := contDiffOn_chartChange hc x
  obtain ⟨κ, hκ, k, hev⟩ :=
    TorusChart.eventually_taming_and_injective hJ hmem hGt hs hs' w hw hpos
  obtain ⟨N, hN, hNo, hN0⟩ := _root_.eventually_nhds_iff.1 hev
  refine ⟨N, hNo, hN0, κ, hκ, fun s hs z hz v => (hN z hz s hs v).1, fun N' hN' hsub h0' =>
    ⟨⟨hmem, h0'⟩, hG0, fun y hy => hGt hy.1, hs.mono fun z hz => hz.1, hs'.mono fun z hz => hz.1,
      fun z hz => ?_, k, fun s hs z hz v => (hN z (hsub hz.2) s hs v).2⟩⟩
  have hz' := hGs z hz.1
  show (extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm (chartChange x c z) ∈ T ↔ _
  rw [hz', hT _ (c.map_target hz.1.1), c.right_inv hz.1.1]

namespace IsStraightPair

variable (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)

include hT hJ

/-- Straightening coordinates at a point of the first subset. -/
theorem exists_straightening_fst (hx : x ∈ Tα) : ∃ G, IsStraightening J x Tα (coordIm d) G := by
  obtain ⟨c, hc, hxc, h0, hcT⟩ := exists_centred_chart hT.flattened_fst hx
  obtain ⟨w, -, hw, -, hpos⟩ := exists_form_of_isTamedPath hJ hc hxc h0
  obtain ⟨N, hN, hN0, -, -, -, h⟩ := exists_straightening_of_chart hJ.1 hc hxc h0 hcT
    (fun v v' hv hv' => hw hx v v' (fderiv_chartChange_mem_tangentVectors hc hxc h0 hcT hv)
      (fderiv_chartChange_mem_tangentVectors hc hxc h0 hcT hv')) hpos
  exact ⟨_, h N hN Subset.rfl hN0⟩

/-- Straightening coordinates at a point of the second subset. -/
theorem exists_straightening_snd (hx : x ∈ Tβ) : ∃ G, IsStraightening J x Tβ (coordIm d) G := by
  obtain ⟨c, hc, hxc, h0, hcT⟩ := exists_centred_chart hT.flattened_snd hx
  obtain ⟨w, -, -, hw, hpos⟩ := exists_form_of_isTamedPath hJ hc hxc h0
  obtain ⟨N, hN, hN0, -, -, -, h⟩ := exists_straightening_of_chart hJ.1 hc hxc h0 hcT
    (fun v v' hv hv' => hw hx v v' (fderiv_chartChange_mem_tangentVectors hc hxc h0 hcT hv)
      (fderiv_chartChange_mem_tangentVectors hc hxc h0 hcT hv')) hpos
  exact ⟨_, h N hN Subset.rfl hN0⟩

/-- Coordinates at a common point that straighten both subsets, with a constant form vanishing on
both that tames the path. -/
theorem exists_straightening_inter (hx : x ∈ Tα ∩ Tβ) :
    ∃ (G : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ))
      (form : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ) (κ : ℝ),
      IsStraightening J x Tα (coordIm d) G ∧ IsStraightening J x Tβ (coordRe d) G ∧
      (∀ v w, form v w = -form w v) ∧
      (∀ v v', coordIm d v = 0 → coordIm d v' = 0 → form v v' = 0) ∧
      (∀ v v', coordRe d v = 0 → coordRe d v' = 0 → form v v' = 0) ∧ 0 < κ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ G.source, ∀ v, κ * ‖v‖ ^ 2 ≤
        form v (changeCoords (coefficients J x) G (s, z) v) := by
  obtain ⟨c, hc, hxc, h0, hcT⟩ := hT.exists_chart x hx
  have hα : ∀ z ∈ c.source, z ∈ Tα ↔ coordIm d (c z) = 0 := fun z hz =>
    (hcT z hz).1.trans TorusChart.coordIm_eq_zero_iff.symm
  have hβ : ∀ z ∈ c.source, z ∈ Tβ ↔ coordRe d (c z) = 0 := fun z hz =>
    (hcT z hz).2.trans (TorusChart.coordRe_eq_zero_iff.trans
      (by simp [realVectors, Complex.mul_im])).symm
  obtain ⟨w, hskew, hwα, hwβ, hpos⟩ := exists_form_of_isTamedPath hJ hc hxc h0
  have hwα' : ∀ v v', coordIm d v = 0 → coordIm d v' = 0 → w v v' = 0 := fun v v' hv hv' =>
    hwα hx.1 v v' (fderiv_chartChange_mem_tangentVectors hc hxc h0 hα hv)
      (fderiv_chartChange_mem_tangentVectors hc hxc h0 hα hv')
  have hwβ' : ∀ v v', coordRe d v = 0 → coordRe d v' = 0 → w v v' = 0 := fun v v' hv hv' =>
    hwβ hx.2 v v' (fderiv_chartChange_mem_tangentVectors hc hxc h0 hβ hv)
      (fderiv_chartChange_mem_tangentVectors hc hxc h0 hβ hv')
  obtain ⟨N, hN, hN0, κ, hκ, htame, h⟩ := exists_straightening_of_chart hJ.1 hc hxc h0 hα hwα' hpos
  obtain ⟨N', hN', hN0', -, -, -, h'⟩ := exists_straightening_of_chart hJ.1 hc hxc h0 hβ hwβ' hpos
  exact ⟨(chartChange x c).restrOpen (N ∩ N') (hN.inter hN'), w, κ,
    h _ (hN.inter hN') inter_subset_left ⟨hN0, hN0'⟩,
    h' _ (hN.inter hN') inter_subset_right ⟨hN0, hN0'⟩, hskew, hwα', hwβ', hκ,
    fun s hs z hz v => htame s hs z hz.2.1 v⟩

variable {y : X} {u : C(closedBall (0 : ℂ) 1, X)}

/-- **Regularity of discs.**  Holomorphic discs between common points are smooth up to the boundary
and converge exponentially at their ends. -/
theorem smooth_disc (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hw : IsWhitneyDisk Tα Tβ x y u)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u) :
    IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y := by
  refine ⟨StripDisc.isSmoothUpToBoundary_of_stripForm
    (StripChart.contMDiffOn_closedStrip hu ?_), ?_⟩
  · rintro c (rfl | rfl) t
    · have hmem := StripDisc.stripForm_mem_of_zero hw t
      obtain ⟨G, hG⟩ := hT.exists_straightening_snd hJ hmem
      exact StripChart.contMDiffWithinAt_edge hJ.1 hu hG (c := 0) (ε := 1) (Or.inl ⟨rfl, rfl⟩)
        (StripDisc.stripForm_mem_of_zero hw)
        ⟨mem_extChartAt_source _, by rw [mem_preimage, ← hG.apply_zero]; exact G.map_source hG.mem⟩
    · have hmem := StripDisc.stripForm_mem_of_one hw t
      obtain ⟨G, hG⟩ := hT.exists_straightening_fst hJ hmem
      exact StripChart.contMDiffWithinAt_edge hJ.1 hu hG (c := 1) (ε := -1) (Or.inr ⟨rfl, rfl⟩)
        (StripDisc.stripForm_mem_of_one hw)
        ⟨mem_extChartAt_source _, by rw [mem_preimage, ← hG.apply_zero]; exact G.map_source hG.mem⟩
  · have hend : ∀ z ∈ Tα ∩ Tβ, ∀ τ : ℝ, τ * τ = 1 →
        (∀ U ∈ 𝓝 z, ∃ R, MapsTo (fun p => stripForm u (p.1, τ * p.2)) (halfStrip R) U) →
        ConvergesExponentially 𝓘(ℝ, Fin d → ℂ) (fun p => stripForm u (p.1, τ * p.2)) z := by
      intro z hz τ hτ hlim
      obtain ⟨G, form, κ, hGa, hGb, hskew, hfa, hfb, hκ, htame⟩ :=
        hT.exists_straightening_inter hJ hz
      refine StripChart.convergesExponentially_end hJ.1 hu hGb hGa ?_ hskew hfb hfa hκ
        htame hτ (StripDisc.stripForm_mem_of_zero hw) (StripDisc.stripForm_mem_of_one hw) hlim
      rw [Submodule.disjoint_def]
      intro v hre him
      funext k
      exact Complex.ext (TorusChart.coordRe_eq_zero_iff.1 hre k)
        (TorusChart.coordIm_eq_zero_iff.1 him k)
    refine ⟨?_, ?_⟩
    · have h := hend x hx (-1) (by norm_num) fun U hU => by
        simpa using StripDisc.exists_mapsTo_halfStrip_bot hw hU
      simpa using h
    · have h := hend y hy 1 (by norm_num) fun U hU => by
        simpa using StripDisc.exists_mapsTo_halfStrip_top hw hU
      simpa using h

omit hJ in
/-- In a chart family a family of tamed paths with smooth coefficients gives coefficients of the
strip equation. -/
theorem isStripCoeff {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {U : Set P} (hU : IsOpen U) (F : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (hF : ∀ c ∈ U, IsTamedPath Tα Tβ (F c))
    (hsm : ∀ x₀ : X, ContDiffOn ℝ ∞ (fun b : P × (ℝ × (Fin d → ℂ)) => coefficients (F b.1) x₀ b.2)
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target))) :
    TR.IsStripCoeff U ρ (R + 1) (TR.chartLead Φ F) (TR.chartZero Φ F) :=
  TR.isStripCoeff_chart h hU F (fun c hc => (hF c hc).1) hsm
    (fun c hc _ hz => hT.exists_straightening_snd (hF c hc) hz)
    (fun c hc _ hz => hT.exists_straightening_fst (hF c hc) hz)

/-- In a chart family one tamed path gives coefficients of the strip equation, as a family with
any space of parameters. -/
theorem isStripCoeff_const {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (P : Type*) [NormedAddCommGroup P]
    [NormedSpace ℝ P] :
    TR.IsStripCoeff (univ : Set P) ρ (R + 1) (TR.chartLead Φ fun _ : P => J)
      (TR.chartZero Φ fun _ : P => J) :=
  hT.isStripCoeff h isOpen_univ (fun _ => J) (fun _ _ => hJ) fun x₀ =>
    ((isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJ.1).2 x₀).comp
      contDiff_snd.contDiffOn fun _ hb => hb.2

omit hJ in
/-- Coordinates along a strip between common points, prescribed at the positive end. -/
theorem exists_discCoordinates [T2Space X] (hx : x ∈ Tα ∩ Tβ) {g : ℝ × ℝ → X}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ g strip)
    (hg₀ : ∀ t, g (0, t) ∈ Tβ) (hg₁ : ∀ t, g (1, t) ∈ Tα)
    (hgy : ∀ U ∈ 𝓝 y, ∃ M, ∀ q ∈ strip, M ≤ q.2 → g q ∈ U)
    (hgx : ∀ U ∈ 𝓝 x, ∃ M, ∀ q ∈ strip, q.2 ≤ -M → g q ∈ U)
    {e : OpenPartialHomeomorph X (Fin d → ℂ)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) (∞ : ℕ∞ω) X)
    (hye : y ∈ e.source ∧ e y = 0)
    (heflat : ∀ z ∈ e.source, (z ∈ Tα ↔ e z ∈ realVectors d) ∧
      (z ∈ Tβ ↔ Complex.I • e z ∈ realVectors d))
    {T : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hTs : ContDiff ℝ ∞ T)
    (hTinj : ∀ s, Function.Injective (T s))
    (hT₀ : ∀ v, Complex.I • v ∈ realVectors d → T 0 v ∈ realVectors d) (hT₁ : ∀ v, T 1 v = v) :
    ∃ F O R, GLUA.IsDiscCoordinates Tα Tβ x y g F O R ∧
      ∀ q : ℝ × ℝ, R < q.2 → ∀ z, ((q, z) ∈ O ↔ z ∈ e.source) ∧
        (z ∈ e.source → F (q, z) = T q.1 (e z)) := by
  obtain ⟨ex, hex, hxe, hx0, hexflat⟩ := hT.exists_chart x hx
  have hflat : ∀ {S : Set X}, GLUB.IsFlattened (d := d) S → ∀ z ∈ S,
      ∃ c : OpenPartialHomeomorph X (Fin d → ℂ),
        z ∈ c.source ∧ ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ c c.source ∧
        ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ c.symm c.target ∧
        ∀ z' ∈ c.source, z' ∈ S ↔ c z' ∈ realVectors d := fun hS z hz => by
    obtain ⟨c, hc, hzc, hcS⟩ := hS z hz
    exact ⟨c, hzc, contMDiffOn_of_mem_maximalAtlas hc, contMDiffOn_symm_of_mem_maximalAtlas hc,
      hcS⟩
  exact GLUA.exists_discCoordinates hg hg₀ hg₁ hgy hgx (hflat hT.flattened_snd)
    (hflat hT.flattened_fst) ex e
    (fun _ => ⟨contMDiffOn_of_mem_maximalAtlas hex, contMDiffOn_symm_of_mem_maximalAtlas hex⟩)
    (fun _ => ⟨contMDiffOn_of_mem_maximalAtlas he, contMDiffOn_symm_of_mem_maximalAtlas he⟩)
    ⟨hxe, hx0⟩ hye
    (Sx₀ := (CR.realSubspace d).comap
      (Complex.I • (LinearMap.id : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ))))
    (Sx₁ := CR.realSubspace d)
    (Sy₀ := (CR.realSubspace d).comap
      (Complex.I • (LinearMap.id : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ))))
    (Sy₁ := CR.realSubspace d)
    (fun z hz => ⟨(hexflat z hz).2, (hexflat z hz).1⟩)
    (fun z hz => ⟨(heflat z hz).2, (heflat z hz).1⟩) hTs (fun s _ => hTinj s)
    (fun v hv => hT₀ v hv) fun v hv => by rw [hT₁]; exact hv

/-- **Chart families along discs.**  A holomorphic disc between common points is a section of some
chart family. -/
theorem exists_sectionChart [T2Space X] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hx : x ∈ Tα ∩ Tβ)
    (hy : y ∈ Tα ∩ Tβ) (hw : IsWhitneyDisk Tα Tβ x y u)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u) :
    ∃ Φ Ψ V W ρ R, TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R ∧
      ∃ ξ : TR.StripSections d p, TR.IsSectionOf Φ ρ ξ u := by
  obtain ⟨hsm, hends⟩ := hT.smooth_disc hJ hx hy hw hu
  obtain ⟨e, he, hye, hy0, heflat⟩ := hT.exists_chart y hy
  obtain ⟨T, hTs, hTinj, hT₀, hT₁⟩ := GLUA.exists_rotation d
  obtain ⟨hgy, hgx⟩ := GLUA.stripForm_limits hw
  obtain ⟨F, O, R, hF, -⟩ := hT.exists_discCoordinates hx
    (TR.contMDiffOn_stripForm_of_smooth hsm) (StripDisc.stripForm_mem_of_zero hw)
    (StripDisc.stripForm_mem_of_one hw) hgy hgx he ⟨hye, hy0⟩ heflat hTs hTinj hT₀ hT₁
  obtain ⟨ρ, hρ, h⟩ := hF.exists_sectionChart (p := p) hw hsm hends hx hy
    hT.flattened_snd hT.flattened_fst
  obtain ⟨R₀, -, h⟩ := h ρ ⟨hρ, le_rfl⟩
  obtain ⟨δ, hδ, h⟩ := h (R₀ + 1) (lt_add_one R₀)
  obtain ⟨Φ, Ψ, W, hW, -, hξ⟩ := h δ ⟨hδ, le_rfl⟩
  obtain ⟨ξ, hξ, -⟩ := hξ
  exact ⟨Φ, Ψ, _, W, ρ, R₀ + 1, hW, ξ, hξ⟩

end IsStraightPair

end SeidelSmith
