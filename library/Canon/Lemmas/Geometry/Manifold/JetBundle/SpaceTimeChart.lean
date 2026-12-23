import Canon.Geometry.Manifold.GenericMap.Cerf
import Canon.Lemmas.Geometry.Manifold.JetBundle.Coord
import Canon.Lemmas.Geometry.Manifold.SecondDerivativeConj
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The first two derivatives of a jet into `ℝ² × I`, read in fixed charts

The derivatives of a 2-jet in fixed charts depend continuously on the jet. For maps into
`ℝ² × I` they determine those in the preferred charts by the chain rule, in which the change of
charts of the target is an affine map with diagonal linear part.
-/

open Set Filter IsManifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.JetSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The coordinates of a jet in a pair of charts, computed by a map that represents it. -/
def chosenCoord (e : OpenPartialHomeomorph M H) (e' : OpenPartialHomeomorph N H') {k : ℕ}
    (σ : JetSpace I I' M N k) : E × ∀ m : ℕ, E [×m]→L[ℝ] E' :=
  jetCoord I I' e e' k (Quotient.out σ).2 (Quotient.out σ).1

/-- In charts of the maximal atlases the coordinates of a jet are those of every representative. -/
theorem chosenCoord_jet [IsManifold I ∞ M] [IsManifold I' ∞ N]
    {e : OpenPartialHomeomorph M H} {e' : OpenPartialHomeomorph N H'} {k : ℕ}
    (he : e ∈ maximalAtlas I ∞ M) (he' : e' ∈ maximalAtlas I' ∞ N) (f : C^∞⟮I, M; I', N⟯) {x : M}
    (hx : x ∈ e.source) (hy : f x ∈ e'.source) :
    chosenCoord e e' (jet I I' k f x) = jetCoord I I' e e' k f x := by
  have h : jet I I' k (Quotient.out (jet I I' k f x)).2 (Quotient.out (jet I I' k f x)).1 =
      jet I I' k f x := Quotient.out_eq _
  unfold chosenCoord
  generalize Quotient.out (jet I I' k f x) = p at h ⊢
  obtain ⟨y, g⟩ := p
  obtain ⟨rfl, -⟩ := (jet_eq_jet_iff I I' k g f y x).1 h
  exact (jetCoord_eq_of_jet_eq I I' he he' hx hy h.symm).symm

/-- The coordinates in charts of the maximal atlases are continuous over the domains of the
charts. -/
theorem continuousAt_chosenCoord [IsManifold I ∞ M] [IsManifold I' ∞ N]
    {e : OpenPartialHomeomorph M H} {e' : OpenPartialHomeomorph N H'} {k : ℕ}
    (he : e ∈ maximalAtlas I ∞ M) (he' : e' ∈ maximalAtlas I' ∞ N) {σ : JetSpace I I' M N k}
    (hx : σ.ends.1 ∈ e.source) (hy : σ.ends.2 ∈ e'.source) :
    ContinuousAt (chosenCoord e e') σ := by
  obtain ⟨f, x, rfl⟩ := exists_jet_eq I I' k σ
  rw [continuousAt_def]
  intro A hA
  obtain ⟨W, hWA, hW, hσW⟩ := mem_nhds_iff.1 hA
  refine mem_of_superset ((isOpen_chartSet I I' k he he' hW).mem_nhds ?_) ?_
  · rw [jet_mem_chartSet_iff I I' k f x he he']
    exact ⟨hx, hy, chosenCoord_jet he he' f hx hy ▸ hσW⟩
  · rintro _ ⟨g, y, rfl, hy', hgy, hgW⟩
    exact hWA (by rw [chosenCoord_jet he he' g hy' hgy]; exact hgW)

/-- The first derivative of a jet in a pair of charts. -/
def differentialIn (e : OpenPartialHomeomorph M H) (e' : OpenPartialHomeomorph N H') {k : ℕ}
    (σ : JetSpace I I' M N k) : E →L[ℝ] E' :=
  continuousMultilinearCurryFin1 ℝ E E' ((chosenCoord e e' σ).2 1)

/-- The second derivative of a jet in a pair of charts. -/
def secondDerivativeIn (e : OpenPartialHomeomorph M H) (e' : OpenPartialHomeomorph N H') {k : ℕ}
    (σ : JetSpace I I' M N k) : E →L[ℝ] E →L[ℝ] E' :=
  ((continuousMultilinearCurryFin1 ℝ E E').toContinuousLinearEquiv :
      (E [×1]→L[ℝ] E') →L[ℝ] E →L[ℝ] E').comp ((chosenCoord e e' σ).2 2).curryLeft

/-- The first two derivatives in charts are continuous over the domains of the charts. -/
theorem continuousAt_differentialIn_secondDerivativeIn [IsManifold I ∞ M] [IsManifold I' ∞ N]
    {e : OpenPartialHomeomorph M H} {e' : OpenPartialHomeomorph N H'} {k : ℕ}
    (he : e ∈ maximalAtlas I ∞ M) (he' : e' ∈ maximalAtlas I' ∞ N) {σ : JetSpace I I' M N k}
    (hx : σ.ends.1 ∈ e.source) (hy : σ.ends.2 ∈ e'.source) :
    ContinuousAt (differentialIn e e') σ ∧ ContinuousAt (secondDerivativeIn e e') σ := by
  have hc := continuousAt_chosenCoord he he' hx hy
  have hm : ∀ m : ℕ, ContinuousAt (fun τ : JetSpace I I' M N k => (chosenCoord e e' τ).2 m) σ :=
    fun m => ((continuous_apply m).comp continuous_snd).continuousAt.comp hc
  refine ⟨(continuousMultilinearCurryFin1 ℝ E E').continuous.continuousAt.comp (hm 1), ?_⟩
  exact ContinuousAt.clm_comp continuousAt_const
    ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => E) E').continuous.continuousAt.comp
      (hm 2))

end Manifold.JetSpace

namespace Manifold

/-- The time coordinate of a chart of `ℝ² × I` is `t` or `1 - t`: any two charts differ by an
affine map with diagonal linear part. -/
theorem exists_chartAt_extend_eq_affine (y y₀ : (Fin 2 → ℝ) × unitInterval) :
    ∃ (ε : Fin 3 → ℝ) (c : Fin 3 → ℝ), (∀ i, ε i ≠ 0) ∧
      ∀ q, extChartAt spaceTimeModel y q = c + ε * extChartAt spaceTimeModel y₀ q := by
  classical
  let b : (Fin 2 → ℝ) × unitInterval → Bool := fun z => decide ((z.2 : ℝ) < 1)
  have key : ∀ z q : (Fin 2 → ℝ) × unitInterval, extChartAt spaceTimeModel z q =
      ![q.1 0, q.1 1, if b z then (q.2 : ℝ) else 1 - (q.2 : ℝ)] := by
    intro z q
    change extChartAt
      ((𝓘(ℝ, Fin 2 → ℝ).prod (𝓡∂ 1)).transContinuousLinearEquiv spaceTimeCoordinates) z q = _
    rw [ModelWithCorners.coe_extChartAt_transContinuousLinearEquiv]
    simp only [Function.comp_apply, extChartAt, OpenPartialHomeomorph.extend_coe,
      prodChartedSpace_chartAt, chartAt_self_eq, Icc_chartedSpaceChartAt]
    by_cases hz : (z.2 : ℝ) < 1
    · simp only [b, hz, decide_true, if_true]
      funext i
      fin_cases i <;> simp [spaceTimeCoordinates, IccLeftChart]; all_goals rfl
    · simp only [b, hz, decide_false, if_false]
      funext i
      fin_cases i <;> simp [spaceTimeCoordinates, IccRightChart]; all_goals rfl
  refine ⟨![1, 1, if b y = b y₀ then 1 else -1], ![0, 0, if b y = b y₀ then 0 else 1], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
    split_ifs <;> norm_num
  · intro q
    rw [key, key]
    cases b y <;> cases b y₀ <;> funext i <;> fin_cases i <;> simp <;> ring

/-- `ℝ² × I` is a smooth manifold in the coordinates `(y₀, y₁, t)`. -/
instance isManifold_spaceTimeModel : IsManifold spaceTimeModel ∞ ((Fin 2 → ℝ) × unitInterval) :=
  inferInstanceAs (IsManifold
    ((𝓘(ℝ, Fin 2 → ℝ).prod (𝓡∂ 1)).transContinuousLinearEquiv spaceTimeCoordinates) ∞
      ((Fin 2 → ℝ) × unitInterval))

namespace JetSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Change to the preferred charts.**  With `T` the change of tangent coordinates from the
preferred chart at the source `x` of a jet to the chart at `x₀` and `ε` diagonal and invertible,
the differential of the jet is `ε ∘ D ∘ T`, for `D` its derivative in the charts at `x₀` and `y₀`,
and its second derivative at `(v, u)` is `ε (D₂ (T v) (T u) + D w)` for some `w`. -/
theorem exists_derivatives_eq_chart {k : ℕ} (h1 : 1 ≤ k) (h2 : 2 ≤ k) (x₀ : M)
    (y₀ : (Fin 2 → ℝ) × unitInterval)
    {σ : JetSpace I spaceTimeModel M ((Fin 2 → ℝ) × unitInterval) k}
    (hx : σ.ends.1 ∈ (chartAt H x₀).source) (hy : σ.ends.2 ∈ (chartAt (ModelProd (Fin 2 → ℝ)
      (EuclideanHalfSpace 1)) y₀).source) :
    ∃ ε : Fin 3 → ℝ, (∀ i, ε i ≠ 0) ∧
      (∀ v, differential h1 σ v = ε * differentialIn (chartAt H x₀)
        (chartAt (ModelProd (Fin 2 → ℝ) (EuclideanHalfSpace 1)) y₀) σ
          (tangentCoordChange I σ.ends.1 x₀ σ.ends.1 v)) ∧
      ∀ v u, ∃ w, iteratedDerivative 2 h2 σ ![v, u] =
        ε * secondDerivativeIn (chartAt H x₀)
            (chartAt (ModelProd (Fin 2 → ℝ) (EuclideanHalfSpace 1)) y₀) σ
            (tangentCoordChange I σ.ends.1 x₀ σ.ends.1 v)
            (tangentCoordChange I σ.ends.1 x₀ σ.ends.1 u) +
          ε * differentialIn (chartAt H x₀)
            (chartAt (ModelProd (Fin 2 → ℝ) (EuclideanHalfSpace 1)) y₀) σ w := by
  obtain ⟨f, x, rfl⟩ := exists_jet_eq I spaceTimeModel k σ
  simp only [ends_jet] at hx hy ⊢
  set e := chartAt H x₀
  set e' := chartAt (ModelProd (Fin 2 → ℝ) (EuclideanHalfSpace 1)) y₀
  have he : e ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas x₀
  have he' : e' ∈ maximalAtlas spaceTimeModel ∞ _ := chart_mem_maximalAtlas y₀
  obtain ⟨ε, c, hε, haff⟩ := exists_chartAt_extend_eq_affine (f x) y₀
  refine ⟨ε, hε, ?_⟩
  let L : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ :=
    ContinuousLinearMap.pi fun i => ε i • ContinuousLinearMap.proj i
  have hL : ∀ p, L p = ε * p := fun p => rfl
  set a := extChartAt I x x
  set T := extChartAt I x₀ ∘ (extChartAt I x).symm
  set G := e'.extend spaceTimeModel ∘ f ∘ (e.extend I).symm
  set G' := writtenInExtChartAt I spaceTimeModel x f
  have hTa : T a = e.extend I x := congrArg (extChartAt I x₀) (extChartAt_to_inv x)
  have ha : a ∈ range I := extChartAt_target_subset_range x (mem_extChartAt_target x)
  have hmaps : ∀ z, T z ∈ range I := fun z => by
    simp only [T, Function.comp_apply, extChartAt, OpenPartialHomeomorph.extend_coe]
    exact mem_range_self _
  have hT : ContDiffWithinAt ℝ 2 T (range I) a :=
    (I.contDiffWithinAt_extendCoordChange' (chart_mem_maximalAtlas x) he (mem_chart_source H x)
      hx).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hG : ContDiffWithinAt ℝ 2 G (range I) (T a) := by
    rw [hTa]
    exact (((contMDiffAt_iff_of_mem_maximalAtlas he he' hx hy).1 f.contMDiff.contMDiffAt).2).of_le
      (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have heq : ∀ᶠ z in 𝓝[range I] a, G' z = c + L (G (T z)) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((chartAt H x).extend_preimage_mem_nhds (I := I)
      (mem_chart_source H x) (e.open_source.mem_nhds hx))] with z hz
    have hz' : (extChartAt I x).symm z ∈ e.source := hz
    simp only [G', G, T, writtenInExtChartAt, Function.comp_apply, hL]
    rw [haff]
    congr 2
    simp only [extChartAt, e]
    rw [(chartAt H x₀).extend_left_inv (x := ((chartAt H x).extend I).symm z) hz']
  obtain ⟨hd, hdd⟩ := fderivWithin_and_iteratedFDerivWithin_two_conj I.uniqueDiffOn ha L c hmaps
    hT hG heq
  have hc : ∀ m ≤ k, (chosenCoord e e' (jet I spaceTimeModel k f x)).2 m =
      iteratedFDerivWithin ℝ m G (range I) (T a) := by
    intro m hm
    rw [chosenCoord_jet he he' f hx hy, hTa]
    simp only [jetCoord, if_pos hm]
    rfl
  have hD : differentialIn e e' (jet I spaceTimeModel k f x) =
      fderivWithin ℝ G (range I) (T a) := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [differentialIn, hc 1 h1, continuousMultilinearCurryFin1_apply]
    exact iteratedFDerivWithin_one_apply (I.uniqueDiffOn _ (hmaps a)) _
  have hT1 : tangentCoordChange I x x₀ x = fderivWithin ℝ T (range I) a := tangentCoordChange_def
  refine ⟨fun v => ?_, fun v u => ⟨iteratedFDerivWithin ℝ 2 T (range I) a ![v, u], ?_⟩⟩
  · change mfderiv I spaceTimeModel f x v = _
    rw [(f.contMDiff.mdifferentiableAt (WithTop.coe_ne_zero.2 ENat.top_ne_zero)).mfderiv, hD, hT1]
    change fderivWithin ℝ G' (range I) a v = _
    rw [hd]
    exact hL _
  · change iteratedFDerivWithin ℝ 2 G' (range I) a ![v, u] = _
    rw [hdd, hD, hT1]
    simp only [hL]
    congr 2
    rw [secondDerivativeIn, hc 2 h2]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i <;> rfl

end JetSpace

end Manifold
