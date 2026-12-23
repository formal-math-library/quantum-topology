/-
Stabilisation data whose interpolation is steep.
-/
import Canon.Lemmas.FloerTheory.Naturality.StageEdges.Datum

/-!
# Stabilisation data with a steep step

The paths that join the complex structure to a given path in the neck of a stabilisation may change
with the radius in any way between `1/2` and `1`. Here they change only from `7/8` on, which leaves
the complex structure on a larger disc about the puncture of the torus.

## Main definitions

* `FurtherTheory.FloerNaturality.Placement.steepStep`: the step in the radius.
* `FurtherTheory.FloerNaturality.Placement.steepPath`: the path on a connected sum.
* `FurtherTheory.FloerNaturality.Placement.steepDatum`: the datum at a disc.

## Main results

* `FurtherTheory.FloerNaturality.Placement.isJoinedPath_splitPath`: split paths are built from the
  interpolation by any step.
-/

open scoped Manifold ContDiff Real
open Set Metric Topology HeegaardFloer FloerAnalysis SymmetricProductSpace
  FloerAnalysis.StabilisationExample FloerTheory.StageEdges

noncomputable section

namespace FurtherTheory.FloerNaturality.Placement

/-- A smooth step in the radius, zero up to `7/8` and one from `1` on. -/
def steepStep (r : ℝ) : ℝ := radiusStep (4 * r - 3)

/-- The step is zero up to `7/8`. -/
theorem steepStep_of_le {r : ℝ} (h : r ≤ 7 / 8) : steepStep r = 0 :=
  radiusStep_of_le_half (by linarith)

/-- The step is one from `1` on. -/
theorem steepStep_of_one_le {r : ℝ} (h : 1 ≤ r) : steepStep r = 1 :=
  radiusStep_of_one_le (by linarith)

section Sum

variable {S T S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] [CompactSpace T]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {z : OpenPartialHomeomorph S ℂ} {w : OpenPartialHomeomorph T ℂ} {ε : ℝ}
  {e₁ : OpenPartialHomeomorph S S'} {e₂ : OpenPartialHomeomorph T S'}
  (hz : closedBall (0 : ℂ) 1 ⊆ z.target) (hw : closedBall (0 : ℂ) 1 ⊆ w.target)
  (hε : ε ∈ Ioo (0 : ℝ) (1 / 4)) (h : IsPlumbing z w ε e₁ e₂)

omit [ChartedSpace ℂ T] [RiemannSurface T] [CompactSpace T] in
include hw in
/-- In the chart the step in the radius is that of the coordinate; it is zero in a disc. -/
theorem steepStep_neckRadius (y : T) :
    (y ∈ w.source → steepStep (neckRadius w y) = steepStep ‖w y‖) ∧
      (y ∈ w.symm '' closedBall 0 (1 / 2) → steepStep (neckRadius w y) = 0) := by
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · by_cases hd : y ∈ w.symm '' closedBall 0 1
    · rw [neckRadius, if_pos hd]
    · rw [neckRadius, if_neg hd, steepStep_of_one_le le_rfl, steepStep_of_one_le]
      exact (not_le.1 fun hn => hd ⟨w y, mem_closedBall_zero_iff.2 hn, w.left_inv hy⟩).le
  · rw [neckRadius, if_pos (image_mono (closedBall_subset_closedBall (by norm_num)) hy)]
    exact steepStep_of_le ((norm_le_of_mem_image hw (by norm_num) hy).trans (by norm_num))

omit [CompactSpace T] in
include hw in
/-- The step in the radius is smooth on the torus. -/
theorem contMDiff_steepStep_neckRadius (hwm : w ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω T) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ fun y => steepStep (neckRadius w y) := by
  have hnorm : ContDiff ℝ ∞ fun a : ℂ => steepStep ‖a‖ := by
    refine contDiff_iff_contDiffAt.2 fun a => ?_
    by_cases ha : a = 0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds a (by norm_num : (0 : ℝ) < 7 / 8)] with b hb
      exact steepStep_of_le (le_of_lt (by simpa [ha] using hb))
    · exact contDiff_radiusStep.contDiffAt.comp a
        ((contDiffAt_const.mul (contDiffAt_norm ℝ ha)).sub contDiffAt_const)
  intro y
  by_cases hy : y ∈ w.source
  · have hwr : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ w w.source :=
      StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn w.open_source
        ((contMDiffOn_of_mem_maximalAtlas hwm).mdifferentiableOn (by simp))
    refine (hnorm.contMDiff.contMDiffAt.comp y
      (hwr.contMDiffAt (w.open_source.mem_nhds hy))).congr_of_eventuallyEq ?_
    filter_upwards [w.open_source.mem_nhds hy] with x hx using (steepStep_neckRadius hw x).1 hx
  · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_compl_disc hw le_rfl).mem_nhds (x := y) fun hd => hy (by
      obtain ⟨a, ha, rfl⟩ := hd
      exact w.map_target (hw ha))] with x hx
    rw [neckRadius, if_neg hx, steepStep_of_one_le le_rfl]

variable (w e₂) in
/-- The step in the radius of the second summand, on the sum, zero elsewhere. -/
def steepCutoff : S' → ℝ :=
  e₂.target.indicator fun q => steepStep (neckRadius w (e₂.symm q))

omit [ChartedSpace ℂ T] [RiemannSurface T] [CompactSpace T] [ChartedSpace ℂ S']
  [RiemannSurface S'] [Nonempty S'] in
include hw in
/-- Off a compact set the step on the sum is zero. -/
theorem steepCutoff_eq_zero {q : S'} (hq : q ∉ cutoffSupport w e₂) : steepCutoff w e₂ q = 0 := by
  by_cases ht : q ∈ e₂.target
  · rw [steepCutoff, indicator_of_mem ht]
    refine (steepStep_neckRadius hw _).2 (image_mono ball_subset_closedBall ?_)
    exact not_not.1 fun hn => hq ⟨_, hn, e₂.right_inv ht⟩
  · exact indicator_of_notMem ht _

omit [RiemannSurface S] [Nonempty S] [CompactSpace S] [Nonempty S'] in
include hw hε h in
/-- The step on the sum is smooth. -/
theorem contMDiff_steepCutoff (hwm : w ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω T) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (steepCutoff w e₂) := by
  intro q
  by_cases ht : q ∈ e₂.target
  · have hs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e₂.symm q :=
      (StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn e₂.open_target
        ((contMDiffOn_omega_and_symm h.2.2.2.1).2.mdifferentiableOn (by simp))).contMDiffAt
        (e₂.open_target.mem_nhds ht)
    refine ((contMDiff_steepStep_neckRadius hw hwm).contMDiffAt.comp q hs).congr_of_eventuallyEq ?_
    filter_upwards [e₂.open_target.mem_nhds ht] with x hx using indicator_of_mem hx _
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hK := isCompact_cutoffSupport hw hε h
    filter_upwards [hK.1.isClosed.isOpen_compl.mem_nhds (x := q) fun hq => ht (by
      obtain ⟨y, hy, rfl⟩ := hK.2 hq
      exact e₂.map_source ((mem_source_of_notMem hε h).2 hy))] with x hx
    exact steepCutoff_eq_zero hw hx

variable {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

omit [CompactSpace S] [CompactSpace T] in
/-- **A split path is built from the interpolation** by the step which is its cut-off. -/
theorem isJoinedPath_splitPath {χ : S' → ℝ} {σ : ℝ → ℝ}
    (hχ : ∀ y ∈ e₂.source, χ (e₂ y) = σ (neckRadius w y))
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin (d + 1) → ℂ) (Stab.splitPath (d := d) (outerPart e₁ hz hε)
      (isOpen_torusSide hw hε h) (disjoint_outerPart_torusSide hz hε h) χ J)) :
    IsJoinedPath z w ε (fun r => Scaling.scaledPath (fun _ _ => σ r) J) e₁ e₂
      (Stab.splitPath (outerPart e₁ hz hε) (isOpen_torusSide hw hε h)
        (disjoint_outerPart_torusSide hz hε h) χ J) := by
  set f := outerPart e₁ hz hε
  have hf := contMDiffOn_outerPart hz hε h
  set Φ := Stab.splitChart (d := d) f (isOpen_torusSide hw hε h)
    (disjoint_outerPart_torusSide hz hε h)
  refine ⟨hJ, fun s hs => ⟨fun p y τ hp hy v v₂ u hv => ?_, fun x' hx' v => ?_⟩⟩
  · -- the map of the product is the splitting after the quotient map and the map of the torus
    have hmap : (fun a : (Fin d → S) × T =>
        (SymmetricProductSpace.mk (joinTuple e₁ e₂ τ a) : SymmetricProductSpace S' (d + 1))) =
        Φ ∘ Prod.map (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) e₂ := by
      funext a
      show _ = appendPoint (SymmetricProductSpace.map f (SymmetricProductSpace.mk a.1), e₂ a.2)
      rw [map_mk, appendPoint_mk]
      refine ((mk_eq_mk_iff _ _).2 ⟨τ.trans (finSuccEquiv d).symm, funext fun i => ?_⟩).symm
      simp only [Function.comp_apply, Equiv.trans_apply, joinTuple]
      cases τ i <;> rfl
    have hys : y ∈ e₂.source := (mem_source_of_notMem hε h).2 hy
    have hsrc : ((SymmetricProductSpace.mk p, e₂ y) : SymmetricProductSpace S d × S') ∈ Φ.source :=
      (Stab.mem_splitChart_source f _ _).2 ⟨fun x hx => by
        obtain ⟨k, rfl⟩ := mem_points_mk.1 hx
        rw [outerPart_source hz hε h]
        exact hp k, mem_image_of_mem _ hy⟩
    have he₂ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e₂ y :=
      h.2.2.2.1.mdifferentiableAt (e₂.open_source.mem_nhds hys)
    have hΦ : HasMFDerivAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) Φ
        (SymmetricProductSpace.mk p, e₂ y) (Stab.splitDeriv f (isOpen_torusSide hw hε h)
          (disjoint_outerPart_torusSide hz hε h) (SymmetricProductSpace.mk p, e₂ y)) :=
      (((Stab.contMDiffOn_splitChart f _ _ hf.1 hf.2).mdifferentiableOn
        (by simp)).mdifferentiableAt (Φ.open_source.mem_nhds hsrc)).hasMFDerivAt
    have he₂r : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₂ y :=
      ((StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn e₂.open_source
        h.2.2.2.1).contMDiffAt (e₂.open_source.mem_nhds hys)).mdifferentiableAt (by simp)
    have hin : HasMFDerivAt ((ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ))
        ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ))
        (Prod.map (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) e₂) (p, y)
        ((mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
            SymmetricProductSpace.mk p).prodMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₂ y)) :=
      HasMFDerivAt.prodMap (p := (p, y))
        ((contMDiff_mk_real p).mdifferentiableAt one_ne_zero).hasMFDerivAt he₂r.hasMFDerivAt
    have hd : HasMFDerivAt ((ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ))
        𝓘(ℝ, Fin (d + 1) → ℂ)
        (fun a => SymmetricProductSpace.mk (joinTuple e₁ e₂ τ a)) (p, y) _ :=
      hmap.symm ▸ HasMFDerivAt.comp (p, y) hΦ hin
    rw [hd.mfderiv, congrFun hmap (p, y)]
    refine Eq.trans ?_ (Stab.splitPath_apply f _ _ hf.1 hf.2 s hsrc _ _).symm
    rw [hχ y hys]
    exact congrArg (Stab.splitDeriv f _ _ (SymmetricProductSpace.mk p, e₂ y))
      (Prod.ext hv (ModuliTransport.mfderiv_real_smul_I he₂ u))
  · refine Stab.splitPath_apply_of_eq f _ _ hf.1 hf.2 (fun ht => absurd ?_ hx') v
    have hsrc := (Stab.mem_splitChart_source f _ _).1 (Φ.map_target ht)
    have hval := Φ.right_inv ht
    obtain ⟨r, hr⟩ := mk_surjective (Φ.symm x').1
    obtain ⟨y, hy, hye⟩ := hsrc.2
    refine ⟨r, y, finSuccEquiv d, fun k => ?_, hy, ?_⟩
    · have := hsrc.1 (r k) (hr ▸ mem_points_mk.2 ⟨k, rfl⟩)
      rwa [outerPart_source hz hε h] at this
    · rw [← hval, Stab.splitChart_apply, ← hr, ← hye, map_mk, appendPoint_mk]
      refine congrArg SymmetricProductSpace.mk (funext fun i => ?_)
      refine Fin.cases ?_ (fun k => ?_) i <;> rfl

variable (J) in
/-- The path on the sum with the steep step. -/
def steepPath : ℝ → ∀ x : SymmetricProductSpace S' (d + 1),
    TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x :=
  Stab.splitPath (outerPart e₁ hz hε) (isOpen_torusSide hw hε h)
    (disjoint_outerPart_torusSide hz hε h) (steepCutoff w e₂) J

/-- The path with the steep step is built from the interpolation. -/
theorem isJoinedPath_steepPath (hwm : w ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω T)
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
    (hVK : ∀ x : SymmetricProductSpace S d,
      (∃ a ∈ points x, a ∈ z.symm '' ball 0 1) → x ∈ V)
    (hg : ∀ (p : S) (v u : ℂ), g.inner p (Complex.I * v) (Complex.I * u) = g.inner p v u)
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) :
    IsJoinedPath z w ε (fun r => Scaling.scaledPath (fun _ _ => steepStep r) J) e₁ e₂
      (steepPath hz hw hε h J) := by
  have hf := contMDiffOn_outerPart hz hε h
  refine isJoinedPath_splitPath hz hw hε h (fun y hy => ?_)
    (Stab.isAlmostComplexPath_splitPath _ _ _ hf.1 hf.2 (isCompact_compl_ball hz hε h).1
      (isCompact_compl_ball hz hε h).2 (isCompact_cutoffSupport hw hε h).1
      (isCompact_cutoffSupport hw hε h).2 hV (fun x ⟨a, ha, hn⟩ => hVK x ⟨a, ha, not_not.1 hn⟩) hg
      hJ (contMDiff_steepCutoff hw hε h hwm) (fun q => ?_) fun _ hq => steepCutoff_eq_zero hw hq)
  · rw [steepCutoff, indicator_of_mem (e₂.map_source hy), e₂.left_inv hy]
  · by_cases ht : q ∈ e₂.target
    · rw [steepCutoff, indicator_of_mem ht]
      exact radiusStep_mem_Icc _
    · rw [steepCutoff, indicator_of_notMem ht]
      exact left_mem_Icc.2 zero_le_one

end Sum

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}
  {z : OpenPartialHomeomorph D.Surface ℂ} (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface)
  (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
  (hdisj : Disjoint (z.symm '' closedBall 0 1)
    ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint}))
  (hnear : ∀ p : Fin (D.genus + 1 - 1) → D.Surface,
    (∃ k, p k ∈ z.symm '' closedBall 0 1) → SymmetricProductSpace.mk p ∈ D.nearDiagonal)
  {J : D.StructurePath}
  (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)

include hJ in
/-- The interpolation by the steep step is smooth. -/
theorem contMDiffOn_steepInterpolation :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ).tangent)
      𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ).tangent ∞
      (fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
          (SymmetricProductSpace D.Surface (D.genus + 1 - 1)) =>
        (⟨a.2.1, interpolation D J (4 * a.1.1 - 3) a.1.2 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
            (SymmetricProductSpace D.Surface (D.genus + 1 - 1))))
      ((univ ×ˢ Icc (0 : ℝ) 1) ×ˢ univ) := by
  have hstep : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => (4 * p.1 - 3, p.2)) :=
    ((ContDiff.contMDiff (by fun_prop : ContDiff ℝ ∞ fun r : ℝ => 4 * r - 3)).comp
      contMDiff_fst).prodMk contMDiff_snd
  have hmap : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ).tangent)
      ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ).tangent) ∞
      (fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
          (SymmetricProductSpace D.Surface (D.genus + 1 - 1)) => ((4 * a.1.1 - 3, a.1.2), a.2)) :=
    (hstep.comp contMDiff_fst).prodMk contMDiff_snd
  exact (contMDiffOn_interpolation hJ).comp hmap.contMDiffOn
    fun a ha => ⟨⟨mem_univ _, ha.1.2⟩, mem_univ _⟩

/-- A connected sum with the torus of two angles at the centre of the chart `z`. -/
structure TorusNeckSum {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    (z : OpenPartialHomeomorph S ℂ) (ε : ℝ) where
  /-- The surface. -/
  Sum : Type
  [topology : TopologicalSpace Sum]
  [chartedSpace : ChartedSpace ℂ Sum]
  [riemannSurface : RiemannSurface Sum]
  [nonempty : Nonempty Sum]
  /-- The map of the given surface. -/
  oldPart : OpenPartialHomeomorph S Sum
  /-- The map of the torus. -/
  newPart : OpenPartialHomeomorph AngleTorus Sum
  isPlumbing : IsPlumbing z torusCoordinate ε oldPart newPart

attribute [local instance] TorusNeckSum.topology TorusNeckSum.chartedSpace
  TorusNeckSum.riemannSurface TorusNeckSum.nonempty

/-- The connected sum for a neck parameter. -/
def torusNeckSum (ε : Ioo (0 : ℝ) (1 / 4)) : TorusNeckSum z ε.1 :=
  Classical.choice <| by
    obtain ⟨A, _, _, _, _, e₁, e₂, h⟩ := exists_torusSum hzm hz ε
    exact ⟨{ Sum := A, oldPart := e₁, newPart := e₂, isPlumbing := h }⟩

/-- **The datum at a disc with a steep step.** -/
def steepDatum : StabilisationDatum D J :=
  { datum hzm hz hdisj hnear hJ with
    interp := fun r => interpolation D J (4 * r - 3)
    contMDiffOn_interp := contMDiffOn_steepInterpolation hJ
    isNearlySymmetric_interp := fun r => isNearlySymmetricPathFor_interpolation hJ _
    interp_of_one_le := fun r hr s hs => interpolation_of_one_le hJ (by linarith) hs
    interp_of_le_half := fun r hr s _ => interpolation_of_le_half (by linarith) s
    ConnectedSum := fun ε => (torusNeckSum hzm hz ε).Sum
    sumTopology := fun ε => (torusNeckSum hzm hz ε).topology
    sumChartedSpace := fun ε => (torusNeckSum hzm hz ε).chartedSpace
    sumRiemannSurface := fun ε => (torusNeckSum hzm hz ε).riemannSurface
    nonemptyConnectedSum := fun ε => (torusNeckSum hzm hz ε).nonempty
    oldPart := fun ε => (torusNeckSum hzm hz ε).oldPart
    newPart := fun ε => (torusNeckSum hzm hz ε).newPart
    isPlumbing := fun ε => (torusNeckSum hzm hz ε).isPlumbing
    path := fun ε =>
      have := compactSpace_surface D
      steepPath hz closedBall_subset_target ε.2 (torusNeckSum hzm hz ε).isPlumbing J
    isJoinedPath := fun ε =>
      have := compactSpace_surface D
      isJoinedPath_steepPath hz closedBall_subset_target ε.2 (torusNeckSum hzm hz ε).isPlumbing
        (IsManifold.chart_mem_maximalAtlas (AngleTorus.mk 1 1)) (diag_subset_and_hermitian D).1
        (mem_nearDiagonal_of_points hnear) (diag_subset_and_hermitian D).2 hJ }

end FurtherTheory.FloerNaturality.Placement

end
