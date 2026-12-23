/-
The path of a stretched stabilisation on the symmetric product of a connected sum.
-/
import Canon.FloerAnalysis.Naturality.Stabilisation
import Canon.Lemmas.FloerTheory.Naturality.StageEdges.Interpolation
import Canon.Lemmas.FloerAnalysis.Stab.SplitPath
import Canon.Lemmas.RiemannSurface.InverseHolomorphic
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic

/-!
# The joined path of a neck

On a connected sum glued by `z w = ε`, `ε < 1/4`, the tuples with one point in the second summand
and the others in the first, all off the discs of radius `√ε`, form a product.  A nearly
symmetric path of the first summand, scaled towards `i` by the step in the radius of the point of
the second summand, times `i`, and `i` outside the product, is the path built from the
interpolation.

## Main definitions

* `FloerTheory.StageEdges.joinedPath`: the path.

## Main results

* `FloerTheory.StageEdges.isJoinedPath_joinedPath`: it is the path built from the interpolation.
* `FloerTheory.StageEdges.isNearlySymmetricPathFor_joinedPath`: it is nearly symmetric.
-/

open scoped Manifold ContDiff
open Set Metric Topology Filter HeegaardFloer FloerAnalysis SymmetricProductSpace

noncomputable section

namespace FloerTheory.StageEdges

variable {S T S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] [CompactSpace T]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {z : OpenPartialHomeomorph S ℂ} {w : OpenPartialHomeomorph T ℂ} {ε : ℝ}
  {e₁ : OpenPartialHomeomorph S S'} {e₂ : OpenPartialHomeomorph T S'}
  (hz : closedBall (0 : ℂ) 1 ⊆ z.target) (hw : closedBall (0 : ℂ) 1 ⊆ w.target)
  (hε : ε ∈ Ioo (0 : ℝ) (1 / 4)) (h : IsPlumbing z w ε e₁ e₂)

include hε in
/-- The radius `√ε` is less than one half. -/
theorem sqrt_lt_half : Real.sqrt ε < 1 / 2 :=
  (Real.sqrt_lt' (by norm_num)).2 (by linarith [hε.2])

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [CompactSpace S] in
/-- The coordinate of a point of a disc of the chart. -/
theorem norm_le_of_mem_image {c : OpenPartialHomeomorph S ℂ}
    (hc : closedBall (0 : ℂ) 1 ⊆ c.target) {r : ℝ} (hr : r ≤ 1) {x : S}
    (hx : x ∈ c.symm '' closedBall 0 r) : ‖c x‖ ≤ r := by
  obtain ⟨a, ha, rfl⟩ := hx
  rw [c.right_inv (hc (closedBall_subset_closedBall hr ha))]
  exact mem_closedBall_zero_iff.1 ha

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [CompactSpace S] in
/-- The complement of a closed disc of a chart is open. -/
theorem isOpen_compl_disc [T2Space S] {c : OpenPartialHomeomorph S ℂ}
    (hc : closedBall (0 : ℂ) 1 ⊆ c.target) {r : ℝ} (hr : r ≤ 1) :
    IsOpen (c.symm '' closedBall 0 r)ᶜ :=
  ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn (c.continuousOn_symm.mono
    ((closedBall_subset_closedBall hr).trans hc))).isClosed.isOpen_compl

variable (e₁) in
/-- The first summand without the disc of radius `√ε`, mapped into the sum. -/
def outerPart : OpenPartialHomeomorph S S' :=
  e₁.restrOpen (z.symm '' closedBall 0 (Real.sqrt ε))ᶜ
    (isOpen_compl_disc hz (by linarith [sqrt_lt_half hε]))

variable (w e₂ ε) in
/-- The second summand without the disc of radius `√ε`, in the sum. -/
def torusSide : Set S' := e₂ '' (w.symm '' closedBall 0 (Real.sqrt ε))ᶜ

variable (w e₂) in
/-- The step in the radius of the second summand, on the sum, zero elsewhere. -/
def neckCutoff : S' → ℝ :=
  e₂.target.indicator fun q => radiusStep (neckRadius w (e₂.symm q))

omit [RiemannSurface S] [Nonempty S] [CompactSpace S] [RiemannSurface T] [CompactSpace T]
  [RiemannSurface S'] [Nonempty S'] in
include hε h in
/-- Points off the disc of radius `√ε` are in the domains of the maps into the sum. -/
theorem mem_source_of_notMem :
    (z.symm '' closedBall 0 (Real.sqrt ε))ᶜ ⊆ e₁.source ∧
      (w.symm '' closedBall 0 (Real.sqrt ε))ᶜ ⊆ e₂.source := by
  have hle : ε ≤ Real.sqrt ε :=
    Real.le_sqrt_of_sq_le (by nlinarith [hε.1, hε.2])
  exact ⟨h.1.symm ▸ compl_subset_compl.2 (image_mono (closedBall_subset_closedBall hle)),
    h.2.1.symm ▸ compl_subset_compl.2 (image_mono (closedBall_subset_closedBall hle))⟩

omit [Nonempty S] [CompactSpace S] [RiemannSurface T] [CompactSpace T] [RiemannSurface S']
  [Nonempty S'] in
include h in
/-- The domain of the first part of the product. -/
theorem outerPart_source :
    (outerPart e₁ hz hε).source = (z.symm '' closedBall 0 (Real.sqrt ε))ᶜ :=
  inter_eq_right.2 (mem_source_of_notMem hε h).1

omit [RiemannSurface S] [Nonempty S] [CompactSpace S] [CompactSpace T] [RiemannSurface S']
  [Nonempty S'] in
include hw hε h in
/-- The second side of the product is open. -/
theorem isOpen_torusSide : IsOpen (torusSide w ε e₂) :=
  e₂.isOpen_image_of_subset_source (isOpen_compl_disc hw (by linarith [sqrt_lt_half hε]))
    (mem_source_of_notMem hε h).2

omit [Nonempty S] [CompactSpace S] [RiemannSurface T] [CompactSpace T] [RiemannSurface S']
  [Nonempty S'] in
include hz hε h in
/-- The two sides of the product are disjoint. -/
theorem disjoint_outerPart_torusSide :
    Disjoint (outerPart e₁ hz hε).target (torusSide w ε e₂) := by
  rw [disjoint_left]
  rintro q hq ⟨y, hy, hye⟩
  have hx := (outerPart e₁ hz hε).map_target hq
  have hxq : e₁ ((outerPart e₁ hz hε).symm q) = q := (outerPart e₁ hz hε).right_inv hq
  generalize (outerPart e₁ hz hε).symm q = x at hx hxq
  rw [outerPart_source hz hε h] at hx
  obtain ⟨hxs, hys, -, hprod⟩ := (h.2.2.2.2.2 x ((mem_source_of_notMem hε h).1 hx) y
    ((mem_source_of_notMem hε h).2 hy)).1 (hxq.trans hye.symm)
  have h1 : Real.sqrt ε < ‖z x‖ := not_le.1 fun hn =>
    hx ⟨z x, mem_closedBall_zero_iff.2 hn, z.left_inv hxs⟩
  have h2 : Real.sqrt ε < ‖w y‖ := not_le.1 fun hn =>
    hy ⟨w y, mem_closedBall_zero_iff.2 hn, w.left_inv hys⟩
  have h3 := congrArg norm hprod
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1.le] at h3
  nlinarith [Real.mul_self_sqrt hε.1.le, Real.sqrt_nonneg ε]

omit [Nonempty S] [CompactSpace S] [Nonempty S'] in
/-- A holomorphic open partial homeomorphism is analytic with analytic inverse. -/
theorem contMDiffOn_omega_and_symm {e : OpenPartialHomeomorph S S'}
    (he : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source ∧ ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target :=
  ⟨StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn e.open_source he,
    StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn e.open_target
      (RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn e.open_source e.open_target he
        e.bijOn ⟨fun _ hx => e.left_inv hx, fun _ hy => e.right_inv hy⟩ e.continuousOn_symm)⟩

omit [Nonempty S] [CompactSpace S] [RiemannSurface T] [CompactSpace T] [Nonempty S'] in
include h in
/-- The first part of the product is analytic with analytic inverse. -/
theorem contMDiffOn_outerPart :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (outerPart e₁ hz hε) (outerPart e₁ hz hε).source ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (outerPart e₁ hz hε).symm (outerPart e₁ hz hε).target :=
  contMDiffOn_omega_and_symm (h.2.2.1.mono inter_subset_left)

omit [ChartedSpace ℂ T] [RiemannSurface T] [CompactSpace T] in
include hw in
/-- Off the open half disc the step in the radius is the step of the coordinate; the step is
zero in the closed half disc. -/
theorem radiusStep_neckRadius (y : T) :
    (y ∈ w.source → radiusStep (neckRadius w y) = radiusStep ‖w y‖) ∧
      (y ∈ w.symm '' closedBall 0 (1 / 2) → radiusStep (neckRadius w y) = 0) := by
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · by_cases hd : y ∈ w.symm '' closedBall 0 1
    · rw [neckRadius, if_pos hd]
    · rw [neckRadius, if_neg hd, radiusStep_of_one_le le_rfl, radiusStep_of_one_le]
      exact (not_le.1 fun hn => hd ⟨w y, mem_closedBall_zero_iff.2 hn, w.left_inv hy⟩).le
  · rw [neckRadius, if_pos (image_mono (closedBall_subset_closedBall (by norm_num)) hy)]
    exact radiusStep_of_le_half (norm_le_of_mem_image hw (by norm_num) hy)

variable (w e₂) in
/-- The compact part of the second side where the step is not zero. -/
def cutoffSupport : Set S' := e₂ '' (w.symm '' ball 0 (1 / 2))ᶜ

omit [RiemannSurface S] [Nonempty S] [CompactSpace S] [RiemannSurface T] [RiemannSurface S']
  [Nonempty S'] in
include hw hε h in
/-- The support of the step is a compact subset of the second side. -/
theorem isCompact_cutoffSupport :
    IsCompact (cutoffSupport w e₂) ∧ cutoffSupport w e₂ ⊆ torusSide w ε e₂ := by
  have hsub : (w.symm '' ball 0 (1 / 2))ᶜ ⊆ (w.symm '' closedBall 0 (Real.sqrt ε))ᶜ :=
    compl_subset_compl.2 (image_mono (closedBall_subset_ball (sqrt_lt_half hε)))
  refine ⟨?_, image_mono hsub⟩
  refine IsCompact.image_of_continuousOn (IsClosed.isCompact ?_)
    (e₂.continuousOn.mono (hsub.trans (mem_source_of_notMem hε h).2))
  exact (w.isOpen_image_symm_of_subset_target isOpen_ball
    ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))).trans hw)
    ).isClosed_compl

omit [ChartedSpace ℂ T] [RiemannSurface T] [CompactSpace T] [ChartedSpace ℂ S']
  [RiemannSurface S'] [Nonempty S'] in
include hw in
/-- Off its support the step is zero. -/
theorem neckCutoff_eq_zero {q : S'} (hq : q ∉ cutoffSupport w e₂) : neckCutoff w e₂ q = 0 := by
  by_cases ht : q ∈ e₂.target
  · rw [neckCutoff, indicator_of_mem ht]
    refine (radiusStep_neckRadius hw _).2 (image_mono ball_subset_closedBall ?_)
    exact not_not.1 fun hn => hq ⟨_, hn, e₂.right_inv ht⟩
  · exact indicator_of_notMem ht _

omit [ChartedSpace ℂ T] [RiemannSurface T] [CompactSpace T] [ChartedSpace ℂ S']
  [RiemannSurface S'] [Nonempty S'] in
/-- The step lies between zero and one. -/
theorem neckCutoff_mem_Icc (q : S') : neckCutoff w e₂ q ∈ Icc (0 : ℝ) 1 := by
  by_cases ht : q ∈ e₂.target
  · rw [neckCutoff, indicator_of_mem ht]
    exact radiusStep_mem_Icc _
  · rw [neckCutoff, indicator_of_notMem ht]
    exact left_mem_Icc.2 zero_le_one

variable (hwm : w ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω T)

omit [CompactSpace T] in
include hw hwm in
/-- On the second summand the step in the radius is smooth. -/
theorem contMDiff_radiusStep_neckRadius :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ fun y => radiusStep (neckRadius w y) := by
  have hnorm : ContDiff ℝ ∞ fun a : ℂ => radiusStep ‖a‖ := by
    rw [contDiff_iff_contDiffAt]
    intro a
    by_cases ha : a = 0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds a (by norm_num : (0 : ℝ) < 1 / 2)] with b hb
      exact radiusStep_of_le_half (le_of_lt (by simpa [ha] using hb))
    · exact contDiff_radiusStep.contDiffAt.comp a (contDiffAt_norm ℝ ha)
  intro y
  by_cases hy : y ∈ w.source
  · have hwr : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ w w.source :=
      StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn w.open_source
        ((contMDiffOn_of_mem_maximalAtlas hwm).mdifferentiableOn (by simp))
    refine (hnorm.contMDiff.contMDiffAt.comp y
      (hwr.contMDiffAt (w.open_source.mem_nhds hy))).congr_of_eventuallyEq ?_
    filter_upwards [w.open_source.mem_nhds hy] with x hx
    exact (radiusStep_neckRadius hw x).1 hx
  · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_compl_disc hw le_rfl).mem_nhds (x := y) fun hd => hy (by
      obtain ⟨a, ha, rfl⟩ := hd
      exact w.map_target (hw ha))] with x hx
    rw [neckRadius, if_neg hx, radiusStep_of_one_le le_rfl]

omit [RiemannSurface S] [Nonempty S] [CompactSpace S] [Nonempty S'] in
include hw hε h hwm in
/-- The step on the sum is smooth. -/
theorem contMDiff_neckCutoff : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (neckCutoff w e₂) := by
  intro q
  by_cases ht : q ∈ e₂.target
  · have hs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e₂.symm q :=
      (StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn e₂.open_target
        ((contMDiffOn_omega_and_symm h.2.2.2.1).2.mdifferentiableOn (by simp))).contMDiffAt
        (e₂.open_target.mem_nhds ht)
    refine ((contMDiff_radiusStep_neckRadius hw hwm).contMDiffAt.comp q hs).congr_of_eventuallyEq ?_
    filter_upwards [e₂.open_target.mem_nhds ht] with x hx
    exact indicator_of_mem hx _
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hK := isCompact_cutoffSupport hw hε h
    filter_upwards [hK.1.isClosed.isOpen_compl.mem_nhds (x := q) fun hq => ht (by
      obtain ⟨y, hy, rfl⟩ := hK.2 hq
      exact e₂.map_source ((mem_source_of_notMem hε h).2 hy))] with x hx
    exact neckCutoff_eq_zero hw hx

variable {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

variable (J) in
/-- The path on the sum: the product of the scaled path with `i` on the product region. -/
def joinedPath : ℝ → ∀ x : SymmetricProductSpace S' (d + 1),
    TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x :=
  Stab.splitPath (outerPart e₁ hz hε) (isOpen_torusSide hw hε h)
    (disjoint_outerPart_torusSide hz hε h) (neckCutoff w e₂) J

variable (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
  (hVK : ∀ x : SymmetricProductSpace S d,
    (∃ a ∈ points x, a ∈ z.symm '' ball 0 1) → x ∈ V)
  (hg : ∀ (p : S) (v u : ℂ), g.inner p (Complex.I * v) (Complex.I * u) = g.inner p v u)
  (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)

omit [Nonempty S] [RiemannSurface T] [CompactSpace T] [RiemannSurface S'] [Nonempty S'] in
include hz hε h in
/-- The first summand off the open unit disc is a compact part of the first side. -/
theorem isCompact_compl_ball :
    IsCompact (z.symm '' ball 0 1)ᶜ ∧ (z.symm '' ball 0 1)ᶜ ⊆ (outerPart e₁ hz hε).source := by
  refine ⟨(z.isOpen_image_symm_of_subset_target isOpen_ball
    (ball_subset_closedBall.trans hz)).isClosed_compl.isCompact, ?_⟩
  rw [outerPart_source hz hε h]
  exact compl_subset_compl.2
    (image_mono (closedBall_subset_ball (by linarith [sqrt_lt_half hε])))

include hV hVK hg hJ hwm in
/-- **The path is nearly symmetric** for the Hermitian metrics of the sum that agree with that of
the first summand off the disc. -/
theorem isNearlySymmetricPathFor_joinedPath
    {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg' : ∀ (p : S') (v u : ℂ), g'.inner p (Complex.I * v) (Complex.I * u) = g'.inner p v u)
    (hgf : ∀ x ∈ (z.symm '' ball 0 1)ᶜ, ∀ v u : ℂ,
      g'.inner (e₁ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₁ x v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₁ x u) =
        g.inner x v u) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk
      (Stab.splitNearDiagonal (outerPart e₁ hz hε) (isOpen_torusSide hw hε h)
        (disjoint_outerPart_torusSide hz hε h) (z.symm '' ball 0 1)ᶜ (cutoffSupport w e₂) V)
      g' (joinedPath hz hw hε h J) :=
  Stab.isNearlySymmetricPathFor_splitPath _ _ _ (contMDiffOn_outerPart hz hε h).1
    (contMDiffOn_outerPart hz hε h).2 (isCompact_compl_ball hz hε h).1
    (isCompact_compl_ball hz hε h).2 (isCompact_cutoffSupport hw hε h).1
    (isCompact_cutoffSupport hw hε h).2 hV
    (fun x ⟨a, ha, hn⟩ => hVK x ⟨a, ha, not_not.1 hn⟩) hg hJ (contMDiff_neckCutoff hw hε h hwm)
    neckCutoff_mem_Icc (fun _ hq => neckCutoff_eq_zero hw hq) hg' hgf

include hV hVK hg hJ hwm in
/-- **The path is the one built from the interpolation.** -/
theorem isJoinedPath_joinedPath :
    IsJoinedPath z w ε (fun r => Scaling.scaledPath (fun _ _ => radiusStep r) J) e₁ e₂
      (joinedPath hz hw hε h J) := by
  set f := outerPart e₁ hz hε
  have hf := contMDiffOn_outerPart hz hε h
  refine ⟨Stab.isAlmostComplexPath_splitPath _ _ _ hf.1 hf.2 (isCompact_compl_ball hz hε h).1
    (isCompact_compl_ball hz hε h).2 (isCompact_cutoffSupport hw hε h).1
    (isCompact_cutoffSupport hw hε h).2 hV
    (fun x ⟨a, ha, hn⟩ => hVK x ⟨a, ha, not_not.1 hn⟩) hg hJ (contMDiff_neckCutoff hw hε h hwm)
    neckCutoff_mem_Icc (fun _ hq => neckCutoff_eq_zero hw hq), fun s hs => ⟨?_, ?_⟩⟩
  · intro p y σ hp hy v v₂ u hv
    set Φ := Stab.splitChart (d := d) f (isOpen_torusSide hw hε h)
      (disjoint_outerPart_torusSide hz hε h)
    -- the map of the product is the splitting after the quotient map and the map of the summand
    have hmap : (fun a : (Fin d → S) × T =>
        (SymmetricProductSpace.mk (joinTuple e₁ e₂ σ a) : SymmetricProductSpace S' (d + 1))) =
        Φ ∘ Prod.map (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) e₂ := by
      funext a
      show _ = appendPoint (SymmetricProductSpace.map f (SymmetricProductSpace.mk a.1), e₂ a.2)
      rw [map_mk, appendPoint_mk]
      refine ((mk_eq_mk_iff _ _).2 ⟨σ.trans (finSuccEquiv d).symm, funext fun i => ?_⟩).symm
      simp only [Function.comp_apply, Equiv.trans_apply, joinTuple]
      cases σ i <;> rfl
    have hys : y ∈ e₂.source := (mem_source_of_notMem hε h).2 hy
    have hsrc : ((SymmetricProductSpace.mk p, e₂ y) : SymmetricProductSpace S d × S') ∈
        Φ.source := (Stab.mem_splitChart_source f _ _).2 ⟨fun x hx => by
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
        (fun a => SymmetricProductSpace.mk (joinTuple e₁ e₂ σ a)) (p, y) _ :=
      hmap.symm ▸ HasMFDerivAt.comp (p, y) hΦ hin
    rw [hd.mfderiv, congrFun hmap (p, y)]
    have hχ : neckCutoff w e₂ (e₂ y) = radiusStep (neckRadius w y) := by
      rw [neckCutoff, indicator_of_mem (e₂.map_source hys), e₂.left_inv hys]
    refine Eq.trans ?_ (Stab.splitPath_apply f _ _ hf.1 hf.2 s hsrc _ _).symm
    rw [hχ]
    exact congrArg (Stab.splitDeriv f _ _ (SymmetricProductSpace.mk p, e₂ y))
      (Prod.ext hv (ModuliTransport.mfderiv_real_smul_I he₂ u))
  · intro x' hx' v
    refine Stab.splitPath_apply_of_eq f _ _ hf.1 hf.2 (fun ht => absurd ?_ hx') v
    have hsrc := (Stab.mem_splitChart_source f _ _).1 ((Stab.splitChart f _ _).map_target ht)
    have hval := (Stab.splitChart f _ _).right_inv ht
    obtain ⟨r, hr⟩ := mk_surjective ((Stab.splitChart f _ _).symm x').1
    obtain ⟨y, hy, hye⟩ := hsrc.2
    refine ⟨r, y, finSuccEquiv d, fun k => ?_, hy, ?_⟩
    · have := hsrc.1 (r k) (hr ▸ mem_points_mk.2 ⟨k, rfl⟩)
      rwa [outerPart_source hz hε h] at this
    · rw [← hval, Stab.splitChart_apply, ← hr, ← hye, map_mk, appendPoint_mk]
      refine congrArg SymmetricProductSpace.mk (funext fun i => ?_)
      refine Fin.cases ?_ (fun k => ?_) i <;> rfl

end FloerTheory.StageEdges

end
