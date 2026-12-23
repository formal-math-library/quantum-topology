/-
The split link with its arc has a model singular connection.
-/
import Canon.Lemmas.InstantonFloer.Admissible
import Canon.Lemmas.InstantonFloer.Gauge
import Canon.Lemmas.InstantonFloer.HopfModel.Exists
import Canon.Lemmas.InstantonFloer.SplitLink.Chart
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A model singular connection of the split link with its arc

The connection `SingularInstanton.splitModel` is the pullback of the Hopf model along
`SingularInstanton.splitChart`, multiplied by a smooth function that is `1` near the link and
the arc and `0` near the further zeros of the chart.  The image of a small disc transverse to
the link or the arc, projected to the sphere, is a disc transverse to the Hopf link or its arc,
so `IsSingularModel splitArcLink splitModel`.
-/

open scoped Quaternion ContDiff Topology Real Manifold
open Metric Filter

noncomputable section

namespace SingularInstanton

/-- Two connections that take the same values along two loops have the same holonomy. -/
theorem holonomyAround_eq_of_alongCurve {A A' : Form} {c c' : ℝ → ℍ[ℝ]}
    (h : ∀ τ, alongCurve A c τ = alongCurve A' c' τ) :
    holonomyAround A c = holonomyAround A' c' := by
  have h' : alongCurve A c = alongCurve A' c' := funext h
  unfold holonomyAround transport IsTransport
  generalize alongCurve A c = α at h'
  subst h'
  rfl

/-- There is a smooth function that is `1` near the link and the arc and `0` near the further
zeros of the chart. -/
theorem exists_splitBump : ∃ χ : ℍ[ℝ] → ℝ, ContDiff ℝ ∞ χ ∧
    (∀ᶠ x in 𝓝ˢ splitBad, χ x = 0) ∧ ∀ᶠ x in 𝓝ˢ splitArcLink.singularSet, χ x = 1 := by
  obtain ⟨f, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℍ[ℝ]) (n := (⊤ : ℕ∞))
    isClosed_splitBad splitArcLink.isClosed_singularSet disjoint_splitBad.symm
  exact ⟨f, f.contMDiff.contDiff, h0, h1⟩

/-- The smooth cut-off. -/
def splitBump : ℍ[ℝ] → ℝ := Classical.choose exists_splitBump

/-- The properties of the cut-off. -/
theorem splitBump_spec : ContDiff ℝ ∞ splitBump ∧ (∀ᶠ x in 𝓝ˢ splitBad, splitBump x = 0) ∧
    ∀ᶠ x in 𝓝ˢ splitArcLink.singularSet, splitBump x = 1 :=
  Classical.choose_spec exists_splitBump

/-- The model connection of the split link with its arc. -/
def splitModel : Form := fun a x => splitBump x • pullModel splitChart a x

/-- The model has imaginary values. -/
theorem re_splitModel (a : Fin 3) (x : ℍ[ℝ]) : (splitModel a x).re = 0 := by
  simp [splitModel, re_pullModel]

/-- The model is smooth at the points of the complement. -/
theorem contDiffAt_splitModel {x : ℍ[ℝ]} (hx : x ∈ splitArcLink.complement) (a : Fin 3) :
    ContDiffAt ℝ ∞ (splitModel a) x := by
  by_cases hb : x ∈ splitBad
  · refine (contDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_nhdsSet_iff_forall.1 splitBump_spec.2.1 x hb] with y hy
    simp [splitModel, hy]
  · exact splitBump_spec.1.contDiffAt.smul
      (contDiffAt_pullModel contDiff_splitChart (splitChart_mem_twoCone hx hb) a)

/-- The model is smooth on the complement. -/
theorem smoothOn_splitModel (a : Fin 3) : SmoothOn (splitModel a) splitArcLink.complement := by
  intro y hy
  have hy0 : y ≠ 0 := fun h => by simp [h, ArcLink.complement] at hy
  have hn : ContDiffAt ℝ ∞ (fun z : ℍ[ℝ] => ‖z‖⁻¹ • z) y :=
    ((contDiffAt_norm ℝ hy0).inv (norm_ne_zero_iff.2 hy0)).smul contDiffAt_id
  have he : ‖y‖⁻¹ • y ∈ splitArcLink.complement := hy
  exact (ContDiffAt.comp (g := splitModel a) (f := fun z : ℍ[ℝ] => ‖z‖⁻¹ • z) y
    (contDiffAt_splitModel he a) hn).contDiffWithinAt

/-- Where the cut-off is `1` on the complement the chart takes values in the domain. -/
theorem splitChart_mem_twoCone_of_bump {x : ℍ[ℝ]} (hx : x ∈ splitArcLink.complement)
    (h1 : splitBump x = 1) : splitChart x ∈ twoCone :=
  splitChart_mem_twoCone hx fun hb => by
    simpa [h1] using splitBump_spec.2.1.self_of_nhdsSet x hb

/-- The model is flat where the cut-off is `1` nearby. -/
theorem curvatureForm_splitModel {x : ℍ[ℝ]} (hx : x ∈ splitArcLink.complement)
    (h1 : ∀ᶠ y in 𝓝 x, splitBump y = 1) (a : Fin 3) : curvatureForm splitModel a x = 0 := by
  have he : ∀ b, splitModel b =ᶠ[𝓝 x] pullModel splitChart b := fun b => by
    filter_upwards [h1] with y hy
    simp [splitModel, hy]
  rw [← curvatureForm_pullModel contDiff_splitChart
    (splitChart_mem_twoCone_of_bump hx h1.self_of_nhds) a]
  simp only [curvatureForm, frameDeriv_congr_of_eventuallyEq _ (he _), (he _).self_of_nhds]

/-- The radial projection of the image of the chart. -/
def chartPoint (x : ℍ[ℝ]) : ℍ[ℝ] := ‖ofCoordPair (splitChart x)‖⁻¹ • ofCoordPair (splitChart x)

/-- The image of the chart is a smooth function. -/
theorem contDiff_ofCoordPair_splitChart : ContDiff ℝ ∞ fun x => ofCoordPair (splitChart x) := by
  have h := contDiff_splitChart
  unfold ofCoordPair
  exact ((((Complex.reCLM.contDiff.comp h.fst).smul contDiff_const).add
    ((Complex.imCLM.contDiff.comp h.fst).smul contDiff_const)).add
    ((Complex.reCLM.contDiff.comp h.snd).smul contDiff_const)).add
    ((Complex.imCLM.contDiff.comp h.snd).smul contDiff_const)

/-- A point of the sphere where the cut-off is `1` has a non-zero image. -/
theorem ofCoordPair_splitChart_ne_zero_of_bump {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (h1 : splitBump x = 1) : ofCoordPair (splitChart x) ≠ 0 := by
  by_cases hs : x ∈ splitArcLink.singularSet
  · exact ofCoordPair_splitChart_ne_zero hs
  · intro h
    have h' := congrArg coordPair h
    rw [coordPair_ofCoordPair, map_zero] at h'
    exact (splitChart_mem_twoCone_of_bump ⟨hx, hs⟩ h1).1 (by rw [h']; rfl)

/-- A disc of the split link: smooth, on the sphere, where the cut-off is `1`, meeting the link
and the arc at most at its centre. -/
structure IsSplitDisc (δ : EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]) : Prop where
  /-- The disc is smooth. -/
  contDiff : ContDiff ℝ ∞ δ
  /-- The disc lies on the unit sphere. -/
  norm_eq : ∀ y, ‖y‖ ≤ 1 → ‖δ y‖ = 1
  /-- On the disc the cut-off is `1`. -/
  bump_eq : ∀ y, ‖y‖ ≤ 1 → splitBump (δ y) = 1
  /-- Off its centre the disc lies in the complement. -/
  notMem : ∀ y, ‖y‖ ≤ 1 → y ≠ 0 → δ y ∉ splitArcLink.singularSet

variable {δ : EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]}

/-- A smooth extension of the image of the disc is a disc of the Hopf link, with the same
holonomy around its boundary. -/
theorem IsSplitDisc.exists_hopfDisc (hδ : IsSplitDisc δ) :
    ∃ δ', IsHopfDisc δ' ∧ δ' =ᶠ[𝓝 0] (fun y => chartPoint (δ y)) ∧
      holonomyAround splitModel (fun τ => δ !₂[Real.cos τ, Real.sin τ]) =
        holonomyAround hopfModel fun τ => δ' !₂[Real.cos τ, Real.sin τ] := by
  set q : EuclideanSpace ℝ (Fin 2) → ℍ[ℝ] := fun y => ofCoordPair (splitChart (δ y))
  have hq : ContDiff ℝ ∞ q := contDiff_ofCoordPair_splitChart.comp hδ.contDiff
  have hne : ∀ y, ‖y‖ ≤ 1 → q y ≠ 0 := fun y hy =>
    ofCoordPair_splitChart_ne_zero_of_bump (hδ.norm_eq y hy) (hδ.bump_eq y hy)
  obtain ⟨φ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (n := (⊤ : ℕ∞)) (isClosed_eq hq.continuous continuous_const)
    (isClosed_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (ε := 1))
    (Set.disjoint_left.2 fun y hy hy' => hne y (mem_closedBall_zero_iff.1 hy') hy)
  set δ' : EuclideanSpace ℝ (Fin 2) → ℍ[ℝ] := fun y => φ y • chartPoint (δ y)
  have hφ1 : ∀ y, ‖y‖ ≤ 1 → δ' y = chartPoint (δ y) := fun y hy => by
    simp [δ', show φ y = 1 from h1.self_of_nhdsSet y (mem_closedBall_zero_iff.2 hy)]
  have hcomp : ∀ y, ‖y‖ ≤ 1 → y ≠ 0 → splitChart (δ y) ∈ twoCone := fun y hy hy0 =>
    splitChart_mem_twoCone_of_bump ⟨hδ.norm_eq y hy, hδ.notMem y hy hy0⟩ (hδ.bump_eq y hy)
  refine ⟨δ', ⟨contDiff_iff_contDiffAt.2 fun y => ?_, fun y hy => ?_, fun y hy hy0 => ?_⟩, ?_, ?_⟩
  · by_cases hy : q y = 0
    · refine (contDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_nhdsSet_iff_forall.1 h0 y hy] with z hz
      simp [δ', hz]
    · exact φ.contMDiff.contDiff.contDiffAt.smul
        (((hq.contDiffAt.norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul hq.contDiffAt)
  · rw [hφ1 y hy]
    exact norm_smul_inv_norm (hne y hy)
  · rw [hφ1 y hy]
    exact (normalize_mem_complement (by rw [coordPair_ofCoordPair]; exact hcomp y hy hy0)).2
  · filter_upwards [eventually_nhdsSet_iff_forall.1 h1 0 (by simp)] with z hz
    simp [δ', hz]
  · refine holonomyAround_eq_of_alongCurve fun τ => ?_
    have hc : ∀ t, ‖circlePoint t‖ ≤ 1 ∧ circlePoint t ≠ 0 := fun t =>
      ⟨(norm_circlePoint t).le, fun h => by simpa [h] using norm_circlePoint t⟩
    have e : (fun τ => δ' !₂[Real.cos τ, Real.sin τ]) =
        pullLoop splitChart fun τ => δ (circlePoint τ) :=
      funext fun t => hφ1 _ (hc t).1
    rw [e, ← alongCurve_pullModel (c := fun t => δ (circlePoint t))
      (contDiff_splitChart.differentiable (by simp) _)
      ((hδ.contDiff.comp contDiff_circlePoint).differentiable (by simp) τ)
      (Eventually.of_forall fun t => hδ.norm_eq _ (hc t).1)
      (Eventually.of_forall fun t => hcomp _ (hc t).1 (hc t).2)]
    refine alongCurve_congr fun a => ?_
    show splitBump (δ (circlePoint τ)) • _ = _
    rw [hδ.bump_eq _ (hc τ).1, one_smul]

/-- The derivative of the chart along a curve at a point with `x₀² = 9/25`, `x₃ = 0`, or on the
arc. -/
theorem hasDerivAt_splitChart {w : ℝ → ℍ[ℝ]} {v : ℍ[ℝ]} (hw : HasDerivAt w v 0) :
    HasDerivAt (fun s => (splitChart (w s)).1.re)
        (v.re * (3 / 5 - (w 0).re + (w 0).imI) + (3 / 5 + (w 0).re) * (v.imI - v.re)) 0 ∧
      HasDerivAt (fun s => (splitChart (w s)).2.re)
        (-v.re * (3 / 5 + (w 0).re + (w 0).imI) + (3 / 5 - (w 0).re) * (v.imI + v.re)) 0 ∧
      HasDerivAt (fun s => (splitChart (w s)).1.im)
        (v.re * ((w 0).imJ - (w 0).imK) + (3 / 5 - (w 0).re) * v.imK +
          (3 / 5 + (w 0).re) * v.imJ) 0 ∧
      HasDerivAt (fun s => (splitChart (w s)).2.im)
        (-v.re * ((w 0).imK + (w 0).imJ) - (3 / 5 + (w 0).re) * v.imK +
          (3 / 5 - (w 0).re) * v.imJ) 0 := by
  obtain ⟨k0, k1, k2, k3⟩ := contDiff_coords
  have h : ∀ (g : ℍ[ℝ] → ℝ) (q : ℍ[ℝ]), (∀ x, g x = inner ℝ q x) →
      HasDerivAt (fun s => g (w s)) (g v) 0 := fun g q hg => by
    have := (innerSL ℝ q).hasFDerivAt.comp_hasDerivAt 0 hw
    simpa [hg, Function.comp_def] using this
  have a0 := h (fun x => x.re) 1 fun x => by simp [inner_eq_components]
  have a1 := h (fun x => x.imI) (imUnit 0) fun x => by
    simp [inner_eq_components, imUnit_coords, re_imUnit]
  have a2 := h (fun x => x.imJ) (imUnit 1) fun x => by
    simp [inner_eq_components, imUnit_coords, re_imUnit]
  have a3 := h (fun x => x.imK) (imUnit 2) fun x => by
    simp [inner_eq_components, imUnit_coords, re_imUnit]
  simp only [fun x => (splitChart_coords x).1.1, fun x => (splitChart_coords x).1.2,
    fun x => (splitChart_coords x).2.1, fun x => (splitChart_coords x).2.2, chartImOne,
    chartImTwo]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((a0.const_add _).mul ((a0.const_sub _).add a1)).congr_deriv (by simp only [Pi.add_apply]; ring)
  · exact ((a0.const_sub _).mul ((a0.const_add _).add a1)).congr_deriv (by simp only [Pi.add_apply]; ring)
  · exact (((a0.const_sub _).mul a3).add ((a0.const_add _).mul a2)).congr_deriv (by simp; ring)
  · exact ((((a0.const_add _).mul a3).neg).add
      ((a0.const_sub _).mul a2)).congr_deriv (by simp; ring)

/-- Where a function `f` of the image of the disc vanishes at the centre, the derivative of the
normalised value is a multiple of the derivative of the value. -/
theorem IsSplitDisc.deriv_coord_eq_zero (hδ : IsSplitDisc δ) {δ' : EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]}
    (hδ' : ContDiff ℝ ∞ δ') (he : δ' =ᶠ[𝓝 0] fun y => chartPoint (δ y))
    {L : ℍ[ℝ] →L[ℝ] ℝ} {g : ℂ × ℂ → ℝ} (hL : ∀ p, L (ofCoordPair p) = g p)
    (h0 : g (splitChart (δ 0)) = 0) {y : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hd : HasDerivAt (fun s : ℝ => g (splitChart (δ (s • y)))) d 0)
    (hz : L (fderiv ℝ δ' 0 y) = 0) : d = 0 := by
  have hl : HasDerivAt (fun s : ℝ => s • y) y 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const y
  have hq0 : ofCoordPair (splitChart (δ 0)) ≠ 0 :=
    ofCoordPair_splitChart_ne_zero_of_bump (hδ.norm_eq 0 (by simp)) (hδ.bump_eq 0 (by simp))
  set k : ℝ → ℝ := fun s => ‖ofCoordPair (splitChart (δ (s • y)))‖⁻¹
  have hk0 : k 0 ≠ 0 := by simpa [k] using hq0
  have hk : DifferentiableAt ℝ k 0 := by
    have h1 : DifferentiableAt ℝ (fun s : ℝ => ofCoordPair (splitChart (δ (s • y)))) 0 :=
      ((contDiff_ofCoordPair_splitChart.comp hδ.contDiff).differentiable (by simp) _).comp 0
        hl.differentiableAt
    have h2 : ofCoordPair (splitChart (δ ((0 : ℝ) • y))) ≠ 0 := by simpa using hq0
    exact (h1.norm ℝ h2).inv (norm_ne_zero_iff.2 h2)
  have h1 : HasDerivAt (fun s : ℝ => L (δ' (s • y))) (L (fderiv ℝ δ' 0 y)) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0
      ((hδ'.differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (zero_smul ℝ y).symm)
  have h2 : HasDerivAt (fun s : ℝ => L (δ' (s • y)))
      (deriv k 0 * g (splitChart (δ ((0 : ℝ) • y))) + k 0 * d) 0 := by
    refine (hk.hasDerivAt.mul hd).congr_of_eventuallyEq ?_
    have ht : Tendsto (fun s : ℝ => s • y) (𝓝 0) (𝓝 0) := by
      simpa using hl.continuousAt.tendsto
    filter_upwards [ht.eventually he] with s hs
    simp [hs, chartPoint, k, hL]
  have h3 := h1.unique h2
  rw [hz, zero_smul, h0, mul_zero, zero_add] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_left hk0

/-- Around a disc transverse to the link at its centre the holonomy has real part zero. -/
theorem IsSplitDisc.re_holonomyAround_link (hδ : IsSplitDisc δ) {i : Fin 2} {t : ℝ}
    (h0 : δ 0 = toQuaternion (splitArcLink.link i t))
    (hind : LinearIndependent ℝ ![fderiv ℝ δ 0 (EuclideanSpace.single 0 1),
      fderiv ℝ δ 0 (EuclideanSpace.single 1 1),
      toQuaternion (deriv (fun u => (splitArcLink.link i u : EuclideanSpace ℝ (Fin 4))) t)]) :
    (holonomyAround splitModel fun τ => δ !₂[Real.cos τ, Real.sin τ]).re = 0 := by
  obtain ⟨δ', hδ', he, hhol⟩ := hδ.exists_hopfDisc
  rw [hhol]
  rw [show deriv (fun u => (splitArcLink.link i u : EuclideanSpace ℝ (Fin 4))) t = _ from
    (hasDerivAt_splitCircle i t).deriv] at hind
  have hcs := Real.sin_sq_add_cos_sq t
  have hcos := Real.neg_one_le_cos t
  have c0 : (δ 0).re = splitHeight i := by rw [h0]; rfl
  have c1 : (δ 0).imI = 4 / 5 * Real.cos t := by rw [h0]; rfl
  have c2 : (δ 0).imJ = 4 / 5 * Real.sin t := by rw [h0]; rfl
  have c3 : (δ 0).imK = 0 := by rw [h0]; rfl
  have horth : ∀ y, inner ℝ (δ 0) (fderiv ℝ δ 0 y) = (0 : ℝ) := fun y => by
    have h := (hδ.contDiff.differentiable (by simp) 0).hasFDerivAt.norm_sq
    have h' : HasFDerivAt (fun y => ‖δ y‖ ^ 2) (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 :=
      (hasFDerivAt_const (1 : ℝ) 0).congr_of_eventuallyEq <| by
        filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) one_pos] with z hz
        rw [hδ.norm_eq z (mem_closedBall_zero_iff.1 hz), one_pow]
    have := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L y) (h.unique h')
    simpa [innerSL_apply_apply] using this
  have hcurve : ∀ y, HasDerivAt (fun s : ℝ => δ (s • y)) (fderiv ℝ δ 0 y) 0 := fun y =>
    (hδ.contDiff.differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const y) (zero_smul ℝ y).symm
  have key : ∀ y, (fderiv ℝ δ 0 y).re = 0 → (fderiv ℝ δ 0 y).imK = 0 → y = 0 := fun y hR hK => by
    have ho := horth y
    rw [inner_eq_components, hR, hK, c1, c2] at ho
    refine eq_zero_of_linearIndependent hind
      (l := 5 / 4 * (-(Real.sin t * (fderiv ℝ δ 0 y).imI) +
        Real.cos t * (fderiv ℝ δ 0 y).imJ)) ?_
    ext <;> simp [toQuaternion_coords, hR, hK]
    · linear_combination (-(fderiv ℝ δ 0 y).imI) * hcs + 5 / 4 * Real.cos t * ho
    · linear_combination (-(fderiv ℝ δ 0 y).imJ) * hcs + 5 / 4 * Real.sin t * ho
  have hsimp : chartPoint (δ 0) = δ' 0 := he.self_of_nhds.symm
  fin_cases i
  · have z1 : (splitChart (δ 0)).2.re = 0 := by
      rw [(splitChart_coords _).2.1, c0]; simp [splitHeight]
    have z2 : (splitChart (δ 0)).2.im = 0 := by
      rw [(splitChart_coords _).2.2, chartImTwo, c0, c3]; simp [splitHeight]
    refine hδ'.re_eq_zero_of_simple_zero (Or.inl rfl) ?_ fun y hy => ?_
    · rw [← hsimp, chartPoint, map_smul, coordPair_ofCoordPair]
      simp [Complex.ext_iff, z1, z2]
    · obtain ⟨-, d1, -, d2⟩ := hasDerivAt_splitChart (hcurve y)
      have e1 := hδ.deriv_coord_eq_zero hδ'.contDiff he
        (L := Complex.reCLM.comp ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp coordPair))
        (g := fun p => p.2.re) (fun p => by simp [coordPair_ofCoordPair]) z1 d1
        (congrArg Complex.re hy)
      have e2 := hδ.deriv_coord_eq_zero hδ'.contDiff he
        (L := Complex.imCLM.comp ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp coordPair))
        (g := fun p => p.2.im) (fun p => by simp [coordPair_ofCoordPair]) z2 d2
        (congrArg Complex.im hy)
      rw [zero_smul, c0] at e1 e2
      simp [splitHeight, c1, c2, c3] at e1 e2
      have hR : (fderiv ℝ δ 0 y).re = 0 := by
        rcases e1 with e | e
        · exact e
        · linarith
      exact key y hR (by rw [hR] at e2; linarith)
  · have z1 : (splitChart (δ 0)).1.re = 0 := by
      rw [(splitChart_coords _).1.1, c0]; simp [splitHeight]
    have z2 : (splitChart (δ 0)).1.im = 0 := by
      rw [(splitChart_coords _).1.2, chartImOne, c0, c3]; simp [splitHeight]
    refine hδ'.re_eq_zero_of_simple_zero (Or.inr rfl) ?_ fun y hy => ?_
    · rw [← hsimp, chartPoint]
      show (coordPair _).1 = 0
      rw [map_smul, coordPair_ofCoordPair]
      simp [Complex.ext_iff, z1, z2]
    · obtain ⟨d1, -, d2, -⟩ := hasDerivAt_splitChart (hcurve y)
      have e1 := hδ.deriv_coord_eq_zero hδ'.contDiff he
        (L := Complex.reCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp coordPair))
        (g := fun p => p.1.re) (fun p => by simp [coordPair_ofCoordPair]) z1 d1
        (congrArg Complex.re hy)
      have e2 := hδ.deriv_coord_eq_zero hδ'.contDiff he
        (L := Complex.imCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp coordPair))
        (g := fun p => p.1.im) (fun p => by simp [coordPair_ofCoordPair]) z2 d2
        (congrArg Complex.im hy)
      rw [zero_smul, c0] at e1 e2
      simp [splitHeight, c1, c2, c3] at e1 e2
      have hR : (fderiv ℝ δ 0 y).re = 0 := by
        rcases e1 with e | e
        · exact e
        · linarith
      exact key y hR (by rw [hR] at e2; linarith)

/-- The height and the sine at an interior point of the arc. -/
theorem splitArc_interior {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    |Real.cos (splitParam s)| < 3 / 5 ∧ 0 < Real.sin (splitParam s) := by
  obtain ⟨hc, -, hp, hp2⟩ := splitAngle_spec
  have hu1 : splitAngle < splitParam s := by
    simp only [splitParam]; nlinarith [hs.1, splitSpeed_pos]
  have hu2 : splitParam s < π - splitAngle := by
    simp only [splitParam]; nlinarith [hs.2, splitSpeed_pos]
  refine ⟨abs_lt.2 ⟨?_, ?_⟩, Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩
  · rw [← hc, ← Real.cos_pi_sub]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hu2
  · exact hc ▸ Real.cos_lt_cos_of_nonneg_of_le_pi hp.le (by linarith) hu1

/-- The chart sends an interior point of the arc to an interior point of the great arc. -/
theorem exists_greatArc_chartPoint {x : ℍ[ℝ]} (hJ : x.imJ = 0) (hK : x.imK = 0)
    (h0 : |x.re| < 3 / 5) (hI : 0 < x.imI) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, chartPoint x = toQuaternion (greatHopf.arcCoe s) := by
  rw [abs_lt] at h0
  obtain ⟨⟨w1, w2⟩, w3, w4⟩ := splitChart_coords x
  simp only [chartImOne, chartImTwo, hJ, hK, mul_zero, add_zero, neg_zero] at w2 w4
  set r1 := (3 / 5 + x.re) * (3 / 5 - x.re + x.imI)
  set r2 := (3 / 5 - x.re) * (3 / 5 + x.re + x.imI)
  have hr1 : 0 < r1 := mul_pos (by linarith) (by linarith)
  have hr2 : 0 < r2 := mul_pos (by linarith) (by linarith)
  set n := Real.sqrt (r1 ^ 2 + r2 ^ 2) with hndef
  have hn : 0 < n := Real.sqrt_pos.2 (by positivity)
  have hn2 : n ^ 2 = r1 ^ 2 + r2 ^ 2 := Real.sq_sqrt (by positivity)
  set C := r1 / n with hCdef
  set S := r2 / n with hSdef
  have hC : 0 < C := div_pos hr1 hn
  have hS : 0 < S := div_pos hr2 hn
  have hCS : C ^ 2 + S ^ 2 = 1 := by
    simp only [C, S, div_pow, ← add_div, ← hn2]
    exact div_self (pow_ne_zero _ hn.ne')
  have hC1 : C < 1 := by nlinarith
  set t := Real.arccos C / (π / 2) with htdef
  have hpi : (0 : ℝ) < π / 2 := by positivity
  have hang : π / 2 * t = Real.arccos C := by rw [htdef, mul_div_cancel₀ _ hpi.ne']
  refine ⟨t, ⟨div_pos (Real.arccos_pos.2 hC1) hpi,
    (div_lt_one hpi).2 (Real.arccos_lt_pi_div_two.2 hC)⟩, ?_⟩
  have hcos : Real.cos (π / 2 * t) = C := by rw [hang, Real.cos_arccos (by linarith) hC1.le]
  have hsin : Real.sin (π / 2 * t) = S := by
    rw [hang, Real.sin_arccos, show 1 - C ^ 2 = S ^ 2 by linarith, Real.sqrt_sq hS.le]
  have hco := coordPair_ofCoordPair (splitChart x)
  simp only [coordPair_apply, Prod.ext_iff] at hco
  have hnorm : ‖ofCoordPair (splitChart x)‖ = n := by
    rw [← Real.sqrt_sq (norm_nonneg _), hndef, norm_sq_eq_coord, hco.1, hco.2,
      Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, w1, w2, w3, w4]
    ring_nf
  have h1 : toQuaternion (greatHopf.arcCoe t) = toQuaternion (!₂[C, 0, S, 0] :
      EuclideanSpace ℝ (Fin 4)) := by
    rw [← hcos, ← hsin, greatHopf_arcCoe]
    rfl
  rw [h1, chartPoint, hnorm]
  ext <;> simp [toQuaternion_coords, C, S, div_eq_inv_mul, ofCoordPair, w1, w2, w3, w4,
    imUnit_coords, re_imUnit]

/-- At an interior point of the arc the differential of the imaginary parts of the chart is
injective on the vectors orthogonal to the point and the arc. -/
theorem exists_smul_of_chartIm {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) {v : ℍ[ℝ]}
    (horth : a * v.re + b * v.imI = 0)
    (e1 : (3 / 5 - a) * v.imK + (3 / 5 + a) * v.imJ = 0)
    (e2 : -((3 / 5 + a) * v.imK) + (3 / 5 - a) * v.imJ = 0) {k : ℝ} (hk : k ≠ 0) :
    v = ((-b * v.re + a * v.imI) / k) •
      toQuaternion (!₂[-b * k, a * k, 0, 0] : EuclideanSpace ℝ (Fin 4)) := by
  have hd : 0 < (3 / 5 - a) ^ 2 + (3 / 5 + a) ^ 2 := by nlinarith
  have hvK : v.imK = 0 := by
    refine (mul_eq_zero.1 (?_ : ((3 / 5 - a) ^ 2 + (3 / 5 + a) ^ 2) * v.imK = 0)).resolve_left
      hd.ne'
    linear_combination (3 / 5 - a) * e1 - (3 / 5 + a) * e2
  have hvJ : v.imJ = 0 := by
    refine (mul_eq_zero.1 (?_ : ((3 / 5 - a) ^ 2 + (3 / 5 + a) ^ 2) * v.imJ = 0)).resolve_left
      hd.ne'
    linear_combination (3 / 5 + a) * e1 + (3 / 5 - a) * e2
  ext <;> simp [toQuaternion_coords, hvJ, hvK]
  · field_simp
    linear_combination (-v.re) * hab + a * horth
  · field_simp
    linear_combination (-v.imI) * hab + b * horth

/-- At a disc transverse to the arc the image disc has imaginary parts with injective
differential. -/
theorem IsSplitDisc.injective_imag (hδ : IsSplitDisc δ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (h0 : δ 0 = toQuaternion (splitArcLink.arcCoe s))
    (hind : LinearIndependent ℝ ![fderiv ℝ δ 0 (EuclideanSpace.single 0 1),
      fderiv ℝ δ 0 (EuclideanSpace.single 1 1), toQuaternion (deriv splitArcLink.arcCoe s)])
    {δ' : EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]} (hδ' : ContDiff ℝ ∞ δ')
    (he : δ' =ᶠ[𝓝 0] fun y => chartPoint (δ y)) {y : EuclideanSpace ℝ (Fin 2)}
    (hI : (fderiv ℝ δ' 0 y).imI = 0) (hK : (fderiv ℝ δ' 0 y).imK = 0) : y = 0 := by
  obtain ⟨hh, hb⟩ := splitArc_interior hs
  have c0 : (δ 0).re = Real.cos (splitParam s) := by rw [h0]; rfl
  have c1 : (δ 0).imI = Real.sin (splitParam s) := by rw [h0]; rfl
  have c2 : (δ 0).imJ = 0 := by rw [h0]; rfl
  have c3 : (δ 0).imK = 0 := by rw [h0]; rfl
  obtain ⟨⟨-, w2⟩, -, w4⟩ := splitChart_coords (δ 0)
  simp only [chartImOne, chartImTwo, c2, c3, mul_zero, add_zero, neg_zero] at w2 w4
  have hcurve : HasDerivAt (fun r : ℝ => δ (r • y)) (fderiv ℝ δ 0 y) 0 :=
    (hδ.contDiff.differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const y) (zero_smul ℝ y).symm
  obtain ⟨-, -, d1, d2⟩ := hasDerivAt_splitChart hcurve
  have e1 := hδ.deriv_coord_eq_zero hδ' he
    (L := Complex.imCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp coordPair))
    (g := fun p => p.1.im) (fun p => by simp [coordPair_ofCoordPair]) w2 d1
    (by simpa [coordPair_apply, coordOne_apply] using hI)
  have e2 := hδ.deriv_coord_eq_zero hδ' he
    (L := Complex.imCLM.comp ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp coordPair))
    (g := fun p => p.2.im) (fun p => by simp [coordPair_ofCoordPair]) w4 d2
    (by simpa [coordPair_apply, coordTwo_apply] using hK)
  rw [zero_smul, c0] at e1 e2
  simp only [c2, c3, add_zero, mul_zero, sub_zero, zero_add, zero_sub] at e1 e2
  have horth : Real.cos (splitParam s) * (fderiv ℝ δ 0 y).re +
      Real.sin (splitParam s) * (fderiv ℝ δ 0 y).imI = 0 := by
    have h := (hδ.contDiff.differentiable (by simp) 0).hasFDerivAt.norm_sq
    have h' : HasFDerivAt (fun y => ‖δ y‖ ^ 2) (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 :=
      (hasFDerivAt_const (1 : ℝ) 0).congr_of_eventuallyEq <| by
        filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) one_pos] with z hz
        rw [hδ.norm_eq z (mem_closedBall_zero_iff.1 hz), one_pow]
    have := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L y) (h.unique h')
    simp [innerSL_apply_apply, inner_eq_components, c0, c1, c2, c3] at this
    linarith
  rw [show deriv splitArcLink.arcCoe s = _ from (hasDerivAt_splitArc s).deriv] at hind
  refine eq_zero_of_linearIndependent hind ?_ (l := (-Real.sin (splitParam s) *
    (fderiv ℝ δ 0 y).re + Real.cos (splitParam s) * (fderiv ℝ δ 0 y).imI) /
      (π - 2 * splitAngle))
  exact exists_smul_of_chartIm (Real.cos_sq_add_sin_sq _) horth (by linarith) (by linarith)
    splitSpeed_pos.ne'

/-- Around a disc transverse to the arc at an interior point the holonomy is `-1`. -/
theorem IsSplitDisc.holonomyAround_arc (hδ : IsSplitDisc δ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (h0 : δ 0 = toQuaternion (splitArcLink.arcCoe s))
    (hind : LinearIndependent ℝ ![fderiv ℝ δ 0 (EuclideanSpace.single 0 1),
      fderiv ℝ δ 0 (EuclideanSpace.single 1 1), toQuaternion (deriv splitArcLink.arcCoe s)]) :
    holonomyAround splitModel (fun τ => δ !₂[Real.cos τ, Real.sin τ]) = -1 := by
  obtain ⟨δ', hδ', he, hhol⟩ := hδ.exists_hopfDisc
  rw [hhol]
  obtain ⟨hh, hb⟩ := splitArc_interior hs
  obtain ⟨s', hs', hpt⟩ := exists_greatArc_chartPoint (x := δ 0) (by rw [h0]; rfl)
    (by rw [h0]; rfl) (by rw [h0]; exact hh) (by rw [h0]; exact hb)
  have h0' : δ' 0 = toQuaternion (greatHopf.arcCoe s') := he.self_of_nhds.trans hpt
  have hind' : LinearIndependent ℝ ![fderiv ℝ δ' 0 (EuclideanSpace.single 0 1),
      fderiv ℝ δ' 0 (EuclideanSpace.single 1 1), toQuaternion (deriv greatHopf.arcCoe s')] := by
    rw [show deriv greatHopf.arcCoe s' = _ from (hasDerivAt_greatArc s').deriv,
      Fintype.linearIndependent_iff]
    intro g hg
    set y := g 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      g 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) with hy
    have hg' : fderiv ℝ δ' 0 y + g 2 • toQuaternion
        (!₂[-Real.sin (π / 2 * s') * (π / 2), 0, Real.cos (π / 2 * s') * (π / 2), 0] :
          EuclideanSpace ℝ (Fin 4)) = 0 := by
      rw [← hg, hy, map_add, map_smul, map_smul, Fin.sum_univ_three]
      simp
    have hI := congrArg (fun q : ℍ[ℝ] => q.imI) hg'
    have hK := congrArg (fun q : ℍ[ℝ] => q.imK) hg'
    have hy0 := hδ.injective_imag hs h0 hind hδ'.contDiff he
      (y := y) (by simpa [toQuaternion_coords] using hI) (by simpa [toQuaternion_coords] using hK)
    have g0 : g 0 = 0 := by simpa [hy] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hy0
    have g1 : g 1 = 0 := by simpa [hy] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hy0
    rw [hy0, map_zero, zero_add] at hg'
    have hJ := congrArg (fun q : ℍ[ℝ] => q.imJ) hg'
    have hC : 0 < Real.cos (π / 2 * s') := (greatArc_pos hs').1
    simp [toQuaternion_coords, hC.ne', Real.pi_pos.ne'] at hJ
    intro i
    fin_cases i
    · exact g0
    · exact g1
    · exact hJ
  refine eq_neg_one_of_re_eq (norm_holonomyAround_of_re_eq_zero fun τ _ => ?_)
    (hδ'.re_holonomyAround_arc hs' h0' hind')
  simp [alongCurve, re_hopfModel]

/-- The link and the arc form a compact set. -/
theorem isCompact_singularSet_splitArcLink : IsCompact splitArcLink.singularSet :=
  (isCompact_sphere (0 : ℍ[ℝ]) 1).of_isClosed_subset splitArcLink.isClosed_singularSet
    fun x hx => by
      rcases hx with ⟨i, t, rfl⟩ | ⟨s, -, rfl⟩
      · exact mem_sphere_zero_iff_norm.2 ((norm_toQuaternion _).trans
          (mem_sphere_zero_iff_norm.1 (splitArcLink.link i t).2))
      · exact mem_sphere_zero_iff_norm.2 ((norm_toQuaternion _).trans
          (mem_sphere_zero_iff_norm.1 (splitArcLink.arcCoe_mem_sphere s)))

/-- An example: the split link with its arc has a model singular connection. -/
theorem isSingularModel_splitModel : IsSingularModel splitArcLink splitModel := by
  obtain ⟨ε, hε, hsub⟩ : ∃ ε > 0, thickening ε splitArcLink.singularSet ⊆
      interior {x | splitBump x = 1} := by
    have hb : splitArcLink.singularSet ⊆ interior {x | splitBump x = 1} := fun x hx =>
      mem_interior_iff_mem_nhds.2 (eventually_nhdsSet_iff_forall.1 splitBump_spec.2.2 x hx)
    exact isCompact_singularSet_splitArcLink.exists_thickening_subset_open isOpen_interior hb
  refine ⟨smoothOn_splitModel, fun a x _ => re_splitModel a x, ε, hε, fun a x hx => ?_,
    fun δ hδ hball => ?_⟩
  · exact curvatureForm_splitModel hx.1 (mem_interior_iff_mem_nhds.1 (hsub hx.2)) a
  · have hd : IsSplitDisc δ := ⟨hδ, fun y hy => (hball y (mem_closedBall_zero_iff.2 hy)).1,
      fun y hy => show δ y ∈ {x | splitBump x = 1} from
        interior_subset (hsub (hball y (mem_closedBall_zero_iff.2 hy)).2.1),
      fun y hy => (hball y (mem_closedBall_zero_iff.2 hy)).2.2⟩
    exact ⟨fun i t h0 hind => hd.re_holonomyAround_link h0 hind,
      fun s hs h0 hind => hd.holonomyAround_arc hs h0 hind⟩

end SingularInstanton
