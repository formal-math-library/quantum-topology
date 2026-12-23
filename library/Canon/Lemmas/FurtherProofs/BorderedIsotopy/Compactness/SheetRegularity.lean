/-
The sheets of a twisted curve are smooth up to the edges of the strip.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.StripSections
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Inside.Sheets
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Regularity

/-!
# Sheets of twisted curves

Over a relatively open part of the closed strip without branch values the moving map of a twisted
curve consists of maps to the surface that follow the path of structures inside and are smooth up to
the edges, away from east infinity.

## Main results

* `BorderedFloer.Isotopy.IsCurveData.exists_regular_sheets`.
-/

open scoped Topology Manifold ContDiff
open Set Filter Metric HeegaardFloer BorderedRiemannSurface CauchyTransform

noncomputable section

namespace BorderedFloer.Isotopy

/-- A system of holomorphic sheets is one of continuous sheets. -/
theorem isSheeting_of_isSheetSystem {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] {v : X → ℂ} {P Q : Set X}
    (hv : StripCover.IsStripMap v P Q) {d : ℕ} {w : ℂ} {r : ℝ}
    {e : Fin d → OpenPartialHomeomorph X (EuclideanHalfSpace 2)} {φ : Fin d → ℂ → ℂ}
    (hs : StripCover.IsSheetSystem v (P ∪ Q) w r e φ) :
    IsSheeting v (P ∪ Q) (ball w r) fun j z => insideParam (e j) (φ j z) where
  continuousOn j z hz := ((continuousAt_insideParam (hs.mem_insideTarget j z hz).2).comp
    ((hs.differentiableOn j).differentiableAt
      (isOpen_ball.mem_nhds hz)).continuousAt).continuousWithinAt
  notMem j z hz hP := (𝓡∂ 2).disjoint_interior_boundary.le_bot
    ⟨insideParam_mem_interior (hs.chart j) (hs.mem_insideTarget j z hz), hv.subset_boundary hP⟩
  section_eq := hs.section_eq
  injective z hz i j hij := by
    obtain ⟨W, -, hW, hWm⟩ := hs.separated
    by_contra hne
    exact disjoint_left.1 (hW hne) (hWm i z hz) (by
      rw [show insideParam (e i) (φ i z) = _ from hij]
      exact hWm j z hz)
  fibre z hz q hq hqz := (hs.fibre z hz q hq hqz).imp fun _ h => h.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] {V : Set H.Surface} {J : H.StructureFamily}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ}

namespace IsCurveData

/-- The number of punctures at the lower end. -/
theorem ncard_bot (h : IsCurveData H J x y ρs Pm Pp E u v) : Pm.ncard = H.genus := by
  rw [← h.asymptotic.1.1.ncard_image, h.asymptotic.1.2, CurveProjection.ncard_generator]

/-- A point over an edge is a boundary point. -/
theorem mem_boundary (h : IsCurveData H J x y ρs Pm Pp E u v) {q : X}
    (hq : (v q).re ∉ Ioo (0 : ℝ) 1) : q ∈ (𝓡∂ 2).boundary X := by
  have := h.source.2
  exact not_not.1 fun hb => hq (h.isStripMap.re_mem_Ioo hb)

/-- **The sheets of a twisted curve.** -/
theorem exists_regular_sheets (h : IsCurveData H J x y ρs Pm Pp E u v)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    ∃ B : Set ℂ, B.Finite ∧ (∀ w ∈ B, w.re ∈ Ioo (0 : ℝ) 1) ∧
      (∀ C ⊆ planeStrip \ B, Convex ℝ C → C.Nonempty →
        ∃ S : Fin H.genus → ℂ → X, IsSheeting v (Pm ∪ Pp) C S) ∧
      ∀ C ⊆ planeStrip \ B, (∀ z ∈ C, C ∈ 𝓝[planeStrip] z) → ∀ S : Fin H.genus → ℂ → X,
        IsSheeting v (Pm ∪ Pp) C S → ∀ j,
          IsSurfaceCurveOn (S := H.Surface) J (H.moving Pm Pp u v ∘ S j) id
            (C ∩ {z | z.re ∈ Ioo (0 : ℝ) 1}) ∧
          ∀ z ∈ C, S j z ∉ E →
            ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (H.moving Pm Pp u v ∘ S j) planeStrip z := by
  have := h.source.1
  have := h.source.2
  have hv := h.isStripMap
  have hin := h.isInsideCurve hJ
  obtain ⟨B₁, hB₁, hB₁i, hsec⟩ := exists_stripSections hv
  obtain ⟨B₂, hB₂, hsys⟩ := hv.exists_sheets
  rw [h.ncard_bot] at hsec hsys
  refine ⟨B₁ ∪ {w ∈ B₂ | w.re ∈ Ioo (0 : ℝ) 1}, hB₁.union (hB₂.subset (sep_subset _ _)),
    fun w hw => hw.elim (hB₁i w) And.right,
    fun C hC => hsec C (hC.trans (sdiff_subset_sdiff_right subset_union_left)),
    fun C hC hCo S hS j => ?_⟩
  set U := H.moving Pm Pp u v
  have hCi : ∀ z ∈ C, z.re ∈ Ioo (0 : ℝ) 1 → C ∈ 𝓝 z := fun z hz hi => by
    have hN : planeStrip ∈ 𝓝 z := mem_of_superset
      ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hi) (preimage_mono Ioo_subset_Icc_self)
    have := hCo z hz
    rwa [nhdsWithin_eq_nhds.2 hN] at this
  have hopen : IsOpen (C ∩ {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1}) := isOpen_iff_mem_nhds.2 fun z hz =>
    inter_mem (hCi z hz.1 hz.2) ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hz.2)
  -- inside the sheets are holomorphic
  have hinside : IsSurfaceCurveOn (S := H.Surface) J (U ∘ S j) id
      (C ∩ {z | z.re ∈ Ioo (0 : ℝ) 1}) := by
    have hloc : ∀ z ∈ C, z.re ∈ Ioo (0 : ℝ) 1 → ∃ f : ℂ → H.Surface, ∃ r > 0,
        IsSurfaceCurveOn (S := H.Surface) J f id (ball z r) ∧ U ∘ S j =ᶠ[𝓝 z] f := by
      intro z hz hi
      obtain ⟨r, hr, ch, φ, hs⟩ := hsys z hi fun hB => (hC hz).2 (.inr ⟨hB, hi⟩)
      have hs' := isSheeting_of_isSheetSystem hv hs
      obtain ⟨i, hi'⟩ := hs'.fibre z (mem_ball_self hr) (S j z) (hS.notMem j z hz)
        (hS.section_eq j z hz)
      have hN : ball z r ∩ C ∈ 𝓝 z := inter_mem (ball_mem_nhds z hr) (hCi z hz hi)
      have hev := (hs'.mono (inter_subset_left (t := C))).eventuallyEq ⟨mem_ball_self hr, hz⟩
        ((hS.continuousOn j z hz).mono inter_subset_right) (fun w hw => hS.notMem j w hw.2)
        (fun w hw => hS.section_eq j w hw.2) hi'
      rw [nhdsWithin_eq_nhds.2 hN] at hev
      exact ⟨_, r, hr, hin.isSurfaceCurveOn_sheet hs i, hev.fun_comp U⟩
    refine ⟨hJ.1, fun t ht a w hw => (hJ.2 t ht).1 a w hw, hopen, fun z hz => ?_,
      differentiableOn_id, fun z hz => hz.2, fun z hz => ?_⟩
    · obtain ⟨f, r, hr, hf, hev⟩ := hloc z hz.1 hz.2
      exact ((hf.smooth.contMDiffAt (ball_mem_nhds z hr)).congr_of_eventuallyEq
        hev).contMDiffWithinAt
    · obtain ⟨f, r, hr, hf, hev⟩ := hloc z hz.1 hz.2
      have heq := hf.equation z (mem_ball_self hr)
      rw [hev.mfderiv_eq, hev.self_of_nhds]
      exact heq
  refine ⟨hinside, fun z₀ hz₀ hE => ?_⟩
  by_cases hi : z₀.re ∈ Ioo (0 : ℝ) 1
  · exact (hinside.smooth.contMDiffAt (hopen.mem_nhds ⟨hz₀, hi⟩)).contMDiffWithinAt
  -- over an edge
  have hval : ∀ z ∈ C, U (S j z) = H.twist z (u (S j z)) := fun z hz => by
    show H.moving Pm Pp u v (S j z) = _
    rw [TwistedDiagram.moving_of_notMem (hS.notMem j z hz), hS.section_eq j z hz]
  have hz₀s : z₀.re ∈ Icc (0 : ℝ) 1 := (hC hz₀).1
  have hSE : ∀ᶠ z in 𝓝[planeStrip] z₀, z ∈ C ∧ S j z ∉ E := by
    have h1 : ContinuousWithinAt (S j) planeStrip z₀ :=
      (hS.continuousOn j z₀ hz₀).mono_of_mem_nhdsWithin (hCo z₀ hz₀)
    exact (eventually_mem_set.2 (hCo z₀ hz₀)).and (h1.eventually
      (((h.punctures.1.subset subset_union_right).isClosed.isOpen_compl).mem_nhds hE))
  -- a chart that straightens the boundary condition
  obtain ⟨φ, hφ, hφz, hedge⟩ : ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface,
      u (S j z₀) ∈ φ.source ∧ ∀ z ∈ C, S j z ∉ E → z.re = z₀.re → u (S j z) ∈ φ.source →
        (φ (u (S j z))).im = 0 := by
    have hb : ∀ z ∈ C, S j z ∉ E → z.re = z₀.re →
        (z.re = 1 ∧ u (S j z) ∈ H.alphaSet) ∨ (z.re = 0 ∧ u (S j z) ∈ H.betaSet) :=
      fun z hz hzE hre => by
        have h1 := h.boundary (S j z) ⟨h.mem_boundary (by rwa [hS.section_eq j z hz, hre]),
          fun h' => h'.elim (hS.notMem j z hz) hzE⟩
        rwa [hS.section_eq j z hz] at h1
    rcases hb z₀ hz₀ hE rfl with h1 | h1
    · obtain ⟨φ, hφ, hφq, hA⟩ := exists_lineChart (CurveRegularity.exists_alphaCoords h1.2
        fun h' => hE ((h.eq_puncture_iff _).1 h'))
      refine ⟨φ, hφ, hφq, fun z hz hzE hre hs => (hA _ hs).1 ?_⟩
      rcases hb z hz hzE hre with h2 | h2
      · exact h2.2
      · rw [hre, h1.1] at h2; exact absurd h2.1 one_ne_zero
    · obtain ⟨φ, hφ, hφq, hA⟩ := exists_lineChart (CurveRegularity.exists_betaCoords h1.2)
      refine ⟨φ, hφ, hφq, fun z hz hzE hre hs => (hA _ hs).1 ?_⟩
      rcases hb z hz hzE hre with h2 | h2
      · rw [hre, h1.1] at h2; exact absurd h2.1 zero_ne_one
      · exact h2.2
  -- an affine map from the half plane
  obtain ⟨a, b, t, hb0, hab, hstrip, hre⟩ : ∃ (a b : ℂ) (t : ℝ), b ≠ 0 ∧ a + b * t = z₀ ∧
      (∀ᶠ ζ in 𝓝 (t : ℂ), (0 ≤ ζ.im ↔ a + b * ζ ∈ planeStrip) ∧
        (0 < ζ.im → (a + b * ζ).re ∈ Ioo (0 : ℝ) 1)) ∧
      ∀ ζ : ℂ, ζ.im = 0 → (a + b * ζ).re = z₀.re := by
    have hcase : z₀.re = 0 ∨ z₀.re = 1 := by
      by_contra! h'
      exact hi ⟨hz₀s.1.lt_of_ne' h'.1, hz₀s.2.lt_of_ne h'.2⟩
    have him : ∀ t : ℝ, ∀ᶠ ζ in 𝓝 (t : ℂ), |ζ.im| < 1 := fun t => by
      have : ContinuousAt (fun ζ : ℂ => |ζ.im|) (t : ℂ) := Complex.continuous_im.abs.continuousAt
      exact this.eventually_lt continuousAt_const (by simp)
    rcases hcase with h0 | h0
    · refine ⟨0, -Complex.I, -z₀.im, by simp, Complex.ext (by simp [h0]) (by simp), ?_,
        fun ζ hζ => by simp [hζ, h0]⟩
      filter_upwards [him (-z₀.im)] with ζ hζ
      have := abs_lt.1 hζ
      simp only [planeStrip, mem_preimage, mem_Icc, mem_Ioo, Complex.add_re, Complex.zero_re,
        Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im]
      constructor
      · constructor
        · intro h'; constructor <;> linarith
        · intro h'; linarith [h'.1]
      · intro h'; constructor <;> linarith
    · refine ⟨1, Complex.I, z₀.im, by simp, Complex.ext (by simp [h0]) (by simp), ?_,
        fun ζ hζ => by simp [hζ, h0]⟩
      filter_upwards [him z₀.im] with ζ hζ
      have := abs_lt.1 hζ
      simp only [planeStrip, mem_preimage, mem_Icc, mem_Ioo, Complex.add_re, Complex.one_re,
        Complex.mul_re, Complex.I_re, Complex.I_im]
      constructor
      · constructor
        · intro h'; constructor <;> linarith
        · intro h'; linarith [h'.2]
      · intro h'; constructor <;> linarith
  set W : ℂ → ℂ := fun ζ => a + b * ζ
  have hWc : Continuous W := by fun_prop
  have hWd : Differentiable ℂ W := by fun_prop
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hstrip.and
    (hWc.continuousAt.eventually (show ∀ᶠ z in 𝓝 (W t), z ∈ planeStrip → z ∈ C ∧ S j z ∉ E from by
      rw [show W t = z₀ from hab]
      exact eventually_nhdsWithin_iff.1 hSE)))
  have hWC : ∀ ζ ∈ ball (t : ℂ) r, 0 ≤ ζ.im → W ζ ∈ C ∧ S j (W ζ) ∉ E := fun ζ hζ hi =>
    (hball ζ hζ).2 ((hball ζ hζ).1.1.1 hi)
  have hcomp := hinside.comp_holomorphic (t := ball (t : ℂ) r ∩ {ζ | 0 < ζ.im}) (φ := W)
    (isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)) hWd.differentiableOn
    fun ζ hζ => ⟨(hWC ζ hζ.1 (le_of_lt hζ.2)).1, (hball ζ hζ.1).1.2 hζ.2⟩
  have hreg : ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun ζ => u (S j (W ζ))) {ζ | 0 ≤ ζ.im}
      (t : ℂ) := by
    refine H.twist.contMDiffWithinAt_halfPlane hJ.1 hφ (W := W) hr
      (by rwa [show W t = z₀ from hab])
      (h.continuous.1.comp_continuousOn ((hS.continuousOn j).comp hWc.continuousOn
        fun ζ hζ => (hWC ζ hζ.1 hζ.2).1)) (fun ζ hζ hi => ?_)
      ((hWd.contDiff (n := ∞)).restrict_scalars ℝ).contDiffOn
      (fun ζ hζ hi => (hball ζ hζ).1.1.1 hi)
      (fun ζ hζ hi hs => hedge _ (hWC ζ hζ hi.ge).1 (hWC ζ hζ hi.ge).2 (hre ζ hi) hs)
      fun ζ hζ hi => ?_
    · have h1 := hcomp.smooth.contMDiffAt (hcomp.isOpen.mem_nhds ⟨hζ, hi⟩)
      have h2 := (H.twist.contMDiff_inv (W ζ, U (S j (W ζ)))).comp ζ
        (((hWd.contDiff (n := ∞)).restrict_scalars ℝ).contMDiff.contMDiffAt.prodMk h1)
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [hcomp.isOpen.mem_nhds ⟨hζ, hi⟩] with ζ' hζ'
      show _ = H.twist.inv (W ζ') (U (S j (W ζ')))
      rw [hval _ (hWC ζ' hζ'.1 (le_of_lt hζ'.2)).1, H.twist.inv_toFun]
    · have h1 := hcomp.equation ζ ⟨hζ, hi⟩
      have h2 : (fun y => H.twist (W y) (u (S j (W y)))) =ᶠ[𝓝 ζ] (U ∘ S j) ∘ W := by
        filter_upwards [hcomp.isOpen.mem_nhds ⟨hζ, hi⟩] with ζ' hζ'
        exact (hval _ (hWC ζ' hζ'.1 (le_of_lt hζ'.2)).1).symm
      rw [h2.mfderiv_eq, ← hval _ (hWC ζ hζ hi.le).1]
      exact h1
  -- back to the strip
  set W' : ℂ → ℂ := fun z => (z - a) / b
  have hW' : ∀ z, W (W' z) = z := fun z => by simp only [W, W']; field_simp; ring
  have hW'0 : W' z₀ = t := by
    simp only [W']
    rw [← hab]
    field_simp
    ring
  have hW'd : Differentiable ℂ W' := by fun_prop
  have hW's := ((hW'd.contDiff (n := ∞)).restrict_scalars ℝ).contMDiff
  have hev : ∀ᶠ z in 𝓝[planeStrip] z₀, z ∈ C ∧ 0 ≤ (W' z).im := by
    have h1 : ∀ᶠ z in 𝓝 z₀, W' z ∈ ball (t : ℂ) r :=
      hW'd.continuous.continuousAt.eventually_mem (isOpen_ball.mem_nhds (by
        rw [hW'0]; exact mem_ball_self hr))
    filter_upwards [hSE, nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with z hz hzb hzs
    exact ⟨hz.1, (hball _ hzb).1.1.2 (by
      show W (W' z) ∈ planeStrip
      rw [hW']
      exact hzs)⟩
  have h3 : ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => u (S j (W (W' z)))) planeStrip z₀ := by
    rw [← hW'0] at hreg
    exact (hreg.comp' z₀ hW's.contMDiffAt.contMDiffWithinAt).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (hev.mono fun z hz => hz.2))
  refine ((H.twist.contMDiff_toFun (z₀, u (S j (W (W' z₀))))).comp_contMDiffWithinAt z₀
    (contMDiffWithinAt_id.prodMk h3)).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hev] with z hz
    show U (S j z) = H.twist z (u (S j (W (W' z))))
    rw [hW', hval z hz.1]
  · show U (S j z₀) = H.twist z₀ (u (S j (W (W' z₀))))
    rw [hW', hval z₀ hz₀]

end IsCurveData

end BorderedFloer.Isotopy
