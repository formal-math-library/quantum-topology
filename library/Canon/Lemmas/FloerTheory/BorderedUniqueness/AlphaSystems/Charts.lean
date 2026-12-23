/-
Balls in a surface about a point, straight along a curve through it, and motions read in them.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.CircleStraightening
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.Manifold.ImplantDiffeotopy
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Charts on balls

About a point of a surface there is a smooth injective immersion of the unit disc into any
neighbourhood of it, and if a smooth regular injective curve passes through the point the disc can
be chosen to meet the curve in its real diameter.  A supported family of the plane is read through
such a map as a family of diffeomorphisms of the surface.

## Main results

* `FloerTheory.BorderedUniqueness.exists_ballChart`: the disc.
* `FloerTheory.BorderedUniqueness.exists_lineChart`: the disc along a curve.
* `FloerTheory.BorderedUniqueness.exists_family_of_chart`: the implanted family.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric TopologicalSpace

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- A map of a disc with its properties: smooth, injective, immersive. -/
def IsBallChart (h : ℂ → S) (r : ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h (ball 0 r) ∧ InjOn h (ball 0 r) ∧
    ∀ z ∈ ball (0 : ℂ) r, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h z)

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- A smaller disc, moved and scaled, is one as well. -/
theorem IsBallChart.affine {h : ℂ → S} {r : ℝ} (hh : IsBallChart h r) {c : ℝ} (hc : c ≠ 0)
    {b : ℂ} {r' : ℝ} (hsub : ∀ z ∈ ball (0 : ℂ) r', c • (z + b) ∈ ball (0 : ℂ) r) :
    IsBallChart (fun z => h (c • (z + b))) r' := by
  have hA : ContDiff ℝ ∞ fun z : ℂ => c • (z + b) := (contDiff_id.add contDiff_const).const_smul c
  refine ⟨hh.1.comp hA.contMDiff.contMDiffOn hsub, fun z hz z' hz' e => ?_, fun z hz => ?_⟩
  · exact add_right_cancel (smul_right_injective ℂ hc (hh.2.1 (hsub z hz) (hsub z' hz') e))
  · rw [show (fun z => h (c • (z + b))) = h ∘ fun z : ℂ => c • (z + b) from rfl,
      mfderiv_comp (g := h) z ((hh.1.contMDiffAt (isOpen_ball.mem_nhds (hsub z hz))).mdifferentiableAt
        (by simp)) (hA.contMDiff.mdifferentiableAt (by simp))]
    refine (hh.2.2 _ (hsub z hz)).comp ?_
    have hd : HasFDerivAt (fun z : ℂ => c • (z + b)) (c • ContinuousLinearMap.id ℝ ℂ) z :=
      ((hasFDerivAt_id z).add_const b).const_smul c
    rw [mfderiv_eq_fderiv, hd.fderiv]
    exact smul_right_injective ℂ hc

/-- A disc is an open map. -/
theorem IsBallChart.isOpen_image {h : ℂ → S} {r : ℝ} (hh : IsBallChart h r) {W : Set ℂ}
    (hW : IsOpen W) (hWr : W ⊆ ball 0 r) : IsOpen (h '' W) :=
  Manifold.isOpen_image_of_isLocalDiffeomorphAt hW fun z hz =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      ((eventually_mem_nhds_iff.2 (isOpen_ball.mem_nhds (hWr hz))).mono fun _ hy =>
        hh.1.contMDiffAt hy)
      ⟨hh.2.2 z (hWr hz), (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h z).toLinearMap) rfl).1
        (hh.2.2 z (hWr hz))⟩

/-- The inverse of a disc is smooth on its image. -/
theorem IsBallChart.contMDiffAt_inv {h : ℂ → S} {r : ℝ} (hh : IsBallChart h r) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) r) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (invFunOn h (ball 0 r)) (h z) :=
  (Manifold.isLocalDiffeomorphAt_invFunOn isOpen_ball hh.2.1 hz
    (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      ((eventually_mem_nhds_iff.2 (isOpen_ball.mem_nhds hz)).mono fun _ hy => hh.1.contMDiffAt hy)
      ⟨hh.2.2 z hz, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h z).toLinearMap) rfl).1
        (hh.2.2 z hz)⟩)).contMDiffAt

/-- A smooth local coordinate written over a chart gives discs in every neighbourhood. -/
theorem exists_ballChart_of_coordinates (x : S) (Hc : OpenPartialHomeomorph ℂ ℂ)
    (h0 : (0 : ℂ) ∈ Hc.source) (hH0 : Hc 0 = chartAt ℂ x x)
    (hs : ContDiffOn ℝ ∞ Hc Hc.source) (hs' : ContDiffOn ℝ ∞ Hc.symm Hc.target)
    {U : Set S} (hU : U ∈ 𝓝 x) :
    ∃ ε > 0, IsBallChart (fun z => (chartAt ℂ x).symm (Hc z)) ε ∧
      (chartAt ℂ x).symm (Hc 0) = x ∧ ∀ z ∈ ball (0 : ℂ) ε, (chartAt ℂ x).symm (Hc z) ∈ U := by
  set φ := chartAt ℂ x
  have hx : x ∈ φ.source := mem_chart_source ℂ x
  have ht : Hc 0 ∈ φ.target := hH0 ▸ φ.map_source hx
  have hcont : ContinuousAt (fun z => φ.symm (Hc z)) 0 :=
    ContinuousAt.comp (g := φ.symm) (φ.continuousAt_symm ht) (Hc.continuousAt h0)
  have hval : φ.symm (Hc 0) = x := by rw [hH0, φ.left_inv hx]
  obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff_ball.1 ((Hc.open_source.eventually_mem h0).and
    (((Hc.continuousAt h0).eventually_mem (φ.open_target.mem_nhds ht)).and
      (hcont.eventually_mem (s := U) (by rwa [hval]))))
  have hmax : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S := IsManifold.chart_mem_maximalAtlas x
  refine ⟨ε, hε, ⟨(contMDiffOn_symm_of_mem_maximalAtlas hmax).comp
    (hs.contMDiffOn.mono fun z hz => (hsub z hz).1) fun z hz => (hsub z hz).2.1, ?_, ?_⟩, hval,
    fun z hz => (hsub z hz).2.2⟩
  · intro z hz z' hz' e
    exact Hc.injOn (hsub z hz).1 (hsub z' hz').1
      (φ.symm.injOn (hsub z hz).2.1 (hsub z' hz').2.1 e)
  · intro z hz
    obtain ⟨h1, h2, -⟩ := hsub z hz
    have hg : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y => Hc.symm (φ y)) (φ.symm (Hc z)) := by
      have ha : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ (φ.symm (Hc z)) :=
        (contMDiffOn_of_mem_maximalAtlas hmax).contMDiffAt
          (φ.open_source.mem_nhds (φ.map_target h2))
      refine ContMDiffAt.comp (g := Hc.symm) _ ?_ ha
      rw [φ.right_inv h2]
      exact (hs'.contDiffAt (Hc.open_target.mem_nhds (Hc.map_source h1))).contMDiffAt
    have hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y => φ.symm (Hc y)) z :=
      ((contMDiffOn_symm_of_mem_maximalAtlas hmax).contMDiffAt (φ.open_target.mem_nhds h2)).comp z
        ((hs.contDiffAt (Hc.open_source.mem_nhds h1)).contMDiffAt)
    have he : ((fun y => Hc.symm (φ y)) ∘ fun y => φ.symm (Hc y)) =ᶠ[𝓝 z] id := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      show Hc.symm (φ (φ.symm (Hc y))) = y
      rw [φ.right_inv (hsub y hy).2.1, Hc.left_inv (hsub y hy).1]
    have hd := mfderiv_comp z (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
    rw [he.mfderiv_eq, mfderiv_id] at hd
    intro v w hvw
    have hv := congrArg (fun T : ℂ →L[ℝ] ℂ => T v) hd
    have hw := congrArg (fun T : ℂ →L[ℝ] ℂ => T w) hd
    exact hv.trans ((congrArg _ hvw).trans hw.symm)

/-- **Discs about a point.** -/
theorem exists_ballChart (x : S) {U : Set S} (hU : U ∈ 𝓝 x) :
    ∃ h : ℂ → S, IsBallChart h 1 ∧ h 0 = x ∧ h '' ball 0 1 ⊆ U := by
  let Hc : OpenPartialHomeomorph ℂ ℂ :=
    (Homeomorph.addLeft (chartAt ℂ x x)).toOpenPartialHomeomorph
  obtain ⟨ε, hε, hb, h0, hsub⟩ := exists_ballChart_of_coordinates x Hc (mem_univ _)
    (add_zero _) (contDiff_const.add contDiff_id).contDiffOn
    (contDiff_const.add contDiff_id).contDiffOn hU
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, ε • (z + 0) ∈ ball (0 : ℂ) ε := fun z hz => by
    rw [add_zero, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hε.le]
    exact mul_lt_of_lt_one_right hε (mem_ball_zero_iff.1 hz)
  refine ⟨_, hb.affine hε.ne' hmem, ?_, image_subset_iff.2 fun z hz => hsub _ (hmem z hz)⟩
  simpa using h0

/-- **Discs along a curve.** -/
theorem exists_lineChart [T2Space S] {c : Circle → S} (hc : Continuous c) (hinj : Injective c)
    {s : Circle} (hs : ∀ᶠ u in 𝓝 s, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c u)
    (hv : HeegaardFloer.velocity c s ≠ 0) {U : Set S} (hU : U ∈ 𝓝 (c s)) :
    ∃ h : ℂ → S, IsBallChart h 1 ∧ h 0 = c s ∧ h '' ball 0 1 ⊆ U ∧
      range c ∩ h '' ball 0 1 = h '' (ball 0 1 ∩ {z | z.im = 0}) := by
  set x := c s
  set φ := chartAt ℂ x
  set γ : ℝ → ℂ := fun θ => φ (c (s * Circle.exp θ)) with hγdef
  have hexp : Tendsto (fun θ : ℝ => s * Circle.exp θ) (𝓝 0) (𝓝 s) :=
    ((map_continuous Circle.exp).const_mul s).tendsto' 0 s (by simp)
  obtain ⟨W, hWsub, hW, hW0⟩ := _root_.eventually_nhds_iff.1 ((hexp.eventually hs).and
    (((hc.continuousAt.tendsto.comp hexp).eventually
      (φ.open_source.eventually_mem (mem_chart_source ℂ x)))))
  have hγ : ContDiffOn ℝ ∞ γ W := by
    intro θ hθ
    obtain ⟨h1, h2⟩ := hWsub θ hθ
    refine ContMDiffAt.contDiffAt ?_ |>.contDiffWithinAt
    exact ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)).contMDiffAt
      (φ.open_source.mem_nhds h2)).comp θ (h1.comp θ
        ((contMDiff_const.mul contMDiff_circleExp) θ))
  set δ : ℝ → ℂ := fun b => γ 0 + b • (Complex.I * deriv γ 0) with hδdef
  have hγ0 : deriv γ 0 ≠ 0 := hv
  have hδ' : deriv δ 0 = Complex.I * deriv γ 0 := by
    refine HasDerivAt.deriv ?_
    simpa [hδdef] using ((hasDerivAt_id (0 : ℝ)).smul_const (Complex.I * deriv γ 0)).const_add (γ 0)
  obtain ⟨Hc, hH0, hH, hline, hHs, hHs'⟩ := FloerAnalysis.TorusChart.exists_curvesStraightening
    (δ := δ) hW hW0 hγ (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
    (by simp [hδdef]) (by
      rw [hδ', ← mul_assoc, mul_comm _ Complex.I, mul_assoc, ← Complex.normSq_eq_conj_mul_self]
      simpa using hγ0)
  have hH' : Hc 0 = φ x := by simpa [hγdef] using hH
  have h1 := FloerAnalysis.TorusChart.eventually_mem_range_iff hc hinj s hH0 hH' (u := 1)
    (by simp) (hline.mono fun a ha => by simpa using ha.1)
  obtain ⟨ε₁, hε₁, hiff⟩ := Metric.eventually_nhds_iff_ball.1 h1
  obtain ⟨ε₂, hε₂, hb, h0, hsub⟩ := exists_ballChart_of_coordinates x Hc hH0 hH' hHs hHs' hU
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, ε • (z + 0) ∈ ball (0 : ℂ) ε := fun z hz => by
    rw [add_zero, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hε.le]
    exact mul_lt_of_lt_one_right hε (mem_ball_zero_iff.1 hz)
  have hmem₂ : ∀ z ∈ ball (0 : ℂ) 1, ε • (z + 0) ∈ ball (0 : ℂ) ε₂ := fun z hz =>
    ball_subset_ball (min_le_right _ _) (hmem z hz)
  have hreal : ∀ z ∈ ball (0 : ℂ) 1, φ.symm (Hc (ε • (z + 0))) ∈ range c ↔ z.im = 0 := fun z hz => by
    refine (hiff _ (ball_subset_ball (min_le_left _ _) (hmem z hz))).trans ⟨?_, fun h => ?_⟩
    · rintro ⟨a, ha⟩
      have := congrArg Complex.im ha
      simpa [hε.ne'] using this
    · exact ⟨ε * z.re, Complex.ext (by simp) (by simp [h])⟩
  refine ⟨_, hb.affine hε.ne' hmem₂, by simpa using h0,
    image_subset_iff.2 fun z hz => hsub _ (hmem₂ z hz), ?_⟩
  ext y
  constructor
  · rintro ⟨hy, z, hz, rfl⟩
    exact ⟨z, ⟨hz, (hreal z hz).1 hy⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hzim⟩, rfl⟩
    exact ⟨(hreal z hz).2 hzim, z, hz, rfl⟩

/-- **Families read in a disc.**  A family of the plane supported in the disc of radius `r` is read
through a disc as a family of diffeomorphisms which moves only points of its image. -/
theorem exists_family_of_chart [T2Space S] {h : ℂ → S} {r : ℝ} (hr : 0 < r)
    (hh : IsBallChart h r) {Θ : ℝ → ℂ → ℂ} (hΘ : Manifold.IsSupportedFamily (ball 0 r) Θ) :
    ∃ Ξ : ℝ → S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × S => Ξ p.1 p.2) ∧
      (∀ x, Ξ 0 x = x) ∧ (∀ t, ∀ z ∈ ball (0 : ℂ) r, Ξ t (h z) = h (Θ t z)) ∧
      ∀ t, ∀ x ∉ h '' ball 0 r, Ξ t x = x := by
  let U : Opens ℂ := ⟨ball 0 r, isOpen_ball⟩
  have : Nonempty U := ⟨⟨0, mem_ball_self hr⟩⟩
  obtain ⟨C, hC, hCU, hfix⟩ := hΘ.2.2.2
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hsm : ∀ {T : ℝ → ℂ → ℂ} (_ : ContDiff ℝ ∞ (uncurry T))
      (hT : ∀ t, MapsTo (T t) (ball 0 r) (ball (0 : ℂ) r)),
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        fun p : ℝ × U => (⟨T p.1 p.2, hT p.1 p.2.2⟩ : U) := by
    intro T hTs hT p
    refine (ContMDiffAt.subtypeVal_comp_iff U _ p).1 ?_
    exact ContMDiffAt.comp (g := uncurry T) (f := fun p : ℝ × U => (p.1, (p.2 : ℂ))) p
      (hTs.contMDiff _)
      (contMDiffAt_fst.prodMk_space ((contMDiff_subtype_val _).comp p contMDiffAt_snd))
  have hq : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (h ∘ Subtype.val : U → S) := fun x => by
    have hx : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h (x : ℂ) := hh.1.contMDiffAt (isOpen_ball.mem_nhds x.2)
    have hev : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (h ∘ Subtype.val : U → S) y :=
      Eventually.of_forall fun y =>
        (hh.1.contMDiffAt (isOpen_ball.mem_nhds y.2)).comp y (contMDiff_subtype_val y)
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint hev ?_
    rw [mfderiv_comp x (hx.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)),
      Manifold.mfderiv_opens_subtype_val]
    exact ⟨hh.2.2 _ x.2, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h (x : ℂ)).toLinearMap) rfl).1
      (hh.2.2 _ x.2)⟩
  obtain ⟨Ξ, hΞ, hΞ0, hΞq, hΞout⟩ := Manifold.exists_diffeomorph_family_implant
    (q := (h ∘ Subtype.val : U → S))
    (fun a b e => Subtype.ext (hh.2.1 a.2 b.2 e)) hq
    (C := Subtype.val ⁻¹' C) (Subtype.isCompact_iff.2 (by
      rwa [image_preimage_eq_of_subset fun z hz => ⟨⟨z, hCU hz⟩, rfl⟩]))
    (k := fun t z => ⟨Θ t z, hΘ.mapsTo t z.2⟩) (l := fun t z => ⟨Θ' t z, hΘ'.mapsTo t z.2⟩)
    (hsm hΘ.1 fun t => hΘ.mapsTo t) (hsm hΘ'.1 fun t => hΘ'.mapsTo t)
    (fun t z => Subtype.ext (hinv t z).2) (fun t z => Subtype.ext (hinv t z).1)
    (fun z => Subtype.ext (hΘ.2.1 z)) fun t z hz => Subtype.ext (hfix t z hz)
  exact ⟨Ξ, hΞ, hΞ0, fun t z hz => hΞq t ⟨z, hz⟩, fun t x hx =>
    hΞout t x fun ⟨z, _, hz⟩ => hx ⟨z, z.2, hz⟩⟩

end FloerTheory.BorderedUniqueness

end
