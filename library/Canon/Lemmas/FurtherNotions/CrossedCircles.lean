/-
Circles in space and in the 3-torus, and closed surfaces that cross them.
-/
import Canon.Knot.Standard
import Canon.Lemmas.GaugeAnalysis.PreimageParity
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.SubmersionChart
import Canon.Lemmas.FurtherNotions.CurveCrossing
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Tactic

/-!
# Circles crossed by closed surfaces

A smooth map from a closed surface to the plane takes a regular value an even number of times.
The unit circle of space is the zero set of a map to the plane, which has bijective differential on
every surface transverse to the circle.  Unit spheres are transverse to the curves that are tangent
to them nowhere; one of them crosses the unit circle in two points.  In the 3-torus a circle factor
is crossed in one point by the torus of the other two factors.

## Main results

* `FurtherNotions.CurveCrossing.even_ncard_preimage_regular`: regular values of maps to the plane.
* `FurtherNotions.CurveCrossing.bijective_fderiv_planeMap_comp`: surfaces transverse to the unit circle.
* `FurtherNotions.CurveCrossing.exists_sphere_crossing_twice`: a sphere that crosses the unit circle.
* `FurtherNotions.CurveCrossing.transverse_levelTorus`, `FurtherNotions.CurveCrossing.preimage_torusCircle`:
  a torus that crosses a circle factor once.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Module Topology Filter
open Manifold (FlatTorus)

noncomputable section

namespace FurtherNotions.CurveCrossing

/-- Euclidean space of dimension three. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- A smooth map from a closed surface to the plane takes a regular value an even number of
times. -/
theorem even_ncard_preimage_regular {F : Type} [TopologicalSpace F]
    [ChartedSpace Plane F] [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [T2Space F] {g : F → Plane}
    (hg : ContMDiff (𝓡 2) 𝓘(ℝ, Plane) ∞ g) {c : Plane} (h : ∀ x, g x = c →
      Function.Bijective (fderiv ℝ (g ∘ (extChartAt (𝓡 2) x).symm) (extChartAt (𝓡 2) x x))) :
    Even (g ⁻¹' {c}).ncard :=
  TopManifold.even_ncard_preimage_singleton ⟨g, hg.continuous⟩ c fun x hx => by
    obtain ⟨e, he, -, heq, -⟩ := Manifold.exists_openPartialHomeomorph_of_bijective_fderiv
      isOpen_univ (mem_univ x) hg.contMDiffOn (h x hx)
    refine ⟨e.source, e.open_source, he, ?_⟩
    rw [show e.source.domRestrict (⟨g, hg.continuous⟩ : C(F, Plane)) =
      e.source.domRestrict e from funext fun y => (heq y y.2).symm]
    exact e.isOpenEmbedding_restrict

/-- The empty link. -/
def emptyLink {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ Space H) (Y : Type*)
    [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [T2Space Y] : Knot.Link I Y 0 where
  toFun i := i.elim0
  contMDiff' i := i.elim0
  periodic' i := i.elim0
  mfderiv_ne_zero' i := i.elim0
  injective' i := i.elim0

theorem carrier_emptyLink {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ Space H)
    (Y : Type*) [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [T2Space Y] :
    (emptyLink I Y).carrier = ∅ := iUnion_of_empty _

/-- A map to the plane with the unit circle as its zero set. -/
def planeMap (x : Space) : Plane := !₂[x 0 ^ 2 + x 1 ^ 2 - 1, x 2]

theorem contDiff_planeMap : ContDiff ℝ ∞ planeMap := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun x : Space => x 0 ^ 2 + x 1 ^ 2 - 1
    fun_prop
  · show ContDiff ℝ ∞ fun x : Space => x 2
    fun_prop

theorem fderiv_planeMap (x v : Space) :
    fderiv ℝ planeMap x v = !₂[2 * x 0 * v 0 + 2 * x 1 * v 1, v 2] := by
  have hd : HasFDerivAt planeMap (fderiv ℝ planeMap x) x :=
    (contDiff_planeMap.differentiable (by simp) x).hasFDerivAt
  have h (i : Fin 2) : HasFDerivAt (fun y => planeMap y i)
      ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).comp (fderiv ℝ planeMap x)) x :=
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp x hd
  have hc (i : Fin 3) : HasFDerivAt (fun y : Space => y i)
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt
  ext i
  fin_cases i
  · have h1 := congrArg (fun A : Space →L[ℝ] ℝ => A v)
      ((h 0).unique ((((hc 0).pow 2).add ((hc 1).pow 2)).sub_const 1))
    simpa using h1
  · exact congrArg (fun A : Space →L[ℝ] ℝ => A v) ((h 1).unique (hc 2))

theorem mem_carrier_unknot {x : Space} : x ∈ Knot.unknot.carrier ↔ planeMap x = 0 := by
  constructor
  · intro hx
    obtain ⟨_, t, rfl⟩ := mem_iUnion.1 hx
    ext i
    fin_cases i
    · show Real.cos t ^ 2 + Real.sin t ^ 2 - 1 = 0
      rw [Real.cos_sq_add_sin_sq, sub_self]
    · rfl
  · intro hx
    have h0 : x 0 ^ 2 + x 1 ^ 2 - 1 = 0 := congrArg (fun v : Plane => v 0) hx
    have h1 : x 2 = 0 := congrArg (fun v : Plane => v 1) hx
    obtain ⟨t, ht⟩ := Circle.exp_surjective ⟨⟨x 0, x 1⟩, mem_sphere_zero_iff_norm.2 (by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
      exact sub_eq_zero.1 h0)⟩
    have h4 : Complex.exp (t * Complex.I) = ⟨x 0, x 1⟩ := congrArg Subtype.val ht
    have h2 : Real.cos t = x 0 := by rw [← Complex.exp_ofReal_mul_I_re, h4]
    have h3 : Real.sin t = x 1 := by rw [← Complex.exp_ofReal_mul_I_im, h4]
    refine mem_iUnion.2 ⟨0, t, ?_⟩
    ext i
    fin_cases i
    exacts [h2, h3, h1.symm]

/-- Where a surface is transverse to the unit circle, the map to the plane has bijective
differential on it. -/
theorem bijective_fderiv_planeMap_comp {F : Type} [TopologicalSpace F] [ChartedSpace Plane F]
    [IsManifold (𝓡 2) ∞ F] {f : C^∞⟮𝓡 2, F; 𝓡 3, Space⟯}
    (h : Manifold.Transverse (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) f (Knot.unknot 0)) {x : F}
    (hx : f x ∈ Knot.unknot.carrier) : Function.Bijective
      (fderiv ℝ ((planeMap ∘ f) ∘ (extChartAt (𝓡 2) x).symm) (extChartAt (𝓡 2) x x)) := by
  obtain ⟨i, t, ht⟩ := mem_iUnion.1 hx
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have hf : MDifferentiableAt (𝓡 2) (𝓡 3) f x :=
    f.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  let D : Plane →L[ℝ] Space := mfderiv (𝓡 2) (𝓡 3) f x
  let A : Space →L[ℝ] Plane := fderiv ℝ planeMap (f x)
  have e : fderiv ℝ ((planeMap ∘ f) ∘ (extChartAt (𝓡 2) x).symm) (extChartAt (𝓡 2) x x) =
      A ∘L D := by
    have h1 : HasFDerivWithinAt (f ∘ (extChartAt (𝓡 2) x).symm) D (range (𝓡 2))
        (extChartAt (𝓡 2) x x) := hf.hasMFDerivAt.2
    rw [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h1
    have h2 : HasFDerivAt planeMap A ((f ∘ (extChartAt (𝓡 2) x).symm) (extChartAt (𝓡 2) x x)) := by
      rw [Function.comp_apply, extChartAt_to_inv]
      exact (contDiff_planeMap.differentiable (by simp) _).hasFDerivAt
    exact (h2.comp _ h1).fderiv
  have hv : fderiv ℝ (Knot.unknot 0) t 1 = !₂[-Real.sin t, Real.cos t, 0] :=
    (Knot.hasDerivAt_unknotCurve t).deriv
  have hsur : Function.Surjective (A ∘L D) := fun v => by
    obtain ⟨⟨u, r⟩, hur⟩ := h x t ht.symm !₂[v 0 / 2 * Real.cos t, v 0 / 2 * Real.sin t, v 1]
    have hr : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.unknot 0) t r = r • !₂[-Real.sin t, Real.cos t, 0] := by
      rw [mfderiv_eq_fderiv, ← hv]
      exact (congrArg _ (mul_one r).symm).trans ((fderiv ℝ (Knot.unknot 0) t).map_smul r 1)
    have hDu : D u = !₂[v 0 / 2 * Real.cos t, v 0 / 2 * Real.sin t, v 1] -
        r • !₂[-Real.sin t, Real.cos t, 0] := eq_sub_of_add_eq (hr ▸ hur)
    refine ⟨u, ?_⟩
    have hx0 : f x 0 = Real.cos t := congrArg (fun v : Space => v 0) ht.symm
    have hx1 : f x 1 = Real.sin t := congrArg (fun v : Space => v 1) ht.symm
    show fderiv ℝ planeMap (f x) (D u) = v
    rw [fderiv_planeMap, hDu, hx0, hx1]
    have hcs := Real.cos_sq_add_sin_sq t
    ext i
    fin_cases i
    · simp
      linear_combination v 0 * hcs
    · simp
  rw [e]
  exact ⟨(LinearMap.injective_iff_surjective (f := (A ∘L D).toLinearMap)).2 hsur, hsur⟩

theorem fact_finrank_space : Fact (finrank ℝ Space = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank_space

/-- The unit sphere about a point. -/
def sphereAbout (c : Space) : C^∞⟮𝓡 2, Metric.sphere (0 : Space) 1; 𝓡 3, Space⟯ :=
  ⟨fun z => z + c, contMDiff_coe_sphere.add contMDiff_const⟩

/-- A sphere is transverse to a curve that is tangent to it nowhere. -/
theorem transverse_sphereAbout {c : Space} {γ : ℝ → Space} (hγ : Differentiable ℝ γ)
    (h : ∀ (z : Metric.sphere (0 : Space) 1) t, (z : Space) + c = γ t →
      ⟪(z : Space), deriv γ t⟫ ≠ 0) :
    Manifold.Transverse (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) (sphereAbout c) γ := by
  intro z t hz y
  have h0 := h z t hz
  have hmem : y - (⟪(z : Space), y⟫ / ⟪(z : Space), deriv γ t⟫) • deriv γ t ∈
      (ℝ ∙ (z : Space))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      div_mul_cancel₀ _ h0, sub_self]
  rw [← range_mvfderiv_subtypeVal (n := 2) z] at hmem
  let D : Plane →L[ℝ] Space := mfderiv (𝓡 2) (𝓡 3) (sphereAbout c) z
  have hD : D = mvfderiv (𝓡 2) ((↑) : Metric.sphere (0 : Space) 1 → Space) z :=
    ((contMDiff_coe_sphere.mdifferentiable one_ne_zero z).hasMFDerivAt.add
      (hasMFDerivAt_const c z)).mfderiv.trans (add_zero _)
  obtain ⟨u, hu⟩ := hmem
  refine ⟨(u, ⟪(z : Space), y⟫ / ⟪(z : Space), deriv γ t⟫), ?_⟩
  let A : ℝ →L[ℝ] Space := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t
  have hA (r : ℝ) : A r = r • deriv γ t := by
    show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t r = _
    rw [mfderiv_eq_fderiv, (hγ t).hasDerivAt.hasFDerivAt.fderiv]; rfl
  show D u + A (⟪(z : Space), y⟫ / ⟪(z : Space), deriv γ t⟫) = y
  rw [hA, hD]
  exact eq_sub_iff_add_eq.1 hu

/-- A unit sphere crosses the unit circle transversely in two points. -/
theorem exists_sphere_crossing_twice :
    ∃ f : C^∞⟮𝓡 2, Metric.sphere (0 : Space) 1; 𝓡 3, Space⟯,
      Manifold.Transverse (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) f (Knot.unknot 0) ∧
        (f ⁻¹' Knot.unknot.carrier).ncard = 2 := by
  have hd (t : ℝ) : deriv (Knot.unknot 0) t = !₂[-Real.sin t, Real.cos t, 0] :=
    (Knot.hasDerivAt_unknotCurve t).deriv
  have hz (z : Metric.sphere (0 : Space) 1) : z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq z.1
    rw [norm_eq_of_mem_sphere z, Fin.sum_univ_three] at h
    simpa using h.symm
  refine ⟨sphereAbout !₂[1, 1, 0], transverse_sphereAbout
    (fun t => (Knot.hasDerivAt_unknotCurve t).differentiableAt) fun z t h hi => ?_, ?_⟩
  · have h0 : z.1 0 = Real.cos t - 1 := eq_sub_of_add_eq (congrArg (fun v : Space => v 0) h)
    have h1 : z.1 1 = Real.sin t - 1 := eq_sub_of_add_eq (congrArg (fun v : Space => v 1) h)
    have h2 : z.1 2 = 0 - 0 := eq_sub_of_add_eq (congrArg (fun v : Space => v 2) h)
    have h3 : z.1 0 * -Real.sin t + z.1 1 * Real.cos t = 0 := by
      rw [hd] at hi
      simpa [PiLp.inner_apply, Fin.sum_univ_three, mul_comm] using hi
    have h4 := hz z
    rw [h0, h1] at h3
    rw [h0, h1, h2] at h4
    have h5 := Real.cos_sq_add_sin_sq t
    have h6 : Real.sin t = Real.cos t := by linarith
    rw [h6] at h4 h5
    nlinarith
  · have hp : (!₂[0, -1, 0] : Space) ∈ Metric.sphere (0 : Space) 1 := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    have hq : (!₂[-1, 0, 0] : Space) ∈ Metric.sphere (0 : Space) 1 := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    have hne : (⟨_, hp⟩ : Metric.sphere (0 : Space) 1) ≠ ⟨_, hq⟩ := fun e => by
      simpa using congrArg (fun z : Metric.sphere (0 : Space) 1 => z.1 0) e
    refine (congrArg ncard (ext fun z => ?_)).trans (ncard_pair hne)
    rw [mem_preimage, mem_carrier_unknot]
    constructor
    · intro h
      have h0 : (z.1 0 + 1) ^ 2 + (z.1 1 + 1) ^ 2 - 1 = 0 := congrArg (fun v : Plane => v 0) h
      have h1 : z.1 2 + 0 = 0 := congrArg (fun v : Plane => v 1) h
      have h2 := hz z
      rw [add_zero] at h1
      rw [h1] at h2
      have h3 : z.1 1 = -1 - z.1 0 := by linarith
      rw [h3] at h2
      have h4 : z.1 0 * (z.1 0 + 1) = 0 := by linarith
      rcases mul_eq_zero.1 h4 with h5 | h5
      · refine Or.inl (Subtype.ext ?_)
        ext i
        fin_cases i
        exacts [h5, by simpa [h5] using h3, h1]
      · have h6 : z.1 0 = -1 := eq_neg_of_add_eq_zero_left h5
        refine Or.inr (Subtype.ext ?_)
        ext i
        fin_cases i
        exacts [h6, by simpa [h6] using h3, h1]
    · rintro (rfl | rfl)
      · ext i
        fin_cases i <;> simp [planeMap, sphereAbout]
      · ext i
        fin_cases i <;> simp [planeMap, sphereAbout]

/-! ### A circle factor of the 3-torus -/

/-- A line along the last axis, which closes up in the torus after time `2π`. -/
def axisCurve (t : ℝ) : Space := (t / (2 * Real.pi)) • EuclideanSpace.single 2 1

theorem hasDerivAt_axisCurve (t : ℝ) :
    HasDerivAt axisCurve ((1 / (2 * Real.pi)) • EuclideanSpace.single 2 1) t :=
  ((hasDerivAt_id t).div_const _).smul_const _

theorem contDiff_axisCurve : ContDiff ℝ ∞ axisCurve :=
  (contDiff_id.div_const _).smul contDiff_const

theorem mfderiv_proj_axisCurve (t r : ℝ) :
    (show Space from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (FlatTorus.proj ∘ axisCurve) t r) =
      (r / (2 * Real.pi)) • EuclideanSpace.single 2 1 := by
  rw [mfderiv_comp t ((FlatTorus.contMDiff_proj ∞).mdifferentiableAt (by simp))
    (hasDerivAt_axisCurve t).differentiableAt.mdifferentiableAt, FlatTorus.mfderiv_proj,
    mfderiv_eq_fderiv, (hasDerivAt_axisCurve t).hasFDerivAt.fderiv]
  show r • (1 / (2 * Real.pi)) • (EuclideanSpace.single 2 1 : Space) = _
  rw [smul_smul, mul_one_div]

/-- A circle factor of the 3-torus. -/
def torusCircle : Knot.Link (𝓡 3) (FlatTorus 3) 1 where
  toFun _ := FlatTorus.proj ∘ axisCurve
  contMDiff' _ := (FlatTorus.contMDiff_proj ∞).comp contDiff_axisCurve.contMDiff
  periodic' _ t := by
    show FlatTorus.proj (axisCurve (t + 2 * Real.pi)) = FlatTorus.proj (axisCurve t)
    rw [axisCurve, add_div, div_self Real.two_pi_pos.ne', add_smul, one_smul]
    exact FlatTorus.proj_add_single_one _ _
  mfderiv_ne_zero' _ t h := by
    have h1 : (0 : Space) = _ :=
      (congrArg (fun A : ℝ →L[ℝ] Space => A 1) h).symm.trans (mfderiv_proj_axisCurve t 1)
    simpa using congrArg (fun v : Space => v 2) h1
  injective' i j s t h := by
    obtain ⟨k, hk⟩ := FlatTorus.proj_eq_proj_iff.1 h 2
    refine ⟨Subsingleton.elim _ _, -k, ?_⟩
    have h1 : t / (2 * Real.pi) - s / (2 * Real.pi) = k := by simpa [axisCurve] using hk
    rw [← sub_div, div_eq_iff Real.two_pi_pos.ne'] at h1
    push_cast
    linarith

/-- The plane of the first two axes. -/
def levelPlane : Plane →L[ℝ] Space :=
  (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 1)

theorem levelPlane_apply (v : Plane) : levelPlane v = !₂[v 0, v 1, 0] := by
  ext i
  fin_cases i <;> simp [levelPlane]

/-- The torus over the plane of the first two axes, as a map. -/
def levelMap (q : FlatTorus 2) : FlatTorus 3 := fun i => ![q 0, q 1, 0] i

theorem levelMap_proj (v : Plane) :
    levelMap (FlatTorus.proj v) = FlatTorus.proj (levelPlane v) := by
  funext i
  show _ = ((levelPlane v i : ℝ) : AddCircle (1 : ℝ))
  rw [levelPlane_apply]
  fin_cases i <;> rfl

theorem contMDiff_levelMap : ContMDiff (𝓡 2) (𝓡 3) ∞ levelMap := fun q => by
  obtain ⟨v, rfl⟩ := FlatTorus.proj_surjective q
  have h := FlatTorus.isLocalDiffeomorph_proj (d := 2) ∞ v
  refine (((FlatTorus.contMDiff_proj ∞).comp levelPlane.contMDiff).contMDiffAt.comp _
    h.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [h.localInverse_eventuallyEq_right] with p hp
  exact (congrArg levelMap hp.symm).trans (levelMap_proj _)

theorem mfderiv_levelMap (v : Plane) :
    mfderiv (𝓡 2) (𝓡 3) levelMap (FlatTorus.proj v) = levelPlane := by
  have h := mfderiv_comp v ((contMDiff_levelMap).mdifferentiableAt (by simp))
    ((FlatTorus.contMDiff_proj (d := 2) ∞).mdifferentiableAt (x := v) (by simp))
  rw [show levelMap ∘ FlatTorus.proj = FlatTorus.proj ∘ levelPlane from funext levelMap_proj,
    mfderiv_comp v ((FlatTorus.contMDiff_proj ∞).mdifferentiableAt (by simp))
    levelPlane.mdifferentiableAt, FlatTorus.mfderiv_proj, FlatTorus.mfderiv_proj,
    levelPlane.mfderiv_eq] at h
  exact h.symm

/-- The torus over the plane of the first two axes. -/
def levelTorus : C^∞⟮𝓡 2, FlatTorus 2; 𝓡 3, FlatTorus 3⟯ := ⟨levelMap, contMDiff_levelMap⟩

theorem transverse_levelTorus (k : Fin 1) :
    Manifold.Transverse (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) (id ∘ levelTorus) (torusCircle k) := by
  intro q t _ w
  obtain ⟨v, rfl⟩ := FlatTorus.proj_surjective q
  refine ⟨(!₂[w 0, w 1], w 2 * (2 * Real.pi)), ?_⟩
  show (show Space from mfderiv (𝓡 2) (𝓡 3) levelMap (FlatTorus.proj v) !₂[w 0, w 1]) +
    (show Space from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (FlatTorus.proj ∘ axisCurve) t
      (w 2 * (2 * Real.pi))) = w
  rw [mfderiv_proj_axisCurve, mfderiv_levelMap, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
  show levelPlane !₂[w 0, w 1] + _ = w
  rw [levelPlane_apply]
  ext i
  fin_cases i <;> simp

theorem preimage_torusCircle : (id ∘ levelTorus) ⁻¹' torusCircle.carrier = {FlatTorus.proj 0} := by
  ext q
  obtain ⟨v, rfl⟩ := FlatTorus.proj_surjective q
  constructor
  · intro hv
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hv
    have h := FlatTorus.proj_eq_proj_iff.1
      (show FlatTorus.proj (axisCurve t) = _ from ht.trans (levelMap_proj v))
    refine (FlatTorus.proj_eq_proj_iff.2 fun i => ?_).symm
    fin_cases i
    · simpa [axisCurve, levelPlane_apply] using h 0
    · simpa [axisCurve, levelPlane_apply] using h 1
  · intro hv
    refine mem_iUnion.2 ⟨0, 0, ?_⟩
    rw [mem_singleton_iff.1 hv]
    show FlatTorus.proj (axisCurve 0) = levelMap (FlatTorus.proj 0)
    rw [levelMap_proj, map_zero, axisCurve, zero_div, zero_smul]

end FurtherNotions.CurveCrossing

end
