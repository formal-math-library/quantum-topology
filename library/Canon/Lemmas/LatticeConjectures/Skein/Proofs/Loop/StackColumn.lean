/-
Curves of the top layer in the box of a vertex.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.CutFigures
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackLanes
import Canon.Lemmas.RibbonGraph.CurveCalculus
import Canon.Lemmas.RibbonGraph.Stacks

/-!
# Curves of the top layer in the box of a vertex

A curve of the upper half of the cube in the middle plane goes under the box of a vertex to a
curve over the plane of the vertex, and the first coordinate goes to a positive multiple of the
direction to the top sheet. A vertical of the cube is the vertical over its place.

## Main results

* `LatticeConjectures.Skein.StackProfile.contDiffAt_rowAt`,
  `LatticeConjectures.Skein.StackProfile.contDiffAt_heightAt`: the places are smooth.
* `LatticeConjectures.Skein.StackProfile.map_curveFigure_top`: the image of a curve.
* `LatticeConjectures.Skein.StackProfile.curveFigureOn_eq_vertical`: the image of a vertical.
-/

open CombinatorialMapB CategoryTheory Set RibbonGraphB Real Filter
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

namespace StackProfile

variable (K : StackProfile)

/-- The positions and the heights of the cube form open sets. -/
theorem isOpen_range_across_upright : IsOpen (range K.across) ∧ IsOpen (range K.upright) := by
  refine ⟨?_, ?_⟩
  · have h : range K.across =
        (fun x : ℝ => (x, K.upright 0, depthPlace 0)) ⁻¹' range K.coords := by
      ext x
      refine ⟨fun hx => K.mem_range_coords hx ⟨0, rfl⟩ ⟨0, rfl⟩, ?_⟩
      rintro ⟨q, hq⟩
      exact ⟨q.2.1, congrArg Prod.fst hq⟩
    rw [h]
    exact K.contDiffOn_back.1.preimage (by fun_prop)
  · have h : range K.upright =
        (fun y : ℝ => (K.across 0, y, depthPlace 0)) ⁻¹' range K.coords := by
      ext y
      refine ⟨fun hy => K.mem_range_coords ⟨0, rfl⟩ hy ⟨0, rfl⟩, ?_⟩
      rintro ⟨q, hq⟩
      exact ⟨q.2.2, congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hq⟩
    rw [h]
    exact K.contDiffOn_back.1.preimage (by fun_prop)

/-- The place in the row is smooth, with a positive velocity. -/
theorem contDiffAt_rowAt {x : ℝ} (hx : x ∈ range K.across) :
    ContDiffAt ℝ ∞ K.rowAt x ∧ 0 < deriv K.rowAt x := by
  have hq : ((x, K.upright 0, depthPlace 0) : ℝ × ℝ × ℝ) ∈ range K.coords :=
    K.mem_range_coords hx ⟨0, rfl⟩ ⟨0, rfl⟩
  have h : ContDiffAt ℝ ∞ K.rowAt x :=
    (contDiff_snd.fst.contDiffAt).comp x
      ((K.contDiffOn_back.2.contDiffAt (K.contDiffOn_back.1.mem_nhds hq)).comp x
        (contDiffAt_id.prodMk contDiffAt_const))
  refine ⟨h, ?_⟩
  obtain ⟨r, rfl⟩ := hx
  have hd := (h.differentiableAt (by simp)).hasDerivAt.comp r
    (K.contDiff_across.differentiable (by simp) r).hasDerivAt
  have e : HasDerivAt (K.rowAt ∘ K.across) 1 r :=
    (hasDerivAt_id r).congr_of_eventuallyEq (.of_forall fun u => K.rowAt_across u)
  nlinarith [hd.unique e, K.deriv_across_pos r]

/-- The height in the cube is smooth, with a positive velocity. -/
theorem contDiffAt_heightAt {y : ℝ} (hy : y ∈ range K.upright) :
    ContDiffAt ℝ ∞ K.heightAt y ∧ 0 < deriv K.heightAt y := by
  have hq : ((K.across 0, y, depthPlace 0) : ℝ × ℝ × ℝ) ∈ range K.coords :=
    K.mem_range_coords ⟨0, rfl⟩ hy ⟨0, rfl⟩
  have h : ContDiffAt ℝ ∞ K.heightAt y :=
    (contDiff_snd.snd.contDiffAt).comp y
      ((K.contDiffOn_back.2.contDiffAt (K.contDiffOn_back.1.mem_nhds hq)).comp y
        (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const)))
  refine ⟨h, ?_⟩
  obtain ⟨r, rfl⟩ := hy
  have hd := (h.differentiableAt (by simp)).hasDerivAt.comp r
    (K.contDiff_upright.differentiable (by simp) r).hasDerivAt
  have e : HasDerivAt (K.heightAt ∘ K.upright) 1 r :=
    (hasDerivAt_id r).congr_of_eventuallyEq (.of_forall fun u => K.heightAt_upright u)
  nlinarith [hd.unique e, K.deriv_upright_pos r]

/-- The height of a height inside the top layer lies inside its half of the cube. -/
theorem heightAt_mem_Ioo {y : ℝ} (hy : y ∈ Ioo (61 / 64 : ℝ) (K.upright 1)) :
    2 * K.heightAt y - 1 ∈ Ioo (0 : ℝ) 1 := by
  have hm := strictMono_of_deriv_pos K.deriv_upright_pos
  obtain ⟨h, rfl⟩ := K.mem_range_upright (y := y) ⟨by linarith [hy.1], hy.2.le⟩
  rw [K.heightAt_upright]
  rw [← K.upright_half] at hy
  constructor <;> linarith [hm.lt_iff_lt.1 hy.1, hm.lt_iff_lt.1 hy.2]

universe u w v'

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  (G : ThickGraph Γ) (v : V) {C : Type w} [Category.{v'} C]

/-- The image of a curve of the middle plane of the upper half of the cube. -/
def topCurve (r t : ℝ → ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  G.vertexMap v (K.across (r s), K.upright ((1 + t s) / 2), 0)

/-- The framing of the image of a curve of the middle plane of the upper half of the cube. -/
def topFraming (r t : ℝ → ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  fderiv ℝ (G.vertexMap v) (K.across (r s), K.upright ((1 + t s) / 2), 0) (0, 0, 1)

/-- **The image of a curve of the upper half of the cube**, framed by the first coordinate. -/
theorem map_curveFigure_top {r t : ℝ → ℝ} (hr : Differentiable ℝ r) (ht : Differentiable ℝ t)
    (d : Bool) (X : C) :
    ((curveFigure (fun s => (((1 / 2 : ℝ), r s, t s) : ℝ × ℝ × ℝ))
        (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward d) X).map (squeeze true)).map
        (K.stackBox G v) =
      curveFigureOn (Icc 0 1) (K.topCurve G v r t) (K.topFraming G v r t) (outward d) X := by
  have hγ : Differentiable ℝ fun s => (((1 / 2 : ℝ), r s, t s) : ℝ × ℝ × ℝ) :=
    (differentiable_const _).prodMk (hr.prodMk ht)
  have hB : Differentiable ℝ (K.stackBox G v) :=
    (contDiffOn_univ.1 (K.isPositiveMap_stackBox G v).contDiffOn).differentiable (by simp)
  have hsq : Differentiable ℝ (squeeze true) := fun q =>
    (hasFDerivAt_squeeze true q).differentiableAt
  rw [curveFigure, curveFigureOn_map_squeeze true hγ, curveFigureOn_map hB (hsq.comp hγ)]
  have hp : ∀ s, K.coords (squeeze true ((1 / 2 : ℝ), r s, t s)) =
      (K.across (r s), K.upright ((1 + t s) / 2), 0) := fun s => by
    simp only [squeeze, coords, level, if_true, depthPlace_half]
  refine curveFigureOn_eq_of_change (h := id) (image_id _) X fun s _ => ?_
  have hfun : K.stackBox G v ∘ squeeze true ∘ (fun s => (((1 / 2 : ℝ), r s, t s) : ℝ × ℝ × ℝ)) =
      K.topCurve G v r t := funext fun u => congrArg (G.vertexMap v) (hp u)
  obtain ⟨c, hc, hd⟩ := hasDerivAt_depthPlace (1 / 2)
  refine ⟨congrFun hfun s, ⟨1, by cases d <;> simp [outward], by rw [hfun, id, one_smul]⟩, c, hc,
    ?_⟩
  have hm := ((G.vertexMap_positive v).contDiffOn.contDiffAt (isOpen_vertexDom.mem_nhds
    (vertexCoreDom_subset (K.coords_mem (squeeze true ((1 / 2 : ℝ), r s, t s)))))).differentiableAt
      (by simp)
  simp only [Function.comp_apply, zero_div, stackBox, id]
  rw [fderiv_comp _ hm (K.contDiff_coords.differentiable (by simp) _),
    ContinuousLinearMap.comp_apply, K.fderiv_coords_apply, hp]
  simp only [mul_zero, mul_one, squeeze, topFraming]
  rw [hd.deriv, ← map_smul]
  simp

/-- **The image of a vertical of the upper half of the cube.** A framed curve that runs
monotonically over the vertical of a place from the height `61 / 64` to the top, framed towards
the top sheet, has the figure of the image of the vertical of the cube over that place. -/
theorem curveFigureOn_eq_vertical {x : ℝ} (hx : x ∈ range K.across) {I : Set ℝ} {f : ℝ → ℝ}
    {γ ν : ℝ → ℝ × ℝ × ℝ} {σ : ℝ} {d : Bool} (hI : f '' I = Icc (61 / 64) (K.upright 1))
    (hγ : ∀ θ ∈ I, ∀ᶠ u in 𝓝 θ, γ u = G.vertexMap v (x, f u, 0))
    (hν : ∀ θ ∈ I, ν θ = fderiv ℝ (G.vertexMap v) (x, f θ, 0) (0, 0, 1))
    (hf : ∀ θ ∈ I, ∃ c, 0 < σ * c * outward d ∧ HasDerivAt f c θ) (X : C) :
    curveFigureOn I γ ν σ X =
      curveFigureOn (Icc 0 1) (K.topCurve G v (fun _ => K.rowAt x) id)
        (K.topFraming G v (fun _ => K.rowAt x) id) (outward d) X := by
  have hmem : ∀ θ ∈ I, f θ ∈ Icc (61 / 64) (K.upright 1) := fun θ hθ => hI ▸ mem_image_of_mem f hθ
  have hrange : ∀ θ ∈ I, f θ ∈ range K.upright := fun θ hθ =>
    K.mem_range_upright ⟨by linarith [(hmem θ hθ).1], (hmem θ hθ).2⟩
  have hpt : ∀ y ∈ range K.upright, (K.across (K.rowAt x),
      K.upright ((1 + (2 * K.heightAt y - 1)) / 2), (0 : ℝ)) = (x, y, 0) := fun y hy => by
    rw [show (1 + (2 * K.heightAt y - 1)) / 2 = K.heightAt y by ring, K.across_rowAt hx,
      K.upright_heightAt hy]
  refine curveFigureOn_eq_of_change (h := fun θ => 2 * K.heightAt (f θ) - 1) ?_ X fun θ hθ => ?_
  · rw [show (fun θ => 2 * K.heightAt (f θ) - 1) = (fun y => 2 * K.heightAt y - 1) ∘ f from rfl,
      image_comp, hI]
    ext t
    have hm := strictMono_of_deriv_pos K.deriv_upright_pos
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨h, rfl⟩ := K.mem_range_upright (y := y) ⟨by linarith [hy.1], hy.2⟩
      rw [← K.upright_half] at hy
      simp only [K.heightAt_upright, mem_Icc]
      constructor <;> linarith [hm.le_iff_le.1 hy.1, hm.le_iff_le.1 hy.2]
    · intro ht
      refine ⟨K.upright ((1 + t) / 2), ⟨?_, hm.monotone (by linarith [ht.2])⟩, ?_⟩
      · rw [← K.upright_half]
        exact hm.monotone (by linarith [ht.1])
      · simp only [K.heightAt_upright]
        ring
  obtain ⟨c, hc, hfd⟩ := hf θ hθ
  obtain ⟨hh, hh'⟩ := K.contDiffAt_heightAt (hrange θ hθ)
  have hchange : HasDerivAt (fun θ => 2 * K.heightAt (f θ) - 1)
      (2 * (deriv K.heightAt (f θ) * c)) θ :=
    (((hh.differentiableAt (by simp)).hasDerivAt.comp θ hfd).const_mul 2).sub_const 1
  have hev : γ =ᶠ[𝓝 θ] K.topCurve G v (fun _ => K.rowAt x) id ∘
      fun θ => 2 * K.heightAt (f θ) - 1 := by
    filter_upwards [hγ θ hθ, hfd.continuousAt.eventually_mem
      (K.isOpen_range_across_upright.2.mem_nhds (hrange θ hθ))] with u hu hu'
    rw [hu]
    exact congrArg (G.vertexMap v) (hpt _ hu').symm
  have htop : Differentiable ℝ (K.topCurve G v (fun _ => K.rowAt x) id) := by
    have hcd : ContDiff ℝ ∞ (K.topCurve G v (fun _ => K.rowAt x) id) := by
      refine (G.vertexMap_positive v).contDiffOn.comp_contDiff (f := fun s : ℝ =>
        ((K.across (K.rowAt x), K.upright ((1 + s) / 2), 0) : ℝ × ℝ × ℝ))
        (contDiff_const.prodMk ((K.contDiff_upright.comp
          ((contDiff_const.add contDiff_id).div_const 2)).prodMk contDiff_const)) fun s => ?_
      refine vertexCoreDom_subset ?_
      have := K.coords_mem ((1 / 2 : ℝ), K.rowAt x, (1 + s) / 2)
      rwa [coords, depthPlace_half] at this
    exact hcd.differentiable (by simp)
  refine ⟨hev.self_of_nhds, ⟨2 * (deriv K.heightAt (f θ) * c), by
      rw [show σ * (2 * (deriv K.heightAt (f θ) * c)) * outward d =
        2 * deriv K.heightAt (f θ) * (σ * c * outward d) by ring]
      positivity, ?_⟩, 1, one_pos, ?_⟩
  · rw [hev.deriv_eq]
    exact ((htop _).hasDerivAt.scomp θ hchange).deriv
  · rw [hν θ hθ, one_smul]
    simp only [topFraming, id, hpt _ (hrange θ hθ)]

end StackProfile

end LatticeConjectures.Skein
