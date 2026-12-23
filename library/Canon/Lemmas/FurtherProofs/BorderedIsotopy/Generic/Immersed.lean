/-
A point of a curve of a static twist that moves under translation.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.Immersed
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.KernelMotion
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Transversality.TrivialComponent

/-!
# A point that moves under translation

Where the twist does not depend on the height, translation moves a twisted curve along the height of
the strip.  If its surface projection takes a value that is no point of the generator at `-∞`, the
moving map is constant near no point of the component of such a value, so somewhere inside, where
the projection to the strip is a chart, its derivative along the height is not zero, and neither is
that of the surface projection.

## Main results

* `BorderedFloer.Isotopy.IsSimpleCurve.exists_moving_point`: the point.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer StripCover EuclideanHalfSpace CauchyTransform BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Isotopy.IsSimpleCurve

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {V : Set H.Surface}
  {J : H.StructureFamily} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X]
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ} {ι κ : Type} [Fintype ι]

/-- **A point that moves.**  For a twist that does not depend on the height a non-trivial simple
curve has a point inside, in a chart given by the projection to the strip, at which the derivative
along the height is not zero in every chart of the surface. -/
theorem exists_moving_point (hH : ∀ z a, ∀ r : ℝ, H.twist (z + r * Complex.I) a = H.twist z a)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (D : DeformationData v ι κ) (hne : ∃ q, u q ∉ x.1) :
    ∃ c : StripChart v, Disjoint c.source (Pm ∪ Pp) ∧ EqOn c.toFun v c.source ∧
      ∃ r ∈ c.source, r ∉ (𝓡∂ 2).boundary X ∧
        ∀ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface, u r ∈ ψ.source →
          fderiv ℝ (fun z => ψ (u (c.invFun z))) (v r) Complex.I ≠ 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have := h.source.1
  obtain ⟨q, hq⟩ := hne
  obtain ⟨q₀, hq₀C, hq₀m⟩ := h.branchedCover.1 q
  -- a point of the component inside, no centre of a disc
  obtain ⟨U, hUo, hqU, hUC, -, hdense⟩ :=
    BorderedRiemannSurface.exists_nhds_connected_inter_interior (mem_connectedComponent (x := q))
  have : T2Space X := BorderedRiemannSurface.toT2Space
  have hfin : (Set.range fun j => (D.disc j).symm 0).Finite := finite_range _
  obtain ⟨r₀, ⟨hr₀U, hr₀i⟩, hr₀c⟩ : ∃ r₀ ∈ U ∩ (𝓡∂ 2).interior X,
      r₀ ∉ Set.range fun j => (D.disc j).symm 0 := by
    by_contra hcon
    push Not at hcon
    have hsub : U ∩ (𝓡∂ 2).interior X ⊆ Set.range fun j => (D.disc j).symm 0 := hcon
    obtain ⟨r₁, hr₁⟩ := (closure_nonempty_iff.1 ⟨q, hdense hqU⟩ :
      (U ∩ (𝓡∂ 2).interior X).Nonempty)
    refine h.isStripMap.isNowhereConstant r₁ ?_
    have hopen : IsOpen (U ∩ (𝓡∂ 2).interior X) :=
      hUo.inter (ModelWithCorners.isOpen_interior (n := ∞) (by simp))
    filter_upwards [hopen.mem_nhds hr₁,
      ((hfin.subset hsub).subset (sdiff_subset (t := {r₁}))).isClosed.isOpen_compl.mem_nhds
        (fun hh => hh.2 rfl)] with r hr hr'
    rw [show r = r₁ from by_contra fun hne => hr' ⟨hr, hne⟩]
  have hr₀b : r₀ ∉ (𝓡∂ 2).boundary X := fun hb =>
    (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hr₀i, hb⟩
  obtain ⟨c, hrc, hcP, hcv⟩ := exists_chart_of_ne_centre (ρs := ρs) D (h := h) hr₀b fun j hj h0 =>
    hr₀c ⟨j, by simp only [← h0, (D.disc j).left_inv hj]⟩
  refine ⟨c, hcP, hcv, ?_⟩
  have hin := h.isInsideCurve hJ
  set W := H.moving Pm Pp u v
  set g := W ∘ c.invFun
  set t := c.region ∩ openStrip
  have hcurve := hin.isSurfaceCurveOn_stripChart c
  have hto : IsOpen t := hcurve.isOpen
  have hct : ∀ z ∈ t, c.invFun z ∈ c.source := fun z hz => c.map_target' (c.isOpen_inner.2 hz)
  have hvz : ∀ z ∈ t, v (c.invFun z) = z := fun z hz => by
    rw [← hcv (hct z hz)]
    exact c.right_inv' (c.isOpen_inner.2 hz)
  have hg : IsSurfaceCurveOn J g id t :=
    { hcurve with
      holomorphic := differentiableOn_id
      strip := fun z hz => hz.2
      equation := fun z hz => by
        have := hcurve.equation z hz
        rwa [show (v ∘ c.invFun) z = id z from hvz z hz] at this }
  set w₀ := c.toFun r₀
  have hw₀ : w₀ ∈ t := ⟨(c.target_eq.subset (c.map_source' hrc)).1,
    not_not.1 fun h' => hr₀b ((c.mem_boundary_iff r₀ hrc).2 h')⟩
  have hinv : c.invFun w₀ = r₀ := c.left_inv' hrc
  have hnc : ¬∀ᶠ z in 𝓝 w₀, g z = g w₀ := fun hev => by
    have hev' : ∀ᶠ r in 𝓝 r₀, W r = W r₀ := by
      filter_upwards [c.open_source.mem_nhds hrc,
        ((c.continuousOn_toFun.continuousAt (c.open_source.mem_nhds hrc)).tendsto).eventually hev]
        with r hr he
      simp only [g, Function.comp_apply, hinv] at he
      rwa [show c.invFun (c.toFun r) = r from c.left_inv' hr] at he
    have hconst := hin.eqOn_component_of_eventually_eq (hUC hr₀U) hev'
    obtain ⟨N, hNo, hq₀N, hNC, -⟩ :=
      BorderedRiemannSurface.exists_nhds_connected_inter_interior hq₀C
    have htriv := h.trivial_component hJ hq₀m (by
      filter_upwards [h.moving_eventually_eq (.inl hq₀m), hNo.mem_nhds hq₀N] with p hp hpN
      have hq₀W : W q₀ = u q₀ := TwistedDiagram.moving_of_mem (.inl hq₀m)
      exact hp.symm.trans ((hconst (hNC hpN)).trans ((hconst hq₀C).symm.trans hq₀W)))
    rw [← connectedComponent_eq hq₀C] at htriv
    exact hq (htriv.1 mem_connectedComponent ▸
      h.asymptotic.1.2.subset (mem_image_of_mem u hq₀m))
  obtain ⟨z, hbij, hzt, hzs⟩ := ((hg.eventually_bijective hw₀ hnc).and
    (nhdsWithin_le_nhds ((hto.eventually_mem hw₀).and
      ((hg.smooth.continuousOn.continuousAt (hto.mem_nhds hw₀)).eventually_mem
        ((chartAt ℂ (g w₀)).open_source.mem_nhds (mem_chart_source ℂ _)))))).exists
  have hzb : c.invFun z ∉ (𝓡∂ 2).boundary X := fun hb =>
    (c.symm_mem_boundary_iff (c.isOpen_inner.2 hzt)).1 hb hzt.2
  refine ⟨c.invFun z, hct z hzt, hzb, fun ψ hψ hψs h0 => ?_⟩
  rw [hvz z hzt] at h0
  -- along the height the moving map is a fixed map applied to the surface projection
  set φ := chartAt ℂ (g w₀)
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.chart_mem_maximalAtlas _
  have hgT : ∀ w ∈ t, g w = H.twist w (u (c.invFun w)) := fun w hw => by
    have h1 := TwistedDiagram.moving_of_notMem (H := H) (u := u) (v := v)
      (disjoint_left.1 hcP (hct w hw))
    rwa [hvz w hw] at h1
  set f : ℂ → ℂ := fun w => ψ (u (c.invFun w))
  have hf : DifferentiableAt ℝ f z := by
    have h1 := contDiffAt_reading hJ h hcP (hct z hzt) hzb hψ hψs
    rw [show c.toFun (c.invFun z) = z from c.right_inv' (c.isOpen_inner.2 hzt)] at h1
    exact h1.differentiableAt (by simp)
  have hγ : HasDerivAt (fun s : ℝ => z + s * Complex.I) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add z
  have hγ0 : z + (0 : ℝ) * Complex.I = z := by simp
  have hline : ∀ F : ℂ → ℂ, DifferentiableAt ℝ F z →
      HasDerivAt (fun s : ℝ => F (z + s * Complex.I)) (fderiv ℝ F z Complex.I) 0 := fun F hF =>
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rw [hγ0]; exact hF.hasFDerivAt) hγ
  have hmem : (z, f z) ∈ H.twist.readingDomain ψ φ := ⟨ψ.map_source hψs, by
    show H.twist z (ψ.symm (ψ (u (c.invFun z)))) ∈ φ.source
    rw [ψ.left_inv hψs, ← hgT z hzt]
    exact hzs⟩
  have hR : DifferentiableAt ℝ (fun w => H.twist.reading ψ φ (z, w)) (f z) :=
    (((H.twist.contDiffOn_reading hψ hφ).contDiffAt
      ((H.twist.isOpen_readingDomain ψ φ).mem_nhds hmem)).differentiableAt (by simp)).comp _
        (by fun_prop)
  have hRγ : HasDerivAt (fun s : ℝ => H.twist.reading ψ φ (z, f (z + s * Complex.I))) 0 0 := by
    have h1 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rw [hγ0]; exact hR.hasFDerivAt) (hline f hf)
    rwa [h0, map_zero] at h1
  have hgd : DifferentiableAt ℝ (φ ∘ g) z := by
    by_contra hnd
    rw [fderiv_zero_of_not_differentiableAt hnd] at hbij
    exact Complex.I_ne_zero (hbij.1 rfl)
  have hγt : Tendsto (fun s : ℝ => z + s * Complex.I) (𝓝 0) (𝓝 z) := by
    simpa using hγ.continuousAt.tendsto
  have hψt : ∀ᶠ w in 𝓝 z, u (c.invFun w) ∈ ψ.source :=
    (h.continuous.1.continuousAt.comp ((c.continuousOn_invFun.mono c.isOpen_inner.2).continuousAt
      (hto.mem_nhds hzt))).eventually_mem (ψ.open_source.mem_nhds hψs)
  have heq : (fun s : ℝ => (φ ∘ g) (z + s * Complex.I)) =ᶠ[𝓝 0]
      fun s : ℝ => H.twist.reading ψ φ (z, f (z + s * Complex.I)) := by
    filter_upwards [hγt.eventually (hto.mem_nhds hzt), hγt.eventually hψt] with s hs hsψ
    show φ (g _) = φ (H.twist z (ψ.symm (ψ _)))
    rw [ψ.left_inv hsψ, hgT _ hs, hH]
  exact Complex.I_ne_zero (hbij.1 (((hline _ hgd).unique (hRγ.congr_of_eventuallyEq heq)).trans
    (map_zero _).symm))

end BorderedFloer.Isotopy.IsSimpleCurve
