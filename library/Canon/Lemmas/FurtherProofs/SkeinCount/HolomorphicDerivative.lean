/-
Derivatives of holomorphic maps of Riemann surfaces with boundary.
-/
import Canon.Geometry.Manifold.RiemannSurface.Bordered
import Canon.Lemmas.SkeinCount.DiscModel

/-!
# Derivatives of holomorphic maps

## Main results

* `BorderedRiemannSurface.IsHolomorphic.exists_mfderiv_eq`: the derivative of a smooth holomorphic
  map of Riemann surfaces with boundary is complex linear at all points, also on the boundary.
-/

open Filter Set Topology EuclideanHalfSpace
open scoped Manifold ContDiff

noncomputable section

namespace BorderedRiemannSurface

open SkeinsOnBranes.Disc (planeEquiv planeEquiv_apply)

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]

/-- The complex coordinate of a point of the model half-plane. -/
theorem toComplex_symm {y : EuclideanSpace ℝ (Fin 2)} (hy : 0 ≤ y 0) :
    toComplex ((𝓡∂ 2).symm y) = planeEquiv y ∧ ofComplex (planeEquiv y) = (𝓡∂ 2).symm y := by
  have h : y ∈ range (𝓡∂ 2) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hy
  obtain ⟨v, rfl⟩ := h
  rw [(𝓡∂ 2).left_inv, planeEquiv_apply, Canon.Models.CayleyDisc.planeCoord_apply]
  exact ⟨rfl, ofComplex_toComplex v⟩

/-- The derivative of a smooth holomorphic map is the multiplication by a complex number. -/
theorem IsHolomorphic.exists_mfderiv_eq {f : X → Y} (hf : IsHolomorphic f) {p : X}
    (hs : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ f p) : ∃ c : ℂ, ∀ v : EuclideanSpace ℝ (Fin 2),
      planeEquiv (mfderiv (𝓡∂ 2) (𝓡∂ 2) f p v) = c * planeEquiv v := by
  set g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) p f with hg
  set x := extChartAt (𝓡∂ 2) p p
  set e := chartAt (EuclideanHalfSpace 2) p
  set e' := chartAt (EuclideanHalfSpace 2) (f p)
  have h1 : ContDiffWithinAt ℝ ∞ g (range (𝓡∂ 2)) x := (contMDiffAt_iff.1 hs).2
  have h2 : mfderiv (𝓡∂ 2) (𝓡∂ 2) f p = fderivWithin ℝ g (range (𝓡∂ 2)) x :=
    (hs.mdifferentiableAt (by simp)).mfderiv
  have hx : x ∈ range (𝓡∂ 2) := mem_range_self _
  have hr : ∀ y : EuclideanSpace ℝ (Fin 2), y ∈ range (𝓡∂ 2) ↔ 0 ≤ y 0 := fun y => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    rfl
  obtain ⟨u, hu, hxu, hgu⟩ := h1.contDiffOn' (m := 1) (by simp) (by simp)
  rw [insert_eq_of_mem hx] at hgu
  have hud : UniqueDiffOn ℝ (range (𝓡∂ 2) ∩ u) := (𝓡∂ 2).uniqueDiffOn.inter hu
  -- the part of the half-plane on which `f` is given by `g`
  let V : Set (EuclideanHalfSpace 2) := e.target ∩ e.symm ⁻¹' (f ⁻¹' e'.source)
  have hV : IsOpen V :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target (e'.open_source.preimage hf.1)
  have hxp : (𝓡∂ 2).symm x = e p := (𝓡∂ 2).left_inv _
  have hxV : (𝓡∂ 2).symm x ∈ V := by
    rw [hxp]
    refine ⟨e.map_source (mem_chart_source _ p), ?_⟩
    change f (e.symm (e p)) ∈ e'.source
    rw [e.left_inv (mem_chart_source _ p)]
    exact mem_chart_source _ _
  have h3 : ∀ y ∈ u, 0 < y 0 → (𝓡∂ 2).symm y ∈ V → ∀ v,
      planeEquiv (fderivWithin ℝ g (range (𝓡∂ 2) ∩ u) y v) =
        planeEquiv (fderivWithin ℝ g (range (𝓡∂ 2) ∩ u) y (planeEquiv.symm 1)) * planeEquiv v := by
    intro y hyu hy hyV v
    set F : ℂ → ℂ := toComplex ∘ (e' ∘ f ∘ e.symm) ∘ ofComplex with hF
    have him : (planeEquiv y).im = y 0 := by
      rw [planeEquiv_apply, Canon.Models.CayleyDisc.planeCoord_apply]
    have hd : DifferentiableAt ℂ F (planeEquiv y) :=
      (hf.2 e (chart_mem_atlas _ _) e' (chart_mem_atlas _ _)).differentiableAt
        (((isOpen_lt continuous_const Complex.continuous_im).inter
          (hV.preimage continuous_ofComplex)).mem_nhds
            ⟨hy.trans_eq him.symm, by rwa [mem_preimage, (toComplex_symm hy.le).2]⟩)
    have h0 : ∀ᶠ y' : EuclideanSpace ℝ (Fin 2) in 𝓝 y, 0 < y' 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt.eventually (lt_mem_nhds hy)
    have hg1 : g =ᶠ[𝓝 y] planeEquiv.symm ∘ F ∘ planeEquiv := by
      filter_upwards [h0] with y' hy'
      rw [Function.comp_apply, ContinuousLinearEquiv.eq_symm_apply, Function.comp_apply, hF,
        Function.comp_apply, Function.comp_apply, (toComplex_symm hy'.le).2, planeEquiv_apply,
        Canon.Models.CayleyDisc.planeCoord_apply]
      rfl
    have hg2 := ((planeEquiv.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp y
      ((hd.hasFDerivAt.restrictScalars ℝ).comp y
        (planeEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).hasFDerivAt)).congr_of_eventuallyEq hg1
    have hn : range (𝓡∂ 2) ∈ 𝓝 y := h0.mono fun y' hy' => (hr y').2 hy'.le
    rw [fderivWithin_of_mem_nhds (inter_mem hn (hu.mem_nhds hyu)), hg2.fderiv]
    simp [mul_comm]
  have h4 : ∀ v, planeEquiv (fderivWithin ℝ g (range (𝓡∂ 2) ∩ u) x v) =
      planeEquiv (fderivWithin ℝ g (range (𝓡∂ 2) ∩ u) x (planeEquiv.symm 1)) * planeEquiv v := by
    intro v
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => x + s • EuclideanSpace.single 0 1
    have hγ : Tendsto γ (𝓝[>] 0) (𝓝 x) := by
      have h : Continuous γ := by fun_prop
      simpa [γ] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    have hγ0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < γ s 0 := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have h5 := (hr x).1 hx
      simpa [γ] using add_pos_of_nonneg_of_pos h5 hs
    have h5 : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ u ∧ (𝓡∂ 2).symm (γ s) ∈ V :=
      (hγ.eventually (hu.mem_nhds hxu)).and
        (hγ.eventually ((𝓡∂ 2).continuous_symm.continuousAt.eventually (hV.mem_nhds hxV)))
    have h6 : Tendsto (fun s => fderivWithin ℝ g (range (𝓡∂ 2) ∩ u) (γ s)) (𝓝[>] 0)
        (𝓝 (fderivWithin ℝ g (range (𝓡∂ 2) ∩ u) x)) :=
      (hgu.continuousOn_fderivWithin hud le_rfl x ⟨hx, hxu⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hγ, (hγ0.and h5).mono fun s hs => ⟨(hr _).2 hs.1.le, hs.2.1⟩⟩)
    have h7 : ∀ w, Tendsto (fun s => planeEquiv (fderivWithin ℝ g (range (𝓡∂ 2) ∩ u) (γ s) w))
        (𝓝[>] 0) (𝓝 (planeEquiv (fderivWithin ℝ g (range (𝓡∂ 2) ∩ u) x w))) := fun w =>
      ((planeEquiv.continuous.comp (ContinuousLinearMap.apply ℝ _ w).continuous).tendsto _).comp h6
    exact tendsto_nhds_unique_of_eventuallyEq (h7 v) ((h7 _).mul_const _)
      ((hγ0.and h5).mono fun s hs => h3 _ hs.2.1 hs.1 hs.2.2 v)
  refine ⟨planeEquiv (fderivWithin ℝ g (range (𝓡∂ 2) ∩ u) x (planeEquiv.symm 1)), fun v => ?_⟩
  rw [h2, ← fderivWithin_inter (hu.mem_nhds hxu)]
  exact h4 v

/-- A quarter turn of the plane is multiplication by `i`. -/
theorem planeEquiv_turned (w : EuclideanSpace ℝ (Fin 2)) :
    planeEquiv !₂[w 1, -w 0] = Complex.I * planeEquiv w := by
  rw [planeEquiv_apply, planeEquiv_apply, Canon.Models.CayleyDisc.planeCoord_apply,
    Canon.Models.CayleyDisc.planeCoord_apply]
  apply Complex.ext <;> simp

/-- The derivative of a smooth holomorphic map commutes with the complex structures. -/
theorem IsHolomorphic.exists_mfderiv_turned {f : X → Y} (hf : IsHolomorphic f) {p : X}
    (hs : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ f p) (w : EuclideanSpace ℝ (Fin 2)) :
    ∃ b : EuclideanSpace ℝ (Fin 2), mfderiv (𝓡∂ 2) (𝓡∂ 2) f p w = b ∧
      mfderiv (𝓡∂ 2) (𝓡∂ 2) f p !₂[w 1, -w 0] = !₂[b 1, -b 0] := by
  obtain ⟨c, hc⟩ := hf.exists_mfderiv_eq hs
  refine ⟨_, rfl, planeEquiv.injective ((hc _).trans ?_)⟩
  refine ((congrArg _ (planeEquiv_turned w)).trans ?_).trans (planeEquiv_turned _).symm
  exact (mul_left_comm _ _ _).trans (congrArg _ (hc w).symm)

end BorderedRiemannSurface
