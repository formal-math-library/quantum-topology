/-
A circle on the side two-torus of the cylinder over the flat three-torus.
-/
import Canon.Lemmas.InstantonFloer.TorusSlice
import Canon.Lemmas.InstantonFloer.TorusSplitNormal

/-!
# A closed curve on a surface in the cylinder over the flat three-torus

On the two-torus `t = 3/4, q₁ = 1/2` of the cylinder `[0, 1] × ℝ³ / ℤ³` the circle `q₂ = 0` is a
closed curve that avoids the two ends and the vertical arc through the origin.  The second
coordinate vector of the torus is normal to the two-torus along it.

* `InstantonFloer.TorusAxis.sideCircle`: the circle.
* `InstantonFloer.TorusAxis.exists_chart_sideCircle`: charts adapted to the pair of the surface
  with two pieces and the circle.
* `InstantonFloer.TorusAxis.vertical_notMem_span_sideCircle`: normality of the vector field.
-/

open Set Topology Filter
open scoped Manifold ContDiff
open Manifold (FlatTorus)
open Manifold.ProdOverHalfSpace

noncomputable section

namespace InstantonFloer.TorusAxis

open OrientedCylinder Manifold.FlatTorus

/-- The circle `q₂ = 0` on the two-torus `t = 3/4, q₁ = 1/2` of the cylinder. -/
def sideCircle : Set (Space 3 (FlatTorus 3)) :=
  sideTorus ∩ {p | (toProd p).2 2 = 0}

/-- The circle is a closed subset of the cylinder. -/
theorem isClosed_sideCircle : IsClosed sideCircle := by
  have h : Continuous fun p : Space 3 (FlatTorus 3) => toProd p :=
    (Manifold.ModelChange.homeomorph _ (Icc (0 : ℝ) 1 × FlatTorus 3) _).symm.continuous
  have h2 : Continuous fun q : FlatTorus 3 => q 2 := continuous_apply 2
  exact isClosed_sideTorus.inter (isClosed_eq (h2.comp (continuous_snd.comp h)) continuous_const)

/-- The circle has a point. -/
theorem sideCircle_nonempty : sideCircle.Nonempty :=
  ⟨ofProd ((⟨3 / 4, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1),
    proj (WithLp.toLp 2 ![0, 1 / 2, 0])), ⟨rfl, rfl⟩, rfl⟩

/-- The circle lies in the surface with two pieces. -/
theorem sideCircle_subset :
    sideCircle ⊆ cylinderOver (range (circle 0 0)) ∪ sideTorus :=
  inter_subset_left.trans subset_union_right

/-- The circle avoids the vertical arc through the origin and the two ends. -/
theorem disjoint_sideCircle :
    Disjoint sideCircle (range (arc (proj 0)) ∪ range cylinder.incl) := by
  refine disjoint_union_right.2 ⟨?_, ?_⟩
  · exact (disjoint_cylinderOver_sideTorus.symm).mono inter_subset_left
      (range_arc_subset (proj_mem_range_circle 0 0))
  · refine disjoint_left.2 ?_
    rintro _ hp ⟨y, rfl⟩
    exact (Set.ext_iff.1 preimage_incl_sideTorus y).1 hp.1

/-- Around each point of the circle, a chart of the cylinder cuts out the surface with two pieces
by its last two coordinates and the circle by its last three. -/
theorem exists_chart_sideCircle {x : Space 3 (FlatTorus 3)} (hx : x ∈ sideCircle) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ (Space 3 (FlatTorus 3)), x ∈ φ.source ∧
      ∀ y ∈ φ.source,
        (y ∈ cylinderOver (range (circle 0 0)) ∪ sideTorus ↔
          (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) ∧
        (y ∈ sideCircle ↔ (φ y).1 1 = 0 ∧ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) := by
  obtain ⟨b, hb⟩ := proj_surjective (toProd x).2
  have hb1 : (proj b : FlatTorus 3) 1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [hb]
    exact hx.1.2
  have hb2 : (proj b : FlatTorus 3) 2 = 0 := by
    rw [hb]
    exact hx.2
  have hx1 : ((toProd x).1 : ℝ) < 1 := by
    rw [hx.1.1]
    norm_num
  obtain ⟨ψ, hψ, hxψ, hψc⟩ := exists_chart_lift hx1 hb (ε := 1 / 2) (by norm_num)
  obtain ⟨hx0, wx, -, hwx, hxc⟩ := hψc x hxψ
  have h0 : 0 < (ψ x).1 0 := by
    rw [hx0, hx.1.1]
    norm_num
  have h1 : 0 < (Manifold.exchangeSide (ψ x).1 +
      (WithLp.toLp 2 ![1, 0, -(3 / 4), 0] : EuclideanSpace ℝ (Fin (3 + 1)))) 0 := by
    have h2 := hxc 0
    have h3 := abs_lt.1 (hwx 0)
    change 0 < (ψ x).1 1 + 1
    change (ψ x).1 1 = wx 0 - b 0 at h2
    rw [h2]
    linarith [h3.1]
  obtain ⟨φ, hφ, hxφ, hsub, hφc⟩ := Manifold.exists_chart_affine hψ Manifold.exchangeSide
    (WithLp.toLp 2 ![1, 0, -(3 / 4), 0] : EuclideanSpace ℝ (Fin (3 + 1))) hxψ h0 h1
  have hC : IsClosed (cylinderOver (range (circle 0 0))) := isClosed_cylinderOver_circle
  refine ⟨φ.restr (cylinderOver (range (circle 0 0)))ᶜ,
    restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡∂ (3 + 1))) hφ hC.isOpen_compl, ?_,
    fun y hy => ?_⟩
  · rw [OpenPartialHomeomorph.restr_source, hC.isOpen_compl.interior_eq]
    exact ⟨hxφ, fun hs => disjoint_left.1 disjoint_cylinderOver_sideTorus hs hx.1⟩
  rw [OpenPartialHomeomorph.restr_source, hC.isOpen_compl.interior_eq] at hy
  obtain ⟨hy0, w, hw, hwε, hyc⟩ := hψc y (hsub hy.1)
  have e1 : (φ y).1 1 = w 2 - b 2 := by
    rw [hφc y hy.1, ← hyc 2]
    change (ψ y).1 3 + 0 = _
    rw [add_zero]
    rfl
  have e2 : (φ y).1 2 = ((toProd y).1 : ℝ) - 3 / 4 := by
    rw [hφc y hy.1, ← hy0]
    change (ψ y).1 0 + -(3 / 4) = _
    ring
  have e3 : (φ y).1 3 = w 1 - b 1 := by
    rw [hφc y hy.1, ← hyc 1]
    change (ψ y).1 2 + 0 = _
    rw [add_zero]
    rfl
  have hlt : ∀ i, |w i - b i| < 1 := fun i => (hwε i).trans (by norm_num)
  have hq1 : (toProd y).2 1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ↔ w 1 = b 1 := by
    rw [← hw, ← hb1]
    exact proj_apply_eq_iff (hlt 1)
  have hq2 : (toProd y).2 2 = 0 ↔ w 2 = b 2 := by
    rw [← hw, ← hb2]
    exact proj_apply_eq_iff (hlt 2)
  have hT : y ∈ cylinderOver (range (circle 0 0)) ∪ sideTorus ↔ y ∈ sideTorus :=
    ⟨fun h => h.resolve_left hy.2, Or.inr⟩
  have hC' : y ∈ sideCircle ↔ y ∈ sideTorus ∧ (toProd y).2 2 = 0 := Iff.rfl
  change (_ ↔ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) ∧
    (_ ↔ (φ y).1 1 = 0 ∧ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0)
  rw [hC', hT, mem_sideTorus, e1, e2, e3, hq1, hq2, sub_eq_zero, sub_eq_zero, sub_eq_zero]
  exact ⟨Iff.rfl, by tauto⟩

/-- A one-sided velocity vector of a curve of the torus along which the `i`-th coordinate is
constant has vanishing `i`-th component. -/
theorem tangent_apply_eq_zero_of_apply_eq {i : Fin 3} {c : ℝ} {γ : ℝ → FlatTorus 3}
    {w : EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ t ∈ Ici (0 : ℝ), γ t i = (c : AddCircle (1 : ℝ)))
    (hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 3) γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)) :
    w i = 0 := by
  obtain ⟨hc, hf⟩ := hd
  simp only [mfld_simps] at hf
  have hf' : HasFDerivWithinAt (fun t => extChartAt (𝓡 3) (γ 0) (γ t))
      ((1 : ℝ →L[ℝ] ℝ).smulRight w) (Ici 0) 0 := hf
  have hcoe : ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ),
      ((extChartAt (𝓡 3) (γ 0) (γ t) i : ℝ) : AddCircle (1 : ℝ)) = (c : AddCircle (1 : ℝ)) := by
    have hsrc : ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), γ t ∈ (extChartAt (𝓡 3) (γ 0)).source :=
      hc (extChartAt_source_mem_nhds (I := 𝓡 3) (γ 0))
    filter_upwards [hsrc, self_mem_nhdsWithin] with t ht ht0
    rw [← hγ t ht0]
    exact congrFun (Manifold.FlatTorus.proj_extChartAt _ ht) i
  have hcont : ContinuousWithinAt (fun t => extChartAt (𝓡 3) (γ 0) (γ t) i) (Ici 0) 0 :=
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.continuousAt
      ).comp_continuousWithinAt hf'.continuousWithinAt
  have hev : (fun t => extChartAt (𝓡 3) (γ 0) (γ t) i) =ᶠ[𝓝[Ici 0] (0 : ℝ)]
      fun _ => extChartAt (𝓡 3) (γ 0) (γ 0) i := by
    have hclose : ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ),
        |extChartAt (𝓡 3) (γ 0) (γ t) i - extChartAt (𝓡 3) (γ 0) (γ 0) i| < 1 :=
      hcont (Metric.ball_mem_nhds _ one_pos)
    have h0 := hcoe.self_of_nhdsWithin (mem_Ici.2 le_rfl : (0 : ℝ) ∈ Ici 0)
    filter_upwards [hcoe, hclose] with t ht hlt
    exact (TorusSlice.coe_eq_coe_iff hlt).1 (ht.trans h0.symm)
  have hfi : HasFDerivWithinAt (fun t => extChartAt (𝓡 3) (γ 0) (γ t) i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight w)) (Ici 0) 0 :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt
      0 hf'
  have hconst : HasFDerivWithinAt (fun t => extChartAt (𝓡 3) (γ 0) (γ t) i)
      (0 : ℝ →L[ℝ] ℝ) (Ici 0) 0 :=
    (hasFDerivWithinAt_const (extChartAt (𝓡 3) (γ 0) (γ 0) i) (0 : ℝ) (Ici 0)).congr_of_eventuallyEq
      hev rfl
  have huniq := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq hfi hconst
  have h := DFunLike.congr_fun huniq (1 : ℝ)
  simpa using h

/-- Along the circle, the second coordinate vector of the torus is not a combination of one-sided
velocity vectors of curves in the surface with two pieces. -/
theorem vertical_notMem_span_sideCircle {p : Space 3 (FlatTorus 3)} (hp : p ∈ sideCircle) :
    vertical (EuclideanSpace.single 1 1) p ∉
      Submodule.span ℝ {w : EuclideanSpace ℝ (Fin (3 + 1)) |
        ∃ γ : ℝ → Space 3 (FlatTorus 3), γ 0 = p ∧
          γ '' Ici 0 ⊆ cylinderOver (range (circle 0 0)) ∪ sideTorus ∧
          HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ (3 + 1)) γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)} := by
  have h := Manifold.setOf_velocity_union (I := 𝓡∂ (3 + 1)) (L := sideTorus)
    isClosed_cylinderOver_circle
    (fun hs => disjoint_left.1 disjoint_cylinderOver_sideTorus hs hp.1)
  rw [union_comm sideTorus] at h
  intro hmem0
  have hmem : vertical (EuclideanSpace.single 1 1) p ∈ Submodule.span ℝ
      {w : EuclideanSpace ℝ (Fin (3 + 1)) | ∃ γ : ℝ → Space 3 (FlatTorus 3), γ 0 = p ∧
        γ '' Ici 0 ⊆ sideTorus ∧
        HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ (3 + 1)) γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)} :=
    h ▸ hmem0
  have hle : Submodule.span ℝ {w : EuclideanSpace ℝ (Fin (3 + 1)) |
      ∃ γ : ℝ → Space 3 (FlatTorus 3), γ 0 = p ∧ γ '' Ici 0 ⊆ sideTorus ∧
        HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ (3 + 1)) γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)} ≤
      LinearMap.ker (EuclideanSpace.proj (2 : Fin (3 + 1)) :
          EuclideanSpace ℝ (Fin (3 + 1)) →L[ℝ] ℝ).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro w ⟨γ, -, hγ, hd⟩
    have hπ : HasMFDerivAt (𝓡∂ (3 + 1)) (𝓡 3)
        (fun p : Space 3 (FlatTorus 3) => (toProd p).2) (γ 0)
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3))).comp
          (modelEquiv 3).symm.toContinuousLinearMap) :=
      (hasMFDerivAt_snd (I := 𝓡∂ 1) (I' := 𝓡 3) (toProd (γ 0))).comp (γ 0)
        (hasMFDerivAt_toProd (γ 0))
    have hL : ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 3))).comp (modelEquiv 3).symm.toContinuousLinearMap).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight w) =
        (1 : ℝ →L[ℝ] ℝ).smulRight ((modelEquiv 3).symm w).2 :=
      ContinuousLinearMap.ext fun t => by simp
    have hcomp := (hπ.comp_hasMFDerivWithinAt 0 hd).congr_mfderiv hL
    have h1 := tangent_apply_eq_zero_of_apply_eq (i := 1) (c := 1 / 2)
      (fun t ht => (hγ ⟨t, ht, rfl⟩).2) hcomp
    have hw := modelEquiv_apply_succ 3 ((modelEquiv 3).symm w) 1
    rw [ContinuousLinearEquiv.apply_symm_apply] at hw
    exact hw.trans h1
  have h2 := hle hmem
  change modelEquiv 3 ((0 : EuclideanSpace ℝ (Fin 1)),
    (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))) (1 : Fin 3).succ = 0 at h2
  rw [modelEquiv_apply_succ] at h2
  simp at h2

end InstantonFloer.TorusAxis
