/-
The sheet of a piece as a smooth surface with boundary.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Fingers.Width
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.FunctionChart
import Canon.Lemmas.Manifold.DerivativeAlongField
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.OutwardHalfSpace
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.RegularCut

/-!
# The surface of a sheet

Near each of its points a sheet is, in a chart of the three-manifold, the half of a coordinate
plane.  So it is a surface bounded by its rim, a vector tangent to it that points out of it lowers
the height, fields along it that are tangent to it are smooth fields on it, and away from the rim
it is a retract of a neighbourhood.

## Main definitions

* `Canon.Sutured.Piece.IsSheetSurface`

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_isSheetSurface`
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.Canon.Sutured.Piece

open _root_.Canon.Sutured
open FurtherProofs.RationalSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

@[reducible] private def E2 := EuclideanSpace ℝ (Fin 2)

@[reducible] private def E3 := EuclideanSpace ℝ (Fin 3)

/-- The sheet is a surface bounded by its rim, smoothly immersed, with the properties of its
tangent fields and retractions. -/
structure IsSheetSurface (P : Piece N) (φ : N → ℂ)
    [ChartedSpace (EuclideanHalfSpace 2) (P.sheet φ)] : Prop where
  isManifold : IsManifold (𝓡∂ 2) ∞ (P.sheet φ)
  contMDiff_val : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ (Subtype.val : P.sheet φ → N)
  injective_mfderiv : ∀ x : P.sheet φ,
    Injective (mfderiv (𝓡∂ 2) (𝓡 3) (Subtype.val : P.sheet φ → N) x)
  mem_boundary : ∀ x : P.sheet φ, x ∈ (𝓡∂ 2).boundary (P.sheet φ) ↔ P.height x = 0
  /-- An outward vector lowers the height. -/
  outward : ∀ (x : P.sheet φ) (v : E2), Manifold.IsOutwardPointing (𝓡∂ 2) x v →
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height (x : N)
      (mfderiv (𝓡∂ 2) (𝓡 3) (Subtype.val : P.sheet φ → N) x v)) < 0
  /-- A smooth field tangent to the sheet is a smooth field on it. -/
  exists_pullback : ∀ Y : N → E3,
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 3) N)) →
    (∀ y ∈ P.sheet φ,
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).im) y (Y y)) = 0) →
    ∃ Z : ∀ x : P.sheet φ, TangentSpace (𝓡∂ 2) x,
      ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
        (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡∂ 2) (P.sheet φ))) ∧
      ∀ x : P.sheet φ, mfderiv (𝓡∂ 2) (𝓡 3) (Subtype.val : P.sheet φ → N) x (Z x) = Y x
  /-- Away from the rim the sheet is a retract of a neighbourhood in the open piece. -/
  exists_retraction : ∀ x : P.sheet φ, 0 < P.height x → ∃ (U : Set N) (r : N → P.sheet φ),
    IsOpen U ∧ (x : N) ∈ U ∧ (∀ y ∈ U, 0 < P.height y ∧ 0 < (φ y).re) ∧
      ContMDiffOn (𝓡 3) (𝓡∂ 2) ∞ r U ∧ ∀ y ∈ U, y ∈ P.sheet φ → (r y : N) = y

/-- The plane of the first and last coordinate. -/
private def planeIn : E2 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 ![z 0, 0, z 1]
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun a b => by ext i; fin_cases i <;> simp }

/-- The first and last coordinate. -/
private def planeOut : E3 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 ![y 0, y 2]
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun a b => by ext i; fin_cases i <;> simp }

private theorem planeIn_zero (z : E2) : planeIn z 0 = z 0 := by simp [planeIn]

private theorem planeIn_one (z : E2) : planeIn z 1 = 0 := by simp [planeIn]

private theorem planeOut_zero (y : E3) : planeOut y 0 = y 0 := by simp [planeOut]

private theorem planeIn_planeOut {y : E3} (hy : y 1 = 0) : planeIn (planeOut y) = y := by
  ext i; fin_cases i <;> simp [planeIn, planeOut, hy]

private theorem planeOut_planeIn (z : E2) : planeOut (planeIn z) = z := by
  ext i; fin_cases i <;> simp [planeIn, planeOut]

/-- The atlas chart that follows an affine change of coordinates. -/
private theorem transHomeomorph_mem_maximalAtlas
    {e : OpenPartialHomeomorph N E3} (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N)
    (T : E3 ≃ₜ E3) (hT : ContDiff ℝ ∞ T) (hT' : ContDiff ℝ ∞ T.symm) :
    e.transHomeomorph T ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N :=
  (e.transHomeomorph T).mem_maximalAtlas_of_contMDiffOn
    (hT.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he))
    ((contMDiffOn_symm_of_mem_maximalAtlas he).comp hT'.contMDiff.contMDiffOn fun _ h => h)

/-- Near each of its points the sheet is half a coordinate plane, with the edge at its end. -/
private theorem exists_sheetChart (hφ : P.IsSheet φ) {x : N} (hx : x ∈ P.sheet φ) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, x ∈ e.source ∧
      (∀ y ∈ e.source, e y 1 = (φ y).im ∧ 0 < (φ y).re ∧
        (y ∈ P.sheet φ ↔ e y 1 = 0 ∧ 0 ≤ e y 0)) ∧
      ((∀ y ∈ e.source, 0 < P.height y ∧ 0 < e y 0) ∨ ∀ y ∈ e.source, e y 0 = P.height y) := by
  have hre : IsOpen {y : N | 0 < (φ y).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)
  have hxre : 0 < (φ x).re := by simp [hx.2]
  have hhc := P.isCompactSide.contMDiff.continuous
  rcases hx.1.eq_or_lt with h0 | hpos
  · obtain ⟨e, he, hxe, hsub, -, hev⟩ := exists_chart_two_functions hre hxre
      P.isCompactSide.contMDiff.contMDiffOn hφ.contMDiff_im.contMDiffOn
      (hφ.transverse x h0.symm hx.2)
    refine ⟨e, he, hxe, fun y hy => ⟨(hev y hy).2, hsub hy, ?_⟩, Or.inr fun y hy => (hev y hy).1⟩
    rw [(hev y hy).1, (hev y hy).2]
    exact ⟨fun h => ⟨by rw [h.2]; simp, h.1⟩,
      fun h => ⟨h.2, hφ.eq_one_of_im_eq_zero h.2 h.1 (le_of_lt (hsub hy))⟩⟩
  · obtain ⟨e₀, he₀, hxe₀, hx1, -, hev⟩ :=
      exists_chart_function hφ.contMDiff_im (hφ.regular x hx.1 hx.2)
    set U : Set N := {y | 0 < (φ y).re} ∩ {y | 0 < P.height y} with hU
    have hUo : IsOpen U := hre.inter (isOpen_lt continuous_const hhc)
    let T : E3 ≃ₜ E3 :=
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 1)).toHomeomorph.trans
        (Homeomorph.addRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
    have hT : ContDiff ℝ ∞ T :=
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (Equiv.swap (0 : Fin 3) 1)).toContinuousLinearEquiv.contDiff).add contDiff_const
    have hT' : ContDiff ℝ ∞ T.symm :=
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (Equiv.swap (0 : Fin 3) 1)).symm.toContinuousLinearEquiv.contDiff.comp
          (contDiff_id.add contDiff_const)
    have hT0 : ∀ z : E3, T z 0 = z 1 + 1 := fun z => by
      simp [T, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
    have hT1 : ∀ z : E3, T z 1 = z 0 := fun z => by
      simp [T, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
    set e₁ := e₀.restrOpen (U ∩ (e₀.source ∩ e₀ ⁻¹' {z | -1 < z 1}))
      (hUo.inter (e₀.isOpen_inter_preimage
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)))) with he₁
    have he₁a : e₁ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N :=
      e₁.mem_maximalAtlas_of_contMDiffOn
        ((contMDiffOn_of_mem_maximalAtlas he₀).mono fun y hy => hy.1)
        ((contMDiffOn_symm_of_mem_maximalAtlas he₀).mono fun y hy => hy.1)
    refine ⟨e₁.transHomeomorph T, transHomeomorph_mem_maximalAtlas he₁a T hT hT',
      ⟨hxe₀, ⟨hxre, hpos⟩, hxe₀, by simp [hx1]⟩, fun y hy => ?_, Or.inl fun y hy => ?_⟩
    · have hy1 : (e₁.transHomeomorph T) y 1 = (φ y).im := (hT1 _).trans (hev y hy.1)
      have hy0 : 0 < (e₁.transHomeomorph T) y 0 := by
        have h := hy.2.2.2
        show 0 < T (e₀ y) 0
        rw [hT0]
        simp only [mem_preimage, mem_ofPred_eq] at h
        linarith
      refine ⟨hy1, hy.2.1.1, ?_⟩
      rw [hy1]
      exact ⟨fun h => ⟨by rw [h.2]; simp, hy0.le⟩,
        fun h => ⟨hy.2.1.2.le, hφ.eq_one_of_im_eq_zero hy.2.1.2.le h.1 hy.2.1.1.le⟩⟩
    · refine ⟨hy.2.1.2, ?_⟩
      show 0 < T (e₀ y) 0
      rw [hT0]
      have h := hy.2.2.2
      simp only [mem_preimage, mem_ofPred_eq] at h
      linarith

/-- The parametrisation of the sheet by the half plane in such a chart. -/
private def sheetPieceChart {e : OpenPartialHomeomorph N E3}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N)
    (hiff : ∀ y ∈ e.source, y ∈ P.sheet φ ↔ e y 1 = 0 ∧ 0 ≤ e y 0) :
    Manifold.PieceChart (𝓡∂ 2) (𝓡 3) (P.sheet φ) where
  source := e.source
  domain := planeIn ⁻¹' e.target
  coord := planeOut ∘ e
  param := e.symm ∘ planeIn
  isOpen_source := e.open_source
  isOpen_domain := e.open_target.preimage planeIn.continuous
  contMDiffOn_coord :=
    planeOut.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he)
  contMDiffOn_param := (contMDiffOn_symm_of_mem_maximalAtlas he).comp
    planeIn.contMDiff.contMDiffOn fun _ h => h.1
  coord_mem := by
    rintro y ⟨hy, hye⟩
    obtain ⟨h1, h0⟩ := (hiff y hye).1 hy
    refine ⟨?_, ?_⟩
    · show planeIn (planeOut (e y)) ∈ e.target
      rw [planeIn_planeOut h1]
      exact e.map_source hye
    · rw [range_modelWithCornersEuclideanHalfSpace]
      show 0 ≤ planeOut (e y) 0
      rwa [planeOut_zero]
  param_mem := by
    rintro z ⟨hz, hzr⟩
    rw [range_modelWithCornersEuclideanHalfSpace] at hzr
    refine ⟨(hiff _ (e.map_target hz)).2 ?_, e.map_target hz⟩
    show e (e.symm (planeIn z)) 1 = 0 ∧ 0 ≤ e (e.symm (planeIn z)) 0
    rw [e.right_inv hz, planeIn_one, planeIn_zero]
    exact ⟨rfl, hzr⟩
  param_coord := by
    rintro y ⟨hy, hye⟩
    show e.symm (planeIn (planeOut (e y))) = y
    rw [planeIn_planeOut ((hiff y hye).1 hy).1, e.left_inv hye]
  coord_param := by
    rintro z ⟨hz, -⟩
    show planeOut (e (e.symm (planeIn z))) = z
    rw [e.right_inv hz, planeOut_planeIn]

/-- The trivialisation at a point reads a vector through the differential of the chart there. -/
private theorem trivializationAt_snd_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] {x y : M}
    (hy : y ∈ (chartAt (EuclideanHalfSpace 2) x).source) (v : TangentSpace (𝓡∂ 2) y) :
    (trivializationAt E2 (TangentSpace (𝓡∂ 2) : M → Type _) x ⟨y, v⟩).2 =
      (show E2 from mfderiv (𝓡∂ 2) 𝓘(ℝ, E2) (extChartAt (𝓡∂ 2) x) y v) := by
  rw [TangentBundle.trivializationAt_apply, MDifferentiableAt.mfderiv
    (mdifferentiableAt_extChartAt hy)]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp]
  rfl

omit [IsManifold (𝓡 3) ∞ N] in
/-- A vector that keeps `Im φ` is tangent to the sheet. -/
private theorem exists_mfderiv_val_eq [ChartedSpace (EuclideanHalfSpace 2) (P.sheet φ)]
    (hφ : P.IsSheet φ) (hval : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ (Subtype.val : P.sheet φ → N))
    (hinj : ∀ x : P.sheet φ,
      Injective (mfderiv (𝓡∂ 2) (𝓡 3) (Subtype.val : P.sheet φ → N) x))
    (x : P.sheet φ) {w : E3}
    (hw : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).im) (x : N) w) = 0) :
    ∃ u : TangentSpace (𝓡∂ 2) x,
      mfderiv (𝓡∂ 2) (𝓡 3) (Subtype.val : P.sheet φ → N) x u = w := by
  let A : E2 →L[ℝ] E3 := mfderiv (𝓡∂ 2) (𝓡 3) (Subtype.val : P.sheet φ → N) x
  let B : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).im) (x : N)
  have hBA : ∀ u, B (A u) = 0 := fun u => by
    refine (mfderiv_comp_apply x ((hφ.contMDiff_im _).mdifferentiableAt (by simp))
      ((hval x).mdifferentiableAt (by simp)) u).symm.trans ?_
    rw [show ((fun z => (φ z).im) ∘ (Subtype.val : P.sheet φ → N)) = fun _ => (0 : ℝ) from
      funext fun z => by simp [z.2.2], mfderiv_const]
    rfl
  have hle : LinearMap.range A.toLinearMap ≤ LinearMap.ker B.toLinearMap := by
    rintro _ ⟨u, rfl⟩
    exact hBA u
  have hB0 : B.toLinearMap ≠ 0 := fun h =>
    hφ.regular _ x.2.1 x.2.2 (ContinuousLinearMap.coe_injective h)
  have hrk : finrank ℝ (LinearMap.range A.toLinearMap) = 2 :=
    (LinearMap.finrank_range_of_inj (f := A.toLinearMap) (hinj x)).trans finrank_euclideanSpace_fin
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero (f := B.toLinearMap) hB0
  rw [finrank_euclideanSpace_fin] at hker
  have hmem : w ∈ LinearMap.ker B.toLinearMap := hw
  rwa [← Submodule.eq_of_le_of_finrank_eq hle (by omega)] at hmem

/-- A sheet is a surface with boundary. -/
theorem IsSheet.exists_isSheetSurface (hφ : P.IsSheet φ) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 2) (P.sheet φ), P.IsSheetSurface φ := by
  classical
  -- a parametrisation about each point
  have hc : ∀ x : P.sheet φ, ∃ c : Manifold.PieceChart (𝓡∂ 2) (𝓡 3) (P.sheet φ),
      (x : N) ∈ c.source ∧ ((∀ y ∈ c.source, 0 < P.height y ∧ 0 < (φ y).re ∧ 0 < c.coord y 0) ∨
        ∀ y ∈ c.source, c.coord y 0 = P.height y ∧ 0 < (φ y).re) := fun x => by
    obtain ⟨e, he, hxe, hiff, hkind⟩ := exists_sheetChart hφ x.2
    refine ⟨sheetPieceChart he fun y hy => (hiff y hy).2.2, hxe, hkind.imp (fun h y hy => ?_)
      fun h y hy => ?_⟩
    · exact ⟨(h y hy).1, (hiff y hy).2.1, by
        show 0 < planeOut (e y) 0
        rw [planeOut_zero]
        exact (h y hy).2⟩
    · refine ⟨?_, (hiff y hy).2.1⟩
      show planeOut (e y) 0 = _
      rw [planeOut_zero]
      exact h y hy
  let hc' : ∀ x : P.sheet φ, ∃ c : Manifold.PieceChart (𝓡∂ 2) (𝓡 3) (P.sheet φ),
      (x : N) ∈ c.source := fun x => (hc x).imp fun c h => h.1
  let _ := Manifold.PieceChart.chartedSpace hc'
  have hM : IsManifold (𝓡∂ 2) ∞ (P.sheet φ) := Manifold.PieceChart.isManifold hc'
  have hval : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ (Subtype.val : P.sheet φ → N) :=
    Manifold.PieceChart.contMDiff_val hc'
  have hinj := Manifold.PieceChart.injective_mfderiv_val hc'
  have hb : ∀ x : P.sheet φ, x ∈ (𝓡∂ 2).boundary (P.sheet φ) ↔ P.height x = 0 := fun x => by
    obtain ⟨c, hxc, hkind⟩ := hc x
    show (𝓡∂ 2).IsBoundaryPoint x ↔ _
    rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
      Manifold.PieceChart.isInteriorPoint_iff hc' c x hxc,
      interior_range_modelWithCornersEuclideanHalfSpace]
    show ¬0 < c.coord x 0 ↔ _
    rcases hkind with h | h
    · obtain ⟨h1, -, h3⟩ := h x hxc
      exact iff_of_false (not_not.2 h3) h1.ne'
    · rw [(h x hxc).1, not_lt]
      exact ⟨fun h' => le_antisymm h' x.2.1, le_of_eq⟩
  refine ⟨Manifold.PieceChart.chartedSpace hc', hM, hval, hinj, hb, fun x v hv => ?_,
    fun Y hY htan => ?_, fun x hx => ?_⟩
  · obtain ⟨hxb, hv0⟩ := (Manifold.isOutwardPointing_iff_apply_zero_neg x v).1 hv
    have h0 : P.height x = 0 := (hb x).1 hxb
    let k : P.sheet φ → ℝ := fun y => P.height y
    have hk : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) k x :=
      ((P.isCompactSide.contMDiff.comp hval) x).mdifferentiableAt (by simp)
    let B : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height (x : N)
    let A : E2 →L[ℝ] E3 := mfderiv (𝓡∂ 2) (𝓡 3) (Subtype.val : P.sheet φ → N) x
    set D : E2 →L[ℝ] ℝ := B.comp A
    have hD : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) k x = D :=
      mfderiv_comp x ((P.isCompactSide.contMDiff _).mdifferentiableAt (by simp))
        ((hval x).mdifferentiableAt (by simp))
    show D v < 0
    set p : E2 := extChartAt (𝓡∂ 2) x x
    have hp0 : p 0 = 0 := by
      have h := hxb
      rw [ModelWithCorners.isBoundaryPoint_iff,
        frontier_range_modelWithCornersEuclideanHalfSpace] at h
      exact h.symm
    -- the height is least on the edge of the half plane
    have hnonneg : ∀ u : E2, 0 ≤ u 0 → 0 ≤ D u := fun u hu => by
      have hd : HasFDerivWithinAt (writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, ℝ) x k) D (range (𝓡∂ 2)) p :=
        hD ▸ hk.hasMFDerivAt.2
      refine IsLocalMinOn.hasFDerivWithinAt_nonneg ?_ hd
        (mem_posTangentConeAt_of_segment_subset ?_)
      · refine IsMinOn.localize fun z _ => ?_
        simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
          Function.comp_apply, p, extChartAt_to_inv, k, h0]
        exact ((extChartAt (𝓡∂ 2) x).symm z).2.1
      · rw [range_modelWithCornersEuclideanHalfSpace]
        rintro _ ⟨a, b, -, hb', hab, rfl⟩
        show 0 ≤ (a • p + b • (p + u)) 0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp0]
        nlinarith
    have he1 : D (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0 := by
      refine le_antisymm ?_ (hnonneg _ (by simp))
      have h := hnonneg (-EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (by simp)
      rw [map_neg] at h
      linarith
    have hdec : ∀ u : E2, D u = u 0 * D (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := fun u => by
      conv_lhs => rw [show u = u 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        u 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) by ext i; fin_cases i <;> simp]
      rw [map_add, map_smul, map_smul, he1, smul_zero, add_zero, smul_eq_mul]
    -- some tangent vector of the sheet changes it
    obtain ⟨w, hw⟩ := hφ.transverse x h0 x.2.2 (-1, 0)
    have hpair := Prod.ext_iff.1 ((mfderiv_pair_apply
      ((P.isCompactSide.contMDiff _).mdifferentiableAt (by simp))
      ((hφ.contMDiff_im _).mdifferentiableAt (by simp)) w).symm.trans hw)
    obtain ⟨u, hu⟩ := exists_mfderiv_val_eq hφ hval hinj x hpair.2
    have hDu : D u = -1 := (congrArg B hu).trans hpair.1
    rw [hdec]
    refine mul_neg_of_neg_of_pos hv0 ((hnonneg _ (by simp)).lt_of_ne fun h => ?_)
    have h2 : (-1 : ℝ) = 0 := by rw [← hDu]; exact (hdec u).trans (by rw [← h, mul_zero])
    norm_num at h2
  · let Z : ∀ x : P.sheet φ, TangentSpace (𝓡∂ 2) x := fun x =>
      Function.invFun (mfderiv (𝓡∂ 2) (𝓡 3) (Subtype.val : P.sheet φ → N) x) (Y x)
    have hZ : ∀ x : P.sheet φ,
        mfderiv (𝓡∂ 2) (𝓡 3) (Subtype.val : P.sheet φ → N) x (Z x) = Y x := fun x =>
      Function.invFun_eq (exists_mfderiv_val_eq hφ hval hinj x (htan _ x.2))
    refine ⟨Z, fun x => (Bundle.contMDiffAt_section x).2 ?_, hZ⟩
    set c := (hc' x).choose
    have hxc : (x : N) ∈ c.source := (hc' x).choose_spec
    have hext : ∀ y : P.sheet φ, (y : N) ∈ c.source → extChartAt (𝓡∂ 2) x y = c.coord y :=
      fun y hy => c.chart_apply x hy
    -- the differential of the retraction reads the field
    have hcd : ContMDiffAt (𝓡 3) 𝓘(ℝ, E2) ∞ c.coord (x : N) :=
      c.contMDiffOn_coord.contMDiffAt (c.isOpen_source.mem_nhds hxc)
    have hmain : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E2) ∞
        (fun y : P.sheet φ => (show E2 from mfderiv (𝓡 3) 𝓘(ℝ, E2) c.coord (y : N) (Y y))) x := by
      have hG : ContMDiffAt (𝓡 3) 𝓘(ℝ, E2) ∞
          (fun z => (show E2 from mfderiv (𝓡 3) 𝓘(ℝ, E2) c.coord z (Y z))) (x : N) := by
        let π : Fin 2 → E2 →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
        have hi : ∀ i, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞
            (fun z => π i (show E2 from mfderiv (𝓡 3) 𝓘(ℝ, E2) c.coord z (Y z))) (x : N) := by
          intro i
          refine (Manifold.contMDiffAt_mfderiv_apply ((π i).contMDiff.contMDiffAt.comp (x : N) hcd)
            (hY x)).congr_of_eventuallyEq ?_
          filter_upwards [c.isOpen_source.mem_nhds hxc] with z hz
          exact (((π i).hasMFDerivAt.comp z ((c.contMDiffOn_coord.contMDiffAt
            (c.isOpen_source.mem_nhds hz)).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
            |> fun h => (DFunLike.congr_fun h (Y z)).symm)
        exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contMDiff.contMDiffAt.comp (x : N)
          (contMDiffAt_pi_space.2 hi)).congr_of_eventuallyEq (.of_forall fun z => by
            ext i; simp [π])
      exact hG.comp x (hval x)
    refine hmain.congr_of_eventuallyEq ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (c.isOpen_source.mem_nhds hxc)] with y hy
    rw [trivializationAt_snd_eq (show y ∈ (chartAt (EuclideanHalfSpace 2) x).source from hy)]
    have hev : (extChartAt (𝓡∂ 2) x : P.sheet φ → E2) =ᶠ[𝓝 y] c.coord ∘ Subtype.val := by
      filter_upwards [continuous_subtype_val.continuousAt.eventually
        (c.isOpen_source.mem_nhds hy)] with z hz
      exact hext z hz
    rw [hev.mfderiv_eq]
    exact (mfderiv_comp_apply y
      ((c.contMDiffOn_coord.contMDiffAt (c.isOpen_source.mem_nhds hy)).mdifferentiableAt (by simp))
      ((hval y).mdifferentiableAt (by simp)) (Z y)).trans
        (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, E2) c.coord (y : N)) (hZ y))
  · obtain ⟨c, hxc, hkind⟩ := hc x
    set V : Set N := c.source ∩ {y | 0 < P.height y}
    have hVo : IsOpen V :=
      c.isOpen_source.inter (isOpen_lt continuous_const P.isCompactSide.contMDiff.continuous)
    have hV : ∀ y ∈ V, 0 < (φ y).re ∧ 0 < c.coord y 0 := fun y hy => by
      rcases hkind with h | h
      · exact (h y hy.1).2
      · exact ⟨(h y hy.1).2, (h y hy.1).1 ▸ hy.2⟩
    refine ⟨V ∩ c.coord ⁻¹' c.domain, fun y => if h : c.param (c.coord y) ∈ P.sheet φ
        then ⟨_, h⟩ else x,
      (c.contMDiffOn_coord.continuousOn.mono inter_subset_left).isOpen_inter_preimage hVo
        c.isOpen_domain, ⟨⟨hxc, hx⟩, (c.coord_mem x ⟨x.2, hxc⟩).1⟩,
      fun y hy => ⟨hy.1.2, (hV y hy.1).1⟩,
      fun y hy => Manifold.PieceChart.contMDiffWithinAt_of_comp_val hc' ?_, fun y hy hys => ?_⟩
    · have hmem : ∀ z ∈ V ∩ c.coord ⁻¹' c.domain, c.coord z ∈ c.domain ∩ range (𝓡∂ 2) :=
        fun z hz => ⟨hz.2, by
          rw [range_modelWithCornersEuclideanHalfSpace]
          exact (hV z hz.1).2.le⟩
      refine ((c.contMDiffOn_param.comp (c.contMDiffOn_coord.mono fun z hz => hz.1.1) hmem) y
        hy).congr (fun z hz => ?_) ?_
      · simp only [Function.comp_apply]
        rw [dif_pos (c.param_mem _ (hmem _ hz)).1]
      · simp only [Function.comp_apply]
        rw [dif_pos (c.param_mem _ (hmem _ hy)).1]
    · have hp := c.param_coord y ⟨hys, hy.1.1⟩
      simp [hp, hys]

end FurtherProofs.RationalSurgery.Canon.Sutured.Piece

end
