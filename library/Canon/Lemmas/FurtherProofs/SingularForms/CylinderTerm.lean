/-
Cylinder functions of singular connections as functions of slice terms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Holonomy.SliceTerm
import Canon.Lemmas.FurtherProofs.SingularForms.Sphere
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.LoopSystem

/-!
# Cylinder functions as functions of slice terms

The complement of the link and the arc lies in the regular part of the three-sphere as an orbifold.
So the closed curves of a cylinder function form a system of loops there, and the cylinder function
is the function of a smooth slice term over the orbifold.

## Main results

* `FurtherProofs.Orbifold.IsSphere.isReading_onRegular`: the regular part.
* `FurtherProofs.Orbifold.IsSphere.exists_sliceTerm_cylinderFunctional`: cylinder functions.
-/

open scoped Manifold ContDiff Quaternion Topology
open SingularInstanton Set Filter MeasureTheory
open FurtherProofs.InstantonKnot (IsReading readForm Plane)

noncomputable section

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace RegularPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3}
  {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {r : X → ℍ[ℝ]}

/-- **The regular part** of the sphere. -/
theorem isReading_onRegular (h : IsSphere V G A₀ R F r) :
    IsReading V G A₀ R F.onRegular (r ∘ val) where
  contMDiff := fun x => by
    have h1 := (sheetAt x).open_source.mem_nhds (mem_source_sheetAt x)
    refine ((h.isReading.contMDiff (sheetAt x x)).comp x
      ((isSheet_sheetAt x).contMDiffOn.contMDiffAt h1)).congr_of_eventuallyEq ?_
    filter_upwards [h1] with z hz
    exact congrArg r (isSheet_sheetAt x z hz).symm
  norm_eq_one x := by
    have h1 := h.isReading.norm_eq_one (lift x.1)
    rwa [Function.comp_apply, proj_lift] at h1
  isOpen := h.isReading.isOpen
  smoothOn := h.isReading.smoothOn
  mul_mul_transpose := h.isReading.mul_mul_transpose
  det_pos := h.isReading.det_pos
  mfderiv_frame {x} i hx := by
    have he := isSheet_sheetAt x
    have h1 := mem_source_sheetAt x
    have h2 := he x h1
    have h3 : r ∘ val =ᶠ[𝓝 x] (r ∘ proj) ∘ sheetAt x := by
      filter_upwards [(sheetAt x).open_source.mem_nhds h1] with z hz
      exact congrArg r (he z hz).symm
    have h4 := h.isReading.mfderiv_frame (y := sheetAt x x) i (by
      rw [Function.comp_apply, h2]
      exact hx)
    rw [← (T.isIdentification_sheet he).mfderiv_frame i _ h1] at h4
    rw [h3.mfderiv_eq, mfderiv_comp x (h.isReading.contMDiff.mdifferentiableAt (by simp))
      ((he.contMDiffOn.contMDiffAt ((sheetAt x).open_source.mem_nhds h1)).mdifferentiableAt
        (by simp))]
    exact Eq.trans h4 (congrArg (fun q => ∑ a, R q i a • (q * imUnit a)) (congrArg r h2))
  exists_gauge {x} hx := by
    obtain ⟨c, hc⟩ := exists_mem_sheet x
    have he := isSheet_sheet c
    obtain ⟨k, hk, h1⟩ := h.isReading.exists_gauge (y := sheet c x) (by
      rw [Function.comp_apply, he x hc]
      exact hx)
    refine ⟨(k, c), ⟨hc, hk⟩, fun z hz => ?_⟩
    obtain ⟨h2, h3, h4, h5⟩ := h1 _ hz.2
    rw [Function.comp_apply, he z hz.1] at h2 h5
    have h6 : z ∈ (sheet c).symm.target := hz.1
    refine ⟨h2, (InstantonKnot.pushFun_of_mem _ _ h6).trans h3, fun q => ?_, fun i => ?_⟩
    · exact (congrArg (fun L : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => L q)
        (InstantonKnot.pushFun_of_mem _ _ h6)).trans (h4 q)
    · exact (congrArg InstantonKnot.innerPart (InstantonKnot.pushFun_of_mem _ _ h6)).trans (h5 i)

variable [I.Boundaryless] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- **A cylinder function** whose curves agree near their base is the function of a smooth slice
term.  Its majorant depends only on the values in the solid tori. -/
theorem exists_sliceTerm_cylinderFunctional (h : IsSphere V G A₀ R F r)
    (hr : ∀ y : Cover I X, r (proj y) ∈ V → y ∈ regular) {l : ℕ} {q : Fin l → ℝ → Plane → ℍ[ℝ]}
    {f : (Fin l → ℍ[ℝ]) → ℝ} {μ : Plane → ℝ} (hq : IsCylinder V q f μ) {ε : ℝ} (hε : 0 < ε)
    (he : ∀ j k t y, |t| ≤ ε → ‖y‖ ≤ 1 → q j t y = q k t y) :
    ∃ P : SliceTerm F, (P.IsSmoothTerm ∧
      DependsOn P.majorant.toFun (r ⁻¹' {x | ∃ j t y, ‖y‖ ≤ 1 ∧ q j t y = x})) ∧
        ∀ B ∈ configurationSpace V G A₀,
          P.function (toForm V R r F (B - A₀)) = cylinderFunctional q f μ B := by
  classical
  obtain ⟨h1, h2, h3, -, h4, h5, h6, -, ⟨ρ, hρ, h7⟩, -⟩ := hq
  have hμ : tsupport μ ⊆ Metric.closedBall 0 ρ :=
    closure_minimal (fun y hy => mem_closedBall_zero_iff.2 (not_lt.1 fun h =>
      hy (h7 y h.le))) Metric.isClosed_closedBall
  have hδ : 0 < min ε (min (1 - ρ) 1) := lt_min hε (lt_min (sub_pos.2 hρ) one_pos)
  have hδρ : ρ ≤ 1 - min ε (min (1 - ρ) 1) :=
    le_sub_comm.1 ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨L, hL, hLq⟩ := h.isReading_onRegular.exists_isStandard
    (fun x _ y _ hxy => Subtype.ext (h.injective hxy)) (fun x hx => by
      obtain ⟨y, rfl⟩ := h.subset_range hx
      exact ⟨⟨y, hr _ (by rwa [proj_lift])⟩, rfl⟩) h.smoothOn (fun a x hx => h.re_eq_zero a hx)
        h1 h2 h3 hδ ((min_le_right _ _).trans (min_le_right _ _))
          fun j k t y ht => he j k t y (ht.trans (min_le_left _ _))
  obtain ⟨P, ⟨hP1, hP2⟩, hP⟩ := (F.toMetricBundle.isWindow_onRegular).exists_sliceTerm L h4
    (fun u hu x => h5 u x hu) h6 (.of_isClosed_subset (isCompact_closedBall 0 ρ)
      (isClosed_tsupport μ) hμ) (hL.core_eq ▸ hμ.trans (Metric.closedBall_subset_closedBall hδρ))
  refine ⟨P, ⟨hP1, hP2.mono ?_⟩, fun B hB => ?_⟩
  · rintro _ ⟨x, ⟨j, z, hz, rfl⟩, rfl⟩
    exact ⟨j, z.1, z.2, hz, (hLq j z.1 z.2 hz).symm⟩
  rw [hP, cylinderFunctional]
  refine integral_congr_ae (.of_forall fun y => ?_)
  rcases le_or_gt ρ ‖y‖ with hy | hy
  · simp only [h7 y hy, zero_mul, mul_zero]
  · have h8 := funext (hL.holonomy_eq hLq h.isReading_onRegular h.smoothOn
      (fun a x hx => h.re_eq_zero a hx) hδ (a := toForm V R r F (B - A₀) ∘ val) hB.2.1
        (fun a x hx => (hB.2.2.1 x hx).2 a) (fun x hx => toForm_apply _ hx)
          (hL.core_eq ▸ mem_closedBall_zero_iff.2 (hy.le.trans hδρ)))
    rw [add_sub_cancel] at h8
    exact (congrArg (fun w => μ y * f w) h8).trans (mul_comm _ _)

end FurtherProofs.Orbifold.IsSphere
