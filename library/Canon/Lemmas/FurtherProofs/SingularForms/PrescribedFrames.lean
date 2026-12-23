/-
The frames of the three-sphere as an orbifold, prescribed over a link and an arc.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.RegaugeConnection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Regauge
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Bundle
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GivenFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Regauge
import Canon.Lemmas.FurtherProofs.SingularForms.SphereFrame

/-!
# Prescribed frames over a link and an arc

The three-sphere with cone angle `π` along a link has given frames and fibres over the complement of
the link and an arc.  The other ones do not matter.  So they may be chosen to fit to an isometric
orbifold.

## Main results

* `FurtherProofs.InstantonKnot.IsReading.regauge`, `FurtherProofs.Orbifold.IsSphere.regauge`:
  the frames and the fibres over the rest do not matter.
* `FurtherProofs.Orbifold.IsSphere.exists_isIdentification`: prescribed frames.
-/

open scoped Manifold ContDiff Quaternion MeasureTheory
open Set SingularInstanton
open Metric (sphere)

noncomputable section

namespace FurtherProofs

/-- Changes of the frames and of the fibres over the rest do not matter. -/
theorem InstantonKnot.IsReading.regauge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {T : InstantonKnot.MetricFrame I M 3}
    {F : InstantonKnot.QuaternionBundle T} {V : Set ℍ[ℝ]} {G R : Gram} {A : Form} {p : M → ℍ[ℝ]}
    {S : M → Matrix (Fin 3) (Fin 3) ℝ}
    {hS : ∀ y, S y ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {hm : ∀ i l, Measurable[borel M] fun y => S y i l} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {hU : ∀ k q, @Measurable M ℍ[ℝ] (borel M) (borel ℍ[ℝ]) fun y => F.turn k y ((U y).symm q)}
    {hmul : ∀ y q q', U y (q * q') = U y q * U y q'} (h : IsReading V G A R F p)
    (h1 : ∀ y, p y ∈ V → S y = 1 ∧ U y = .refl ℝ ℍ[ℝ]) :
    IsReading V G A R (F.regauge hS hm U hU hmul) p where
  contMDiff := h.contMDiff
  norm_eq_one := h.norm_eq_one
  isOpen := h.isOpen
  smoothOn := h.smoothOn
  mul_mul_transpose := h.mul_mul_transpose
  det_pos := h.det_pos
  mfderiv_frame {y} i hy := by
    have h2 : (T.regauge S hS hm).frame i y = T.frame i y := by
      show ∑ l, S y i l • T.frame l y = _
      simp [(h1 y hy).1, Matrix.one_apply]
    rw [h2, h.mfderiv_frame i hy]
  exists_gauge {y} hy := by
    obtain ⟨k, hk, h2⟩ := h.exists_gauge hy
    refine ⟨k, hk, fun z hz => ⟨(h2 z hz).1, ?_, fun q => ?_, fun i => ?_⟩⟩
    · show T.turn k z * (S z).transpose = 1
      rw [(h2 z hz).2.1, (h1 z (h2 z hz).1).1, Matrix.transpose_one, one_mul]
    · show F.turn k z ((U z).symm q) = q
      rw [(h1 z (h2 z hz).1).2]
      exact (h2 z hz).2.2.1 q
    · rw [QuaternionBundle.potential_regauge, (h1 z (h2 z hz).1).1]
      simp [Matrix.one_apply, (h2 z hz).2.2.2]

namespace Orbifold

open OrbifoldSpace

/-- The frames and the fibres over the link and the arc do not matter. -/
theorem IsSphere.regauge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
    {T : MetricFrame I X 3} {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form}
    {r : X → ℍ[ℝ]} (hF : IsSphere V G A₀ R F r)
    {S : X → Matrix (Fin 3) (Fin 3) ℝ} {hS : ∀ y, S y ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {hm : ∀ i l, Measurable[borel X] fun y => S y i l} {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {hU : ∀ k p, @Measurable (Cover I X) ℍ[ℝ] (borel _) (borel ℍ[ℝ]) fun y =>
      F.cover.turn k y ((U (proj y)).symm p)} {hmul : ∀ y p q, U y (p * q) = U y p * U y q}
    (h : ∀ y, r y ∈ V → S y = 1 ∧ U y = .refl ℝ ℍ[ℝ]) :
    IsSphere V G A₀ R (F.regauge hS hm U hU hmul) r where
  isReading := hF.isReading.regauge (hmul := fun y => hmul (proj y)) fun y hy => h (proj y) hy
  injective := hF.injective
  subset_range := hF.subset_range
  isThin := hF.isThin.regauge (hS := fun y => hS (proj y)) (hm := fun i l => by
    borelize X (Cover I X)
    exact (hm i l).comp continuous_proj.measurable)
  smoothOn := hF.smoothOn
  re_eq_zero := hF.re_eq_zero

/-- **The frames of a link can be prescribed** on an isometric orbifold, if they are the given ones
over the complement of the link and the arc. -/
theorem IsSphere.exists_isIdentification {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {ζ : SimpleFunction}
    (hζ : IsDefiningFunction Γ ζ.toFun) {G R : Gram} {A : Form}
    {T : MetricFrame (𝓡 3) (ConeSphere ζ) 3} {F : QuaternionBundle T}
    (hF : IsSphere Γ.complement G A R F fun x => x.1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
    [TopologicalSpace X] [OrbifoldSpace I X] {T' : MetricFrame I X 3}
    {j : OpenPartialHomeomorph X (ConeSphere ζ)} (hj : T'.IsIsometry T j)
    (hT' : T'.IsGivenOver sphereFrame (fun y => R (toQuaternion y)) ((toConeSphere ζ).symm ∘ j)
      {x | x ∈ j.source ∧ (j x).1 ∈ Γ.complement}) :
    ∃ (T₁ : MetricFrame (𝓡 3) (ConeSphere ζ) 3) (F₁ : QuaternionBundle T₁),
      IsSphere Γ.complement G A R F₁ (fun x => x.1) ∧ T'.IsIdentification T₁ j := by
  have h0 (x : ConeSphere ζ) : toQuaternion ((toConeSphere ζ).symm x) = x.1 :=
    congrArg Subtype.val ((toConeSphere ζ).apply_symm_apply x)
  have hT : T.IsGivenOver sphereFrame (fun y => R (toQuaternion y)) (toConeSphere ζ).symm
      {x | x.1 ∈ Γ.complement} := fun y _ hy =>
    (hF.derivMatrix_eq hy).trans (congrArg R (h0 (proj y)).symm)
  obtain ⟨U, hU, hm, h1, h2⟩ := hT.exists_regauge hT' (fun y _ =>
    (DoubleCover.isRootAt y).eventually_contMDiffAt_proj.self_of_nhds.mdifferentiableAt (by simp))
    hj (fun _ _ => rfl) fun x hx => by
      rw [h0]
      exact (Matrix.isUnit_iff_isUnit_det _).2 (hF.isReading.det_pos hx).ne'.isUnit
  refine ⟨T.regauge U hU hm, F.regauge hU hm (fun _ => .refl ℝ ℍ[ℝ]) F.cover.measurable_turn
    fun _ _ _ => rfl, hF.regauge fun y hy => ⟨h2 y fun x hx hxy => ⟨?_, ?_, hy⟩, rfl⟩, h1⟩
  · obtain ⟨e, he, -⟩ := hj x hx
    refine (he.mem_regular_iff he.lift_mem_source).1 (mem_regular_coneSphere hζ ?_)
    rw [he.apply_lift, proj_lift, hxy]
    exact hy
  · exact ⟨hx, by rwa [hxy]⟩

end Orbifold

end FurtherProofs
