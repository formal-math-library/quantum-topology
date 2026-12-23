/-
One-forms over the orbifold of a cobordism as one-forms over the line times the three-sphere.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Dense
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.CoordinateMatrix
import Canon.Lemmas.FurtherProofs.SingularCobordism.Classes
import Canon.Lemmas.FurtherProofs.SingularCobordism.Descent
import Canon.Lemmas.FurtherProofs.SingularCobordism.Extension

/-!
# One-forms over the orbifold of a cobordism

The product `ℝ × S³` with a metric which has cone angle `π` along a surface is an orbifold.  Smooth
one-forms over the orbifold have smooth components over the complement of the surface and a sheet.

## Main definition

* `FurtherProofs.Orbifold.ofPath`: the one-form over the complement.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.component_eq`: the components are determined.
* `FurtherProofs.Orbifold.IsCobordism.readPath_ofPath`,
  `FurtherProofs.Orbifold.IsCobordism.isSmoothSection_ofPath`: the form over the complement.
-/

open scoped Manifold ContDiff Quaternion
open SingularInstanton Set
open FurtherProofs.InstantonKnot (IsSmoothOver component readPath)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The one-form over `ℝ × S³` which is `a` over the slices `W t`, and zero elsewhere. -/
def ofPath {X : Type*} (W : ℝ → Set ℍ[ℝ]) (R : Gram4) (r : X → ℝ × ℍ[ℝ])
    (a : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) : PairPath := fun t =>
  let f (ν : Fin 4) (x : ℍ[ℝ]) : ℍ[ℝ] :=
    Function.extend r (fun y => ∑ μ, (R (r y).1 (r y).2)⁻¹ ν μ • a y μ) 0 (t, x)
  restrict (W t) (f 0, fun k => f k.succ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 4}
  {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ u v : PairPath} {F : QuaternionBundle T} {r : X → ℝ × ℍ[ℝ]}
  {a b : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {x : X}

namespace IsCobordism

variable (h : IsCobordism W G A₀ R F r)
include h

/-- The components in the orthonormal frame determine those in the frame `(∂/∂t, e₁, e₂, e₃)`. -/
theorem component_eq (hx : (r x).2 ∈ W (r x).1) (e : readPath R r u x = readPath R r v x)
    (ν : Fin 4) : component u ν (r x).1 (r x).2 = component v ν (r x).1 (r x).2 := by
  have h1 := h.valueAt_eq_of_readPath hx e
  rw [valueAt, valueAt, show toQuaternion (Quaternion.linearIsometryEquivTuple (r x).2) = (r x).2
    from Quaternion.linearIsometryEquivTuple.symm_apply_apply _] at h1
  exact ν.cases (congrArg Prod.fst h1) fun k => congrFun (congrArg Prod.snd h1) k

/-- The components of the form over the complement. -/
theorem component_ofPath (hx : (r x).2 ∈ W (r x).1) (ν : Fin 4) :
    component (ofPath W R r a) ν (r x).1 (r x).2 =
      ∑ μ, (R (r x).1 (r x).2)⁻¹ ν μ • a x μ := by
  have h1 (ν : Fin 4) : component (ofPath W R r a) ν (r x).1 (r x).2 = Function.extend r
      (fun y => ∑ μ, (R (r y).1 (r y).2)⁻¹ ν μ • a y μ) 0 (r x) :=
    ν.cases (indicator_of_mem hx _) fun k => indicator_of_mem hx _
  rw [h1, h.injective.extend_apply]

/-- **The form over the complement** in the orthonormal frame. -/
theorem readPath_ofPath (hx : (r x).2 ∈ W (r x).1) : readPath R r (ofPath W R r a) x = a x := by
  refine PiLp.ext fun μ => ?_
  simp only [readPath, h.component_ofPath hx, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (h.isReading.det_pos hx).ne')]
  simp [Matrix.one_apply]

/-- The connection `A₀ + a` over the complement differs from `A₀` by `a`. -/
theorem eq_readPath_ofPath (a : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (x : X)
    (hx : (r x).2 ∈ W (r x).1) : a x = readPath R r (A₀ + ofPath W R r a - A₀) x := by
  rw [add_sub_cancel_left]
  exact (h.readPath_ofPath hx).symm

/-- A one-form over the complement is determined by its components in the orthonormal frame. -/
theorem restrict_eq_ofPath (e : ∀ x, (r x).2 ∈ W (r x).1 → readPath R r u x = a x) :
    (fun t => restrict (W t) (u t)) = ofPath W R r a := by
  have h1 (ν : Fin 4) (t : ℝ) (q : ℍ[ℝ]) :
      component (fun t => restrict (W t) (u t)) ν t q = component (ofPath W R r a) ν t q := by
    by_cases hq : q ∈ W t
    · obtain ⟨x, hx⟩ := h.mem_range hq
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hx
      refine Eq.trans ?_ (h.component_eq hq ((e x hq).trans (h.readPath_ofPath hq).symm) ν)
      exact ν.cases (indicator_of_mem hq _) fun _ => indicator_of_mem hq _
    · refine ν.cases ?_ fun _ => ?_ <;>
        exact (indicator_of_notMem hq _).trans (indicator_of_notMem hq _).symm
  exact funext fun t => Prod.ext (funext (h1 0 t)) (funext fun k => funext (h1 k.succ t))

variable [I.Boundaryless]

omit [I.Boundaryless] in
/-- Forms over the orbifold are functions over the complement. -/
theorem contMDiffAt_form (ha : F.forms.IsSmooth a) {y : Cover I X}
    (hy : (r (proj y)).2 ∈ W (r (proj y)).1) (μ : Fin 4) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => a (proj z) μ) y := by
  obtain ⟨k, hk, h1⟩ := h.isReading.exists_gauge hy
  refine ((PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) μ).contDiff.contMDiff.contMDiffAt.comp y
    ((InstantonKnot.MetricBundle.isSmoothAt_iff hk).1
      (InstantonKnot.MetricBundle.isSmooth_iff.1 ha y))).congr_of_eventuallyEq ?_
  filter_upwards [(T.cover.isOpen_source k).mem_nhds hk] with z hz
  refine Eq.trans ?_ (F.onCover.forms_turn_apply k z _ μ).symm
  simp [(h1 z hz).2.1, (h1 z hz).2.2.1, Matrix.one_apply]

/-- **One-forms which are smooth in some frame** over the complement are smooth sections. -/
theorem isSmoothSection {M : Gram4} (hM : ∀ μ ν, IsSmoothOver W fun t x => M t x μ ν)
    (hM0 : ∀ t, ∀ x ∈ W t, (M t x).det ≠ 0) (hb : ∀ y : Cover I X,
      (r (proj y)).2 ∈ W (r (proj y)).1 → ∀ μ, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => b (proj z) μ) y)
    (hi : ∀ x μ, (b x μ).re = 0) (e : ∀ x, (r x).2 ∈ W (r x).1 → readPath M r u x = b x)
    (h0 : ∀ ν t x, x ∉ W t → component u ν t x = 0) : IsSmoothSection W u := by
  have h1 {x : X} (hx : (r x).2 ∈ W (r x).1) (ν : Fin 4) : component u ν (r x).1 (r x).2 =
      ∑ μ, (M (r x).1 (r x).2)⁻¹ ν μ • b x μ := by
    have h3 := InstantonKnot.sum_smul_sum_smul (M (r x).1 (r x).2)⁻¹ (M (r x).1 (r x).2)
      (fun a => component u a (r x).1 (r x).2) ν
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hM0 _ _ hx))] at h3
    refine Eq.trans ?_ (h3.symm.trans ?_)
    · simp [Matrix.one_apply]
    · simp [← e x hx, readPath]
  have h2 (ν : Fin 4) : IsSmoothOver W (component u ν) := by
    refine h.isReading.isSmoothOver_of_isSmoothAt (fun t q hq => ?_) fun y hy => ?_
    · obtain ⟨x, hx⟩ := h.mem_range hq
      exact ⟨lift x, (congrArg r (proj_lift x)).trans hx⟩
    · obtain ⟨k, hk, h3⟩ := h.isReading.exists_gauge hy
      have h4 (μ : Fin 4) := h.isReading.contMDiffAt_comp (f := fun t x => (M t x)⁻¹ ν μ)
        (PropertyP.contDiffOn_matrix_inv_apply hM (fun p hp => hM0 _ _ hp) ν μ) hy
      refine (InstantonKnot.MetricBundle.isSmoothAt_iff hk).2 ((ContMDiffAt.sum (t := Finset.univ)
        fun μ _ => (h4 μ).smul (hb y hy μ)).congr_of_eventuallyEq ?_)
      filter_upwards [(T.cover.isOpen_source k).mem_nhds hk] with z hz
        using ((h3 z hz).2.2.1 _).trans (h1 (h3 z hz).1 ν)
  have h3 (ν : Fin 4) (t : ℝ) (q : ℍ[ℝ]) : (component u ν t q).re = 0 := by
    by_cases hq : q ∈ W t
    · obtain ⟨x, hx⟩ := h.mem_range hq
      have h4 := h1 (x := x) (by rwa [hx]) ν
      rw [hx] at h4
      rw [h4]
      exact InstantonKnot.imaginary.sum_mem fun μ _ => InstantonKnot.imaginary.smul_mem _ (hi x μ)
    · rw [h0 ν t q hq, Quaternion.re_zero]
  exact ⟨h2 0, fun k => h2 k.succ, fun t q => ⟨h3 0 t q, h0 0 t q, fun k =>
    ⟨h3 k.succ t q, h0 k.succ t q⟩⟩⟩

/-- **Connections over the orbifold** are smooth one-forms over the complement. -/
theorem isSmoothSection_ofPath (ha : F.IsConnection a) : IsSmoothSection W (ofPath W R r a) :=
  h.isSmoothSection h.isReading.isSmoothOver (fun _ _ hx => (h.isReading.det_pos hx).ne')
    (fun _ hy => h.contMDiffAt_form ha.1 hy) ha.2 (fun _ hx => h.readPath_ofPath hx)
    fun ν _ _ hq => ν.cases (indicator_of_notMem hq _) fun _ => indicator_of_notMem hq _

/-- Smooth forms over the orbifold are determined by their values over the complement. -/
theorem form_eq_of_eqOn (ha : F.forms.IsSmooth a) (hb : F.forms.IsSmooth b)
    (e : ∀ x, (r x).2 ∈ W (r x).1 → a x = b x) : a = b :=
  (isOpenQuotientMap_proj I X).surjective.injective_comp_right
    (InstantonKnot.MetricBundle.IsSmooth.eq_of_dense ha hb h.dense fun y hy => e (proj y) hy)

end IsCobordism

end FurtherProofs.Orbifold
