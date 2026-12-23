/-
The one-forms on which the linearised equations over a cobordism act, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Deform
import Canon.Lemmas.FurtherProofs.SingularCobordism.PathForm
import Canon.Lemmas.FurtherProofs.SingularCobordism.SquareSpaces
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismLinearised

/-!
# Decaying sections over a cobordism

The linearised equations over a cobordism of links act on smooth one-forms over the complement of
the surface and the sheet which decay exponentially on the ends and have decaying values.  Smooth
one-forms over the orbifold which decay with their first derivatives are such sections.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.isSmoothSection_of_readValue`: smooth values.
* `FurtherProofs.Orbifold.IsCobordism.mem_cobordismSections`: decaying sections.
-/

open scoped Manifold ContDiff Quaternion
open SingularInstanton Set
open FurtherProofs.InstantonKnot (IsSmoothOver component readPath readValue)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.IsCobordism

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 4}
  {V : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ u : PairPath} {F : QuaternionBundle T} {r : X → ℝ × ℍ[ℝ]}
  {b : X → FormSpace}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [TopologicalSpace H] [I.Boundaryless] [TopologicalSpace X] [OrbifoldSpace I X] in
/-- The values in the frame of their norm. -/
private theorem readPath_valueFrame (x : X) : readPath (valueFrame R) r u x =
    WithLp.toLp 2 (Fin.cons (readValue R r u x 0) fun i : Fin 3 => √2 • readValue R r u x i.succ) :=
  PiLp.ext (Fin.cases (by
    simp [readPath, readValue, valueFrame, Fin.sum_univ_succ (n := 3), component]) fun i => by
      simp [readPath, readValue, valueFrame, Fin.sum_univ_succ (n := 3), component,
        Finset.smul_sum, mul_smul])

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] in
/-- The deformation operator has imaginary values. -/
private theorem re_deformation (hb : F.IsConnection b) (x : X) (μ : Fin 4) :
    (F.deformation 0 b x μ).re = 0 := by
  have h1 : (fun y => InstantonKnot.toForm (InstantonKnot.imaginaryPart (b y))) = b :=
    funext fun y => InstantonKnot.toForm_imaginaryPart (hb.2 y)
  have h2 (k : Fin 4) := QuaternionBundle.isParallel_toForm.deriv
    (hb.isSmooth_imaginaryPart.isDiffAt x) k
  rw [QuaternionBundle.deformation_eq, ← h1]
  simp only [LinearIsometry.coe_toLinearMap] at h2
  simp only [h2, ← InstantonKnot.toForm_imaginarySymbol]
  rw [Pi.zero_apply, map_zero, zero_apply, add_zero, ← map_sum]
  exact (∑ k, InstantonKnot.imaginarySymbol k (F.imaginaryForms.deriv k
    (fun x => InstantonKnot.imaginaryPart (b x)) x)).2 μ

variable (h : IsCobordism V G A₀ R F r)
include h

/-- **Values which are smooth over the orbifold** are smooth sections over the complement. -/
theorem isSmoothSection_of_readValue (hb : F.values.IsSmooth b) (hi : ∀ x μ, (b x μ).re = 0)
    (e : ∀ x, (r x).2 ∈ V (r x).1 → readValue R r u x = b x)
    (h0 : ∀ ν t x, x ∉ V t → component u ν t x = 0) : IsSmoothSection V u := by
  have hM := h.isNormFrame_selfDualNorm
  refine h.isSmoothSection (M := valueFrame R)
    (b := fun x => WithLp.toLp 2 (Fin.cons (b x 0) fun i : Fin 3 => √2 • b x i.succ))
    hM.isSmoothOver (fun _ _ hx => hM.det_ne_zero hx) (fun y hy μ => ?_)
    (fun x μ => μ.cases (hi x 0) fun i => InstantonKnot.imaginary.smul_mem _ (hi x i.succ))
    (fun x hx => by rw [readPath_valueFrame, e x hx]) h0
  obtain ⟨k, hk, h2⟩ := h.isReading.exists_gauge hy
  have h3 (μ : Fin 4) : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => b (proj z) μ) y := by
    refine ((PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) μ).contDiff.contMDiff.contMDiffAt.comp y
      ((InstantonKnot.MetricBundle.isSmoothAt_iff hk).1
        (InstantonKnot.MetricBundle.isSmooth_iff.1 hb y))).congr_of_eventuallyEq ?_
    filter_upwards [(T.cover.isOpen_source k).mem_nhds hk] with z hz
    refine Eq.trans ?_ (F.onCover.values_turn_apply k z _ μ).symm
    simp [(h2 z hz).2.1, (h2 z hz).2.2.1, InstantonKnot.valueTurn_one, Matrix.one_apply]
  refine μ.cases (h3 0) fun i => ?_
  exact ContMDiffAt.smul (contMDiffAt_const (c := √2) (I' := 𝓘(ℝ))) (h3 i.succ)

/-- **Decaying one-forms over the orbifold** are sections on which the linearised equations act. -/
theorem mem_cobordismSections {P : ℝ → Form → Form} {Q : (X → FormSpace) → X → FormSpace}
    (hP : IsPathTermOf F V R A₀ r P Q) (hb : F.IsConnection b)
    (hu : ∀ x, (r x).2 ∈ V (r x).1 → b x = readPath R r u x) (hs : IsSmoothSection V u)
    {v : X → FormSpace} (hv : F.values.IsSmooth v) (hi : ∀ x μ, (v x μ).re = 0)
    (hQ : ∀ x, HasDerivAt (fun s : ℝ => Q (s • b) x) (v x) 0) {δ C : ℝ} (hδ : 0 < δ)
    (h1 : ∀ x, ‖b x‖ ≤ C * Real.exp (-δ * |(r x).1|))
    (h2 : ∀ x, ‖F.deformation 0 b x + v x‖ ≤ C * Real.exp (-δ * |(r x).1|)) :
    u ∈ cobordismSections V G P A₀ := by
  have h0 := QuaternionBundle.isConnection_zero (F := F)
  have h3 (x : X) (hx : (r x).2 ∈ V (r x).1) :
      readValue R r (cobordismOperator V G P A₀ u) x = F.deformation 0 b x + v x := by
    refine h.readValue_cobordismOperator hP h0 (fun x _ => PiLp.ext fun μ => ?_) hb hu
      (Fin.cases hs.1 hs.2.1) hx (by simpa using hQ x)
    have h4 (ν : Fin 4) : component 0 ν (r x).1 (r x).2 = 0 := ν.cases rfl fun _ => rfl
    simp [readPath, h4]
  refine ⟨hs, ⟨δ, hδ, C, fun t q hq => ?_⟩, h.isSmoothSection_of_readValue (b := fun x =>
    F.deformation 0 b x + v x) ((MetricBundle.isSmooth_iff.2 fun x =>
      QuaternionBundle.isSmoothAt_deformation (h0.1.isSmoothAt x) (hb.1.isSmoothAt x)).add hv)
    (fun x μ => ?_) h3 fun ν t q hq => ?_, δ, hδ, √2 * C, fun t q hq => ?_⟩
  · obtain ⟨x, hx⟩ := h.mem_range hq
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hx
    rw [h.isNormFrame_formNorm.norm_eq u hq]
    exact (congrArg norm (hu x hq)).symm.trans_le (h1 x)
  · rw [PiLp.add_apply, Quaternion.re_add, re_deformation hb, hi, add_zero]
  · exact ν.cases (indicator_of_notMem hq _) fun _ => indicator_of_notMem hq _
  · obtain ⟨x, hx⟩ := h.mem_range hq
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hx
    rw [h.isNormFrame_selfDualNorm.norm_eq _ hq]
    have h4 : readPath (valueFrame R) id (cobordismOperator V G P A₀ u) ((r x).1, (r x).2) = _ :=
      readPath_valueFrame (r := r) x
    rw [h4, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h2 x) (Real.sqrt_nonneg 2))
    rw [← h3 x hq, ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt zero_le_two,
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_succ (n := 3), Fin.cons_zero, Fin.cons_succ, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt zero_le_two, ← Finset.mul_sum]
    linarith [sq_nonneg ‖readValue R r (cobordismOperator V G P A₀ u) x 0‖]

end FurtherProofs.Orbifold.IsCobordism
