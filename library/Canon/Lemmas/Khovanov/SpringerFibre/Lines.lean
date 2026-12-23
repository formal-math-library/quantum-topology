import Canon.Lemmas.Khovanov.SpringerFibre.LineFlag
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The sphere of lines and the continuity of the flag of a word

Lines of `ℂ²` carry the topology of their orthogonal projections. The step of a flag over a line
has the projection `T P T†`, with `P` the projection on the line and `T` the inverse of the
evaluation on `steps L`; `T` is written out continuously in the projection on `L`, so the
projections on the flag of a word depend continuously on the word.
-/

noncomputable section

open Module ContinuousLinearMap
open scoped InnerProductSpace

namespace Khovanov.SpringerFibre

/-- The orthogonal projection on a line of `ℂ²`. -/
def Line.proj (l : Line) : Plane →L[ℂ] Plane := l.carrier.starProjection

/-- A line is determined by its orthogonal projection. -/
theorem Line.proj_injective : Function.Injective Line.proj := fun _ _ h =>
  Line.ext (Submodule.starProjection_inj.1 h)

instance : TopologicalSpace Line := .induced Line.proj inferInstance

/-- The projection on a line depends continuously on the line. -/
theorem Line.continuous_proj : Continuous Line.proj := continuous_induced_dom

/-- Lines embed in the operators through their projections. -/
theorem Line.isEmbedding_proj : Topology.IsEmbedding Line.proj :=
  ⟨⟨rfl⟩, Line.proj_injective⟩

instance : T2Space Line := Line.isEmbedding_proj.t2Space

/-- The line through a unit vector. -/
def Line.ofUnit (v : Metric.sphere (0 : Plane) 1) : Line :=
  ⟨Submodule.span ℂ {(v : Plane)}, finrank_span_singleton fun h => by
    have := mem_sphere_zero_iff_norm.1 v.2
    rw [h, norm_zero] at this
    exact zero_ne_one this⟩

/-- Every line is spanned by a unit vector. -/
theorem Line.surjective_ofUnit : Function.Surjective Line.ofUnit := fun l => by
  obtain ⟨⟨v, hvl⟩, hv, -⟩ := finrank_eq_one_iff'.1 l.finrank_eq
  have hv0 : v ≠ 0 := fun e => hv (Subtype.ext e)
  refine ⟨⟨(‖v‖⁻¹ : ℂ) • v, ?_⟩, Line.ext ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
  · show Submodule.span ℂ {(‖v‖⁻¹ : ℂ) • v} = l.carrier
    rw [Submodule.span_singleton_smul_eq (by
      simpa [isUnit_iff_ne_zero] using norm_ne_zero_iff.2 hv0)]
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rwa [Submodule.span_singleton_le_iff_mem]
    · rw [l.finrank_eq, finrank_span_singleton hv0]

/-- The line of a unit vector depends continuously on the vector. -/
theorem Line.continuous_ofUnit : Continuous Line.ofUnit := by
  rw [continuous_induced_rng]
  show Continuous fun v : Metric.sphere (0 : Plane) 1 =>
    (Submodule.span ℂ {(v : Plane)}).starProjection
  have h : ∀ v : Metric.sphere (0 : Plane) 1, (Submodule.span ℂ {(v : Plane)}).starProjection =
      ContinuousLinearMap.smulRightL ℂ Plane Plane (innerSL ℂ (v : Plane)) (v : Plane) := fun v => by
    ext1 w
    rw [Submodule.starProjection_unit_singleton ℂ (mem_sphere_zero_iff_norm.1 v.2) w]
    rfl
  simp only [h]
  exact (((ContinuousLinearMap.smulRightL ℂ Plane Plane).continuous.comp
    ((innerSL ℂ).continuous.comp continuous_subtype_val)).clm_apply continuous_subtype_val)

instance : CompactSpace Line := Line.surjective_ofUnit.compactSpace Line.continuous_ofUnit

/-- The projection on the orthogonal line is the identity minus the projection. -/
theorem proj_perp (l : Line) : (perp l).proj = ContinuousLinearMap.id ℂ Plane - l.proj :=
  Submodule.starProjection_orthogonal l.carrier

/-- The orthogonal line depends continuously on the line. -/
theorem continuous_perp : Continuous perp := by
  rw [continuous_induced_rng]
  show Continuous fun l => (perp l).proj
  simp only [proj_perp]
  exact continuous_const.sub Line.continuous_proj

variable {N : ℕ}

/-- The lowering map as a continuous map. -/
def lowerL (N : ℕ) : Amb N →L[ℂ] Amb N := LinearMap.toContinuousLinearMap (lower N)

/-- The raising map as a continuous map. -/
def raiseL (N : ℕ) : Amb N →L[ℂ] Amb N := LinearMap.toContinuousLinearMap (raise N)

/-- The evaluation as a continuous map. -/
def evalL (N : ℕ) : Amb N →L[ℂ] Plane := LinearMap.toContinuousLinearMap (eval N)

/-- The inverse of the evaluation on `steps L`, written in the projection `P` on `L`. -/
def stepMap (P : Amb N →L[ℂ] Amb N) : Plane →L[ℂ] Amb N :=
  ((ContinuousLinearMap.id ℂ (Amb N) - P) -
    (raiseL N).comp ((ContinuousLinearMap.id ℂ (Amb N) - P).comp (lowerL N))).comp (adjoint (evalL N))

/-- The inverse of the evaluation, written out on a vector. -/
theorem stepMap_apply (P : Amb N →L[ℂ] Amb N) (v : Plane) :
    stepMap P v = (adjoint (evalL N) v - P (adjoint (evalL N) v)) -
      raise N (lower N (adjoint (evalL N) v) - P (lower N (adjoint (evalL N) v))) := rfl

/-- A lowered vector has no component in the top degree. -/
theorem lower_mem_low_pred (w : Amb N) : lower N w ∈ low N (N - 1) := fun a j hj => by
  rw [coeff_lower, coeff_of_le _ _ (by omega)]

section

variable {k : ℕ} (hk : k < N) {L : Submodule ℂ (Amb N)} (hL : L ≤ low N k)
  (hinv : L ≤ L.comap (lower N))

include hk hL hinv

/-- `stepMap` lands in `steps L` and is there adjoint to the evaluation. -/
theorem stepMap_spec (v : Plane) : stepMap L.starProjection v ∈ steps L ∧
    ∀ w ∈ steps L, ⟪w, stepMap L.starProjection v⟫_ℂ = ⟪eval N w, v⟫_ℂ := by
  set c := adjoint (evalL N) v
  have hPmem : ∀ y, L.starProjection y ∈ L := fun y => Submodule.starProjection_apply_mem L y
  have hort : ∀ y, ∀ u ∈ L, ⟪u, y - L.starProjection y⟫_ℂ = 0 := fun y u hu =>
    Submodule.inner_right_of_mem_orthogonal hu (Submodule.sub_starProjection_mem_orthogonal y)
  refine ⟨⟨?_, ?_⟩, fun w hw => ?_⟩
  · rw [SetLike.mem_coe, Submodule.mem_comap, stepMap_apply, map_sub, map_sub,
      lower_raise (k := N - 1) (by omega) (sub_mem (lower_mem_low_pred c)
        (low_mono (by omega) (hL (hPmem _))))]
    have h2 : lower N c - lower N (L.starProjection c) -
        (lower N c - L.starProjection (lower N c)) =
        L.starProjection (lower N c) - lower N (L.starProjection c) := by abel
    rw [h2]
    exact sub_mem (hPmem _) (hinv (hPmem c))
  · rw [SetLike.mem_coe, Submodule.mem_orthogonal]
    intro u hu
    rw [stepMap_apply, inner_sub_right, inner_raise, hort _ _ hu, hort _ _ (hinv hu), sub_zero]
  · rw [stepMap_apply, inner_sub_right, inner_raise, hort _ _ hw.1, sub_zero, inner_sub_right,
      Submodule.inner_left_of_mem_orthogonal (hPmem c) hw.2, sub_zero, adjoint_inner_right]
    rfl

/-- `stepMap` is a right inverse of the evaluation. -/
theorem eval_stepMap (v : Plane) : eval N (stepMap L.starProjection v) = v := by
  obtain ⟨h1, h2⟩ := stepMap_spec hk hL hinv v
  refine ext_inner_left ℂ fun u => ?_
  obtain ⟨w, rfl⟩ := (evalSteps_bijective hk hL hinv).2 u
  show ⟪eval N (w : Amb N), _⟫_ℂ = ⟪eval N (w : Amb N), v⟫_ℂ
  rw [inner_eval_of_mem_steps hinv w.2 h1, h2 _ w.2]

/-- The projection on the step over a line. -/
theorem starProjection_piece (l : Line) : (piece L l).starProjection =
    (stepMap L.starProjection).comp (l.proj.comp (adjoint (stepMap L.starProjection))) := by
  ext1 y
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (𝕜 := ℂ) ?_ fun p hp => ?_
  · refine ⟨(stepMap_spec hk hL hinv _).1, ?_⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.comp_apply,
      eval_stepMap hk hL hinv]
    exact Submodule.starProjection_apply_mem _ _
  · set T := stepMap L.starProjection
    have hp' : T (eval N p) = p := by
      have := (evalSteps_bijective hk hL hinv).1
        (a₁ := ⟨_, (stepMap_spec hk hL hinv (eval N p)).1⟩) (a₂ := ⟨p, hp.1⟩)
        (eval_stepMap hk hL hinv _)
      exact congrArg Subtype.val this
    rw [inner_eq_zero_symm, inner_sub_right, sub_eq_zero, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    have hiso : ⟪p, T (l.proj (adjoint T y))⟫_ℂ = ⟪eval N p, l.proj (adjoint T y)⟫_ℂ :=
      (stepMap_spec hk hL hinv _).2 p hp.1
    rw [hiso, Line.proj, ← Submodule.inner_starProjection_left_eq_right,
      (Submodule.starProjection_eq_self_iff (K := l.carrier)).2 hp.2, adjoint_inner_right, hp']

end

/-- The projection on a longer flag adds the projection on the step. -/
theorem starProjection_flag_cons {l : Line} {x : List Line} (h : x.length < N) :
    (flag N (l :: x)).starProjection = (flag N x).starProjection +
      (stepMap (flag N x).starProjection).comp
        (l.proj.comp (adjoint (stepMap (flag N x).starProjection))) := by
  rw [← starProjection_piece h (flag_le_low h.le) (flag_le_comap_self h.le) l]
  ext1 y
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (𝕜 := ℂ) ?_ fun p hp => ?_
  · rw [add_apply, flag_cons]
    exact Submodule.add_mem_sup (Submodule.starProjection_apply_mem _ _)
      (Submodule.starProjection_apply_mem _ _)
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hp
    rw [inner_eq_zero_symm, add_apply]
    have hab : ∀ u ∈ flag N x, ∀ u' ∈ piece (flag N x) l, ⟪u, u'⟫_ℂ = 0 := fun u hu u' hu' =>
      Submodule.inner_right_of_mem_orthogonal hu (piece_isOrtho _ _ hu')
    have ea : ⟪a, y - (flag N x).starProjection y⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal ha (Submodule.sub_starProjection_mem_orthogonal y)
    have eb : ⟪b, y - (piece (flag N x) l).starProjection y⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal hb (Submodule.sub_starProjection_mem_orthogonal y)
    have h1 := hab a ha _ (Submodule.starProjection_apply_mem (piece (flag N x) l) y)
    have h2 := inner_eq_zero_symm.1 (hab _ (Submodule.starProjection_apply_mem (flag N x) y) b hb)
    rw [inner_sub_right] at ea eb
    rw [inner_sub_right, inner_add_left, inner_add_left, inner_add_right, inner_add_right, h1, h2]
    linear_combination ea + eb

/-- The projection on the flag depends continuously on the word. -/
theorem continuous_starProjection_flag : ∀ {k : ℕ}, k ≤ N →
    Continuous fun x : Fin k → Line => (flag N (List.ofFn x)).starProjection
  | 0, _ => by
    refine continuous_of_const fun x y => ?_
    rw [List.ofFn_zero, List.ofFn_zero]
  | k + 1, hk => by
    have ih : Continuous fun x : Fin (k + 1) → Line =>
        (flag N (List.ofFn fun i : Fin k => x i.succ)).starProjection :=
      (continuous_starProjection_flag (Nat.le_of_succ_le hk)).comp (by fun_prop)
    have e : (fun x : Fin (k + 1) → Line => (flag N (List.ofFn x)).starProjection) = fun x =>
        (flag N (List.ofFn fun i : Fin k => x i.succ)).starProjection +
        (stepMap (flag N (List.ofFn fun i : Fin k => x i.succ)).starProjection).comp
          ((x 0).proj.comp
            (adjoint (stepMap (flag N (List.ofFn fun i : Fin k => x i.succ)).starProjection))) := by
      funext x
      rw [List.ofFn_succ, starProjection_flag_cons (by simpa using hk)]
    rw [e]
    have hT : Continuous fun x : Fin (k + 1) → Line =>
        stepMap (flag N (List.ofFn fun i : Fin k => x i.succ)).starProjection := by
      unfold stepMap
      fun_prop
    exact ih.add (hT.clm_comp ((Line.continuous_proj.comp (continuous_apply 0)).clm_comp
      (adjoint.continuous.comp hT)))

end Khovanov.SpringerFibre
