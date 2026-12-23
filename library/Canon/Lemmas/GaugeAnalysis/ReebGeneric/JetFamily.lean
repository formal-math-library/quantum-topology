/-
Families of smooth maps whose derivatives depend continuously on the parameter.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# Families with continuous jets

A family `f : P → E → F` has continuous jets up to order `n` when the derivatives of `f p` up to
that order exist and are continuous in the parameter and the point together.  No structure beyond
a topology is asked of the parameters, which will range over a space of smooth functions.

## Main results

* `GaugeAnalysis.ReebGeneric.HasJets.smoothComp`: composition with a smooth outer map.
* `GaugeAnalysis.ReebGeneric.HasJets.innerCLM`: composition with a linear inner map.
* `GaugeAnalysis.ReebGeneric.HasJets.prodMk`: pairs.
-/

open Function
open scoped ContDiff

namespace GaugeAnalysis.ReebGeneric

/-- The maps `f p` have derivatives up to order `n` which are continuous in the parameter and the
point together. -/
def HasJets {P E : Type} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ℕ → ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F], (P → E → F) → Prop
  | 0, _, _, _, f => Continuous (uncurry f)
  | n + 1, _, _, _, f => Continuous (uncurry f) ∧ (∀ p, Differentiable ℝ (f p)) ∧
      HasJets n fun p => fderiv ℝ (f p)

variable {P Q E E' F G : Type} [TopologicalSpace P] [TopologicalSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace HasJets

theorem continuous {n : ℕ} {f : P → E → F} (h : HasJets n f) : Continuous (uncurry f) := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem differentiable {n : ℕ} {f : P → E → F} (h : HasJets (n + 1) f) (p : P) :
    Differentiable ℝ (f p) := h.2.1 p

theorem fderiv {n : ℕ} {f : P → E → F} (h : HasJets (n + 1) f) :
    HasJets n fun p => _root_.fderiv ℝ (f p) := h.2.2

theorem of_succ : ∀ {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : P → E → F},
    HasJets (n + 1) f → HasJets n f
  | 0, _, _, _, _, h => h.1
  | _ + 1, _, _, _, _, h => ⟨h.1, h.2.1, of_succ h.2.2⟩

theorem of_le {m n : ℕ} (hmn : m ≤ n) {f : P → E → F} (h : HasJets n f) : HasJets m f := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih h.of_succ

/-- A family that does not depend on the parameter and is smooth has all jets continuous. -/
theorem of_const : ∀ {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F},
    ContDiff ℝ ∞ g → HasJets (P := P) n fun _ => g
  | 0, _, _, _, _, hg => hg.continuous.comp continuous_snd
  | _ + 1, _, _, _, _, hg => ⟨hg.continuous.comp continuous_snd,
      fun _ => hg.differentiable (by simp), of_const (hg.fderiv_right (by simp))⟩

/-- Reparametrisation of a family along a continuous map. -/
theorem reparam : ∀ {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : P → E → F},
    HasJets n f → ∀ {u : Q → P}, Continuous u → HasJets n fun q => f (u q)
  | 0, _, _, _, _, h, _, hu => Continuous.comp h (hu.prodMap continuous_id)
  | _ + 1, _, _, _, _, h, _, hu =>
      ⟨Continuous.comp h.1 (hu.prodMap continuous_id), fun _ => h.2.1 _, reparam h.2.2 hu⟩

/-- Composition with a continuous linear outer map. -/
theorem outerCLM : ∀ {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : P → E → F},
    HasJets n f → ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G),
    HasJets n fun p x => L (f p x)
  | 0, _, _, _, _, h, _, _, _, L => L.continuous.comp h
  | _ + 1, F, _, _, f, h, G, _, _, L => by
      refine ⟨L.continuous.comp h.1, fun p => L.differentiable.comp (h.2.1 p), ?_⟩
      have e : (fun p => _root_.fderiv ℝ fun x => L (f p x)) =
          fun p x => ContinuousLinearMap.compL ℝ E F G L (_root_.fderiv ℝ (f p) x) := by
        funext p x
        rw [ContinuousLinearMap.compL_apply]
        exact (L.hasFDerivAt.comp x (h.2.1 p x).hasFDerivAt).fderiv
      rw [e]
      exact outerCLM h.2.2 _

/-- Pairs of families. -/
theorem prodMk : ∀ {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : P → E → F},
    HasJets n f → ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : P → E → G},
    HasJets n g → HasJets n fun p x => (f p x, g p x)
  | 0, _, _, _, _, hf, _, _, _, _, hg => Continuous.prodMk hf hg
  | n + 1, F, _, _, f, hf, G, _, _, g, hg => by
      refine ⟨Continuous.prodMk hf.1 hg.1, fun p => (hf.2.1 p).prodMk (hg.2.1 p), ?_⟩
      have e : (fun p => _root_.fderiv ℝ fun x => (f p x, g p x)) = fun p x =>
          (ContinuousLinearMap.compL ℝ E F (F × G) (ContinuousLinearMap.inl ℝ F G)).coprod
            (ContinuousLinearMap.compL ℝ E G (F × G) (ContinuousLinearMap.inr ℝ F G))
            (_root_.fderiv ℝ (f p) x, _root_.fderiv ℝ (g p) x) := by
        funext p x
        rw [DifferentiableAt.fderiv_prodMk (hf.2.1 p x) (hg.2.1 p x)]
        ext v <;> simp
      rw [e]
      exact outerCLM (prodMk hf.2.2 hg.2.2) _

/-- Composition with a smooth outer map. -/
theorem smoothComp : ∀ {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P → E → F}, HasJets n f → ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G}, ContDiff ℝ ∞ g → HasJets n fun p x => g (f p x)
  | 0, _, _, _, _, hf, _, _, _, _, hg => hg.continuous.comp hf
  | n + 1, F, _, _, f, hf, G, _, _, g, hg => by
      refine ⟨hg.continuous.comp hf.1, fun p => (hg.differentiable (by simp)).comp (hf.2.1 p), ?_⟩
      have e : (fun p => _root_.fderiv ℝ fun x => g (f p x)) = fun p x =>
          (fun w : (F →L[ℝ] G) × (E →L[ℝ] F) => w.1.comp w.2)
            (_root_.fderiv ℝ g (f p x), _root_.fderiv ℝ (f p) x) := by
        funext p x
        exact ((hg.differentiable (by simp) (f p x)).hasFDerivAt.comp x
          (hf.2.1 p x).hasFDerivAt).fderiv
      rw [e]
      exact smoothComp (prodMk (smoothComp (hf.of_succ) (hg.fderiv_right (by simp))) hf.2.2)
        isBoundedBilinearMap_comp.contDiff

/-- Composition with a linear inner map. -/
theorem innerCLM : ∀ {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : P → E → F},
    HasJets n f → ∀ (L : E' →L[ℝ] E), HasJets n fun p x => f p (L x)
  | 0, _, _, _, _, h, L => Continuous.comp h (continuous_id.prodMap L.continuous)
  | n + 1, F, _, _, f, h, L => by
      refine ⟨Continuous.comp h.1 (continuous_id.prodMap L.continuous),
        fun p => (h.2.1 p).comp L.differentiable, ?_⟩
      have e : (fun p => _root_.fderiv ℝ fun x => f p (L x)) = fun p x =>
          (ContinuousLinearMap.compL ℝ E' E F).flip L (_root_.fderiv ℝ (f p) (L x)) := by
        funext p x
        simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
        exact ((h.2.1 p (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
      rw [e]
      exact outerCLM (innerCLM h.2.2 L) _

/-- Composition with a translation. -/
theorem shift : ∀ {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : P → E → F},
    HasJets n f → ∀ c : E, HasJets n fun p x => f p (x + c)
  | 0, _, _, _, _, h, c => Continuous.comp h (continuous_id.prodMap (continuous_add_const c))
  | n + 1, F, _, _, f, h, c => by
      refine ⟨Continuous.comp h.1 (continuous_id.prodMap (continuous_add_const c)),
        fun p => (h.2.1 p).comp (differentiable_id.add_const c), ?_⟩
      have e : (fun p => _root_.fderiv ℝ fun x => f p (x + c)) = fun p x =>
          _root_.fderiv ℝ (f p) (x + c) := by
        funext p x
        exact fderiv_comp_add_right c
      rw [e]
      exact shift h.2.2 c

open Topology in
/-- Continuity of jets is local in the point. -/
theorem of_locally_point : ∀ {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P → E → F}, (∀ x₀, ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧ ∃ g : P → E → F, HasJets n g ∧
      ∀ p, Set.EqOn (f p) (g p) U) → HasJets n f := by
  intro n
  induction n with
  | zero =>
    intro F _ _ f h
    refine continuous_iff_continuousAt.2 fun ⟨p, x₀⟩ => ?_
    obtain ⟨U, hU, hx, g, hg, he⟩ := h x₀
    refine hg.continuous.continuousAt.congr ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds (hU.mem_nhds hx)] with q hq
    exact (he q.1 hq).symm
  | succ n ih =>
    intro F _ _ f h
    refine ⟨?_, fun p x₀ => ?_, ih fun x₀ => ?_⟩
    · refine continuous_iff_continuousAt.2 fun ⟨p, x₀⟩ => ?_
      obtain ⟨U, hU, hx, g, hg, he⟩ := h x₀
      refine hg.continuous.continuousAt.congr ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (hU.mem_nhds hx)] with q hq
      exact (he q.1 hq).symm
    · obtain ⟨U, hU, hx, g, hg, he⟩ := h x₀
      exact (hg.differentiable p x₀).congr_of_eventuallyEq
        ((he p).eventuallyEq_of_mem (hU.mem_nhds hx))
    · obtain ⟨U, hU, hx, g, hg, he⟩ := h x₀
      exact ⟨U, hU, hx, _, hg.fderiv, fun p x hxU =>
        ((he p).eventuallyEq_of_mem (hU.mem_nhds hxU)).fderiv_eq⟩

end HasJets

end GaugeAnalysis.ReebGeneric
