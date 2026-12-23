/-
Collars of tori, squeezed and turned round.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Circle
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.FurtherProofs.TightWeb.TorusCut
import Canon.Lemmas.FieldTheoryResults.RTDefect.LineSqueeze
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Turned collars

If a manifold is cut along tori, their collars may be squeezed to their middles and turned round.

## Main definition and result

* `FurtherProofs.TightWeb.turnCollar`: a squeeze, with the two circles exchanged or not.
* `FurtherProofs.TightWeb.IsTorusCut.turn`: the cut with the new collars.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

open Manifold3 (realLine)
open Surface (torusOrientation)

/-- The line is squeezed into an interval, with a part of it at rest. -/
theorem exists_squeeze : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 < deriv f x) ∧
    (∀ x, |f x| ≤ 1) ∧ ∀ x, |x| ≤ Real.log 2 → f x = x := by
  have h0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 := Real.log_two_lt_d9
  obtain ⟨f, hf, hf', h2, h3⟩ := FieldTheoryResults.RTDefect.exists_squeeze
    (neg_lt_self h0) (show (0 : ℝ) < 1 / 8 by norm_num)
  refine ⟨fun x => 2 * Real.log 2 * f x - Real.log 2, (contDiff_const.mul hf).sub contDiff_const,
    fun x => ?_, fun x => abs_le.2 ⟨?_, ?_⟩, fun x hx => ?_⟩
  · rw [deriv_sub_const, deriv_const_mul _ (hf.differentiable (by simp) x)]
    exact mul_pos (by positivity) (hf' x)
  · nlinarith [(h2 x).1]
  · nlinarith [(h2 x).2]
  · dsimp only
    rw [h3 x (abs_le.1 hx)]
    field_simp
    ring

variable {N Y ι μ : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oN : Manifold.Orientation (𝓡 3) N} {oY : Manifold.Orientation (𝓡 3) Y}
  {V : μ → Circle × ℂ → N} {j : N → Y} {U : ι → (Circle × Circle) × ℝ → Y} {m : μ → ι × Bool}

/-- The collar squeezed, and turned round if `t` holds. -/
def turnCollar (f : ℝ → ℝ) (t : Bool) (p : (Circle × Circle) × ℝ) : (Circle × Circle) × ℝ :=
  if t then (p.1.swap, -f p.2) else (p.1, f p.2)

variable {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ x, 0 < deriv f x) (t : Bool)
include hf'

theorem injective_turnCollar : Injective (turnCollar f t) := by
  have h := (strictMono_of_deriv_pos hf').injective
  cases t
  · exact injective_id.prodMap h
  · exact Prod.swap_injective.prodMap (neg_injective.comp h)

include hf

theorem isLocalDiffeomorph_turnCollar : IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
    (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ (turnCollar f t) := by
  have h {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ x, deriv f x ≠ 0) :
      IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f := fun x => by
    have h1 (v : ℝ) : fderiv ℝ f x v = v * deriv f x := by
      rw [fderiv_eq_smul_deriv, smul_eq_mul]
    have h2 : Bijective (fderiv ℝ f x) := ⟨fun v v' hv => mul_right_cancel₀ (hf' x)
      ((h1 v).symm.trans (hv.trans (h1 v'))), fun v =>
        ⟨v / deriv f x, (h1 _).trans (div_mul_cancel₀ v (hf' x))⟩⟩
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun x => hf.contMDiff x) ?_
    rwa [mfderiv_eq_fderiv]
  cases t
  · exact IsLocalDiffeomorph.prodMap
      (Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞).isLocalDiffeomorph
      (h hf fun x => (hf' x).ne')
  · exact IsLocalDiffeomorph.prodMap
      (Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞).isLocalDiffeomorph
      (h hf.neg fun x => by
        rw [deriv.fun_neg]
        exact neg_ne_zero.2 (hf' x).ne')

theorem preserves_turnCollar : (torusOrientation.prod realLine).Preserves
    (torusOrientation.prod realLine) (turnCollar f t) := by
  have hd : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f := hf.contMDiff.mdifferentiable (by simp)
  cases t
  · exact Manifold.Orientation.Preserves.prodMap (fun x => Manifold.Orientation.preservesAt_id _ x)
      (fun x => Manifold.Orientation.preservesAt_real_of_deriv_pos rfl rfl (hf' x))
      mdifferentiable_id hd
  · have h1 : torusOrientation.Preserves (-torusOrientation) Prod.swap :=
      Manifold.Orientation.reverses_prod_swap_of_odd _ _ (by simp)
    have h2 : realLine.Preserves (-realLine) fun x => -f x := fun x =>
      Manifold.Orientation.preservesAt_neg_real_of_deriv_neg rfl rfl (by
        rw [deriv.fun_neg]
        exact neg_lt_zero.2 (hf' x))
    have h3 := h1.prodMap h2 ((Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞).mdifferentiable
      (by simp)) hd.neg
    rwa [Manifold.Orientation.neg_prod_neg] at h3

/-- The collars of the tori may be squeezed and turned round. -/
theorem IsTorusCut.turn (h : IsTorusCut oN oY V j U m) (h2 : ∀ x, |x| ≤ Real.log 2 → f x = x)
    (t : ι → Bool) : IsTorusCut oN oY V j (fun i => U i ∘ turnCollar f (t i))
      fun k => ((m k).1, (m k).2 ^^ t (m k).1) where
  __ := h
  isOpenEmbedding i := by
    have h1 := isLocalDiffeomorph_turnCollar hf hf' (t i)
    exact (h.isOpenEmbedding i).comp (.of_continuous_injective_isOpenMap h1.contMDiff.continuous
      (injective_turnCollar hf' (t i)) h1.isLocalHomeomorph.isOpenMap)
  isLocalDiffeomorph i p :=
    (isLocalDiffeomorph_turnCollar hf hf' (t i) p).comp _ _ (h.isLocalDiffeomorph i _)
  preserves i p := (h.preserves i _).comp (preserves_turnCollar hf hf' (t i) p)
    ((h.isLocalDiffeomorph i).contMDiff.mdifferentiable (by simp) _)
    ((isLocalDiffeomorph_turnCollar hf hf' (t i)).contMDiff.mdifferentiable (by simp) _)
  disjoint i l hil := (h.disjoint hil).mono (range_comp_subset_range _ _)
    (range_comp_subset_range _ _)
  injective k l hkl := by
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 hkl
    exact h.injective (Prod.ext h3 (by simpa [show (m k).1 = (m l).1 from h3] using h4))
  apply_tube k a b r hr hr' := by
    have h3 : |Real.log r| ≤ Real.log 2 := by
      rw [abs_of_pos (Real.log_pos hr)]
      exact Real.log_le_log (by linarith) hr'.le
    rw [h.apply_tube k a b r hr hr']
    refine congrArg _ ?_
    have h4 := h2 (-_) ((abs_neg _).trans_le h3)
    cases (m k).2 <;> cases t (m k).1 <;> simp [turnCollar, h2 _ h3, h4]
  frontier_subset := h.frontier_subset.trans (iUnion_mono fun i => by
    have h3 : f 0 = 0 := h2 0 (by simpa using Real.log_nonneg one_le_two)
    rintro _ ⟨z, rfl⟩
    cases t i
    · exact ⟨z, by simp [turnCollar, h3]⟩
    · exact ⟨z.swap, by simp [turnCollar, h3]⟩)

end FurtherProofs.TightWeb

end
