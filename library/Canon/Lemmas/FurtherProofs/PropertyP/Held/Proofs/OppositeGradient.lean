/-
Gradients of functions of the slices in the opposite frame.
-/
import Canon.Lemmas.Manifold.ExpFrame
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.FlatFunction
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.ReversedTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.HolonomyGradient

/-!
# Gradients in the opposite frame

The holonomies of a connection do not depend on the frame, so a function of them has a gradient in
the opposite frame, too.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.exists_opposite`: the gradient in the opposite frame.
* `FurtherProofs.PropertyP.SliceTerm.IsPeak.neg`: peaks.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o o' : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {f' : OrientedFrame o'} (hf' : f'.toFun = fun i y => -f.toFun i y)
include hf'

/-- The value of a connection on a velocity. -/
private theorem alongCurve_neg (A : Form N) (c : ℝ → N) (t : ℝ) :
    alongCurve f' (-A) c t = alongCurve f A c t := by
  have h1 : ∀ {g : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
      (hg : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ g univ),
      g = (fun i y => -f.toFun i y) → ∀ i y, hg.coeff i y = -f.isFrame.coeff i y := by
    rintro _ hg rfl i y
    refine (f.isFrame.toBasisAt (mem_univ y)).ext fun k => ?_
    rw [f.isFrame.toBasisAt_coe, LinearMap.neg_apply, f.isFrame.coeff_self (mem_univ y),
      ← hg.coeff_self (mem_univ y), ← map_neg, neg_neg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1 f'.isFrame hf', LinearMap.neg_apply, Pi.neg_apply, Pi.neg_apply, neg_smul_neg]

/-- The holonomies do not depend on the frame. -/
private theorem eval_neg (D : CylinderData N) (A : Form N) : D.eval f' (-A) = D.eval f A := by
  have key : ∀ R S : (ℝ → ℍ[ℝ]) → Prop, R = S →
      open Classical in (if h : ∃! w, ∃ u, R u ∧ u (2 * Real.pi) = w then h.choose else 1 : ℍ[ℝ]) =
        if h : ∃! w, ∃ u, S u ∧ u (2 * Real.pi) = w then h.choose else 1 := fun R S hRS => by
    subst hRS
    rfl
  have h1 : ∀ c : ℝ → N, InstantonFloer.Closed.holonomy f' (-A) c =
      InstantonFloer.Closed.holonomy f A c := fun c => key _ _ (funext fun u => by
    simp only [IsTransport, alongCurve_neg hf'])
  simp only [CylinderData.eval, h1]

variable {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} [MeasurableSpace N] [BorelSpace N]

/-- **The gradient of the same function** in the opposite frame. -/
theorem SliceTerm.exists_opposite (S : SliceTerm f.isFrame q) : ∃ S' : SliceTerm f'.isFrame q,
    (∀ A, S'.toFun (-A) = -S.toFun A) ∧ (∀ A a, S'.deriv (-A) (-a) = -S.deriv A a) ∧
      (∀ {A}, IsConnection (𝓡 3) q A → ((-1 : ℝ) • S).IsRegular A → S'.IsRegular (-A)) ∧
        (S.IsHolonomyGradient → S'.IsHolonomyGradient) := by
  obtain ⟨S', h1, h2, h6⟩ : ∃ S' : SliceTerm f'.isFrame q, (∀ A, S'.toFun (-A) = -S.toFun A) ∧
      (∀ A a, S'.deriv (-A) (-a) = -S.deriv A a) ∧
        ∀ {A}, IsConnection (𝓡 3) q A → ((-1 : ℝ) • S).IsRegular A → S'.IsRegular (-A) := by
    have h1 : ∀ {g : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
        (hg : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ g univ),
        g = (fun i y => -f.toFun i y) → ∃ S' : SliceTerm hg q,
          (∀ A, S'.toFun (-A) = -S.toFun A) ∧ (∀ A a, S'.deriv (-A) (-a) = -S.deriv A a) ∧
            ∀ {A}, IsConnection (𝓡 3) q A → ((-1 : ℝ) • S).IsRegular A → S'.IsRegular (-A) := by
      rintro _ hg rfl
      exact ⟨(-1 : ℝ) • S.reverse hg, fun A => by rw [smul_toFun, reverse_toFun_neg, neg_one_smul],
        fun A a => by rw [smul_deriv, reverse_deriv_neg, neg_one_smul], fun hA h => h.neg hA
          fun A a => by rw [smul_deriv, smul_deriv, reverse_deriv_neg]⟩
    exact h1 f'.isFrame hf'
  refine ⟨S', h1, h2, h6, fun ⟨F, hF, h⟩ => ?_⟩
  obtain ⟨c, hc⟩ := mem_cylinderFunctions.1 hF
  have hneg : ∀ {B : Form N}, InstantonFloer.Closed.IsConnection B →
      InstantonFloer.Closed.IsConnection (-B) := fun hB i =>
    ⟨(hB i).1.neg, fun x => by simp [(hB i).2 x]⟩
  refine ⟨fun A => F (-A), mem_cylinderFunctions.2 ⟨c, fun A hA => ?_⟩, fun A hA => ?_⟩
  · rw [hc _ (hneg hA)]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [← eval_neg hf', neg_neg]
  · obtain ⟨hν, hd⟩ := h _ hA.neg
    have h3 := h1 (-A)
    rw [neg_neg] at h3
    rw [h3]
    refine ⟨hneg hν, fun b hb hbc => ?_⟩
    have h4 := hd (-b) (hneg hb) fun i => (hbc i).neg
    have h5 : l2Inner f' (-S.toFun (-A)) b = l2Inner f (S.toFun (-A)) (-b) := by
      simp only [l2Inner, hf', frameVolume_neg_frame f.isFrame, Pi.neg_apply, inner_neg_left,
        inner_neg_right]
    rw [h5]
    simpa only [smul_neg, ← neg_add] using h4

variable {S : SliceTerm f.isFrame q} {S' : SliceTerm f'.isFrame q}
  (hS : ∀ A, S'.toFun (-A) = -S.toFun A)
include hS

/-- The functions are the same. -/
theorem SliceTerm.function_neg (A : Form N) : S'.function (-A) = S.function A := by
  simp only [function, smul_neg, hS, hf', frameVolume_neg_frame f.isFrame, Pi.neg_apply,
    inner_neg_neg]

/-- **Peaks** in the opposite frame. -/
theorem SliceTerm.IsPeak.neg {B : Form N} {δ : ℝ} (h : S.IsPeak B δ) : S'.IsPeak (-B) δ where
  function_le {A} hA := by
    rw [function_neg hf' hS, ← neg_neg A, function_neg hf' hS]
    exact h.function_le hA.neg
  integral_sq_le {A} hA := by
    rw [function_neg hf' hS, ← neg_neg A, function_neg hf' hS]
    refine le_of_eq_of_le ?_ (h.integral_sq_le hA.neg)
    simp only [hS, hf', frameVolume_neg_frame f.isFrame, Pi.neg_apply, norm_neg]

end FurtherProofs.PropertyP
