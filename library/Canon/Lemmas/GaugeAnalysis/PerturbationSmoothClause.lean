/-
The smoothness clause of a family of perturbations follows from the gradient clause.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity
import Canon.Lemmas.InstantonFloer.Closed.HolonomyGradient
import Canon.Lemmas.InstantonFloer.Closed.ZeroPerturbation

/-!
# Cylinder functions and their gradients are smooth on finite families

On a closed manifold the gradient of a cylinder function is a fixed sum of weights along loops,
and there is one gradient at most at a connection.  So whatever assigns the gradient to each
connection is smooth, jointly in the parameters and the point, on every finite-dimensional affine
family of connections: the clause of smoothness of a family of perturbations follows from the
clause of the gradients.

## Main results

* `GaugeAnalysis.isGradient_eq`: a function has one gradient at most at a connection.
* `GaugeAnalysis.smooth_of_isGradient`: the smoothness of one member from its gradient.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open MeasureTheory
open InstantonFloer.Closed
open FarTopology.InstantonClosed (integrable_inner_forms)

noncomputable section

namespace GaugeAnalysis

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [T2Space M] in
/-- **There is one gradient at most** at a connection of a function of connections. -/
theorem isGradient_eq {f : Form M → ℝ} {A ν ν' : Form M} (h : IsGradient e f A ν)
    (h' : IsGradient e f A ν') : ν = ν' := by
  have hd : IsConnection (ν - ν') := fun a =>
    ⟨(h.1 a).1.sub (h'.1 a).1, fun x => by simp [(h.1 a).2 x, (h'.1 a).2 x]⟩
  have hc : ∀ a, Continuous ((ν - ν') a) := fun a => (hd a).1.continuous
  have he := (h.2 _ hd fun _ => .of_compactSpace _).unique (h'.2 _ hd fun _ => .of_compactSpace _)
  have hzero : ∫ x, ∑ a, ⟪(ν - ν') a x, (ν - ν') a x⟫ ∂Manifold.frameVolume e.toFun = 0 := by
    refine Eq.trans ?_ (sub_eq_zero.2 he)
    rw [l2Inner, l2Inner, ← integral_sub (integrable_inner_forms e (fun a => (h.1 a).1.continuous)
      hc) (integrable_inner_forms e (fun a => (h'.1 a).1.continuous) hc)]
    simp only [Pi.sub_apply, inner_sub_left, Finset.sum_sub_distrib]
  have hz := eq_zero_of_integral_eq_zero (e := e)
    (continuous_finsetSum _ fun a _ => (hc a).inner (hc a))
    (fun x => Finset.sum_nonneg fun a _ => real_inner_self_nonneg)
    (integrable_inner_forms e hc hc) hzero
  funext a x
  exact sub_eq_zero.1 (inner_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
    fun a _ => real_inner_self_nonneg).1 (congrFun hz x) a (Finset.mem_univ a)))

/-- **Smoothness follows from the gradient**: if `G A` is the gradient of the cylinder function of
`D` at every connection `A`, then on each finite-dimensional affine family of connections the
function is smooth and so is `G`, jointly in the parameters and the point. -/
theorem smooth_of_isGradient (D : CylinderData M) (G : Form M → Form M)
    (hG : ∀ A, IsConnection A → IsGradient e (D.eval e) A (G A)) (n : ℕ) (A : Form M)
    (b : Fin n → Form M) (hA : IsConnection A) (hb : ∀ k, IsConnection (b k)) :
    ContDiff ℝ ∞ (fun s : Fin n → ℝ => D.eval e (A + ∑ k, s k • b k)) ∧
      ∀ a, ContMDiff (𝓘(ℝ, Fin n → ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun p : (Fin n → ℝ) × M => G (A + ∑ k, p.1 k • b k) a p.2 := by
  obtain ⟨N, idx, χ, σ, r, -, -, hχ, hσ, -, -, hgrad⟩ := D.exists_isGradient_gradientForm e
  refine ⟨D.contDiff_eval_family e (2 * Real.pi + 2) hA hb, fun a => ?_⟩
  refine (contMDiff_gradientForm_family e (2 * Real.pi + 2)
    (q := fun k t => D.q k t.1 t.2) D.contMDiff_q D.contDiff_h (idx := idx) hχ hσ hA hb a).congr
      fun p => ?_
  have hAp : IsConnection (A + ∑ k, p.1 k • b k) :=
    Finset.sum_induction _ (fun B => IsConnection (A + B)) (fun B B' h h' => by
      have h1 := (h.add h').add (hA.smul (-1))
      rwa [show A + (B + B') = A + B + (A + B') + (-1 : ℝ) • A by module])
      (by simpa using hA) fun k _ => hA.add ((hb k).smul _)
  exact congrFun (congrFun (isGradient_eq (hG _ hAp) (hgrad _ hAp)) a) p.2

end GaugeAnalysis
