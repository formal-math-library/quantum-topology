/-
A gradient of cylinder data that is not zero has a derivative that is not zero.
-/
import Canon.Lemmas.InstantonFloer.Closed.ZeroPerturbation
import Canon.Lemmas.InstantonFloer.PerturbationSeries
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity

/-!
# The derivative of a gradient is not zero

A cylinder function is bounded on all connections.  So where its gradient `ν` at a connection `A`
is not zero it cannot be constant along the line `A + s ν`: otherwise the function would grow
linearly there.  With the element of one coefficient this gives a connection at which the
perturbation term of the Hessian does not vanish.

* `GaugeAnalysis.exists_gradientDeriv_ne_zero`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory
open InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace GaugeAnalysis

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}

/-- **Where one gradient of the sequence is not zero, some perturbation has a Hessian term that is
not zero**, in the direction of that gradient. -/
theorem exists_gradientDeriv_ne_zero {i : ℕ} {A : Form M} (hA : IsConnection A)
    (hne : P.grad i A ≠ 0) :
    ∃ (π : P.Element) (B b : Form M), IsConnection B ∧ IsConnection b ∧
      P.gradientDeriv π B b ≠ 0 := by
  set π : P.Element := ⟨Pi.single i 1, summable_of_ne_finset_zero (s := {i}) fun j hj => by
    simp [Pi.single_eq_of_ne (Finset.notMem_singleton.1 hj)]⟩ with hπ
  set ν : Form M := P.grad i A with hν
  have hνc : IsConnection ν := (P.isGradient i A hA).1
  have hline : ∀ s : ℝ, IsConnection (A + s • ν) := fun s => hA.add (hνc.smul s)
  have hgrad : ∀ B : Form M, P.gradient π B = P.grad i B := fun B => by
    funext a x
    rw [PerturbationFamily.gradient, tsum_eq_single i fun j hj => by
      simp [hπ, Pi.single_eq_of_ne hj]]
    simp [hπ]
  by_contra! hall
  -- the gradient is constant along the line
  have hd : ∀ s a x, HasDerivAt (fun r : ℝ => P.grad i (A + r • ν) a x) 0 s := fun s a x => by
    have h := hasDerivAt_gradient_zero P π (hline s) hνc a x
    rw [hall π _ _ (hline s) hνc] at h
    simp only [hgrad, Pi.zero_apply, add_assoc, ← add_smul] at h
    rw [← sub_self s] at h
    simpa using h.comp_sub_const s s
  have hconst : ∀ s, P.grad i (A + s • ν) = ν := fun s => funext fun a => funext fun x => by
    have h := is_const_of_deriv_eq_zero (fun r => (hd r a x).differentiableAt)
      (fun r => (hd r a x).deriv) s 0
    simpa [hν] using h
  -- so the function is affine along it
  set C := l2Inner e ν ν
  have hf : ∀ s, HasDerivAt (fun r : ℝ => (P.data i).eval e (A + r • ν)) C s := fun s => by
    have h := (P.isGradient i _ (hline s)).2 ν hνc fun _ => .of_compactSpace _
    simp only [hconst, add_assoc, ← add_smul] at h
    rw [← sub_self s] at h
    simpa using h.comp_sub_const s s
  have hC : C = 0 := by
    obtain ⟨K, -, hK⟩ := P.exists_abs_data_eval_le
    by_contra hC
    set f := fun r : ℝ => (P.data i).eval e (A + r • ν) with hfd
    have hk : ∀ s, HasDerivAt (fun r => f r - C * r) 0 s := fun s =>
      (((hf s).sub ((hasDerivAt_id s).const_mul C))).congr_deriv (by simp)
    set R := (2 * |K * P.weight i| + 1) / C
    have hlin : f R - C * R = f 0 - C * 0 :=
      is_const_of_deriv_eq_zero (fun r => (hk r).differentiableAt) (fun r => (hk r).deriv) R 0
    have h1 := abs_le.1 (hK i _ (hline R))
    have h2 := abs_le.1 (hK i _ (hline 0))
    have hR : C * R = 2 * |K * P.weight i| + 1 := by
      simp only [R]
      field_simp
    simp only [hfd] at hlin
    linarith [le_abs_self (K * P.weight i)]
  -- hence the gradient vanishes
  have hc : ∀ a, Continuous (ν a) := fun a => (hνc a).1.continuous
  have hz := eq_zero_of_integral_eq_zero (e := e)
    (continuous_finsetSum _ fun a _ => (hc a).inner (hc a))
    (fun x => Finset.sum_nonneg fun a _ => real_inner_self_nonneg)
    (integrable_inner_forms e hc hc) hC
  exact hne (funext fun a => funext fun x => inner_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => real_inner_self_nonneg).1 (congrFun hz x) a
      (Finset.mem_univ a)))

end GaugeAnalysis

end
