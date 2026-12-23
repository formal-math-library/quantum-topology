/-
The Levi-Civita connection of a metric in an orthonormal frame.
-/
import Canon.Lemmas.Links3.Manifold.ParallelFields
import Canon.Lemmas.Manifold.LeviCivita

/-!
# The Levi-Civita connection in an orthonormal frame

## Main results

* `Published3.Links.inner_leviCivita_frame`: the coefficients of the connection in an orthonormal
  frame are those given by the structure functions of the frame.
* `Published3.Links.inner_leviCivita_sum_smul`: the derivative of a field in terms of its
  coefficients in the frame.
* `Published3.Links.leviCivita_eq_zero_iff`: parallel fields in terms of the frame.
-/

open scoped Manifold ContDiff
open Bundle Manifold Set

namespace Published3.Links

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace (𝓡 n) x}

/-- The products of a combination of vectors with a vector. -/
theorem inner_sum_smul (x : M) (c : ι → ℝ) (v : TangentSpace (𝓡 n) x) :
    g.inner x (∑ j, c j • e j x) v = ∑ j, c j * g.inner x (e j x) v := by
  have h (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (w : ι → EuclideanSpace ℝ (Fin n)) (v) : L (∑ j, c j • w j) v = ∑ j, c j * L (w j) v := by
    simp [map_sum]
  exact h _ _ v

variable [DecidableEq ι] (he : IsLocalFrameOn (𝓡 n) (EuclideanSpace ℝ (Fin n)) ∞ e univ)
  (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
include he hg

/-- The coefficients of a vector in an orthonormal frame. -/
theorem inner_frame (x : M) (v : TangentSpace (𝓡 n) x) (k : ι) :
    g.inner x v (e k x) = he.coeff k x v :=
  (congrArg (fun w => g.inner x w (e k x)) (he.coeff_sum_eq (fun _ => v) (mem_univ x))).trans
    ((inner_sum_smul x _ _).trans (by simp [hg, -map_sum]))

/-- **The Levi-Civita connection in an orthonormal frame** is given by the structure functions. -/
theorem inner_leviCivita_frame (i j k : ι) (x : M) :
    g.inner x (leviCivita g (e j) x (e i x)) (e k x) = frameLeviCivitaCoeff he i j k x := by
  have hd (i : ι) := (he.contMDiffAt isOpen_univ (mem_univ x) i).mdifferentiableAt (by simp)
  have h1 (i j k : ι) : g.inner x (leviCivita g (e j) x (e i x)) (e k x) +
      g.inner x (leviCivita g (e k) x (e i x)) (e j x) = 0 := by
    have hc : (fun y => g.inner y (e j y) (e k y)) = fun _ => if j = k then 1 else 0 :=
      funext fun y => hg y j k
    have h := mfderiv_inner_eq_leviCivita g (hd j) (hd k) (by
      rw [hc]
      exact mdifferentiableAt_const) (e i x)
    rw [hc, mfderiv_const] at h
    exact (congrArg (_ + ·) (g.symm x _ _)).trans h.symm
  have h2 (i j k : ι) : g.inner x (leviCivita g (e j) x (e i x)) (e k x) -
      g.inner x (leviCivita g (e i) x (e j x)) (e k x) = structureFunction he i j k x := by
    refine Eq.trans ?_ ((congrArg (fun w => g.inner x w (e k x))
      (leviCivita_sub_leviCivita g (e i) (e j) x)).trans (inner_frame he hg x _ k))
    have h (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (u v w : EuclideanSpace ℝ (Fin n)) : L u w - L v w = L (u - v) w := by simp
    exact h _ _ _ _
  rw [frameLeviCivitaCoeff, ← h2, ← h2, ← h2]
  linarith [h1 i j k, h1 j i k, h1 k i j]

/-- The derivative of a field in terms of its coefficients in an orthonormal frame. -/
theorem inner_leviCivita_sum_smul {f : M → ι → ℝ} {x : M}
    (hf : ∀ k, MDifferentiableAt (𝓡 n) 𝓘(ℝ) (fun y => f y k) x) (i k : ι) :
    g.inner x (leviCivita g (fun y => ∑ j, f y j • e j y) x (e i x)) (e k x) =
      frameDeriv e i (fun y => f y k) x + ∑ j, f x j * frameLeviCivitaCoeff he i j k x := by
  have hd (i : ι) := (he.contMDiffAt isOpen_univ (mem_univ x) i).mdifferentiableAt (by simp)
  have hc : (fun y => g.inner y (∑ j, f y j • e j y) (e k y)) = fun y => f y k :=
    funext fun y => (inner_sum_smul y _ _).trans (by simp [hg])
  have h := mfderiv_inner_eq_leviCivita g (Y := fun y => ∑ j, f y j • e j y)
    (.sum_section fun j _ => (hf j).smul_section (hd j)) (hd k) (by
      rw [hc]
      exact hf k) (e i x)
  rw [hc] at h
  refine (eq_sub_of_add_eq h.symm).trans ((sub_eq_add_neg _ _).trans (congrArg (_ + ·) ?_))
  refine (congrArg Neg.neg (inner_sum_smul x (f x) _)).trans
    (Finset.sum_neg_distrib _).symm |>.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [g.symm, inner_leviCivita_frame he hg, frameLeviCivitaCoeff_swap, mul_neg, neg_neg]

/-- A field is parallel at a point when the coefficients of its derivatives vanish. -/
theorem leviCivita_eq_zero_iff (Y : (x : M) → TangentSpace (𝓡 n) x) (x : M) :
    (∀ v, leviCivita g Y x v = 0) ↔ ∀ i k, g.inner x (leviCivita g Y x (e i x)) (e k x) = 0 := by
  refine ⟨fun h i k => by rw [h, map_zero]; rfl, fun h v => ?_⟩
  have h1 (i : ι) : leviCivita g Y x (e i x) = 0 := by
    refine (he.coeff_sum_eq (fun _ => leviCivita g Y x (e i x)) (mem_univ x)).trans
      (Finset.sum_eq_zero fun k _ => ?_)
    rw [← inner_frame he hg, h, zero_smul]
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ v, leviCivita g Y x v = L v :=
    ⟨fderiv ℝ (leviCivita.chartField Y x) (extChartAt (𝓡 n) x x) +
      (Riemannian.christoffelCLM (leviCivita.chartMetric g x) (extChartAt (𝓡 n) x x)).flip (Y x),
      fun v => congrArg (_ + ·) (Riemannian.christoffelCLM_apply _ _ _ _).symm⟩
  have h2 := he.coeff_sum_eq (fun _ => v) (mem_univ x)
  have h3 (c : ι → ℝ) (w : ι → EuclideanSpace ℝ (Fin n)) (hw : ∀ i, L (w i) = 0) :
      L (∑ i, c i • w i) = 0 := by
    simp [map_sum, hw]
  exact (hL v).trans ((congrArg L h2).trans (h3 _ _ fun i => (hL _).symm.trans (h1 i)))

end Published3.Links
