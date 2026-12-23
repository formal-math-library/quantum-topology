/-
The weights of the gradient of a cylinder function as functions of the transports.
-/
import Mathlib.Analysis.InnerProductSpace.Dual
import Canon.Lemmas.InstantonFloer.Closed.HolonomyLoop

/-!
# The weights of the gradient of a cylinder function

The derivative of `h` of the holonomies `U k` in the direction `b` is `∑ k` of the integral over
the loop `k` of `⟨w k, b⟩`, with `w k = -Im (u U k⁻¹ G k u⁻¹)`, `u` the transport to the time and
`G k` the gradient of `h` in the variable `k`.  Invariance of `h` makes the sum over `k` of the
`w k` at the times `0` and `2π` agree, so that the gradient has no jump at the base disc.

## Main definitions

* `InstantonFloer.Closed.loopArg`: the transports on which the weights depend.
* `InstantonFloer.Closed.weightFun`: the weight as a function of these.

## Main results

* `InstantonFloer.Closed.contDiff_loopArg_family`: the transports are smooth in parameters.
* `InstantonFloer.Closed.imPart_sum_partialGradient`: what invariance gives.
-/

open Set
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace

noncomputable section

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {l : ℕ}

/-- The transports from the time `-L` on which the weight of the loop `j` depends: to the time of
the point and to the time `0` along the loop `j`, and to the times `2π` and `0` along every loop. -/
def loopArg (L : ℝ) (q : Fin l → ℝ × EuclideanSpace ℝ (Fin 2) → M) (j : Fin l) (A : Form M)
    (x : ℝ × EuclideanSpace ℝ (Fin 2)) : (ℍ[ℝ] × ℍ[ℝ]) × (Fin l → ℍ[ℝ] × ℍ[ℝ]) :=
  ((LinearTransport.fromBase L (loopPullback e (q j) A) x,
      LinearTransport.fromBase L (loopPullback e (q j) A) (0, x.2)),
    fun k => (LinearTransport.fromBase L (loopPullback e (q k) A) (2 * Real.pi, x.2),
      LinearTransport.fromBase L (loopPullback e (q k) A) (0, x.2)))

/-- Transports along an affine family of connections are smooth in the parameters and the point. -/
theorem contDiff_fromBase_family {q : ℝ × EuclideanSpace ℝ (Fin 2) → M}
    (hq : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ q) (L : ℝ) {n : ℕ} {A : Form M}
    {b : Fin n → Form M} (hA : IsConnection A) (hb : ∀ k, IsConnection (b k)) :
    ContDiff ℝ ∞ fun p : (Fin n → ℝ) × (ℝ × EuclideanSpace ℝ (Fin 2)) =>
      LinearTransport.fromBase L (loopPullback e q (A + ∑ k, p.1 k • b k)) p.2 := by
  set a : ℝ × ((Fin n → ℝ) × EuclideanSpace ℝ (Fin 2)) → ℍ[ℝ] := fun z =>
    loopPullback e q A (z.1, z.2.2) + ∑ k, z.2.1 k • loopPullback e q (b k) (z.1, z.2.2)
  have hlin : ∀ (s : Fin n → ℝ) (t : ℝ × EuclideanSpace ℝ (Fin 2)),
      loopPullback e q (A + ∑ k, s k • b k) t =
        loopPullback e q A t + ∑ k, s k • loopPullback e q (b k) t := fun s t => by
    simp only [loopPullback, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_add,
      Finset.sum_add_distrib, Finset.smul_sum, smul_comm (s _)]
    rw [Finset.sum_comm]
  have ha : ContDiff ℝ ∞ a :=
    ((contDiff_loopPullback e hq hA).comp (by fun_prop)).add (ContDiff.sum fun k _ =>
      ((contDiff_apply ℝ ℝ k).comp (by fun_prop)).smul
        ((contDiff_loopPullback e hq (hb k)).comp (by fun_prop)))
  have he : (fun p : (Fin n → ℝ) × (ℝ × EuclideanSpace ℝ (Fin 2)) =>
      LinearTransport.fromBase L (loopPullback e q (A + ∑ k, p.1 k • b k)) p.2) =
      fun p => LinearTransport.fromBase L a (p.2.1, (p.1, p.2.2)) := by
    funext p
    have hc : LinearTransport.coefficient L (loopPullback e q (A + ∑ k, p.1 k • b k)) =
        fun z => LinearTransport.coefficient L a ((z.1.1, (p.1, z.1.2)), z.2) := by
      funext z
      simp only [LinearTransport.coefficient, LinearTransport.timeMap, hlin, a]
    simp only [LinearTransport.fromBase, hc, LinearTransport.solution]
    exact tsum_congr fun i => LinearTransport.term_comp (LinearTransport.coefficient L a)
      (fun x : ℝ × EuclideanSpace ℝ (Fin 2) => (x.1, (p.1, x.2))) i p.2 1
  rw [he]
  exact (LinearTransport.contDiff_fromBase L ha).comp (by fun_prop)

/-- The transports of the weight along an affine family of connections are smooth. -/
theorem contDiff_loopArg_family {q : Fin l → ℝ × EuclideanSpace ℝ (Fin 2) → M}
    (hq : ∀ k, ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ (q k)) (L : ℝ) (j : Fin l)
    {n : ℕ} {A : Form M} {b : Fin n → Form M} (hA : IsConnection A)
    (hb : ∀ k, IsConnection (b k)) :
    ContDiff ℝ ∞ fun p : (Fin n → ℝ) × (ℝ × EuclideanSpace ℝ (Fin 2)) =>
      loopArg e L q j (A + ∑ k, p.1 k • b k) p.2 := by
  have h0 : ∀ (k : Fin l) (c : ℝ), ContDiff ℝ ∞ fun p : (Fin n → ℝ) × (ℝ × EuclideanSpace ℝ (Fin 2)) =>
      LinearTransport.fromBase L (loopPullback e (q k) (A + ∑ i, p.1 i • b i)) (c, p.2.2) :=
    fun k c => (contDiff_fromBase_family e (hq k) L hA hb).comp
      (f := fun p : (Fin n → ℝ) × (ℝ × EuclideanSpace ℝ (Fin 2)) => (p.1, (c, p.2.2))) (by fun_prop)
  exact ((contDiff_fromBase_family e (hq j) L hA hb).prodMk (h0 j 0)).prodMk
    (contDiff_pi.2 fun k => (h0 k _).prodMk (h0 k 0))

/-- The gradient of `h` in the variable `j`. -/
def partialGradient (h : (Fin l → ℍ[ℝ]) → ℝ) (j : Fin l) (u : Fin l → ℍ[ℝ]) : ℍ[ℝ] :=
  (InnerProductSpace.toDual ℝ ℍ[ℝ]).symm
    ((fderiv ℝ h u).comp (ContinuousLinearMap.single ℝ (fun _ => ℍ[ℝ]) j))

/-- The gradient in a variable is smooth. -/
theorem contDiff_partialGradient {h : (Fin l → ℍ[ℝ]) → ℝ} (hh : ContDiff ℝ ∞ h) (j : Fin l) :
    ContDiff ℝ ∞ (partialGradient h j) :=
  (InnerProductSpace.toDual ℝ ℍ[ℝ]).symm.contDiff.comp
    ((hh.fderiv_right (by simp)).clm_comp contDiff_const)

/-- The gradients in the variables give the derivative. -/
theorem fderiv_eq_sum_inner_partialGradient (h : (Fin l → ℍ[ℝ]) → ℝ) (u v : Fin l → ℍ[ℝ]) :
    fderiv ℝ h u v = ∑ j, ⟪partialGradient h j u, v j⟫ := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [partialGradient, InnerProductSpace.toDual_symm_apply]
  rfl

/-- The imaginary part of a quaternion. -/
def imPart (p : ℍ[ℝ]) : ℍ[ℝ] := (1 / 2 : ℝ) • (p - star p)

/-- The imaginary part has real part zero. -/
theorem re_imPart (p : ℍ[ℝ]) : (imPart p).re = 0 := by simp [imPart]

/-- An imaginary quaternion is its imaginary part. -/
theorem inner_imPart {v : ℍ[ℝ]} (hv : v.re = 0) (p : ℍ[ℝ]) : ⟪imPart p, v⟫ = ⟪p, v⟫ := by
  simp [imPart, Quaternion.inner_def, hv]
  ring

/-- Conjugation by a unit quaternion commutes with the imaginary part. -/
theorem imPart_conj (u p : ℍ[ℝ]) : imPart (u * p * star u) = u * imPart p * star u := by
  simp [imPart, mul_sub, sub_mul, mul_assoc, smul_sub]

/-- The imaginary part is smooth. -/
theorem contDiff_imPart : ContDiff ℝ ∞ imPart :=
  (contDiff_id.sub LinearTransport.contDiff_quaternion_star).const_smul (1 / 2 : ℝ)

/-- **What invariance gives.**  For a function invariant under simultaneous conjugation the sums of
the imaginary parts of `G j ū j` and of `ū j G j` agree at every family of quaternions. -/
theorem imPart_sum_partialGradient {h : (Fin l → ℍ[ℝ]) → ℝ} (hh : ContDiff ℝ ∞ h)
    (hinv : ∀ (g : ℍ[ℝ]) (w : Fin l → ℍ[ℝ]), ‖g‖ = 1 → h (fun j => g * w j * star g) = h w)
    (u : Fin l → ℍ[ℝ]) :
    imPart (∑ j, star (u j) * partialGradient h j u) =
      imPart (∑ j, partialGradient h j u * star (u j)) := by
  set d : ℍ[ℝ] := ∑ j, (partialGradient h j u * star (u j) - star (u j) * partialGradient h j u)
  have key : ∀ v : ℍ[ℝ], v.re = 0 → ⟪d, v⟫ = 0 := by
    intro v hv
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    set w : ℍ[ℝ] := ‖v‖⁻¹ • v
    have hw : w.re = 0 := by simp [w, hv]
    have hw1 : ‖w‖ = 1 := norm_smul_inv_norm hv0
    have hw2 : w * w = -1 := by
      have h1 : star w * w = 1 := (LinearTransport.star_mul_self_of_norm_eq_one hw1).1
      rw [Quaternion.star_eq_neg.2 hw, neg_mul, neg_eq_iff_eq_neg] at h1
      exact h1
    set g : ℝ → ℍ[ℝ] := fun t => Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • w
    have hg : ∀ t, ‖g t‖ = 1 := fun t => by
      have hn : w.imI ^ 2 + w.imJ ^ 2 + w.imK ^ 2 = 1 := by
        have h := Quaternion.normSq_eq_norm_mul_self w
        rw [Quaternion.normSq_def', hw, hw1] at h
        linarith
      have h2 : ‖g t‖ * ‖g t‖ = 1 := by
        rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
        simp [g, hw]
        linear_combination Real.sin t ^ 2 * hn + Real.cos_sq_add_sin_sq t
      nlinarith [norm_nonneg (g t)]
    have hgd : HasDerivAt g w 0 :=
      (((Real.hasDerivAt_cos 0).smul_const (1 : ℍ[ℝ])).add
        ((Real.hasDerivAt_sin 0).smul_const w)).congr_deriv (by simp)
    have hgs : HasDerivAt (fun t => star (g t)) (-w) 0 := by
      have he : (fun t => star (g t)) = fun t => Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • -w :=
        funext fun t => by simp [g, Quaternion.star_eq_neg.2 hw]
      rw [he]
      exact (((Real.hasDerivAt_cos 0).smul_const (1 : ℍ[ℝ])).add
        ((Real.hasDerivAt_sin 0).smul_const (-w))).congr_deriv (by simp)
    have hd : HasDerivAt (fun t => h fun j => g t * u j * star (g t))
        (fderiv ℝ h u fun j => w * u j - u j * w) 0 := by
      have hu : HasDerivAt (fun t j => g t * u j * star (g t)) (fun j => w * u j - u j * w) 0 :=
        hasDerivAt_pi.2 fun j => ((hgd.mul_const (u j)).mul hgs).congr_deriv (by
          simp [g, sub_eq_add_neg])
      refine (hh.differentiable (by simp) u).hasFDerivAt.comp_hasDerivAt_of_eq 0 hu ?_
      funext j
      simp [g]
    have h0 : fderiv ℝ h u (fun j => w * u j - u j * w) = 0 :=
      hd.unique ((hasDerivAt_const (0 : ℝ) (h u)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => hinv (g t) u (hg t)))
    rw [fderiv_eq_sum_inner_partialGradient] at h0
    have h1 : ⟪d, w⟫ = 0 := by
      rw [← h0]
      simp only [d, sum_inner]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Quaternion.inner_def]
      ring
    have hv' : v = ‖v‖ • w := by
      simp [w, smul_smul, norm_ne_zero_iff.2 hv0]
    rw [hv', real_inner_smul_right, h1, mul_zero]
  have h0 : imPart d = 0 := by
    have h1 := key (imPart d) (re_imPart d)
    rw [← inner_imPart (re_imPart d)] at h1
    exact inner_self_eq_zero.1 h1
  have h2 : imPart d = imPart (∑ j, partialGradient h j u * star (u j)) -
      imPart (∑ j, star (u j) * partialGradient h j u) := by
    simp only [d, imPart, Finset.sum_sub_distrib, star_sub, ← smul_sub]
    congr 1
    abel
  rw [h0] at h2
  exact (sub_eq_zero.1 h2.symm).symm

/-- The weight of the loop `j` as a function of the transports. -/
def weightFun (h : (Fin l → ℍ[ℝ]) → ℝ) (j : Fin l)
    (v : (ℍ[ℝ] × ℍ[ℝ]) × (Fin l → ℍ[ℝ] × ℍ[ℝ])) : ℍ[ℝ] :=
  -imPart (v.1.1 * star v.1.2 * (star ((v.2 j).1 * star (v.2 j).2) *
    partialGradient h j fun k => (v.2 k).1 * star (v.2 k).2) * star (v.1.1 * star v.1.2))

/-- The weight is smooth in the transports. -/
theorem contDiff_weightFun {h : (Fin l → ℍ[ℝ]) → ℝ} (hh : ContDiff ℝ ∞ h) (j : Fin l) :
    ContDiff ℝ ∞ (weightFun h j) := by
  have hs := LinearTransport.contDiff_quaternion_star
  have hu : ContDiff ℝ ∞ fun v : (ℍ[ℝ] × ℍ[ℝ]) × (Fin l → ℍ[ℝ] × ℍ[ℝ]) => v.1.1 * star v.1.2 :=
    contDiff_fst.fst.mul (hs.comp contDiff_fst.snd)
  have hU : ∀ k, ContDiff ℝ ∞
      fun v : (ℍ[ℝ] × ℍ[ℝ]) × (Fin l → ℍ[ℝ] × ℍ[ℝ]) => (v.2 k).1 * star (v.2 k).2 := fun k => by
    have hk : ContDiff ℝ ∞ fun v : (ℍ[ℝ] × ℍ[ℝ]) × (Fin l → ℍ[ℝ] × ℍ[ℝ]) => v.2 k :=
      (contDiff_apply ℝ (ℍ[ℝ] × ℍ[ℝ]) k).comp contDiff_snd
    exact hk.fst.mul (hs.comp hk.snd)
  exact (contDiff_imPart.comp ((hu.mul ((hs.comp (hU j)).mul
    ((contDiff_partialGradient hh j).comp (contDiff_pi.2 hU)))).mul (hs.comp hu))).neg

end InstantonFloer.Closed
