/-
Frames of the adjoint bundle and the law of change of the curvature.
-/
import Canon.Lemmas.Gauge.CylinderDecay.Calculus
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Frames

A frame `k` gives a section `w` the value `k w` and carries the connection with components `a'` to
the one with components `a` when `d_a ∘ k = k ∘ d_a'`.  The curvature of the one is then the image
of that of the other.

## Main results

* `Gauge.CylinderDecay.br_rotVec`: a skew map of the fibre is the bracket with a vector.
* `Gauge.CylinderDecay.covd_frame`: covariant derivatives in a frame.
* `Gauge.CylinderDecay.curv_frame`: the curvature in a frame.
-/

open scoped RealInnerProductSpace ContDiff Topology
open Filter Set ContinuousLinearMap

noncomputable section

namespace Gauge.CylinderDecay

namespace IsRot

variable {L : Fib →L[ℝ] Fib}

/-- A rotation is surjective. -/
theorem surjective (h : IsRot L) : Function.Surjective L :=
  LinearMap.surjective_of_injective (f := L.toLinearMap) h.injective

/-- The adjoint of a rotation is a left inverse. -/
theorem star_mul_self (h : IsRot L) : star L * L = 1 := by
  ext v : 1
  refine ext_inner_right ℝ fun w => ?_
  simp [star_eq_adjoint, adjoint_inner_left, h.inner_map]

/-- The adjoint of a rotation is a right inverse. -/
theorem self_mul_star (h : IsRot L) : L * star L = 1 := by
  ext v : 1
  obtain ⟨u, rfl⟩ := h.surjective v
  simpa using congr(L ($(h.star_mul_self) u))

/-- The adjoint of a rotation undoes it. -/
theorem star_apply_apply (h : IsRot L) (v : Fib) : star L (L v) = v :=
  congr($(h.star_mul_self) v)

/-- A rotation undoes its adjoint. -/
theorem apply_star_apply (h : IsRot L) (v : Fib) : L (star L v) = v :=
  congr($(h.self_mul_star) v)

/-- A rotation has norm at most one. -/
theorem norm_le_one (h : IsRot L) : ‖L‖ ≤ 1 :=
  L.opNorm_le_bound zero_le_one fun v => by rw [h.norm_map, one_mul]

/-- The adjoint of a rotation is a rotation. -/
theorem star_isRot (h : IsRot L) : IsRot (star L) := by
  refine ⟨fun v w => ?_, fun v w => h.injective ?_⟩
  · rw [← h.inner_map, h.apply_star_apply, h.apply_star_apply]
  · rw [h.map_br, h.apply_star_apply, h.apply_star_apply, h.apply_star_apply]

end IsRot

/-- The limit of rotations is a rotation. -/
theorem isClosed_setOf_isRot : IsClosed {L : Fib →L[ℝ] Fib | IsRot L} := by
  have hev : ∀ v : Fib, Continuous fun L : Fib →L[ℝ] Fib => L v := fun v =>
    (ContinuousLinearMap.apply ℝ Fib v).continuous
  have h : {L : Fib →L[ℝ] Fib | IsRot L} =
      (⋂ v, ⋂ w, {L : Fib →L[ℝ] Fib | ⟪L v, L w⟫ = ⟪v, w⟫}) ∩
        ⋂ v, ⋂ w, {L : Fib →L[ℝ] Fib | L (br v w) = br (L v) (L w)} := by
    ext L
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun h => ⟨h.inner_map, h.map_br⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [h]
  exact (isClosed_iInter fun v => isClosed_iInter fun w =>
      isClosed_eq ((hev v).inner (hev w)) continuous_const).inter
    (isClosed_iInter fun v => isClosed_iInter fun w =>
      isClosed_eq (hev _) (((br.continuous.comp (hev v))).clm_apply (hev w)))

/-- The vector of the skew part of an endomorphism of the fibre. -/
def rotVec : (Fib →L[ℝ] Fib) →L[ℝ] Fib :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L => WithLp.toLp 2 fun i => L (EuclideanSpace.single (i + 1) 1) (i + 2)
      map_add' := fun L L' => by ext i; simp
      map_smul' := fun c L => by ext i; simp }

/-- The components of the vector of a skew map. -/
theorem rotVec_apply (L : Fib →L[ℝ] Fib) (i : Fin 3) :
    rotVec L i = L (EuclideanSpace.single (i + 1) 1) (i + 2) :=
  rfl

/-- A skew map of the fibre is the bracket with its vector. -/
theorem br_rotVec {L : Fib →L[ℝ] Fib} (h : ∀ v w, ⟪L v, w⟫ + ⟪v, L w⟫ = 0) (w : Fib) :
    br (rotVec L) w = L w := by
  have hskew : ∀ i j : Fin 3, L (EuclideanSpace.single i 1) j +
      L (EuclideanSpace.single j 1) i = 0 := fun i j => by
    simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using
      h (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hw : w = ∑ j, w j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  ext i
  conv_rhs => rw [hw]
  simp only [br_apply_apply, rotVec_apply, Fin.sum_univ_three]
  have h00 : L (EuclideanSpace.single 0 1) 0 = 0 := by linarith [hskew 0 0]
  have h11 : L (EuclideanSpace.single 1 1) 1 = 0 := by linarith [hskew 1 1]
  have h22 : L (EuclideanSpace.single 2 1) 2 = 0 := by linarith [hskew 2 2]
  have h10 : L (EuclideanSpace.single 1 1) 0 = -L (EuclideanSpace.single 0 1) 1 := by
    linarith [hskew 0 1]
  have h02 : L (EuclideanSpace.single 0 1) 2 = -L (EuclideanSpace.single 2 1) 0 := by
    linarith [hskew 0 2]
  have h21 : L (EuclideanSpace.single 2 1) 1 = -L (EuclideanSpace.single 1 1) 2 := by
    linarith [hskew 1 2]
  fin_cases i <;>
    simp [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, h00, h11, h22, h10, h02,
      h21] <;>
    ring

variable {k : Coord → (Fib →L[ℝ] Fib)} {a a' : Fin 3 → Coord → Fib} {w : Coord → Fib}
  {x : Coord} {s : Set Coord}

/-- The derivative of a frame applied to a section. -/
theorem pd_frame (hk : DifferentiableAt ℝ k x) (hw : DifferentiableAt ℝ w x) (i : Fin 3) :
    pd i (fun y => k y (w y)) x = pd i k x (w x) + k x (pd i w x) := by
  simp [pd, fderiv_clm_apply hk hw, add_comm]

/-- The covariant derivative of a section given in a frame. -/
theorem covd_frame (hk : DifferentiableAt ℝ k x) (hw : DifferentiableAt ℝ w x) (i : Fin 3)
    (h : ∀ v, pd i k x v + br (a i x) (k x v) = k x (br (a' i x) v)) :
    covd a i (fun y => k y (w y)) x = k x (covd a' i w x) := by
  simp only [covd, pd_frame hk hw, map_add, ← h]
  abel

/-- **The curvature in a frame.** -/
theorem curv_frame (hs : IsOpen s) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) s)
    (ha' : ∀ i, ContDiffOn ℝ ∞ (a' i) s) (hk : ContDiffOn ℝ ∞ k s)
    (h : ∀ y ∈ s, IsRot (k y) ∧ ∀ i v, pd i k y v + br (a i y) (k y v) = k y (br (a' i y) v))
    (hx : x ∈ s) (i : Fin 3) : curv a i x = k x (curv a' i x) := by
  refine eq_of_br_eq fun u => ?_
  obtain ⟨v, rfl⟩ := (h x hx).1.surjective u
  rw [← (h x hx).1.map_br]
  have hd : ∀ {w' : Coord → Fib}, ContDiffOn ℝ ∞ w' s → ∀ l, ∀ y ∈ s,
      covd a l (fun z => k z (w' z)) y = k y (covd a' l w' y) := fun hw l y hy =>
    covd_frame (differentiableAt_of_contDiffOn hs hk hy) (differentiableAt_of_contDiffOn hs hw hy)
      l ((h y hy).2 l)
  have hv : ContDiffOn ℝ ∞ (fun _ => v : Coord → Fib) s := contDiffOn_const
  have hkv : ContDiffOn ℝ ∞ (fun y => k y v) s := hk.clm_apply contDiffOn_const
  have e : ∀ j l, covd a j (covd a l fun y => k y v) x =
      k x (covd a' j (covd a' l fun _ => v) x) := fun j l => by
    rw [← hd (contDiffOn_covd hs ha' hv l) j x hx]
    have : covd a l (fun y => k y v) =ᶠ[𝓝 x] fun y => k y (covd a' l (fun _ => v) y) :=
      Filter.eventually_of_mem (hs.mem_nhds hx) (hd hv l)
    show pd j _ x + br (a j x) _ = pd j _ x + br (a j x) _
    rw [pd_congr this, this.eq_of_nhds]
  rw [← covd_covd_sub hs ha hkv hx, ← covd_covd_sub hs ha' hv hx, map_sub, e, e]

/-- The components of the curvature bound all its entries. -/
theorem norm_pd_sub_pd_add_br_le {ε : ℝ} (hε : ∀ l, ‖curv a l x‖ ≤ ε) (i j : Fin 3) :
    ‖pd i (a j) x - pd j (a i) x + br (a i x) (a j x)‖ ≤ ε := by
  have h0 : 0 ≤ ε := (norm_nonneg _).trans (hε 0)
  have hneg : ∀ p q : Fin 3, pd p (a q) x - pd q (a p) x + br (a p x) (a q x) =
      -(pd q (a p) x - pd p (a q) x + br (a q x) (a p x)) := fun p q => by
    rw [br_swap (a p x) (a q x)]
    abel
  have hc := fun l => hε l
  fin_cases i <;> fin_cases j
  any_goals simpa using h0
  · exact hc 2
  · exact (congrArg norm (hneg _ _)).trans_le ((norm_neg _).trans_le (hc 1))
  · exact (congrArg norm (hneg _ _)).trans_le ((norm_neg _).trans_le (hc 2))
  · exact hc 0
  · exact hc 1
  · exact (congrArg norm (hneg _ _)).trans_le ((norm_neg _).trans_le (hc 0))

end Gauge.CylinderDecay

end
