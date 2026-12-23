/-
A gauge on a closed box in which the components of a connection are bounded by its curvature.
-/
import Canon.Lemmas.Analysis.FlatPrimitive
import Canon.Lemmas.Gauge.CylinderDecay.Frames
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Algebra.Module.Star

/-!
# The gauge of the rays from a corner of a box

Parallel transport along the rays from a corner of a box gives a frame of rotations in which the
connection annihilates the radial direction.  Each component is then the integral of the curvature
along a ray, and so is bounded by it.

## Main results

* `Gauge.CylinderDecay.exists_radial_frame`: the frame of a connection on the whole space.
* `Gauge.CylinderDecay.exists_axial_gauge`: the frame on a box, with the bound.
-/

open scoped RealInnerProductSpace ContDiff Topology
open Filter Set ContinuousLinearMap Metric

noncomputable section

namespace Gauge.CylinderDecay

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A derivative is the combination of the partial derivatives. -/
theorem fderiv_eq_sum_pd (f : Coord → V) (x v : Coord) :
    fderiv ℝ f x v = ∑ i, v i • pd i f x := by
  conv_lhs => rw [show v = ∑ i, v i • Pi.single i (1 : ℝ) by
    simp [← Pi.single_smul, Finset.univ_sum_single]]
  simp [pd]

/-- A function with zero derivative on `[0, 1]` is constant there. -/
theorem eq_of_hasDerivAt_zero {f : ℝ → V} (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f 0 t) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : f t = f 0 :=
  constant_of_has_deriv_right_zero (fun u hu => (hf u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hf u (Ico_subset_Icc_self hu)).hasDerivWithinAt) t ht

/-- The components of a connection as a form with values in the endomorphisms of the fibre. -/
def formOf (a : Fin 3 → Coord → Fib) (y : Coord) : Coord →L[ℝ] (Fib →L[ℝ] Fib) :=
  br ∘L ∑ i, (ContinuousLinearMap.proj i : Coord →L[ℝ] ℝ).smulRight (a i y)

/-- The values of the form of a connection. -/
theorem formOf_apply (a : Fin 3 → Coord → Fib) (y v : Coord) :
    formOf a y v = br (∑ i, v i • a i y) := by
  simp [formOf]

/-- The form of a smooth connection is smooth. -/
theorem contDiff_formOf {a : Fin 3 → Coord → Fib} (ha : ∀ i, ContDiff ℝ ∞ (a i)) :
    ContDiff ℝ ∞ (formOf a) :=
  contDiff_const.clm_comp (ContDiff.sum fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ Coord Fib
      (ContinuousLinearMap.proj i : Coord →L[ℝ] ℝ)).contDiff.comp (ha i))

/-- **The radial frame.**  A smooth connection on coordinate space has a frame of rotations on a
ball in which it annihilates the radial direction. -/
theorem exists_radial_frame {a : Fin 3 → Coord → Fib} (ha : ∀ i, ContDiff ℝ ∞ (a i)) (c : Coord)
    (r : ℝ) :
    ∃ (k : Coord → (Fib →L[ℝ] Fib)) (a' : Fin 3 → Coord → Fib),
      ContDiff ℝ ∞ k ∧ (∀ i, ContDiff ℝ ∞ (a' i)) ∧
      ∀ y ∈ ball c r, IsRot (k y) ∧
        (∀ i v, pd i k y v + br (a i y) (k y v) = k y (br (a' i y) v)) ∧
        ∑ i, (y i - c i) • a' i y = 0 := by
  obtain ⟨G, hG, hG0, hGd⟩ := FlatPrimitive.exists_rayTransport (contDiff_formOf ha) c r
  have hms : ∀ (s : ℝ) (A B : Fib →L[ℝ] Fib), A * (s • B) = s • (A * B) := fun s A B => by
    ext1 w
    simp
  have hsm : ∀ (s : ℝ) (A B : Fib →L[ℝ] Fib), (s • A) * B = s • (A * B) := fun s A B => by
    ext1 w
    simp
  let S : (Fib →L[ℝ] Fib) ≃L[ℝ] (Fib →L[ℝ] Fib) := starL' ℝ
  let k : Coord → (Fib →L[ℝ] Fib) := fun y => star (G (1, y - c))
  have hk : ContDiff ℝ ∞ k := S.contDiff.comp
    (hG.comp (contDiff_const.prodMk (contDiff_id.sub contDiff_const)))
  let M : Fin 3 → Coord → (Fib →L[ℝ] Fib) := fun i y => pd i k y + br (a i y) * k y
  have hM : ∀ i, ContDiff ℝ ∞ (M i) := fun i =>
    ((hk.fderiv_right le_rfl).clm_apply contDiff_const).add
      ((br.contDiff.comp (ha i)).mul hk)
  let a' : Fin 3 → Coord → Fib := fun i y => rotVec (star (k y) * M i y)
  have ha' : ∀ i, ContDiff ℝ ∞ (a' i) := fun i =>
    rotVec.contDiff.comp ((S.contDiff.comp hk).mul (hM i))
  -- the curve of frames along a ray
  have hK : ∀ v : Coord, ‖v‖ < r → ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => star (G (s, v)))
        (-(br (∑ i, v i • a i (c + t • v)) * star (G (t, v)))) t := by
    intro v hv t ht
    refine ((S.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t (hGd v hv t ht)).congr_deriv ?_
    show star (G (t, v) * formOf a (c + t • v) v) = _
    rw [star_mul, formOf_apply]
    ext1 w
    simp only [mul_apply_eq_comp, neg_apply]
    refine ext_inner_right ℝ fun z => ?_
    rw [star_eq_adjoint (br _), adjoint_inner_left, inner_neg_left, inner_br_left, neg_neg]
  have hrot : ∀ v : Coord, ‖v‖ < r → IsRot (star (G (1, v))) := by
    intro v hv
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hap : ∀ (u : Fib), ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => star (G (s, v)) u)
        (-(br (∑ i, v i • a i (c + t • v)) (star (G (t, v)) u))) t := fun u t ht =>
      ((ContinuousLinearMap.apply ℝ Fib u).hasFDerivAt).comp_hasDerivAt t (hK v hv t ht)
    refine ⟨fun u w => ?_, fun u w => ?_⟩
    · have h := eq_of_hasDerivAt_zero (f := fun s => ⟪star (G (s, v)) u, star (G (s, v)) w⟫)
        (fun t ht => ((hap u t ht).inner ℝ (hap w t ht)).congr_deriv (by
          rw [inner_neg_right, inner_neg_left, inner_br_left]
          ring)) h1
      simpa [hG0] using h
    · let P : ℝ → Fib := fun s => star (G (s, v)) (br u w) -
        br (star (G (s, v)) u) (star (G (s, v)) w)
      have hP : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt P (-(br (∑ i, v i • a i (c + t • v)) (P t))) t := by
        intro t ht
        refine ((hap (br u w) t ht).sub
          (((br.hasFDerivAt).comp_hasDerivAt t (hap u t ht)).clm_apply (hap w t ht))).congr_deriv ?_
        simp only [P, map_sub, map_neg, neg_apply,
          br_br (∑ i, v i • a i (c + t • v)) (star (G (t, v)) u) (star (G (t, v)) w)]
        abel
      have h := eq_of_hasDerivAt_zero (f := fun s => ⟪P s, P s⟫) (fun t ht =>
        ((hP t ht).inner ℝ (hP t ht)).congr_deriv (by
          rw [inner_neg_right, inner_neg_left, inner_br_left]
          ring)) h1
      have h0 : P 0 = 0 := by simp [P, hG0]
      simp only [h0, inner_zero_left, inner_self_eq_zero] at h
      exact sub_eq_zero.1 h
  have hball : ∀ y ∈ ball c r, ‖y - c‖ < r := fun y hy => mem_ball_iff_norm.1 hy
  refine ⟨k, a', hk, ha', fun y hy => ?_⟩
  have hky : IsRot (k y) := hrot _ (hball y hy)
  have hd : DifferentiableAt ℝ k y := hk.differentiable (by simp) y
  have hMeq : ∀ i v, M i y v = pd i k y v + br (a i y) (k y v) := fun i v => rfl
  have hskew : ∀ i v w, ⟪(star (k y) * M i y) v, w⟫ + ⟪v, (star (k y) * M i y) w⟫ = 0 := by
    intro i v w
    have hc : pd i (fun z => ⟪k z v, k z w⟫) y = 0 := by
      have : (fun z => ⟪k z v, k z w⟫) =ᶠ[𝓝 y] fun _ => ⟪v, w⟫ :=
        eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz => (hrot _ (hball z hz)).inner_map v w
      rw [pd_congr this]
      simp [pd]
    rw [pd_inner (hd.clm_apply (differentiableAt_const v))
      (hd.clm_apply (differentiableAt_const w))] at hc
    have hpd : ∀ u, pd i (fun z => k z u) y = pd i k y u := fun u => by
      simp [pd, fderiv_clm_apply hd (differentiableAt_const u)]
    rw [hpd, hpd] at hc
    simp only [mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_left, adjoint_inner_right, hMeq,
      inner_add_left, inner_add_right, inner_br_left]
    linarith
  refine ⟨hky, fun i v => ?_, ?_⟩
  · show _ = k y (br (rotVec (star (k y) * M i y)) v)
    rw [br_rotVec (hskew i), mul_apply_eq_comp, hky.apply_star_apply, hMeq]
  · -- the radial derivative of the frame
    set v := y - c with hv
    have hvr : ‖v‖ < r := hball y hy
    have hscale : ∀ s ∈ Icc (0 : ℝ) 1, k (c + s • v) = star (G (s, v)) := by
      intro s hs
      have hsv : ‖s • v‖ < r := by
        rw [norm_smul, Real.norm_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg v) hs.2).trans_lt hvr
      have hst : ∀ t ∈ Icc (0 : ℝ) 1, t * s ∈ Icc (0 : ℝ) 1 := fun t ht =>
        ⟨mul_nonneg ht.1 hs.1, mul_le_one₀ ht.2 hs.1 hs.2⟩
      have hG1 : ∀ w : Coord, Continuous fun t : ℝ => formOf a (c + t • w) w := fun w =>
        ((contDiff_formOf ha).continuous.comp (by fun_prop)).clm_apply continuous_const
      have hP := FlatPrimitive.eq_zero_of_hasDerivAt_mul
        (P := fun t => G (t, s • v) - G (t * s, v))
        (c := fun t => formOf a (c + t • (s • v)) (s • v)) (hG1 _).continuousOn (fun t ht => ?_)
        (by simp [hG0])
      · show star (G (1, c + s • v - c)) = _
        rw [add_sub_cancel_left]
        exact congrArg star (by simpa [sub_eq_zero] using hP)
      · have h1 := (hGd v hvr (t * s) (hst t ht)).scomp t ((hasDerivAt_id t).mul_const s)
        simp only [Function.comp_def, id, one_mul] at h1
        refine ((hGd _ hsv t ht).sub h1).congr_deriv ?_
        rw [map_smul, smul_smul, sub_mul, hms, hms]
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hyv : y = c + (1 : ℝ) • v := by rw [one_smul, hv, add_sub_cancel]
    have hd1 : HasDerivWithinAt (fun s : ℝ => k (c + s • v)) (fderiv ℝ k y v) (Icc 0 1) 1 :=
      (hd.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ)
        (by simpa using ((hasDerivAt_id (1 : ℝ)).smul_const v).const_add c) hyv).hasDerivWithinAt
    have hd2 : HasDerivWithinAt (fun s : ℝ => k (c + s • v))
        (-(br (∑ i, v i • a i y) * k y)) (Icc 0 1) 1 := by
      refine ((hK v hvr 1 h1).hasDerivWithinAt.congr hscale (hscale 1 h1)).congr_deriv ?_
      rw [hyv, hscale 1 h1]
    have hrad : ∑ i, v i • M i y = 0 := by
      have e := (uniqueDiffOn_Icc (zero_lt_one' ℝ) 1 h1).eq_deriv _ hd1 hd2
      rw [fderiv_eq_sum_pd, map_sum, Finset.sum_mul] at e
      simp only [map_smul, hsm] at e
      simp only [M, smul_add, Finset.sum_add_distrib, e, neg_add_cancel]
    show ∑ i, v i • rotVec (star (k y) * M i y) = 0
    simp only [← map_smul, ← map_sum, ← hms, ← Finset.mul_sum, hrad, mul_zero, map_zero]

/-- **A gauge on a box with small components.**  In a suitable frame of rotations on a closed box
the components of a connection are bounded by a multiple of its curvature. -/
theorem exists_axial_gauge {lo hi : Coord} (h : ∀ i, lo i < hi i) :
    ∃ C : ℝ, ∀ (Q : Set Coord), IsOpen Q → Icc lo hi ⊆ Q → ∀ a : Fin 3 → Coord → Fib,
      (∀ i, ContDiffOn ℝ ∞ (a i) Q) →
      ∃ (k : Coord → (Fib →L[ℝ] Fib)) (a' : Fin 3 → Coord → Fib),
        ContDiff ℝ ∞ k ∧ (∀ i, ContDiff ℝ ∞ (a' i)) ∧
        (∀ x ∈ Icc lo hi, IsRot (k x) ∧ ∀ i v,
          pd i k x v + br (a i x) (k x v) = k x (br (a' i x) v)) ∧
        ∀ ε : ℝ, (∀ i, ∀ x ∈ Icc lo hi, ‖curv a i x‖ ≤ ε) →
          ∀ i, ∀ x ∈ Icc lo hi, ‖a' i x‖ ≤ C * ε := by
  refine ⟨∑ i, (hi i - lo i), fun Q hQ hBQ a ha => ?_⟩
  have hB : IsCompact (Icc lo hi) := isCompact_Icc
  obtain ⟨K₁, hK₁, hBK₁, hK₁Q⟩ := exists_compact_between hB hQ hBQ
  obtain ⟨K₂, hK₂, hK₁K₂, hK₂Q⟩ := exists_compact_between hK₁ hQ hK₁Q
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed
    (modelWithCornersSelf ℝ Coord) (n := (⊤ : ℕ∞))
    (isOpen_interior (s := K₂)).isClosed_compl hK₁.isClosed
    (disjoint_compl_left_iff_subset.2 hK₁K₂)
  have hχ : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  let b : Fin 3 → Coord → Fib := fun i x => χ x • a i x
  have hb : ∀ i, ContDiff ℝ ∞ (b i) := fun i => contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ Q
    · exact hχ.contDiffAt.smul ((ha i).contDiffAt (hQ.mem_nhds hx))
    · refine (contDiffAt_const (c := (0 : Fib))).congr_of_eventuallyEq ?_
      filter_upwards [hK₂.isClosed.isOpen_compl.mem_nhds fun h => hx (hK₂Q h)] with z hz
      simp [b, hχ0 (fun h => hz (interior_subset h))]
  obtain ⟨k, a', hk, ha', hka⟩ := exists_radial_frame hb lo (‖hi - lo‖ + 1)
  have hsub : Icc lo hi ⊆ ball lo (‖hi - lo‖ + 1) := fun x hx => by
    rw [mem_ball_iff_norm]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_) (lt_add_one _)
    refine le_trans ?_ (norm_le_pi_norm (hi - lo) i)
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hx.1 i)),
      abs_of_nonneg (sub_nonneg.2 (h i).le)]
    linarith [hx.2 i]
  set s := interior K₁ ∩ ball lo (‖hi - lo‖ + 1) with hs_def
  have hs : IsOpen s := isOpen_interior.inter isOpen_ball
  have hBs : Icc lo hi ⊆ s := subset_inter hBK₁ hsub
  have hba : ∀ i, EqOn (b i) (a i) s := fun i x hx => by simp [b, hχ1 (interior_subset hx.1)]
  refine ⟨k, a', hk, ha', fun x hx => ⟨(hka x (hsub hx)).1, fun i v => ?_⟩, fun ε hε j y hy => ?_⟩
  · rw [← hba i (hBs hx)]
    exact (hka x (hsub hx)).2.1 i v
  -- the curvature in the frame
  have hcurv : ∀ x ∈ Icc lo hi, ∀ l, ‖curv a' l x‖ ≤ ε := by
    intro x hx l
    have hbx : ∀ i, b i =ᶠ[𝓝 x] a i := fun i =>
      eventually_of_mem (hs.mem_nhds (hBs hx)) (hba i)
    have e := curv_frame hs (fun i => (hb i).contDiffOn) (fun i => (ha' i).contDiffOn)
      hk.contDiffOn (fun z hz => ⟨(hka z hz.2).1, (hka z hz.2).2.1⟩) (hBs hx) l
    have e' : curv b l x = curv a l x := by
      simp only [curv, pd_congr (hbx _), (hbx _).eq_of_nhds]
    rw [← (hka x (hsub hx)).1.norm_map, ← e, e']
    exact hε l x hx
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hcurv y hy 0)
  set v := y - lo with hv
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, lo + t • v ∈ Icc lo hi := fun t ht =>
    (convex_Icc lo hi).add_smul_sub_mem (left_mem_Icc.2 fun i => (h i).le) hy ht
  have hdiff : ∀ i x, DifferentiableAt ℝ (a' i) x := fun i x => (ha' i).differentiable (by simp) x
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t • a' j (lo + t • v))
      ((1 : ℝ) • a' j (lo + t • v) + t • fderiv ℝ (a' j) (lo + t • v) v) t := by
    intro t ht
    have hl : HasDerivAt (fun t : ℝ => lo + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add lo
    rw [add_comm]
    exact (hasDerivAt_id t).smul ((hdiff j _).hasFDerivAt.comp_hasDerivAt t hl)
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(1 : ℝ) • a' j (lo + t • v) + t • fderiv ℝ (a' j) (lo + t • v) v‖ ≤
        (∑ i, (hi i - lo i)) * ε := by
    intro t ht
    set p := lo + t • v with hp
    have hpball : p ∈ ball lo (‖hi - lo‖ + 1) := hsub (hseg t ht)
    have hpi : ∀ i, p i - lo i = t * v i := fun i => by simp [hp]
    have hrp : ∑ i, (t * v i) • a' i p = 0 := by
      simpa only [hpi] using (hka p hpball).2.2
    -- the radial identity, differentiated
    have hdr : a' j p + ∑ i, (t * v i) • pd j (a' i) p = 0 := by
      have h0 : pd j (fun z => ∑ i, (z i - lo i) • a' i z) p = 0 := by
        rw [pd_congr (f' := fun _ => (0 : Fib))
          (eventually_of_mem (isOpen_ball.mem_nhds hpball) fun z hz => (hka z hz).2.2)]
        simp [pd]
      have hc : ∀ i : Fin 3, HasFDerivAt (fun z : Coord => z i - lo i)
          (ContinuousLinearMap.proj i : Coord →L[ℝ] ℝ) p := fun i =>
        (hasFDerivAt_apply i p).sub_const _
      rw [pd, (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        (hc i).fun_smul (hdiff i p).hasFDerivAt).fderiv] at h0
      simp only [sum_apply, add_apply, smul_apply, smulRight_apply, proj_apply,
        Finset.sum_add_distrib, hpi] at h0
      rw [show ∑ i, (Pi.single j (1 : ℝ) : Coord) i • a' i p = a' j p by
        simp [Pi.single_apply, ite_smul]] at h0
      exact (add_comm _ _).trans h0
    have hF : ∀ i, ‖(v i) • (t • (pd i (a' j) p - pd j (a' i) p + br (a' i p) (a' j p)))‖ ≤
        (hi i - lo i) * ε := by
      intro i
      have hvi : 0 ≤ v i ∧ v i ≤ hi i - lo i := by
        simp only [hv, Pi.sub_apply]
        exact ⟨sub_nonneg.2 (hy.1 i), by linarith [hy.2 i]⟩
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hvi.1, Real.norm_of_nonneg ht.1]
      exact mul_le_mul hvi.2 ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans
        (norm_pd_sub_pd_add_br_le (hcurv p (hseg t ht)) i j)) (mul_nonneg ht.1 (norm_nonneg _))
        (hvi.1.trans hvi.2)
    rw [Finset.sum_mul, one_smul]
    refine le_trans (le_of_eq ?_) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hF i))
    congr 1
    have hbr : ∑ i, (t * v i) • br (a' i p) (a' j p) = 0 := by
      have := congr(br $hrp (a' j p))
      simpa [map_sum] using this
    conv_lhs => rw [eq_neg_of_add_eq_zero_left hdr, fderiv_eq_sum_pd, Finset.smul_sum]
    simp only [smul_add, smul_sub, smul_smul, mul_comm _ t, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, hbr]
    abel
  have hmean := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hderiv t ht).hasDerivWithinAt) (fun t ht => hbound t (Ico_subset_Icc_self ht))
  simpa [hv] using hmean

end Gauge.CylinderDecay

end
