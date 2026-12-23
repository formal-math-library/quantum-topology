/-
The Hessian of the perturbed Chern-Simons functional is linear on smooth pairs.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Canon.InstantonFloer.Closed.Trajectory
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus
import Canon.Lemmas.InstantonFloer.PerturbationBounds

/-!
# Linearity of the Hessian

The extended Hessian is a first order differential operator, so it is linear on smooth pairs.
The derivative of the perturbation gradient is taken line by line; the weights bound the second
derivatives along all lines, uniformly in the connection, so the gradient is within `O(s²)` of
being affine at the midpoint of `A + 2sb` and `A + 2sc`, and its derivative is additive.

* `InstantonFloer.Closed.hasDerivAt_gradient`: the series may be differentiated term by term.
* `InstantonFloer.Closed.gradientDeriv_add`, `InstantonFloer.Closed.gradientDeriv_smul`.
* `InstantonFloer.Closed.hessian_add`, `InstantonFloer.Closed.hessian_smul`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Sums of connections are connections. -/
theorem IsConnection.add {A B : Form M} (hA : IsConnection A) (hB : IsConnection B) :
    IsConnection (A + B) :=
  fun a => ⟨(hA a).1.add (hB a).1, fun x => by simp [(hA a).2 x, (hB a).2 x]⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- Multiples of connections are connections. -/
theorem IsConnection.smul {A : Form M} (hA : IsConnection A) (c : ℝ) : IsConnection (c • A) :=
  fun a => ⟨(contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := c)).smul (hA a).1, fun x => by simp [(hA a).2 x]⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- Sums of smooth pairs are smooth pairs. -/
theorem IsSmoothPair.add {u v : Pair M} (hu : IsSmoothPair u) (hv : IsSmoothPair v) :
    IsSmoothPair (u + v) :=
  ⟨hu.1.add hv.1, fun x => by simp [hu.2.1 x, hv.2.1 x], hu.2.2.add hv.2.2⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- Multiples of smooth pairs are smooth pairs. -/
theorem IsSmoothPair.smul {u : Pair M} (hu : IsSmoothPair u) (c : ℝ) : IsSmoothPair (c • u) :=
  ⟨(contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := c)).smul hu.1, fun x => by simp [hu.2.1 x], hu.2.2.smul c⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The zero pair is smooth. -/
theorem isSmoothPair_zero : IsSmoothPair (0 : Pair M) :=
  ⟨contMDiff_const, fun _ => by simp, fun _ => ⟨contMDiff_const, fun _ => by simp⟩⟩

/-- The derivative along a field of a frame of a multiple. -/
theorem OrientedFrame.deriv_const_smul (e : OrientedFrame o) (a : Fin 3) (c : ℝ) {p : M → ℍ[ℝ]}
    {x : M} (hp : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) p x) :
    e.deriv a (c • p) x = c • e.deriv a p x :=
  Manifold.frameDeriv_clm_apply e.toFun a (c • ContinuousLinearMap.id ℝ ℍ[ℝ]) hp

/-- The extended Hessian is additive on smooth pairs. -/
theorem extendedHessian_add (e : OrientedFrame o) (A : Form M) {u v : Pair M}
    (hu : IsSmoothPair u) (hv : IsSmoothPair v) :
    extendedHessian e A (u + v) = extendedHessian e A u + extendedHessian e A v := by
  have hd : ∀ {p : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) p x := fun hp x => (hp x).mdifferentiableAt (by simp)
  have h1 : ∀ a x, e.deriv a (u.1 + v.1) x = e.deriv a u.1 x + e.deriv a v.1 x := fun a x =>
    e.deriv_fun_add a (hd hu.1 x) (hd hv.1 x)
  have h2 : ∀ b a x, e.deriv a (u.2 b + v.2 b) x = e.deriv a (u.2 b) x + e.deriv a (v.2 b) x :=
    fun b a x => e.deriv_fun_add a (hd (hu.2.2 b).1 x) (hd (hv.2.2 b).1 x)
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp only [extendedHessian, covAdjoint, Prod.fst_add, Prod.snd_add, Pi.add_apply, h2,
      Ring.lie_def, mul_add, add_mul, smul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel
  · simp only [extendedHessian, covDeriv, starCovCurl, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      h1, h2, Ring.lie_def, mul_add, add_mul, smul_add, Finset.sum_add_distrib]
    abel

/-- The extended Hessian is homogeneous on smooth pairs. -/
theorem extendedHessian_smul (e : OrientedFrame o) (A : Form M) {u : Pair M}
    (hu : IsSmoothPair u) (c : ℝ) :
    extendedHessian e A (c • u) = c • extendedHessian e A u := by
  have hd : ∀ {p : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) p x := fun hp x => (hp x).mdifferentiableAt (by simp)
  have h1 : ∀ a x, e.deriv a (c • u.1) x = c • e.deriv a u.1 x := fun a x =>
    e.deriv_const_smul a c (hd hu.1 x)
  have h2 : ∀ b a x, e.deriv a (c • u.2 b) x = c • e.deriv a (u.2 b) x := fun b a x =>
    e.deriv_const_smul a c (hd (hu.2.2 b).1 x)
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp only [extendedHessian, covAdjoint, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, h2,
      Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_comm (_ : ℝ) c, ← smul_sub, ← smul_add,
      ← Finset.smul_sum, smul_neg]
  · simp only [extendedHessian, covDeriv, starCovCurl, Prod.smul_fst, Prod.smul_snd,
      Pi.smul_apply, h1, h2, Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_comm (_ : ℝ) c,
      ← smul_sub, ← smul_add, ← Finset.smul_sum]

omit [IsManifold (𝓡 3) ∞ M] in
/-- On a compact manifold a connection has bounded components. -/
theorem IsConnection.exists_norm_le [CompactSpace M] {b : Form M} (hb : IsConnection b) :
    ∃ R : ℝ, 0 < R ∧ ∀ a x, ‖b a x‖ ≤ R := by
  choose C hC using fun a => isCompact_univ.exists_bound_of_continuousOn
    (hb a).1.continuous.continuousOn
  refine ⟨1 + ∑ a, |C a|, by positivity, fun a x => (hC a x (mem_univ x)).trans ?_⟩
  linarith [le_abs_self (C a),
    Finset.single_le_sum (f := fun a => |C a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a)]

variable [MeasurableSpace M] [BorelSpace M] {e : OrientedFrame o} (P : PerturbationFamily e)
  (π : P.Element)

/-- The line derivatives of one gradient are bounded by the weight, at every time. -/
theorem norm_iteratedDeriv_grad_le (j : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ i A b (R : ℝ), IsConnection A →
    IsConnection b → 0 < R → (∀ a x, ‖b a x‖ ≤ R) → ∀ (s : ℝ) a x,
      ‖_root_.iteratedDeriv j (fun r : ℝ => P.grad i (A + r • b) a x) s‖ ≤
        K * R ^ j * P.weight i := by
  obtain ⟨K, hK⟩ := P.bound_grad j
  refine ⟨|K|, abs_nonneg _, fun i A b R hA hb hR hbR s a x => ?_⟩
  set g : ℝ → ℍ[ℝ] := fun r => P.grad i ((A + s • b) + r • R⁻¹ • b) a x with hg
  have hsm : ContDiff ℝ ∞ g := ((P.smooth_along i _ _ (hA.add (hb.smul s)) (hb.smul R⁻¹)).2 a x)
  have hb1 : HasCBound e 0 1 (R⁻¹ • b) := fun w hw a x => by
    obtain rfl : w = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)
    simp only [OrientedFrame.iteratedDeriv, List.foldr_nil, Pi.smul_apply, norm_smul, norm_inv,
      Real.norm_of_nonneg hR.le]
    rw [inv_mul_le_iff₀ hR, mul_one]
    exact hbR a x
  have h0 : ‖_root_.iteratedDeriv j g 0‖ ≤ K * P.weight i := by
    simpa [OrientedFrame.iteratedDeriv] using
      hK i _ _ (hA.add (hb.smul s)) (hb.smul R⁻¹) hb1 [] le_rfl a x
  have he : (fun r : ℝ => P.grad i (A + r • b) a x) = fun r => (fun r' => g (R * r')) (r - s) := by
    funext r
    simp only [hg]
    rw [show (A + s • b) + (R * (r - s)) • R⁻¹ • b = A + r • b by
      rw [smul_smul, mul_comm R, mul_assoc, mul_inv_cancel₀ hR.ne', mul_one, add_assoc,
        ← add_smul]
      congr 2
      ring]
  rw [he, iteratedDeriv_comp_sub_const j (f := fun r' => g (R * r')) s]
  simp only [sub_self]
  rw [congrFun (iteratedDeriv_comp_const_smul (hsm.of_le (mod_cast le_top)) R) 0]
  simp only [mul_zero, norm_smul, norm_pow, Real.norm_of_nonneg hR.le]
  calc R ^ j * ‖_root_.iteratedDeriv j g 0‖ ≤ R ^ j * (|K| * P.weight i) := by
        refine mul_le_mul_of_nonneg_left (h0.trans ?_) (pow_nonneg hR.le j)
        exact mul_le_mul_of_nonneg_right (le_abs_self K) (P.weight_pos i).le
    _ = |K| * R ^ j * P.weight i := by ring

/-- **The gradient of a perturbation is differentiable along lines, term by term**, with a
derivative that is Lipschitz uniformly in the base point. -/
theorem hasDerivAt_gradient [CompactSpace M] {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) (s : ℝ) (a : Fin 3) (x : M) :
    HasDerivAt (fun r : ℝ => P.gradient π (A + r • b) a x)
      (∑' i, π.1 i • _root_.deriv (fun r : ℝ => P.grad i (A + r • b) a x) s) s := by
  obtain ⟨R, hR, hbR⟩ := hb.exists_norm_le
  obtain ⟨K, hK0, hK⟩ := norm_iteratedDeriv_grad_le P 1
  obtain ⟨K', hK0', hK'⟩ := norm_iteratedDeriv_grad_le P 0
  have hs : ∀ i, ContDiff ℝ ∞ fun r : ℝ => P.grad i (A + r • b) a x := fun i =>
    (P.smooth_along i A b hA hb).2 a x
  refine hasDerivAt_tsum (u := fun i => K * R * (P.weight i * |π.1 i|)) (π.2.mul_left _)
    (g := fun i r => π.1 i • P.grad i (A + r • b) a x)
    (g' := fun i r => π.1 i • _root_.deriv (fun r : ℝ => P.grad i (A + r • b) a x) r)
    (fun i r => ?_) (fun i r => ?_) (y₀ := (0 : ℝ)) ?_ s
  · exact (((hs i).differentiable (by simp)) r).hasDerivAt.const_smul (π.1 i)
  · have h := hK i A b R hA hb hR hbR r a x
    rw [iteratedDeriv_one, pow_one] at h
    rw [norm_smul, Real.norm_eq_abs]
    calc |π.1 i| * ‖_root_.deriv (fun r : ℝ => P.grad i (A + r • b) a x) r‖
        ≤ |π.1 i| * (K * R * P.weight i) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = K * R * (P.weight i * |π.1 i|) := by ring
  · refine .of_norm_bounded (π.2.mul_left K') fun i => ?_
    have h := hK' i A b R hA hb hR hbR 0 a x
    simp only [iteratedDeriv_zero, pow_zero, mul_one] at h
    rw [norm_smul, Real.norm_eq_abs]
    calc |π.1 i| * ‖P.grad i (A + (0 : ℝ) • b) a x‖ ≤ |π.1 i| * (K' * P.weight i) :=
          mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = K' * (P.weight i * |π.1 i|) := by ring

/-- The derivative of the gradient at the time zero is `gradientDeriv`. -/
theorem hasDerivAt_gradient_zero [CompactSpace M] {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) (a : Fin 3) (x : M) :
    HasDerivAt (fun r : ℝ => P.gradient π (A + r • b) a x) (P.gradientDeriv π A b a x) 0 :=
  (hasDerivAt_gradient P π hA hb 0 a x).differentiableAt.hasDerivAt

/-- Along a line the gradient differs from its linearisation by `O(s²)`, uniformly in the base
point. -/
theorem exists_norm_gradient_sub_le [CompactSpace M] {b : Form M} (hb : IsConnection b)
    (a : Fin 3) (x : M) : ∃ L : ℝ, ∀ A, IsConnection A → ∀ s : ℝ,
      ‖P.gradient π (A + s • b) a x - P.gradient π A a x - s • P.gradientDeriv π A b a x‖ ≤
        L * s ^ 2 := by
  obtain ⟨R, hR, hbR⟩ := hb.exists_norm_le
  obtain ⟨K, hK0, hK⟩ := norm_iteratedDeriv_grad_le P 2
  refine ⟨K * R ^ 2 * ∑' i, P.weight i * |π.1 i|, fun A hA s => ?_⟩
  set L := K * R ^ 2 * ∑' i, P.weight i * |π.1 i| with hL
  set h : ℝ → ℍ[ℝ] := fun r => P.gradient π (A + r • b) a x with hh
  set d : ℝ → ℍ[ℝ] := fun r =>
    ∑' i, π.1 i • _root_.deriv (fun r : ℝ => P.grad i (A + r • b) a x) r with hd
  have hder : ∀ r, HasDerivAt h (d r) r := fun r => hasDerivAt_gradient P π hA hb r a x
  obtain ⟨K1, hK10, hK1⟩ := norm_iteratedDeriv_grad_le P 1
  have hsum : ∀ r, Summable fun i =>
      π.1 i • _root_.deriv (fun r : ℝ => P.grad i (A + r • b) a x) r := fun r => by
    refine .of_norm_bounded (π.2.mul_left (K1 * R)) fun i => ?_
    have h1 := hK1 i A b R hA hb hR hbR r a x
    rw [iteratedDeriv_one, pow_one] at h1
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ |π.1 i| * (K1 * R * P.weight i) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = K1 * R * (P.weight i * |π.1 i|) := by ring
  have hlip : ∀ r, ‖d r - d 0‖ ≤ L * |r| := by
    intro r
    have hb2 : ∀ i, ‖π.1 i • (_root_.deriv (fun r : ℝ => P.grad i (A + r • b) a x) r -
        _root_.deriv (fun r : ℝ => P.grad i (A + r • b) a x) 0)‖ ≤
        K * R ^ 2 * |r| * (P.weight i * |π.1 i|) := by
      intro i
      have hsm : ContDiff ℝ ∞ fun r : ℝ => P.grad i (A + r • b) a x :=
        (P.smooth_along i A b hA hb).2 a x
      have hd1 : Differentiable ℝ (_root_.deriv fun r : ℝ => P.grad i (A + r • b) a x) :=
        ((contDiff_infty_iff_deriv.1 hsm).2).differentiable (by simp)
      have hm := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
        (f := _root_.deriv fun r : ℝ => P.grad i (A + r • b) a x) (C := K * R ^ 2 * P.weight i)
        (fun y _ => hd1 y) (fun y _ => ?_) convex_univ (mem_univ (0 : ℝ)) (mem_univ r)
      · rw [norm_smul, Real.norm_eq_abs]
        calc _ ≤ |π.1 i| * (K * R ^ 2 * P.weight i * ‖r - 0‖) :=
              mul_le_mul_of_nonneg_left hm (abs_nonneg _)
          _ = K * R ^ 2 * |r| * (P.weight i * |π.1 i|) := by
              rw [sub_zero, Real.norm_eq_abs]; ring
      · have h2 := hK i A b R hA hb hR hbR y a x
        rwa [iteratedDeriv_succ, iteratedDeriv_one] at h2
    have hs2 : Summable fun i => K * R ^ 2 * |r| * (P.weight i * |π.1 i|) := π.2.mul_left _
    calc ‖d r - d 0‖ = ‖∑' i, π.1 i • (_root_.deriv (fun r : ℝ => P.grad i (A + r • b) a x) r -
          _root_.deriv (fun r : ℝ => P.grad i (A + r • b) a x) 0)‖ := by
            simp only [hd, smul_sub]
            rw [(hsum r).tsum_sub (hsum 0)]
      _ ≤ ∑' i, K * R ^ 2 * |r| * (P.weight i * |π.1 i|) :=
          tsum_of_norm_bounded hs2.hasSum hb2
      _ = L * |r| := by rw [tsum_mul_left, hL]; ring
  have hL0 : 0 ≤ L := mul_nonneg (mul_nonneg hK0 (sq_nonneg R))
    (tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _))
  have hk : ∀ r, HasDerivAt (fun r => h r - r • d 0) (d r - d 0) r := fun r => by
    have h1 := (hder r).sub ((hasDerivAt_id r).smul_const (d 0))
    simp only [one_smul] at h1
    exact h1
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := uIcc 0 s)
    (f := fun r => h r - r • d 0) (f' := fun r => d r - d 0) (C := L * |s|)
    (fun y _ => (hk y).hasDerivWithinAt) (fun y hy => (hlip y).trans
      (mul_le_mul_of_nonneg_left (by simpa using abs_sub_left_of_mem_uIcc hy) hL0))
    (convex_uIcc 0 s) left_mem_uIcc right_mem_uIcc
  have h0 : h 0 = P.gradient π A a x := by simp [hh]
  have hd0 : d 0 = P.gradientDeriv π A b a x := (hder 0).deriv.symm
  simp only [zero_smul, sub_zero, h0, hd0, Real.norm_eq_abs] at hm
  calc _ = ‖h s - s • P.gradientDeriv π A b a x - P.gradient π A a x‖ := by
        rw [hh]; congr 1; abel
    _ ≤ L * |s| * |s| := hm
    _ = L * s ^ 2 := by rw [← sq_abs s]; ring

/-- The derivative of the gradient is homogeneous in the direction. -/
theorem gradientDeriv_smul [CompactSpace M] {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) (c : ℝ) :
    P.gradientDeriv π A (c • b) = c • P.gradientDeriv π A b := by
  funext a x
  have h := hasDerivAt_gradient_zero P π hA hb a x
  rw [show (0 : ℝ) = 0 * c by simp] at h
  have h' := h.scomp 0 ((hasDerivAt_id (0 : ℝ)).mul_const c)
  rw [one_mul] at h'
  refine HasDerivAt.deriv ?_
  simpa [Function.comp_def, smul_smul] using h'

/-- The derivative of the gradient is additive in the direction. -/
theorem gradientDeriv_add [CompactSpace M] {A b c : Form M} (hA : IsConnection A)
    (hb : IsConnection b) (hc : IsConnection c) :
    P.gradientDeriv π A (b + c) = P.gradientDeriv π A b + P.gradientDeriv π A c := by
  funext a x
  set d : Form M := b + (-1 : ℝ) • c with hd
  have hdc : IsConnection d := hb.add (hc.smul _)
  obtain ⟨L, hL⟩ := exists_norm_gradient_sub_le P π hdc a x
  set Φ : Form M → ℍ[ℝ] := fun v => P.gradient π v a x with hΦ
  set Db := P.gradientDeriv π A b a x
  set Dc := P.gradientDeriv π A c a x
  set Ds := P.gradientDeriv π A (b + c) a x with hDs
  let f : ℝ → ℍ[ℝ] := fun s =>
    Φ (A + s • (2 : ℝ) • b) + Φ (A + s • (2 : ℝ) • c) - (2 : ℝ) • Φ (A + s • (b + c))
  have hf : HasDerivAt f ((2 : ℝ) • Db + (2 : ℝ) • Dc - (2 : ℝ) • Ds) 0 := by
    have h1 := hasDerivAt_gradient_zero P π hA (hb.smul 2) a x
    have h2 := hasDerivAt_gradient_zero P π hA (hc.smul 2) a x
    rw [gradientDeriv_smul P π hA hb] at h1
    rw [gradientDeriv_smul P π hA hc] at h2
    exact (h1.add h2).sub ((hasDerivAt_gradient_zero P π hA (hb.add hc) a x).const_smul (2 : ℝ))
  have hbound : ∀ s : ℝ, ‖f s‖ ≤ 2 * L * s ^ 2 := by
    intro s
    set Q : Form M := A + s • (b + c) with hQ
    have hQc : IsConnection Q := hA.add ((hb.add hc).smul s)
    have h1 := hL Q hQc s
    have h2 := hL Q hQc (-s)
    have e1 : Q + s • d = A + s • (2 : ℝ) • b := by rw [hQ, hd]; module
    have e2 : Q + (-s) • d = A + s • (2 : ℝ) • c := by rw [hQ, hd]; module
    rw [e1] at h1
    rw [e2, neg_sq] at h2
    calc ‖f s‖ = ‖(Φ (A + s • (2 : ℝ) • b) - Φ Q - s • P.gradientDeriv π Q d a x) +
          (Φ (A + s • (2 : ℝ) • c) - Φ Q - (-s) • P.gradientDeriv π Q d a x)‖ := by
            simp only [f, hQ]
            congr 1
            module
      _ ≤ L * s ^ 2 + L * s ^ 2 := norm_add_le_of_le h1 h2
      _ = 2 * L * s ^ 2 := by ring
  have hf0 : HasDerivAt f 0 0 := by
    have h00 : f 0 = 0 := norm_le_zero_iff.1 ((hbound 0).trans_eq (by ring))
    rw [hasDerivAt_iff_isLittleO, h00]
    simp only [sub_zero, smul_zero]
    refine (Asymptotics.IsBigO.of_bound (|2 * L|) (Eventually.of_forall fun s => ?_)).trans_isLittleO
      (Asymptotics.isLittleO_pow_id (n := 2) (by norm_num))
    rw [norm_pow, Real.norm_eq_abs, sq_abs]
    exact (hbound s).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg s))
  have h := hf.unique hf0
  rw [← smul_add, ← smul_sub, smul_eq_zero] at h
  exact (sub_eq_zero.1 (h.resolve_left two_ne_zero)).symm

/-- The Hessian of the perturbed functional is additive on smooth pairs. -/
theorem hessian_add [CompactSpace M] {A : Form M} (hA : IsConnection A) {u v : Pair M}
    (hu : IsSmoothPair u) (hv : IsSmoothPair v) :
    hessian P π A (u + v) = hessian P π A u + hessian P π A v := by
  simp only [hessian, extendedHessian_add e A hu hv, Prod.snd_add,
    gradientDeriv_add P π hA hu.2.2 hv.2.2]
  refine Prod.ext ?_ ?_
  · simp
  · simp only [Prod.snd_add]
    abel

/-- The Hessian of the perturbed functional is homogeneous on smooth pairs. -/
theorem hessian_smul [CompactSpace M] {A : Form M} (hA : IsConnection A) {u : Pair M}
    (hu : IsSmoothPair u) (c : ℝ) : hessian P π A (c • u) = c • hessian P π A u := by
  simp only [hessian, extendedHessian_smul e A hu c, Prod.smul_snd,
    gradientDeriv_smul P π hA hu.2.2, smul_add]
  refine Prod.ext ?_ ?_ <;> simp

end InstantonFloer.Closed
