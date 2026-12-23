/-
Parallel functions of a connection and the lines which they span.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FrameMeanValue
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.UnitPair
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Imaginary
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Solution

/-!
# Parallel functions

A twisted connection which is equivalent to its pull-backs by the group of the twist has parallel
functions: the product of the gauge transformation with the quaternion of the element of the group.
Two elements with anticommuting quaternions give a parallel frame of the imaginary quaternions.
Each of its functions changes at most its sign under the group, so the part of a twisted one-form
along it is twisted.

## Main definitions

* `FurtherProofs.PropertyP.IsParallelFunction e A v`: parallel functions.
* `FurtherProofs.PropertyP.IsParallelLine e A q ε n`: parallel functions with square `-1` which
  the group changes by the signs `ε`.
* `FurtherProofs.PropertyP.partAlong n a`: the part of the one-form `a` along `n`.

## Main results

* `FurtherProofs.PropertyP.IsUnitPair.eq_sum`: the frame of two anticommuting units.
* `FurtherProofs.PropertyP.exists_isParallelLine`: parallel functions from gauge transformations.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {A : ι → M → ℍ[ℝ]} {v w : M → ℍ[ℝ]}

variable (e A) in
/-- The function `v` is parallel for the connection `A`. -/
structure IsParallelFunction (v : M → ℍ[ℝ]) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v
  covDeriv_eq_zero (i : ι) (x : M) : covDeriv e A v i x = 0

namespace IsParallelFunction

theorem frameDeriv_eq (hv : IsParallelFunction e A v) (i : ι) (x : M) :
    frameDeriv e i v x = v x * A i x - A i x * v x := by
  have h := hv.covDeriv_eq_zero i x
  rw [covDeriv, Ring.lie_def] at h
  rw [eq_neg_of_add_eq_zero_left h, neg_sub]

theorem one : IsParallelFunction e A fun _ => (1 : ℍ[ℝ]) where
  contMDiff := contMDiff_const
  covDeriv_eq_zero i x := by
    rw [covDeriv, frameDeriv_fun_const, Ring.lie_def, mul_one, one_mul, sub_self, add_zero]

theorem add (hv : IsParallelFunction e A v) (hw : IsParallelFunction e A w) :
    IsParallelFunction e A fun x => v x + w x where
  contMDiff := hv.contMDiff.add hw.contMDiff
  covDeriv_eq_zero i x := by
    rw [covDeriv, frameDeriv_fun_add e i (hv.contMDiff.mdifferentiable (by simp) x)
      (hw.contMDiff.mdifferentiable (by simp) x), hv.frameDeriv_eq, hw.frameDeriv_eq, Ring.lie_def]
    noncomm_ring

theorem smul (hv : IsParallelFunction e A v) (c : ℝ) :
    IsParallelFunction e A fun x => c • v x where
  contMDiff := (contDiff_const_smul c).comp_contMDiff hv.contMDiff
  covDeriv_eq_zero i x := by
    have h := frameDeriv_clm_apply e i (c • ContinuousLinearMap.id ℝ ℍ[ℝ])
      (hv.contMDiff.mdifferentiable (by simp) x)
    rw [covDeriv, show frameDeriv e i (fun y => c • v y) x = c • frameDeriv e i v x from h,
      hv.frameDeriv_eq, Ring.lie_def, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← smul_add,
      sub_add_sub_cancel, sub_self, smul_zero]

theorem mul (hv : IsParallelFunction e A v) (hw : IsParallelFunction e A w) :
    IsParallelFunction e A fun x => v x * w x where
  contMDiff := contDiff_mul.comp_contMDiff (hv.contMDiff.prodMk_space hw.contMDiff)
  covDeriv_eq_zero i x := by
    rw [covDeriv, frameDeriv_fun_mul e i (hv.contMDiff.mdifferentiable (by simp) x)
      (hw.contMDiff.mdifferentiable (by simp) x), hv.frameDeriv_eq, hw.frameDeriv_eq, Ring.lie_def]
    noncomm_ring

theorem star (hv : IsParallelFunction e A v) (hA : ∀ i x, (A i x).re = 0) :
    IsParallelFunction e A fun x => star (v x) where
  contMDiff := conjugation.contDiff.comp_contMDiff hv.contMDiff
  covDeriv_eq_zero i x := by
    have h := frameDeriv_clm_apply e i conjugation (hv.contMDiff.mdifferentiable (by simp) x)
    rw [covDeriv, show frameDeriv e i (fun y => Star.star (v y)) x = Star.star (frameDeriv e i v x)
      from h, hv.frameDeriv_eq, star_sub, StarMul.star_mul, StarMul.star_mul,
      show Star.star (A i x) = -A i x from Quaternion.star_eq_neg.2 (hA i x), Ring.lie_def]
    noncomm_ring

/-- The derivative of the real part of the product of a parallel function and a function `u` whose
covariant derivative is `z`. -/
theorem frameDeriv_re_mul (hv : IsParallelFunction e A v) {u : M → ℍ[ℝ]} {i : ι} {x : M} {z : ℍ[ℝ]}
    (hu : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) u x)
    (h : frameDeriv e i u x = u x * A i x - A i x * u x + z) :
    frameDeriv e i (fun y => (u y * v y).re) x = (z * v x).re := by
  have h1 := frameDeriv_clm_apply e i realPart (f := fun y => u y * v y)
    (hu.mul (hv.contMDiff.mdifferentiable (by simp) x))
  refine h1.trans ?_
  rw [frameDeriv_fun_mul e i hu (hv.contMDiff.mdifferentiable (by simp) x), hv.frameDeriv_eq, h,
    realPart_apply]
  have h2 : (u x * v x * A i x).re = (A i x * (u x * v x)).re := by
    simp only [Quaternion.re_mul]
    ring
  have h3 : u x * (v x * A i x - A i x * v x) + (u x * A i x - A i x * u x + z) * v x =
      u x * v x * A i x - A i x * (u x * v x) + z * v x := by noncomm_ring
  rw [h3, Quaternion.re_add, Quaternion.re_sub, h2, sub_self, zero_add]

end IsParallelFunction

/-- The quaternions in the frame of two anticommuting units. -/
theorem IsUnitPair.eq_sum {n : Fin 2 → ℍ[ℝ]} (h : IsUnitPair n) (c : ℍ[ℝ]) :
    c = c.re • 1 - (c * n 0).re • n 0 - (c * n 1).re • n 1 -
      (c * (n 0 * n 1)).re • (n 0 * n 1) := by
  obtain ⟨d, hd0, hd1⟩ : ∃ d : Fin 2 → ℍ[ℝ],
      ((d 0).re = 0 ∧ (d 0).imI = 1 ∧ (d 0).imJ = 0 ∧ (d 0).imK = 0) ∧
        (d 1).re = 0 ∧ (d 1).imI = 0 ∧ (d 1).imJ = 1 ∧ (d 1).imK = 0 :=
    ⟨![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩], ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  have hd : IsUnitPair d := by
    refine ⟨fun k => ?_, ?_⟩
    · fin_cases k <;> ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul, hd0, hd1]
    · ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul, hd0, hd1]
  have key : ∀ c : ℍ[ℝ], c = c.re • 1 - (c * d 0).re • d 0 - (c * d 1).re • d 1 -
      (c * (d 0 * d 1)).re • (d 0 * d 1) := fun c => by
    ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      hd0, hd1]
  obtain ⟨p, hp, hpn⟩ := h.exists_conj_eq hd
  have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by rw [hp]; exact one_ne_zero)
  have hn : ∀ k, n k = p * d k * p⁻¹ := fun k => by
    rw [← hpn, mul_assoc, mul_inv_cancel₀ hp0, mul_one]
  have hn2 : n 0 * n 1 = p * (d 0 * d 1) * p⁻¹ := by
    rw [hn, hn]
    calc _ = p * d 0 * (p⁻¹ * p) * d 1 * p⁻¹ := by noncomm_ring
      _ = _ := by rw [inv_mul_cancel₀ hp0]; noncomm_ring
  have hre : ∀ x, (c * (p * x * p⁻¹)).re = (p⁻¹ * c * p * x).re := fun x => by
    rw [← mul_assoc, re_mul_comm, ← mul_assoc, ← mul_assoc]
  have hre1 : (p⁻¹ * c * p).re = c.re := by
    rw [re_mul_comm, ← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
  have h1 : c = p * (p⁻¹ * c * p) * p⁻¹ := by
    calc c = p * p⁻¹ * c * (p * p⁻¹) := by rw [mul_inv_cancel₀ hp0, one_mul, mul_one]
      _ = _ := by noncomm_ring
  rw [hn2, hn, hn, hre, hre, hre]
  conv_lhs => rw [h1, key (p⁻¹ * c * p)]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hre1, mul_one, mul_inv_cancel₀ hp0]

variable {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {ε ε' : G → ℝ} {n n' : M → ℍ[ℝ]}

variable (e A q) in
/-- The function `n` is parallel, its values are square roots of minus one, and the element `g` of
the group changes it by the sign `ε g`. -/
structure IsParallelLine (ε : G → ℝ) (n : M → ℍ[ℝ]) : Prop where
  isParallelFunction : IsParallelFunction e A n
  mul_self (x : M) : n x * n x = -1
  smul_eq (g : G) (x : M) : n (g • x) = ε g • (q g * n x * (q g)⁻¹)

namespace IsParallelLine

/-- The values have norm one. -/
theorem norm_eq_one (hn : IsParallelLine e A q ε n) (x : M) : ‖n x‖ = 1 := by
  have h1 := congrArg norm (hn.mul_self x)
  rw [norm_mul, norm_neg, norm_one] at h1
  nlinarith [norm_nonneg (n x)]

/-- The values are imaginary. -/
theorem re_eq_zero (hn : IsParallelLine e A q ε n) (x : M) : (n x).re = 0 := by
  have h1 : Star.star (n x) = -n x := by
    rw [star_eq_inv_of_norm (hn.norm_eq_one x)]
    exact inv_eq_of_mul_eq_one_left (by rw [neg_mul, hn.mul_self, neg_neg])
  exact Quaternion.star_eq_neg.1 h1

/-- The signs. -/
theorem sq_eq_one [Nonempty M] (ht : IsTwist e q) (hn : IsParallelLine e A q ε n) (g : G) :
    ε g * ε g = 1 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have h1 := hn.norm_eq_one (g • x)
  rw [hn.smul_eq, norm_smul, norm_mul, norm_mul, norm_inv, ht.norm_eq_one, hn.norm_eq_one, one_mul,
    inv_one, mul_one, mul_one, Real.norm_eq_abs] at h1
  rw [← abs_mul_abs_self, h1, one_mul]

/-- The product of anticommuting parallel functions. -/
theorem mul (ht : IsTwist e q) (hn : IsParallelLine e A q ε n) (hn' : IsParallelLine e A q ε' n')
    (h : ∀ x, n x * n' x = -(n' x * n x)) :
    IsParallelLine e A q (fun g => ε g * ε' g) fun x => n x * n' x where
  isParallelFunction := hn.isParallelFunction.mul hn'.isParallelFunction
  mul_self x := by
    calc n x * n' x * (n x * n' x) = n x * (n' x * n x) * n' x := by noncomm_ring
      _ = -(n x * n x * (n' x * n' x)) := by
        rw [← neg_eq_iff_eq_neg.2 (h x)]
        noncomm_ring
      _ = -1 := by rw [hn.mul_self, hn'.mul_self, neg_one_mul, neg_neg]
  smul_eq g x := by
    rw [hn.smul_eq, hn'.smul_eq, smul_mul_smul_comm]
    congr 1
    calc _ = q g * n x * ((q g)⁻¹ * q g) * n' x * (q g)⁻¹ := by noncomm_ring
      _ = _ := by
        rw [inv_mul_cancel₀ (ht.ne_zero g)]
        noncomm_ring

end IsParallelLine

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [Fintype ι]

/-- **The mean value inequality** on a connected manifold with a frame. -/
theorem exists_norm_sub_le [PreconnectedSpace M] (he : IsLocalFrameOn I E ∞ e univ) (x y : M) :
    ∃ C : ℝ, ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : M → F) (B : ℝ), 0 ≤ B →
      MDifferentiable I 𝓘(ℝ, F) f → (∀ i x, ‖frameDeriv e i f x‖ ≤ B) → ‖f x - f y‖ ≤ C * B := by
  let P : M → M → Prop := fun x y => ∃ C : ℝ, ∀ {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : M → F) (B : ℝ), 0 ≤ B → MDifferentiable I 𝓘(ℝ, F) f →
      (∀ i x, ‖frameDeriv e i f x‖ ≤ B) → ‖f x - f y‖ ≤ C * B
  have hsymm : Std.Symm P := ⟨fun x y ⟨C, hC⟩ => ⟨C, fun {F} _ _ f B hB hf h => by
    rw [norm_sub_rev]
    exact hC f B hB hf h⟩⟩
  refine PreconnectedSpace.induction₂ P (fun x => ?_) ⟨fun x y z ⟨C, hC⟩ ⟨D, hD⟩ =>
    ⟨C + D, fun {F} _ _ f B hB hf h => ?_⟩⟩ x y
  · obtain ⟨V, K, C, hV, hxV, hVK, -, -, -, h⟩ := exists_norm_sub_le_of_frameDeriv he isOpen_univ
      (mem_univ x)
    filter_upwards [hV.mem_nhds hxV] with y hy
    exact ⟨C, fun {F} _ _ f B hB hf hf' => h f B hB (fun z _ => hf z) (fun z _ i => hf' i z) x hxV
      y hy⟩
  · rw [add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (f y) _).trans
      (add_le_add (hC f B hB hf h) (hD f B hB hf h))

/-- The norm of a parallel function is constant. -/
theorem IsParallelFunction.norm_eq [PreconnectedSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    (hv : IsParallelFunction e A v) (hA : ∀ i x, (A i x).re = 0) (x y : M) : ‖v x‖ = ‖v y‖ := by
  have h1 : ∀ z, (Star.star (v z) * v z).re = ‖v z‖ * ‖v z‖ := fun z => by
    rw [Quaternion.star_mul_self, Quaternion.re_coe, Quaternion.normSq_eq_norm_mul_self]
  have hs := hv.star hA
  have hf : MDifferentiable I 𝓘(ℝ) fun z => (Star.star (v z) * v z).re :=
    (realPart.contMDiff.comp (contDiff_mul.comp_contMDiff
      (hs.contMDiff.prodMk_space hv.contMDiff))).mdifferentiable (n := ∞) (by simp)
  obtain ⟨C, hC⟩ := exists_norm_sub_le he x y
  have h2 := hC (fun z => (Star.star (v z) * v z).re) 0 le_rfl hf fun i z => by
    rw [hv.frameDeriv_re_mul (hs.contMDiff.mdifferentiable (by simp) z) (z := 0)
      (by rw [hs.frameDeriv_eq, add_zero]), zero_mul, Quaternion.re_zero, norm_zero]
  rw [mul_zero, norm_le_zero_iff, sub_eq_zero, h1, h1] at h2
  exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 h2

/-- The real part of a parallel function is constant. -/
theorem IsParallelFunction.re_eq [PreconnectedSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    (hv : IsParallelFunction e A v) (x y : M) : (v x).re = (v y).re := by
  obtain ⟨C, hC⟩ := exists_norm_sub_le he x y
  have h1 : ∀ i z, frameDeriv e i (fun z => (1 * v z).re) z = 0 := fun i z => by
    rw [hv.frameDeriv_re_mul (u := fun _ => 1) mdifferentiableAt_const (z := 0) (by
      rw [frameDeriv_fun_const]
      simp), zero_mul, Quaternion.re_zero]
  have h2 := hC (fun z => (1 * v z).re) 0 le_rfl
    ((realPart.contMDiff.comp (contDiff_mul.comp_contMDiff
      (contMDiff_const.prodMk_space hv.contMDiff))).mdifferentiable (n := ∞) (by simp))
    fun i z => by rw [h1, norm_zero]
  simpa [sub_eq_zero] using h2

/-- Parallel functions with different signs anticommute. -/
theorem IsParallelLine.anticommute [PreconnectedSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (hn : IsParallelLine e A q ε n) (hn' : IsParallelLine e A q ε' n') {g : G}
    (hg : ε g * ε' g = -1) (x : M) : n x * n' x = -(n' x * n x) := by
  have h1 : (n x * n' x).re = 0 := by
    have h2 := (hn.isParallelFunction.mul hn'.isParallelFunction).re_eq he (g • x) x
    have h3 : n (g • x) * n' (g • x) = (-1 : ℝ) • (q g * (n x * n' x) * (q g)⁻¹) := by
      rw [hn.smul_eq, hn'.smul_eq, smul_mul_smul_comm, hg]
      congr 1
      calc _ = q g * n x * ((q g)⁻¹ * q g) * n' x * (q g)⁻¹ := by noncomm_ring
        _ = _ := by
          rw [inv_mul_cancel₀ (ht.ne_zero g)]
          noncomm_ring
    rw [h3, Quaternion.re_smul, re_mul_comm, ← mul_assoc, inv_mul_cancel₀ (ht.ne_zero g), one_mul,
      smul_eq_mul] at h2
    linarith
  have h2 := hn.re_eq_zero x
  have h3 := hn'.re_eq_zero x
  simp only [Quaternion.re_mul, h2, h3] at h1
  ext <;> simp only [Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, h2, h3] <;>
    linarith

/-- **Parallel functions from gauge transformations.**  If a connection is equivalent to its
pull-back by an element `k` of the group, and the quaternions of the group commute with that of `k`
up to the signs `ε`, not all of them `1`, there is a parallel function with these signs. -/
theorem exists_isParallelLine [PreconnectedSpace M] [Nonempty M] (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) {k g : G} (h : IsGaugeEquivalent e q A fun i x => (q k)⁻¹ * A i x * q k)
    (hε : ∀ g, q g * q k = ε g • (q k * q g)) (hg : ε g = -1) :
    ∃ n, IsParallelLine e A q ε n := by
  obtain ⟨u, hu, huA⟩ := h
  have hk := ht.ne_zero k
  have hn : IsParallelFunction e A fun x => u x * (q k)⁻¹ := by
    refine ⟨contDiff_mul.comp_contMDiff (hu.1.prodMk_space contMDiff_const), fun i x => ?_⟩
    have h1 : frameDeriv e i u x = u x * ((q k)⁻¹ * A i x * q k) - A i x * u x := by
      have h2 : (u x)⁻¹ * A i x * u x + (u x)⁻¹ * frameDeriv e i u x = (q k)⁻¹ * A i x * q k :=
        congrFun (congrFun huA i) x
      rw [← h2, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup hu x), one_mul, one_mul, add_sub_cancel_left]
    rw [covDeriv, frameDeriv_fun_mul e i (hu.1.mdifferentiable (by simp) x)
      mdifferentiableAt_const, frameDeriv_fun_const, mul_zero, zero_add, h1, Ring.lie_def]
    have h3 : u x * ((q k)⁻¹ * A i x * q k) * (q k)⁻¹ = u x * (q k)⁻¹ * A i x := by
      rw [mul_assoc (u x), mul_assoc _ (q k), mul_inv_cancel₀ hk, mul_one, mul_assoc]
    rw [sub_mul, h3]
    noncomm_ring
  have hs : ∀ g x, u (g • x) * (q k)⁻¹ = ε g • (q g * (u x * (q k)⁻¹) * (q g)⁻¹) := fun g x => by
    have h1 : u (g • x) = q g * u x * (q g)⁻¹ := isTwisted_of_mem_gaugeGroup ht hu g x
    have h2 : (q g)⁻¹ * (q k)⁻¹ = ε g • ((q k)⁻¹ * (q g)⁻¹) := by
      have h0 : ε g ≠ 0 := fun h0 => mul_ne_zero (ht.ne_zero g) hk (by rw [hε, h0, zero_smul])
      rw [← mul_inv_rev, ← mul_inv_rev, hε, smul_inv₀, smul_smul, mul_inv_cancel₀ h0, one_smul]
    rw [h1, mul_assoc, h2, mul_smul_comm]
    simp only [mul_assoc]
  have hre : ∀ x, (u x * (q k)⁻¹).re = 0 := fun x => by
    have h1 := hn.re_eq he (g • x) x
    simp only [hs, hg] at h1
    rw [Quaternion.re_smul, re_mul_comm, ← mul_assoc, inv_mul_cancel₀ (ht.ne_zero g), one_mul,
      smul_eq_mul] at h1
    linarith
  refine ⟨_, hn, fun x => ?_, hs⟩
  have h1 : ‖u x * (q k)⁻¹‖ = 1 := by
    rw [norm_mul, norm_inv, hu.2.1, ht.norm_eq_one, inv_one, one_mul]
  have h2 : Star.star (u x * (q k)⁻¹) = -(u x * (q k)⁻¹) := Quaternion.star_eq_neg.2 (hre x)
  have h3 := Quaternion.self_mul_star (u x * (q k)⁻¹)
  rw [h2, Quaternion.normSq_eq_norm_mul_self, h1, mul_one, mul_neg] at h3
  exact neg_eq_iff_eq_neg.1 (by simpa using h3)

/-! ### The parts of one-forms -/

variable {a : ι → M → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [Fintype ι] in
/-- The derivative of the part of a one-form along a parallel function. -/
theorem IsParallelFunction.frameDeriv_re_form (hv : IsParallelFunction e A v)
    (ha : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i)) (i j : ι) (x : M) :
    frameDeriv e i (fun y => (a j y * v y).re) x =
      ((frameDeriv e i (a j) x + ⁅A i x, a j x⁆) * v x).re :=
  hv.frameDeriv_re_mul ((ha j).mdifferentiable (by simp) x) (by
    rw [Ring.lie_def]
    abel)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The divergence of the part of a one-form along a parallel function. -/
theorem IsParallelFunction.sum_frameDeriv_re_form (he : IsLocalFrameOn I E ∞ e univ)
    (hv : IsParallelFunction e A v) (ha : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i)) (x : M) :
    ∑ i, (frameDeriv e i (fun y => (a i y * v y).re) x +
      frameDivergence he i x * (a i x * v x).re) = (covDivergence he A a x * v x).re := by
  rw [covDivergence, Finset.sum_mul, ← realPart_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hv.frameDeriv_re_form ha, realPart_apply]
  simp only [add_mul, smul_mul_assoc, Quaternion.re_add, Quaternion.re_smul, smul_eq_mul]
  ring

/-- Minus the part of the one-form `a` along the function `n` with values of square minus one. -/
def partAlong (n : M → ℍ[ℝ]) (a : ι → M → ℍ[ℝ]) (i : ι) (x : M) : ℍ[ℝ] :=
  (a i x * n x).re • n x

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [Fintype ι] in
/-- The group changes the factor of the part of a twisted one-form by the signs. -/
theorem IsParallelLine.re_mul_smul (ht : IsTwist e q) (hn : IsParallelLine e A q ε n)
    (ha : IsConnection I q a) (i : ι) (g : G) (x : M) :
    (a i (g • x) * n (g • x)).re = ε g * (a i x * n x).re := by
  have h2 : q g * a i x * (q g)⁻¹ * (q g * n x * (q g)⁻¹) = q g * (a i x * n x) * (q g)⁻¹ := by
    calc _ = q g * a i x * ((q g)⁻¹ * q g) * n x * (q g)⁻¹ := by noncomm_ring
      _ = _ := by
        rw [inv_mul_cancel₀ (ht.ne_zero g)]
        noncomm_ring
  rw [(ha i).2.2, hn.smul_eq, mul_smul_comm, h2, Quaternion.re_smul, re_mul_comm, ← mul_assoc,
    inv_mul_cancel₀ (ht.ne_zero g), one_mul, smul_eq_mul]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [Fintype ι] in
/-- The parts of twisted one-forms are twisted. -/
theorem IsParallelLine.isConnection_partAlong [Nonempty M] (ht : IsTwist e q)
    (hn : IsParallelLine e A q ε n) (ha : IsConnection I q a) :
    IsConnection I q (partAlong n a) := fun i => by
  have hnc := hn.isParallelFunction.contMDiff
  have hr : ContMDiff I 𝓘(ℝ) ∞ fun x => (a i x * n x).re :=
    realPart.contMDiff.comp (contDiff_mul.comp_contMDiff ((ha i).1.prodMk_space hnc))
  refine ⟨hr.smul hnc, fun x => ?_, fun g x => ?_⟩
  · rw [partAlong, Quaternion.re_smul, hn.re_eq_zero, smul_zero]
  · rw [partAlong, partAlong, hn.re_mul_smul ht ha, hn.smul_eq, smul_smul, mul_smul_comm,
      smul_mul_assoc]
    congr 1
    linear_combination (a i x * n x).re * hn.sq_eq_one ht g

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [Fintype ι] in
/-- A parallel function remains parallel if multiples of it are added to the connection. -/
theorem IsParallelLine.add_smul (hn : IsParallelLine e A q ε n) (s : ℝ) :
    IsParallelLine e (A + s • partAlong n a) q ε n where
  isParallelFunction := ⟨hn.isParallelFunction.contMDiff, fun i x => by
    have h := hn.isParallelFunction.covDeriv_eq_zero i x
    rw [covDeriv, Ring.lie_def] at h ⊢
    rw [← h]
    simp only [Pi.add_apply, Pi.smul_apply, partAlong, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, add_sub_add_right_eq_sub]⟩
  mul_self := hn.mul_self
  smul_eq := hn.smul_eq

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The curvature of a connection plus a multiple of the part of a one-form along a parallel
function. -/
theorem IsParallelLine.curvature_eq (he : IsLocalFrameOn I E ∞ e univ)
    (hn : IsParallelLine e A q ε n) (hA : IsConnection I q A) (ha : IsConnection I q a) (s : ℝ)
    (i j : ι) (x : M) :
    curvature he (A + s • partAlong n a) i j x =
      curvature he A i j x + (s * (covExtDeriv he A a i j x * n x).re) • n x := by
  have hnc := hn.isParallelFunction.contMDiff
  have hr : ∀ i, ContMDiff I 𝓘(ℝ) ∞ fun x => s * (a i x * n x).re := fun i =>
    (contDiff_const_smul s).comp_contMDiff (realPart.contMDiff.comp
      (contDiff_mul.comp_contMDiff ((ha i).1.prodMk_space hnc)))
  let b : ι → M → ℍ[ℝ] := fun i x => (s * (a i x * n x).re) • n x
  have hb : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (b i) := fun i => (hr i).smul hnc
  have hd : ∀ i j, frameDeriv e i (b j) x =
      (s * ((frameDeriv e i (a j) x + ⁅A i x, a j x⁆) * n x).re) • n x +
        (s * (a j x * n x).re) • (n x * A i x - A i x * n x) := fun i j => by
    have h1 := frameDeriv_fun_bilin e i (ContinuousLinearMap.lsmul ℝ ℝ (E := ℍ[ℝ]))
      ((hr j).mdifferentiable (by simp) x) (hnc.mdifferentiable (by simp) x)
    have h2 := frameDeriv_clm_apply e i (s • ContinuousLinearMap.id ℝ ℝ)
      (f := fun y => (a j y * n y).re) ((realPart.contMDiff.comp (contDiff_mul.comp_contMDiff
        ((ha j).1.prodMk_space hnc))).mdifferentiable (n := ∞) (by simp) x)
    refine h1.trans ?_
    rw [show frameDeriv e i (fun y => s * (a j y * n y).re) x =
      s * frameDeriv e i (fun y => (a j y * n y).re) x from h2,
      hn.isParallelFunction.frameDeriv_re_form fun i => (ha i).1,
      hn.isParallelFunction.frameDeriv_eq]
    rfl
  have h0 : A + s • partAlong n a = A + b := by
    funext i x
    simp only [Pi.add_apply, Pi.smul_apply, partAlong, smul_smul, b]
  have h1 := curvature_add he (A := A) (a := b) (x := x) (fun i => (hA i).1.mdifferentiable
    (by simp) x) (fun i => (hb i).mdifferentiable (by simp) x) i j
  rw [h0]
  refine h1.trans ?_
  have h2 : ∑ k, structureFunction he i j k x • b k x =
      (s * ((∑ k, structureFunction he i j k x • a k x) * n x).re) • n x := by
    rw [Finset.sum_mul, ← realPart_apply, map_sum, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [realPart_apply, smul_mul_assoc, Quaternion.re_smul, smul_smul, smul_eq_mul]
    congr 1
    ring
  have h3 : ⁅b i x, b j x⁆ = 0 := by
    rw [Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (s * _), sub_self]
  have h4 : ∀ i j, ⁅A i x, b j x⁆ =
      -((s * (a j x * n x).re) • (n x * A i x - A i x * n x)) := fun i j => by
    rw [Ring.lie_def, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← smul_neg, neg_sub]
  rw [h3, add_zero, covExtDeriv, extDeriv, hd, hd, h2, covExtDeriv, extDeriv, h4, h4]
  simp only [sub_mul, add_mul, Quaternion.re_sub, Quaternion.re_add]
  module

end FurtherProofs.PropertyP
