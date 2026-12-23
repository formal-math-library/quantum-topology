/-
The side on which the normal of a Heegaard surface stands over a chart.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.Frame
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LevelPlane
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slide.SlidScalar
import Canon.Lemmas.FurtherProofs.KuperbergFramed.RotationRatio

/-!
# The orientation of a chart of the surface

The sign of `normalDet` tells whether the two coordinate directions of a plane chart of the surface
and its normal form a positive frame. It is the same for all framings.

## Main results

* `normalDet_mul_pos`: the sign for two framings.
* `normalDet_polarMap_pos_or`: the sign on a ring.
-/

open Set Filter Metric Kuperberg Manifold Manifold3.KKT
open scoped Manifold ContDiff Topology Real ComplexConjugate

namespace FurtherProofs.KuperbergFramed

/-- A sum of three squares vanishes only if all vanish. -/
theorem eq_zero_of_sq_add_sq_add_sq {n : Fin 3 → ℝ} (h : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 0)
    (i : Fin 3) : n i = 0 :=
  pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (n i)).1
    ((Fin.sum_univ_three _).trans h) i (Finset.mem_univ i))

/-- The product of two vectors is a multiple of every vector orthogonal to both. -/
theorem cross_mul_eq_of_orthogonal {n v w : Fin 3 → ℝ}
    (e1 : n 0 * v 0 + n 1 * v 1 + n 2 * v 2 = 0) (e2 : n 0 * w 0 + n 1 * w 1 + n 2 * w 2 = 0)
    {d : ℝ} (hd : d = n 0 * (v 1 * w 2 - v 2 * w 1) - n 1 * (v 0 * w 2 - v 2 * w 0) +
      n 2 * (v 0 * w 1 - v 1 * w 0)) :
    (v 1 * w 2 - v 2 * w 1) * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) = d * n 0 ∧
      -(v 0 * w 2 - v 2 * w 0) * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) = d * n 1 ∧
      (v 0 * w 1 - v 1 * w 0) * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) = d * n 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [hd]
  · linear_combination (n 1 * w 2 - n 2 * w 1) * e1 + (n 2 * v 1 - n 1 * v 2) * e2
  · linear_combination (n 2 * w 0 - n 0 * w 2) * e1 + (n 0 * v 2 - n 2 * v 0) * e2
  · linear_combination (n 0 * w 1 - n 1 * w 0) * e1 + (n 1 * v 0 - n 0 * v 1) * e2

/-- The determinant of a row, orthogonal to two columns, and these columns, before and after a
linear map. -/
theorem det_mul_eq_of_orthogonal {t : Fin 3 → Fin 3 → ℝ} {n n' v v' w w' : Fin 3 → ℝ}
    (hn : ∀ i, n i = t 0 i * n' 0 + t 1 i * n' 1 + t 2 i * n' 2)
    (hv : ∀ k, v' k = t k 0 * v 0 + t k 1 * v 1 + t k 2 * v 2)
    (hw : ∀ k, w' k = t k 0 * w 0 + t k 1 * w 1 + t k 2 * w 2)
    (e1 : n' 0 * v' 0 + n' 1 * v' 1 + n' 2 * v' 2 = 0)
    (e2 : n' 0 * w' 0 + n' 1 * w' 1 + n' 2 * w' 2 = 0) :
    (t 0 0 * (t 1 1 * t 2 2 - t 1 2 * t 2 1) - t 0 1 * (t 1 0 * t 2 2 - t 1 2 * t 2 0) +
        t 0 2 * (t 1 0 * t 2 1 - t 1 1 * t 2 0)) * (n' 0 ^ 2 + n' 1 ^ 2 + n' 2 ^ 2) *
      (n 0 * (v 1 * w 2 - v 2 * w 1) - n 1 * (v 0 * w 2 - v 2 * w 0) +
        n 2 * (v 0 * w 1 - v 1 * w 0)) =
    (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * (n' 0 * (v' 1 * w' 2 - v' 2 * w' 1) -
      n' 1 * (v' 0 * w' 2 - v' 2 * w' 0) + n' 2 * (v' 0 * w' 1 - v' 1 * w' 0)) := by
  set D := t 0 0 * (t 1 1 * t 2 2 - t 1 2 * t 2 1) - t 0 1 * (t 1 0 * t 2 2 - t 1 2 * t 2 0) +
    t 0 2 * (t 1 0 * t 2 1 - t 1 1 * t 2 0) with hD
  have s0 : t 0 0 * (v' 1 * w' 2 - v' 2 * w' 1) - t 1 0 * (v' 0 * w' 2 - v' 2 * w' 0) +
      t 2 0 * (v' 0 * w' 1 - v' 1 * w' 0) = D * (v 1 * w 2 - v 2 * w 1) := by
    simp only [hv, hw, hD]
    ring
  have s1 : t 0 1 * (v' 1 * w' 2 - v' 2 * w' 1) - t 1 1 * (v' 0 * w' 2 - v' 2 * w' 0) +
      t 2 1 * (v' 0 * w' 1 - v' 1 * w' 0) = -D * (v 0 * w 2 - v 2 * w 0) := by
    simp only [hv, hw, hD]
    ring
  have s2 : t 0 2 * (v' 1 * w' 2 - v' 2 * w' 1) - t 1 2 * (v' 0 * w' 2 - v' 2 * w' 0) +
      t 2 2 * (v' 0 * w' 1 - v' 1 * w' 0) = D * (v 0 * w 1 - v 1 * w 0) := by
    simp only [hv, hw, hD]
    ring
  set d := n' 0 * (v' 1 * w' 2 - v' 2 * w' 1) - n' 1 * (v' 0 * w' 2 - v' 2 * w' 0) +
    n' 2 * (v' 0 * w' 1 - v' 1 * w' 0) with hd
  obtain ⟨a0, a1, a2⟩ := cross_mul_eq_of_orthogonal e1 e2 hd
  set N := n' 0 ^ 2 + n' 1 ^ 2 + n' 2 ^ 2
  have b0 : D * (v 1 * w 2 - v 2 * w 1) * N = d * n 0 := by
    rw [← s0, hn]
    linear_combination t 0 0 * a0 + t 1 0 * a1 + t 2 0 * a2
  have b1 : -D * (v 0 * w 2 - v 2 * w 0) * N = d * n 1 := by
    rw [← s1, hn]
    linear_combination t 0 1 * a0 + t 1 1 * a1 + t 2 1 * a2
  have b2 : D * (v 0 * w 1 - v 1 * w 0) * N = d * n 2 := by
    rw [← s2, hn]
    linear_combination t 0 2 * a0 + t 1 2 * a1 + t 2 2 * a2
  linear_combination n 0 * b0 + n 1 * b1 + n 2 * b2

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {G : ℂ → M}
  {F F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {z : ℂ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The images of vectors of the plane are orthogonal to the normal. -/
theorem sum_frameImage_mul_frameGradient_at (hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h (G z))
    (hG : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) G z) (h0 : ∀ᶠ w in 𝓝 z, h (G w) = 0) (w : ℂ) :
    ∑ i, frameImage F G w z i * frameGradient F h (G z) i = 0 := by
  refine (mfderiv_eq_sum_frameGradient F h (G z) _).symm.trans ?_
  have h1 := mfderiv_comp z hh hG
  rw [Filter.EventuallyEq.mfderiv_eq (f₁ := h ∘ G) (f := fun _ => (0 : ℝ)) h0, mfderiv_const] at h1
  exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L w) h1).symm

omit [IsManifold (𝓡 3) ∞ M] in
/-- The coordinate directions and the normal are independent. -/
theorem normalDet_ne_zero (hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h (G z))
    (hG : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) G z)
    (hGi : Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) G z)) (h0 : ∀ᶠ w in 𝓝 z, h (G w) = 0)
    (hreg : ∃ i, frameGradient F h (G z) i ≠ 0) : normalDet F h G z ≠ 0 := by
  intro hd
  have h1 := sum_frameImage_mul_frameGradient_at (F := F) hh hG h0 1
  have h2 := sum_frameImage_mul_frameGradient_at (F := F) hh hG h0 Complex.I
  rw [Fin.sum_univ_three] at h1 h2
  let L : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (F (G z)).symm.toLinearMap ∘ₗ (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) G z).toLinearMap
  have hL : Function.Injective L := (F (G z)).symm.injective.comp hGi
  have hV : frameImage F G 1 z = L 1 := rfl
  have hW : frameImage F G Complex.I z = L Complex.I := rfl
  have hcross : ∀ k l : Fin 3, L 1 k * L Complex.I l - L 1 l * L Complex.I k = 0 := by
    obtain ⟨a0, a1, a2⟩ := cross_mul_eq_of_orthogonal (n := fun i => frameGradient F h (G z) i)
      (v := fun i => frameImage F G 1 z i) (w := fun i => frameImage F G Complex.I z i)
      (by linarith) (by linarith) hd.symm
    have hN : frameGradient F h (G z) 0 ^ 2 + frameGradient F h (G z) 1 ^ 2 +
        frameGradient F h (G z) 2 ^ 2 ≠ 0 := fun h3 => by
      obtain ⟨i, hi⟩ := hreg
      exact hi (eq_zero_of_sq_add_sq_add_sq h3 i)
    rw [zero_mul] at a0 a1 a2
    have c0 := (mul_eq_zero.1 a0).resolve_right hN
    have c1 := (mul_eq_zero.1 a1).resolve_right hN
    have c2 := (mul_eq_zero.1 a2).resolve_right hN
    beta_reduce at c0 c1 c2
    rw [hV, hW] at c0 c1 c2
    intro k l
    fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linarith
  have hV0 : L 1 ≠ 0 := fun h => one_ne_zero (hL (h.trans (map_zero L).symm))
  obtain ⟨k, hk⟩ : ∃ k, L 1 k ≠ 0 := by
    by_contra! h
    exact hV0 (by ext i; exact h i)
  have h3 : L 1 k • Complex.I - L Complex.I k • (1 : ℂ) = 0 := hL (by
    rw [map_sub, map_smul, map_smul, map_zero]
    ext l
    simpa [mul_comm] using hcross k l)
  have h4 := congrArg Complex.im h3
  simp [hk] at h4

/-- **The orientation of a chart is the same for all framings.** -/
theorem normalDet_mul_pos (hF : IsFraming o F) (hF' : IsFraming o F')
    (hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h (G z)) (hG : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) G z)
    (h0 : ∀ᶠ w in 𝓝 z, h (G w) = 0) (hd : normalDet F h G z ≠ 0) :
    0 < normalDet F h G z * normalDet F' h G z := by
  have hdet := det_frameRatio_pos (hF'.2 (G z)) (hF.2 (G z))
  set T := frameRatio F' F (G z) with hT
  have hcol : ∀ (V : EuclideanSpace ℝ (Fin 3)) (k : Fin 3),
      T V k = T (EuclideanSpace.single 0 1) k * V 0 + T (EuclideanSpace.single 1 1) k * V 1 +
        T (EuclideanSpace.single 2 1) k * V 2 := fun V k => by
    have h1 : V = V 0 • EuclideanSpace.single 0 1 + V 1 • EuclideanSpace.single 1 1 +
        V 2 • EuclideanSpace.single 2 1 := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [h1]
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have himage : ∀ (w : ℂ), frameImage F' G w z = T (frameImage F G w z) := fun w =>
    (congrArg (F' (G z)).symm ((F (G z)).apply_symm_apply _)).symm
  have horth := sum_frameImage_mul_frameGradient_at (F := F') hh hG h0
  have hgrad : ∀ i, frameGradient F h (G z) i =
      T (EuclideanSpace.single i 1) 0 * frameGradient F' h (G z) 0 +
        T (EuclideanSpace.single i 1) 1 * frameGradient F' h (G z) 1 +
          T (EuclideanSpace.single i 1) 2 * frameGradient F' h (G z) 2 := fun i =>
    (mfderiv_eq_sum_frameGradient F' h (G z) (F (G z) (EuclideanSpace.single i 1))).trans
      (Fin.sum_univ_three _)
  have hsum : ∀ w : ℂ, frameGradient F' h (G z) 0 * frameImage F' G w z 0 +
      frameGradient F' h (G z) 1 * frameImage F' G w z 1 +
        frameGradient F' h (G z) 2 * frameImage F' G w z 2 = 0 := fun w => by
    have h1 := horth w
    rw [Fin.sum_univ_three] at h1
    linarith
  have key := det_mul_eq_of_orthogonal (t := fun k i => T (EuclideanSpace.single i 1) k)
    (n := fun i => frameGradient F h (G z) i) (n' := fun i => frameGradient F' h (G z) i)
    (v := fun i => frameImage F G 1 z i) (v' := fun i => frameImage F' G 1 z i)
    (w := fun i => frameImage F G Complex.I z i) (w' := fun i => frameImage F' G Complex.I z i)
    hgrad (fun k => (congrArg (· k) (himage 1)).trans (hcol _ k))
    (fun k => (congrArg (· k) (himage Complex.I)).trans (hcol _ k)) (hsum 1) (hsum Complex.I)
  have hD : T.det = T (EuclideanSpace.single 0 1) 0 * (T (EuclideanSpace.single 1 1) 1 *
        T (EuclideanSpace.single 2 1) 2 - T (EuclideanSpace.single 2 1) 1 *
        T (EuclideanSpace.single 1 1) 2) - T (EuclideanSpace.single 1 1) 0 *
        (T (EuclideanSpace.single 0 1) 1 * T (EuclideanSpace.single 2 1) 2 -
        T (EuclideanSpace.single 2 1) 1 * T (EuclideanSpace.single 0 1) 2) +
        T (EuclideanSpace.single 2 1) 0 * (T (EuclideanSpace.single 0 1) 1 *
        T (EuclideanSpace.single 1 1) 2 - T (EuclideanSpace.single 1 1) 1 *
        T (EuclideanSpace.single 0 1) 2) := by
    rw [det_eq_basis_det, Module.Basis.det_apply, Matrix.det_fin_three]
    have h1 : ∀ i k : Fin 3, (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.repr
        (T (EuclideanSpace.single i 1)) k = T (EuclideanSpace.single i 1) k := fun i k => rfl
    simp only [Module.Basis.toMatrix_apply, h1]
    ring
  beta_reduce at key
  rw [← hD] at key
  set N' := frameGradient F' h (G z) 0 ^ 2 + frameGradient F' h (G z) 1 ^ 2 +
    frameGradient F' h (G z) 2 ^ 2 with hN'
  set N := frameGradient F h (G z) 0 ^ 2 + frameGradient F h (G z) 1 ^ 2 +
    frameGradient F h (G z) 2 ^ 2 with hN
  change T.det * N' * normalDet F h G z = N * normalDet F' h G z at key
  have hN0 : 0 ≤ N := by positivity
  have hN'0 : 0 < N' := by
    refine (show 0 ≤ N' by positivity).lt_of_ne fun h1 => hd ?_
    have h2 := eq_zero_of_sq_add_sq_add_sq h1.symm
    have h3 : ∀ i, frameGradient F h (G z) i = 0 := fun i => by
      rw [hgrad, h2, h2, h2]
      ring
    rw [normalDet, h3, h3, h3]
    ring
  refine pos_of_mul_pos_right (a := N) ?_ hN0
  have h1 : N * (normalDet F h G z * normalDet F' h G z) =
      T.det * N' * (normalDet F h G z * normalDet F h G z) := by
    linear_combination (-normalDet F h G z) * key
  rw [h1]
  exact mul_pos (mul_pos hdet hN'0) (mul_self_pos.2 hd)

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The orientation of the reflected chart.** -/
theorem normalDet_reflect {K : ℂ → M} (hK : ∀ w, K w = G (-conj w))
    (hG : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) G (-conj z)) :
    normalDet F h K z = -normalDet F h G (-conj z) := by
  have hq : HasFDerivAt (fun w : ℂ => -conj w) (-(Complex.conjCLE : ℂ →L[ℝ] ℂ)) z :=
    Complex.conjCLE.hasFDerivAt.neg
  have h1 := frameImage_comp (F := F) (q := fun w => -conj w) hG hq (.of_forall hK)
  have h2 : frameImage F K 1 z = -frameImage F G 1 (-conj z) := by
    rw [h1, show (-(Complex.conjCLE : ℂ →L[ℝ] ℂ)) 1 = (-1 : ℝ) • (1 : ℂ) by simp, frameImage_smul,
      neg_one_smul]
  have h3 : frameImage F K Complex.I z = frameImage F G Complex.I (-conj z) := by
    rw [h1]
    congr 1
    simp
  rw [normalDet, normalDet, h2, h3, hK]
  simp only [PiLp.neg_apply]
  ring

/-- **The sign is constant on a ring**: one of the two directions of the angle is positive for all
framings. -/
theorem normalDet_polarMap_pos_or {κ : ℂ → M} (hF : IsFraming o F)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → ∃ i, frameGradient F h p i ≠ 0)
    (hκ : IsLevelPlane h slideRing κ) :
    (∀ F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p, IsFraming o F' →
      ∀ w : ℂ, w.im ∈ Ioo (-Real.log 5) (Real.log (3 / 2)) → 0 < normalDet F' h (polarMap κ) w) ∨
    ∀ F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p, IsFraming o F' →
      ∀ w : ℂ, w.im ∈ Ioo (-Real.log 5) (Real.log (3 / 2)) →
        0 < normalDet F' h (polarMap fun v => κ (conj v)) w := by
  set S : Set ℂ := {w | w.im ∈ Ioo (-Real.log 5) (Real.log (3 / 2))}
  have hSo : IsOpen S := isOpen_Ioo.preimage Complex.continuous_im
  have hSc : Convex ℝ S := (convex_Ioo _ _).is_linear_preimage Complex.imLm.isLinear
  have hG : ∀ w ∈ S, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (polarMap κ) w ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (polarMap κ) w) := fun w hw => by
    have h1 := (exp_I_mul_mem_slideRing hw).1
    exact injective_mfderiv_polarMap (hκ.contMDiffOn.contMDiffAt (hκ.isOpen.mem_nhds h1))
      (hκ.injective_mfderiv _ h1)
  have h0 : ∀ w ∈ S, h (polarMap κ w) = 0 := fun w hw =>
    hκ.apply_eq_zero _ (exp_I_mul_mem_slideRing hw).1
  have hne : ∀ w ∈ S, normalDet F h (polarMap κ) w ≠ 0 := fun w hw =>
    normalDet_ne_zero (hh.mdifferentiableAt (by simp)) ((hG w hw).1.mdifferentiableAt (by simp))
      (hG w hw).2 (by filter_upwards [hSo.mem_nhds hw] with w' hw' using h0 w' hw')
      (hreg _ (h0 w hw))
  have hc : ContinuousOn (normalDet F h (polarMap κ)) S := fun w hw => by
    have h1 : ∀ (x : ℂ) (i : Fin 3), ContinuousAt (fun w => frameImage F (polarMap κ) x w i) w :=
      fun x i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp
        (continuousAt_frameImage hF ((hG w hw).1.of_le (by simp)) x)
    have h2 : ∀ i : Fin 3, ContinuousAt (fun w => frameGradient F h (polarMap κ w) i) w := fun i =>
      (continuous_frameGradient hF hh i).continuousAt.comp (hG w hw).1.continuousAt
    have h3 := h1 1
    have h4 := h1 Complex.I
    unfold normalDet
    fun_prop
  have hmul : ∀ F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p,
      IsFraming o F' → ∀ w ∈ S,
        0 < normalDet F h (polarMap κ) w * normalDet F' h (polarMap κ) w := fun F' hF' w hw =>
    normalDet_mul_pos hF hF' (hh.mdifferentiableAt (by simp))
      ((hG w hw).1.mdifferentiableAt (by simp))
      (by filter_upwards [hSo.mem_nhds hw] with w' hw' using h0 w' hw') (hne w hw)
  have hsign : (∀ w ∈ S, 0 < normalDet F h (polarMap κ) w) ∨
      ∀ w ∈ S, normalDet F h (polarMap κ) w < 0 := by
    by_contra! hab
    obtain ⟨⟨a, ha, ha0⟩, b, hb, hb0⟩ := hab
    obtain ⟨c, hcS, hc0⟩ := hSc.isPreconnected.intermediate_value ha hb hc ⟨ha0, hb0⟩
    exact hne c hcS hc0
  refine hsign.imp (fun hs F' hF' w hw => pos_of_mul_pos_right (hmul F' hF' w hw) (hs w hw).le)
    fun hs F' hF' w hw => ?_
  have hw' : -conj w ∈ S := by
    show (-conj w).im ∈ Ioo (-Real.log 5) (Real.log (3 / 2))
    rwa [Complex.neg_im, Complex.conj_im, neg_neg]
  rw [normalDet_reflect (G := polarMap κ) (fun w => ?_) ((hG _ hw').1.mdifferentiableAt (by simp)),
    neg_pos]
  · exact neg_of_mul_pos_right (hmul F' hF' _ hw') (hs _ hw').le
  · rw [polarMap, polarMap, ← Complex.exp_conj]
    simp

end FurtherProofs.KuperbergFramed
