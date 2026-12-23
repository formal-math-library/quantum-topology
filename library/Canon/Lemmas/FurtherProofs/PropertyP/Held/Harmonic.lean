/-
The gap of the covariant exterior derivative off the harmonic forms of a twisted bundle.
-/
import Canon.Lemmas.InstantonFloer.ConstantFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.TwistedGap

/-!
# Harmonic forms of a twisted bundle

On a closed framed three-manifold the twisted forms which are harmonic for a connection make a space
of finite dimension, and off this space the covariant exterior derivative is bounded below on the
coclosed forms.

## Main results

* `FurtherProofs.PropertyP.exists_harmonic_near`: coclosed forms are near harmonic ones.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Module FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame PerturbationFamily l2Inner hessian covAdjoint
  starCovCurl loopFreeFamily)

noncomputable section

namespace FurtherProofs.PropertyP

/-- An operator which is bounded below off its kernel of finite dimension is bounded below on the
fixed vectors of a contraction, off the fixed vectors in the kernel. -/
theorem exists_fixed_near {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {T p : F →ₗ[ℝ] F} [FiniteDimensional ℝ (LinearMap.ker T)] {m : ℝ} (hm : 0 < m)
    (hT : ∀ v ∈ (LinearMap.ker T)ᗮ, m * ‖v‖ ≤ ‖T v‖) (hp : ∀ v, ‖p v‖ ≤ ‖v‖) :
    ∃ C > 0, ∃ W : Submodule ℝ F, FiniteDimensional ℝ W ∧ (∀ k ∈ W, T k = 0 ∧ p k = k) ∧
      ∀ u, p u = u → ∃ k ∈ W, ‖k‖ ≤ ‖u‖ ∧ ‖u - k‖ ≤ C * ‖T u‖ := by
  set N := LinearMap.ker T
  set W : Submodule ℝ F := N ⊓ LinearMap.ker (LinearMap.id - p)
  have : FiniteDimensional ℝ W := Submodule.finiteDimensional_inf_left _ _
  have hpW : ∀ k ∈ W, p k = k := fun k hk => (sub_eq_zero.1 (LinearMap.mem_ker.1 hk.2)).symm
  set f : N →ₗ[ℝ] F × W := ((LinearMap.id - p) ∘ₗ N.subtype).prod
    ((W.orthogonalProjectionOnto : F →ₗ[ℝ] W) ∘ₗ N.subtype)
  have hf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot'.2 fun k hk => by
    have h1 : (k : F) ∈ W := ⟨k.2, congrArg Prod.fst hk⟩
    have h2 : W.orthogonalProjectionOnto (k : F) = 0 := congrArg Prod.snd hk
    have h3 := W.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, h1⟩
    have h4 : (k : F) = 0 := congrArg Subtype.val (h3.symm.trans h2)
    exact Subtype.ext h4
  obtain ⟨K, -, hKf⟩ := f.exists_antilipschitzWith hf
  refine ⟨(1 + 2 * K) / m, by positivity, W, this, fun k hk => ⟨hk.1, hpW k hk⟩, fun u hpu =>
    ⟨_, (W.orthogonalProjectionOnto u).2, W.norm_orthogonalProjectionOnto_apply_le u, ?_⟩⟩
  set k : W := W.orthogonalProjectionOnto u
  set u' := u - k
  have hpu' : p u' = u' := by rw [map_sub, hpu, hpW k k.2]
  set n : N := N.orthogonalProjectionOnto u'
  set u'' := u' - n
  have hu'' : m * ‖u''‖ ≤ ‖T u‖ := by
    have h1 := hT u'' (N.sub_starProjection_mem_orthogonal u')
    rwa [map_sub, map_sub, LinearMap.mem_ker.1 n.2, LinearMap.mem_ker.1 k.2.1, sub_zero,
      sub_zero] at h1
  have hn : ‖(n : F)‖ ≤ K * (2 * ‖u''‖) := by
    have h1 := hKf.le_mul_dist n 0
    rw [map_zero, dist_zero_right, dist_zero_right] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    have h2 : (n : F) = u' - u'' := (sub_sub_cancel u' _).symm
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · have h3 : (n : F) - p n = p u'' - u'' := by
        rw [h2, map_sub, hpu']
        abel
      refine le_of_eq_of_le (congrArg norm h3) ((norm_sub_le _ _).trans ?_)
      linarith [hp u'']
    · have h3 : W.orthogonalProjectionOnto u' = 0 :=
        Submodule.orthogonalProjectionOnto_eq_zero_iff.2 (W.sub_starProjection_mem_orthogonal u)
      have h4 : W.orthogonalProjectionOnto (n : F) = -W.orthogonalProjectionOnto u'' := by
        rw [h2, map_sub, h3, zero_sub]
      refine le_of_eq_of_le (congrArg norm h4) ?_
      rw [norm_neg]
      exact (W.norm_orthogonalProjectionOnto_apply_le u'').trans (by linarith [norm_nonneg u''])
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  have h1 : ‖u'‖ ≤ ‖u''‖ + ‖(n : F)‖ := by
    have h2 := norm_add_le u'' (n : F)
    rwa [sub_add_cancel] at h2
  have h3 : (0 : ℝ) ≤ 1 + 2 * K := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hu'' h3]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The gradients of the family without loops vanish. -/
theorem gradient_loopFreeFamily (π : (loopFreeFamily e).Element) (A : Form M) :
    (loopFreeFamily e).gradient π A = 0 := by
  funext a x
  simp [PerturbationFamily.gradient, loopFreeFamily, PerturbationFamily.ofConstant]

/-- The Hessian without perturbation, on forms. -/
theorem hessian_loopFreeFamily (π : (loopFreeFamily e).Element) (γ b : Form M) :
    hessian (loopFreeFamily e) π γ (0, b) = (covAdjoint e γ b, starCovCurl e γ b) := by
  have h0 : ∀ a x, e.deriv a (0 : M → ℍ[ℝ]) x = 0 := fun a x => by
    simp [OrientedFrame.deriv, Pi.zero_def, Manifold.frameDeriv_fun_const]
  refine Prod.ext (add_zero _) (funext fun a => funext fun x => ?_)
  simp [hessian, InstantonFloer.Closed.extendedHessian, InstantonFloer.Closed.covDeriv, h0,
    PerturbationFamily.gradientDeriv, gradient_loopFreeFamily, Ring.lie_def]

/-- On a space of finite dimension the square mean bounds the supremum. -/
theorem exists_norm_toPair_le (W : Submodule ℝ (PairFields e)) [FiniteDimensional ℝ W] :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ k ∈ W, ∀ i x, ‖(toPair k).2 i x‖ ≤ S * ‖k‖ := by
  let L : W →ₗ[ℝ] C(M, Fin 3 → ℍ[ℝ]) :=
    { toFun k := ⟨fun x i => (toPair (k : PairFields e)).2 i x, continuous_pi fun i =>
        ((isSmoothPair_toPair (k : PairFields e)).2.2 i).1.continuous⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact ⟨_, norm_nonneg (LinearMap.toContinuousLinearMap L), fun k hk i x =>
    (norm_le_pi_norm (L ⟨k, hk⟩ x) i).trans (((L ⟨k, hk⟩).norm_coe_le_norm x).trans
      ((LinearMap.toContinuousLinearMap L).le_opNorm ⟨k, hk⟩))⟩

variable [T2Space M] {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- **Coclosed forms are near harmonic ones**, up to the size of the covariant exterior
derivative. -/
theorem exists_harmonic_near [Finite G] (ht : IsTwist e.toFun q) {γ : Form M}
    (hγ : InstantonFloer.Closed.IsConnection γ) :
    ∃ C > 0, ∀ c, IsConnection (𝓡 3) q c → covAdjoint e γ c = 0 → ∃ a, IsConnection (𝓡 3) q a ∧
      covAdjoint e γ a = 0 ∧ starCovCurl e γ a = 0 ∧ (∀ i x, ‖a i x‖ ^ 2 ≤ C * l2Inner e c c) ∧
        l2Inner e (c - a) (c - a) ≤ C * l2Inner e (starCovCurl e γ c) (starCovCurl e γ c) := by
  have := Fintype.ofFinite G
  set T := hessianEnd (loopFreeFamily e) 0 hγ
  have hT := (solvableOperator_hessianEnd (loopFreeFamily e) 0 hγ).toRegularOperator
  obtain ⟨m, hm, hmb⟩ := hT.exists_pos_le_norm_sub_orthogonal 0
  have hker : LinearMap.ker (T - (0 : ℝ) • LinearMap.id) = LinearMap.ker T := by
    rw [zero_smul, sub_zero]
  simp only [zero_smul, sub_zero] at hmb
  have : FiniteDimensional ℝ (LinearMap.ker T) := hker ▸ hT.finiteDimensional_ker_sub 0
  obtain ⟨D, hD, W, hW, hWk, hnear⟩ := exists_fixed_near hm hmb (norm_formMean_le ht)
  obtain ⟨S, hS, hSb⟩ := exists_norm_toPair_le W
  refine ⟨S ^ 2 + D ^ 2, by positivity, fun c hc hco => ?_⟩
  obtain ⟨k, hk, hkc, hck⟩ := hnear (formField e c hc.closed) <| toPair_injective <| by
    rw [toPair_formMean, toPair_formField]
    exact Prod.ext rfl (funext fun i => (hc i).2.2.twistedMean_eq ht.ne_zero)
  have h1 : (0, fun i => twistedMean q ((toPair k).2 i)) = toPair k := by
    rw [← toPair_formMean ht, (hWk k hk).2]
  have h2 : toPair k = (0, (toPair k).2) := Prod.ext (congrArg Prod.fst h1).symm rfl
  have h3 : hessian (loopFreeFamily e) 0 γ (0, (toPair k).2) = 0 := by
    rw [← h2, ← toPair_hessianEnd (hA := hγ), (hWk k hk).1, map_zero]
  rw [hessian_loopFreeFamily] at h3
  refine ⟨(toPair k).2, ?_, congrArg Prod.fst h3, congrArg Prod.snd h3, fun i x => ?_, ?_⟩
  · rw [← congrArg Prod.snd h1]
    exact isConnection_twistedMean ht (isSmoothPair_toPair k).2.2
  · refine (pow_le_pow_left₀ (norm_nonneg _)
      ((hSb k hk i x).trans (mul_le_mul_of_nonneg_left hkc hS)) 2).trans ?_
    rw [mul_pow, norm_sq_formField]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg D)) (l2Inner_self_nonneg _)
  · have h4 : l2Inner e (c - (toPair k).2) (c - (toPair k).2) =
        ‖formField e c hc.closed - k‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq_integral_pairInner, map_sub, toPair_formField, h2]
      simp [InstantonFloer.Closed.pairInner, l2Inner]
    have h5 : ‖T (formField e c hc.closed)‖ ^ 2 =
        l2Inner e (starCovCurl e γ c) (starCovCurl e γ c) := by
      rw [← real_inner_self_eq_norm_sq, inner_eq_integral_pairInner, toPair_hessianEnd,
        toPair_formField, hessian_loopFreeFamily, hco]
      simp [InstantonFloer.Closed.pairInner, l2Inner]
    rw [h4, ← h5]
    refine (pow_le_pow_left₀ (norm_nonneg _) hck 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg S)) (sq_nonneg _)

end FurtherProofs.PropertyP
