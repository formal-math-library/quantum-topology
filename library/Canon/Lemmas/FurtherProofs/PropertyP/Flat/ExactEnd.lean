/-
Closed two-forms which are square integrable and exact far out have no pairing with themselves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.ClosedForm

/-!
# Closed two-forms which are exact far out

A square integrable closed two-form `F` which far out is the exterior derivative of a one-form `a`
is a limit of closed forms `F - d(θ a)` with compact support.  If the product of `a` and `F` is
integrable, then the pairings converge, because `dθ ∧ a` has no pairing with itself.  So if closed
forms with compact support have no pairing with themselves, then `F` has none.

## Main results

* `FurtherProofs.PropertyP.isClosedTwoForm_extDeriv`: exterior derivatives are closed.
* `FurtherProofs.PropertyP.IsClosedTwoForm.integral_eq_zero_of_exact`: forms exact far out.
-/

open Set Manifold Filter Function MeasureTheory
open scoped Manifold ContDiff Topology Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  (he : IsLocalFrameOn I E ∞ e univ) {a : ι → M → ℍ[ℝ]}

/-- The exterior derivative of a one-form multiplied by a function. -/
theorem extDeriv_fun_smul {θ : M → ℝ} {x : M} (hθ : MDifferentiableAt I 𝓘(ℝ) θ x)
    (ha : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (a i) x) (i j : ι) :
    extDeriv he (fun i y => θ y • a i y) i j x = θ x • extDeriv he a i j x +
      (frameDeriv e i θ x • a j x - frameDeriv e j θ x • a i x) := by
  simp only [extDeriv, frameDeriv_fun_smul e _ hθ (ha _), smul_sub, Finset.smul_sum,
    smul_comm (θ x)]
  abel

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M]

/-- **Exterior derivatives are closed.** -/
theorem isClosedTwoForm_extDeriv (ha : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i)) :
    IsClosedTwoForm he (extDeriv he a) := by
  classical
  have hneg : ∀ i j x, extDeriv he a j i x = -extDeriv he a i j x := fun i j x => by
    simp only [extDeriv, structureFunction_neg he i j, neg_smul, Finset.sum_neg_distrib]
    abel
  have hs : ∀ i j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (extDeriv he a i j) := fun i j => by
    have hd : ∀ k l, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (frameDeriv e k (a l)) := fun k l =>
      contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn k)) (ha l)
    exact ((hd i j).sub (hd j i)).sub (ContMDiff.sum fun k _ =>
      (contMDiff_structureFunction he i j k).smul (ha k))
  refine ⟨hs, hneg, fun i j k x => ext_inner_left ℝ fun v => ?_⟩
  -- the components are those of the exterior derivative of a real form
  set L := innerSL ℝ v
  have hL : ∀ {f : M → ℍ[ℝ]} (_ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) m y,
      frameDeriv e m (fun y => L (f y)) y = L (frameDeriv e m f y) := fun hf m y =>
    frameDeriv_clm_apply e m L ((hf y).mdifferentiableAt (by simp))
  have hLa := fun i => L.contMDiff.comp (ha i)
  have h1 : Manifold.extDeriv I (ofFrame he fun i => L ∘ a i) =
      ofComponents he fun i j x => L (extDeriv he a i j x) := funext fun y =>
    eq_of_apply_frame he fun v => by
      have hv : (fun k => e (v k) y) = ![e (v 0) y, e (v 1) y] := by
        funext k
        fin_cases k <;> rfl
      rw [hv, ofComponents_apply he fun i j x => by rw [hneg, map_neg]]
      refine (extDeriv_ofFrame_apply he hLa _ _ y).trans ?_
      rw [extDeriv, map_sub, map_sub, map_sum, ← hL (ha _), ← hL (ha _)]
      simp only [map_smul]
      rfl
  have h2 := congrArg (fun η => η x ![e i x, e j x, e k x])
    (extDeriv_extDeriv (isSmoothForm_ofFrame he hLa))
  rw [h1] at h2
  have h3 := (extDeriv_ofComponents_apply he (F := fun i j x => L (extDeriv he a i j x))
    (fun i j => L.contMDiff.comp (hs i j)) (fun i j x => by rw [hneg, map_neg]) i j k x).symm.trans
      h2
  rw [hL (hs _ _), hL (hs _ _), hL (hs _ _), ← map_add, ← map_add] at h3
  refine (sub_eq_zero.1 h3).trans ?_
  change _ = L _
  simp only [map_sum, map_add, map_smul, smul_eq_mul]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
variable {he} in
/-- The difference of closed forms is closed. -/
theorem IsClosedTwoForm.sub {F F' : ι → ι → M → ℍ[ℝ]} (hF : IsClosedTwoForm he F)
    (hF' : IsClosedTwoForm he F') : IsClosedTwoForm he (F - F') := by
  have hd : ∀ i j k x, frameDeriv e i ((F - F') j k) x =
      frameDeriv e i (F j k) x - frameDeriv e i (F' j k) x := fun i j k x =>
    congrArg (fun L : TangentSpace I x →L[ℝ] ℍ[ℝ] => L (e i x))
      (((hF.contMDiff j k).mdifferentiableAt (x := x) (by simp)).hasMFDerivAt.sub
        ((hF'.contMDiff j k).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  refine ⟨fun i j => (hF.contMDiff i j).sub (hF'.contMDiff i j), fun i j x => ?_,
    fun i j k x => ?_⟩
  · simp only [Pi.sub_apply, hF.neg i j x, hF'.neg i j x]
    abel
  · have h1 := hF.closed i j k x
    have h2 := hF'.closed i j k x
    rw [hd, hd, hd, show ∀ u v w u' v' w' : ℍ[ℝ], u - u' + (v - v') + (w - w') =
      u + v + w - (u' + v' + w') from fun _ _ _ _ _ _ => by abel, h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Pi.sub_apply, smul_sub]
    abel

/-- The product of two one-forms with a common factor vanishes. -/
theorem sum_inner_wedge_eq_zero (u : Fin 4 → ℝ) (a : Fin 4 → ℍ[ℝ]) :
    ∑ i : Fin 3, inner ℝ (u 0 • a i.succ - u i.succ • a 0)
      (u (i + 1).succ • a (i + 2).succ - u (i + 2).succ • a (i + 1).succ) = 0 := by
  have h : ∀ i j, inner ℝ (a i) (a j) = inner ℝ (a j) (a i) := fun i j => real_inner_comm _ _
  simp only [Fin.sum_univ_three, Fin.reduceAdd, Fin.reduceSucc, zero_add, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, h 2 1, h 3 1, h 3 2]
  ring

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- **A square integrable closed two-form which is exact far out** has no pairing with itself, if
this is true for forms with compact support. -/
theorem IsClosedTwoForm.integral_eq_zero_of_exact {e : Fin 4 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) {F : Fin 4 → Fin 4 → M → ℍ[ℝ]} {a : Fin 4 → M → ℍ[ℝ]}
    (hc : ∀ {F' : Fin 4 → Fin 4 → M → ℍ[ℝ]}, IsClosedTwoForm he F' →
      (∀ i j, HasCompactSupport (F' i j)) →
      ∫ x, ∑ i : Fin 3, inner ℝ (F' 0 i.succ x) (F' (i + 1).succ (i + 2).succ x)
        ∂frameVolume e = 0)
    (hF : IsClosedTwoForm he F) (hF2 : ∀ i j, MemLp (F i j) 2 (frameVolume e))
    (ha : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i))
    (haF : Integrable (fun x => (∑ i, ‖a i x‖) * ∑ i, ∑ j, ‖F i j x‖) (frameVolume e))
    {τ : M → ℝ} (hτ : IsExhaustion e τ) {R : ℝ}
    (h : ∀ x, R ≤ τ x → ∀ i j, F i j x = extDeriv he a i j x) :
    ∫ x, ∑ i : Fin 3, inner ℝ (F 0 i.succ x) (F (i + 1).succ (i + 2).succ x) ∂frameVolume e =
      0 := by
  obtain ⟨ψ, C, hC, hψ, -, hb, hb', h0, h1⟩ := hτ.exists_cutoffs
  have hs : ∀ n, ContMDiff I 𝓘(ℝ) ∞ fun x => ψ n (τ x) := fun n => (hb n).contMDiff
  -- the closed forms with compact support
  set P : ℕ → Fin 4 → Fin 4 → M → ℍ[ℝ] := fun n =>
    F - extDeriv he fun i y => (1 - ψ n (τ y)) • a i y with hPdef
  have hP : ∀ n, IsClosedTwoForm he (P n) := fun n => hF.sub (isClosedTwoForm_extDeriv he fun i =>
    (contMDiff_const.sub (hs n)).smul (ha i))
  have hflat : ∀ (n : ℕ) (c : ℝ) x, (∀ᶠ y in 𝓝 x, ψ n (τ y) = c) →
      ∀ i, frameDeriv e i (fun y => ψ n (τ y)) x = 0 := fun n c x hx i => by
    have h2 : (fun y => ψ n (τ y)) =ᶠ[𝓝 x] fun _ => c := hx
    rw [frameDeriv, h2.mfderiv_eq, mfderiv_const]
    rfl
  have hval : ∀ n : ℕ, R ≤ n + 1 → ∀ i j x, P n i j x = ψ n (τ x) • F i j x +
      (frameDeriv e i (fun y => ψ n (τ y)) x • a j x -
        frameDeriv e j (fun y => ψ n (τ y)) x • a i x) := by
    intro n hn i j x
    have hd := ((hs n).mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
    have hθ : ∀ i, frameDeriv e i (fun y => 1 - ψ n (τ y)) x =
        -frameDeriv e i (fun y => ψ n (τ y)) x := fun i =>
      (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x))
        ((hasMFDerivAt_const (1 : ℝ) x).sub hd).mfderiv).trans (zero_sub _)
    have h2 := extDeriv_fun_smul he (θ := fun y => 1 - ψ n (τ y))
      ((hasMFDerivAt_const (1 : ℝ) x).sub hd).mdifferentiableAt
      (fun i => (ha i).mdifferentiableAt (by simp)) i j
    have h3 : P n i j x = F i j x - extDeriv he (fun i y => (1 - ψ n (τ y)) • a i y) i j x := rfl
    rw [h3, h2, hθ, hθ]
    rcases le_or_gt R (τ x) with hx | hx
    · rw [← h x hx i j]
      module
    · have h3 : ∀ᶠ y in 𝓝 x, ψ n (τ y) = 1 := by
        filter_upwards [hτ.contMDiff.continuous.continuousAt.eventually (gt_mem_nhds hx)] with y hy
        exact h1 n _ (hy.le.trans hn)
      rw [hflat n 1 x h3, hflat n 1 x h3, h3.self_of_nhds]
      module
  have hPc : ∀ n : ℕ, R ≤ n + 1 → ∀ i j, HasCompactSupport (P n i j) := fun n hn i j =>
    HasCompactSupport.intro (hτ.isCompact_le (2 * (n + 1))) fun x hx => by
      have h3 : ∀ᶠ y in 𝓝 x, ψ n (τ y) = 0 := by
        filter_upwards [hτ.contMDiff.continuous.continuousAt.eventually
          (lt_mem_nhds (not_le.1 hx))] with y hy
        exact h0 n _ hy.le
      rw [hval n hn, hflat n 0 x h3, hflat n 0 x h3, h3.self_of_nhds]
      simp
  -- they converge to the given form
  obtain ⟨N, hN⟩ := exists_nat_ge R
  have hN' : ∀ᶠ n : ℕ in atTop, R ≤ n + 1 := by
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN.trans (by exact_mod_cast hn.trans n.le_succ)
  set S : M → ℝ := fun x => ∑ i, ‖a i x‖
  set Q : M → ℝ := fun x => ∑ i, ∑ j, ‖F i j x‖
  have hle : ∀ n : ℕ, R ≤ n + 1 → ∀ x, ‖∑ i : Fin 3,
      inner ℝ (P n 0 i.succ x) (P n (i + 1).succ (i + 2).succ x)‖ ≤
        ∑ i : Fin 3, ‖F 0 i.succ x‖ * ‖F (i + 1).succ (i + 2).succ x‖ + 12 * C * (S x * Q x) := by
    intro n hn x
    set u : Fin 4 → ℝ := fun i => frameDeriv e i (fun y => ψ n (τ y)) x
    set B : Fin 4 → Fin 4 → ℍ[ℝ] := fun i j => u i • a j x - u j • a i x with hB
    have hu : ∀ i, |u i| ≤ C := fun i =>
      ((hb' n x).2 i).trans (div_le_self hC (by linarith [n.cast_nonneg (α := ℝ)]))
    have hS : ∀ i, ‖a i x‖ ≤ S x := fun i =>
      Finset.single_le_sum (f := fun i => ‖a i x‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    have hQ : ∀ i j, ‖F i j x‖ ≤ Q x := fun i j =>
      (Finset.single_le_sum (f := fun j => ‖F i j x‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, ‖F i j x‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
    have hBS : ∀ i j, ‖B i j‖ ≤ 2 * C * S x := fun i j => by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, mul_assoc, two_mul]
      exact add_le_add (mul_le_mul (hu i) (hS j) (norm_nonneg _) hC)
        (mul_le_mul (hu j) (hS i) (norm_nonneg _) hC)
    have hBB : ∑ i : Fin 3, inner ℝ (B 0 i.succ) (B (i + 1).succ (i + 2).succ) = 0 :=
      sum_inner_wedge_eq_zero u fun i => a i x
    have hp := (hb' n x).1
    have hv : ∀ i j, P n i j x = ψ n (τ x) • F i j x + B i j := fun i j => hval n hn i j x
    have h3 : ∑ i : Fin 3, inner ℝ (P n 0 i.succ x) (P n (i + 1).succ (i + 2).succ x) =
        ∑ i : Fin 3, (ψ n (τ x) * (ψ n (τ x) *
          inner ℝ (F 0 i.succ x) (F (i + 1).succ (i + 2).succ x)) +
          ψ n (τ x) * (inner ℝ (F 0 i.succ x) (B (i + 1).succ (i + 2).succ) +
            inner ℝ (B 0 i.succ) (F (i + 1).succ (i + 2).succ x))) +
          ∑ i : Fin 3, inner ℝ (B 0 i.succ) (B (i + 1).succ (i + 2).succ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hv, hv]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      ring
    have h4 : ∀ y : ℝ, ‖ψ n (τ x) * y‖ ≤ ‖y‖ := fun y => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hp
    have h5 : ∀ i j k l, ‖inner ℝ (F i j x) (B k l)‖ ≤ 2 * C * (S x * Q x) := fun i j k l =>
      (norm_inner_le_norm _ _).trans ((mul_le_mul (hQ i j) (hBS k l) (norm_nonneg _)
        ((norm_nonneg _).trans (hQ i j))).trans_eq (by ring))
    rw [h3, hBB, add_zero]
    refine (norm_sum_le _ _).trans ?_
    have h6 : 12 * C * (S x * Q x) = ∑ _i : Fin 3, (2 * C * (S x * Q x) + 2 * C * (S x * Q x)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    rw [h6, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => (norm_add_le _ _).trans (add_le_add
      ((h4 _).trans ((h4 _).trans (norm_inner_le_norm _ _))) ((h4 _).trans ((norm_add_le _ _).trans
        (add_le_add (h5 _ _ _ _) ?_))))
    rw [real_inner_comm]
    exact h5 _ _ _ _
  have hlim : Tendsto (fun n => ∫ x, ∑ i : Fin 3,
      inner ℝ (P n 0 i.succ x) (P n (i + 1).succ (i + 2).succ x) ∂frameVolume e) atTop
      (𝓝 (∫ x, ∑ i : Fin 3, inner ℝ (F 0 i.succ x) (F (i + 1).succ (i + 2).succ x)
        ∂frameVolume e)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ∑ i : Fin 3, ‖F 0 i.succ x‖ * ‖F (i + 1).succ (i + 2).succ x‖ +
        12 * C * (S x * Q x))
      (Eventually.of_forall fun n => (continuous_finsetSum _ fun i _ =>
        ((hP n).contMDiff _ _).continuous.inner ((hP n).contMDiff _ _).continuous)
          |>.aestronglyMeasurable) ?_
      ((integrable_finsetSum _ fun i _ => (hF2 _ _).norm.integrable_mul (hF2 _ _).norm).add
        (haF.const_mul _)) ?_
    · filter_upwards [hN'] with n hn
      exact ae_of_all _ (hle n hn)
    · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
      obtain ⟨m, hm⟩ := exists_nat_gt (τ x)
      filter_upwards [hN', eventually_ge_atTop m] with n hn hmn
      have h3 : ∀ᶠ y in 𝓝 x, ψ n (τ y) = 1 := by
        filter_upwards [hτ.contMDiff.continuous.continuousAt.eventually (gt_mem_nhds hm)] with y hy
        exact h1 n _ (hy.le.trans (by exact_mod_cast hmn.trans n.le_succ))
      simp only [hval n hn, hflat n 1 x h3, h3.self_of_nhds, one_smul, zero_smul, sub_zero,
        add_zero]
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [hN'] with n hn
  exact (hc (hP n) (hPc n hn)).symm

end FurtherProofs.PropertyP
