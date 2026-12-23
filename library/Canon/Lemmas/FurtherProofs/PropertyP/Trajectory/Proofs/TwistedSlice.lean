/-
The slice at a twisted critical point.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CoulombSlice
import Canon.Lemmas.InstantonFloer.Closed.HolonomyFrameBounds
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.MeanOperators
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.TwistedDecay

/-!
# The slice at a twisted critical point

A twisted connection near a twisted critical point is carried by a twisted gauge transformation into
the slice at this point.  The equation of the gauge transformation is that of the trivial bundle.
The mean over the group commutes with it, so it may be solved among the twisted functions.

## Main results

* `FurtherProofs.PropertyP.exists_twisted_coulombGauge`: the slice.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter Manifold MeasureTheory Module FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame PerturbationFamily vectorField covAdjoint)

noncomputable section

namespace FurtherProofs.PropertyP

section Algebra

variable {M G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {f : M → ℍ[ℝ]}

/-- The conjugate of a twisted function. -/
theorem IsTwisted.star (hq : ∀ g, ‖q g‖ = 1) (hf : IsTwisted q f) :
    IsTwisted q fun x => Star.star (f x) := fun g x => by
  have h1 : (q g)⁻¹ = Star.star (q g) := inv_eq_of_mul_eq_one_left (by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hq g]
    simp)
  simp only [hf g x, h1, star_mul, star_star, mul_assoc]

/-- Constant real functions are twisted. -/
theorem isTwisted_one (hq : ∀ g, q g ≠ 0) : IsTwisted q fun _ : M => (1 : ℍ[ℝ]) := fun g x => by
  rw [mul_one, mul_inv_cancel₀ (hq g)]

end Algebra

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {α : Form M}

/-- The nonlinear part of the equation of the slice is twisted. -/
theorem isTwisted_coulombTerm (ht : IsTwist e.toFun q) (hα : IsConnection (𝓡 3) q α) {a : Form M}
    (ha : IsConnection (𝓡 3) q a) {u : M → ℍ[ℝ]} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u)
    (huq : IsTwisted q u) (i : Fin 3) : IsTwisted q (coulombTerm e α a u i) := by
  have h1 : IsTwisted q fun x => 1 + u x := (isTwisted_one ht.ne_zero).add huq
  have h2 : IsTwisted q (InstantonFloer.Closed.covDeriv e α u i) :=
    (huq.frameDeriv ht (hu.mdifferentiable (by simp)) i).add ((hα i).2.2.lie ht.ne_zero huq)
  have h3 : IsTwisted q fun x => star (u x) * InstantonFloer.Closed.covDeriv e α u i x +
      star (1 + u x) * (a i x * (1 + u x)) :=
    ((huq.star ht.norm_eq_one).mul ht.ne_zero h2).add
      ((h1.star ht.norm_eq_one).mul ht.ne_zero ((ha i).2.2.mul ht.ne_zero h1))
  exact (h3.sub (h3.star ht.norm_eq_one)).smul (w := fun _ => 1 / 2) fun _ _ => rfl

omit [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Half the squared norm of a twisted function is twisted. -/
theorem isTwisted_halfReSq (hq : ∀ g, ‖q g‖ = 1) {u : M → ℍ[ℝ]} (hu : IsTwisted q u) :
    IsTwisted q (halfReSq u) := by
  have h0 : ∀ g, q g ≠ 0 := fun g => norm_ne_zero_iff.1 (by simp [hq g])
  have h1 : IsTwisted q fun x => star (u x) * u x := (hu.star hq).mul h0 hu
  have h2 : IsTwisted q fun x => (1 / 2 : ℝ) • (star (u x) * u x - star (star (u x) * u x)) :=
    (h1.sub (h1.star hq)).smul (w := fun _ => 1 / 2) fun _ _ => rfl
  exact (h1.sub h2).smul (w := fun _ => 1 / 2) fun _ _ => rfl

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {P : PerturbationFamily e} {π : P.Element}

/-- **The equation of the slice has small twisted solutions.** -/
theorem exists_twisted_coulombSolution [Finite G] (ht : IsTwist e.toFun q)
    (hα : IsConnection (𝓡 3) q α) (hα0 : vectorField P π α = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ a, IsConnection (𝓡 3) q a → (∀ i, jetNorm e.toFun 3 (a i) ≤ ρ) →
      ∃ u v, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u ∧ IsTwisted q u ∧
        ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v ∧
        (∀ x, (v x).re = 0) ∧ (∀ x, u x = -v x - halfReCLM (starMulCLM (u x) (u x))) ∧
        covAdjoint e α (InstantonFloer.Closed.covDeriv e α v) =
          covAdjoint e α (coulombTerm e α a u) ∧
        jetNorm e.toFun 4 u ≤ ε ∧ jetNorm e.toFun 4 v ≤ ε ∧
        ∑ i, jetNorm e.toFun 3 (coulombTerm e α a u i) ≤ ε := by
  have := Fintype.ofFinite G
  have hαc := hα.closed
  obtain ⟨S, hS, hSsub, hSgain, K, hK, hKb⟩ := exists_coclosing P π ⟨hαc, hα0⟩
  have hSs := fun W hW => (hS W hW).1
  obtain ⟨Cs, hCs, hCsb⟩ := hSgain 3 (by norm_num)
  obtain ⟨C₂, hC₂, hC₂b⟩ := exists_jetNorm_coulombTerm_le (e := e) hαc (m := 3) (by norm_num)
  obtain ⟨L₁, hL₁, hlip⟩ := exists_coulombStep_sub_le hαc hSs hSsub hCs hCsb
  obtain ⟨L₂, hL₂, hgrow⟩ := exists_coulombStep_growth hαc hSs hK hKb
  -- the constants
  set L := L₁ + L₂
  set X := (1 + Cs) * (C₂ * 5)
  have hL : 0 ≤ L := by positivity
  have hX : 0 ≤ X := by positivity
  set r := min (1 / 2) (min (1 / (2 * (L + 1))) (ε / (X + 1)))
  have hrε : r ≤ ε :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (div_le_self hε.le (by linarith))
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1 / 2 := min_le_left _ _
  have hrL : L * r ≤ 1 / 2 := by
    have h := (min_le_right (1 / 2 : ℝ) _).trans (min_le_left (1 / (2 * (L + 1))) (ε / (X + 1)))
    calc L * r ≤ L * (1 / (2 * (L + 1))) := mul_le_mul_of_nonneg_left h hL
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have hrX : X * r ≤ ε := by
    have h := (min_le_right (1 / 2 : ℝ) _).trans (min_le_right (1 / (2 * (L + 1))) (ε / (X + 1)))
    calc X * r ≤ X * (ε / (X + 1)) := mul_le_mul_of_nonneg_left h hX
      _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  set s := r / (2 * (Cs * C₂ + 1))
  have hs : 0 < s := by positivity
  have hsr : s ≤ r := div_le_self hr.le (by nlinarith [mul_nonneg hCs hC₂])
  have hs2 : Cs * C₂ * s ≤ r / 2 := by
    rw [show r / 2 = (Cs * C₂ + 1) * s by simp only [s]; field_simp]
    nlinarith
  refine ⟨s / 3, by positivity, fun a ha hnear => ?_⟩
  have has : ∑ i, jetNorm e.toFun 3 (a i) ≤ s :=
    (Finset.sum_le_sum fun i _ => hnear i).trans_eq (by simp; ring)
  have ha0 : 0 ≤ ∑ i, jetNorm e.toFun 3 (a i) := Finset.sum_nonneg fun i _ => jetNorm_nonneg _ _
  set W := coulombTerm e α a
  have hW : ∀ {u}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u → InstantonFloer.Closed.IsConnection (W u) :=
    fun hu => isConnection_coulombTerm hαc ha.closed hu
  -- the equation on the means
  have hm : ∀ {u : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (twistedMean q u) := fun hu => ht.contMDiff_twistedMean hu
  have hmle : ∀ k {u : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u →
      jetNorm e.toFun k (twistedMean q u) ≤ jetNorm e.toFun k u := fun k _ hu =>
    ht.jetNorm_twistedMean_le e.isFrame k hu
  have hmsub : ∀ u v : M → ℍ[ℝ], twistedMean q u - twistedMean q v = twistedMean q (u - v) :=
    fun u v => by
      have h1 := twistedMean_add (q := q) (u - v) v
      simp only [Pi.sub_apply, sub_add_cancel] at h1
      exact sub_eq_of_eq_add (h1.trans rfl)
  have hΦ : ∀ {u : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (coulombStep e S α a u) := fun hu =>
    ((hSs _ (hW hu)).neg).sub (contMDiff_halfReSq hu)
  have hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (0 : M → ℍ[ℝ]) := contMDiff_const
  have hz0 : ∀ j, jetNorm e.toFun j (0 : M → ℍ[ℝ]) = 0 := fun j => by
    have h := jetNorm_const_smul (0 : ℝ) j hz e.isFrame
    rwa [zero_smul, abs_zero, zero_mul] at h
  have hm0 : twistedMean q (0 : M → ℍ[ℝ]) = 0 := isTwisted_zero.twistedMean_eq ht.ne_zero
  obtain ⟨u, hu, hur, hfix⟩ := exists_fixedPoint_jetNorm e.isFrame
    (Φ := fun u => twistedMean q (coulombStep e S α a (twistedMean q u)))
    (fun u hu => hm (hΦ (hm hu))) (N := 4) hr.le
    (by
      refine (hmle 4 (hΦ (hm hz))).trans ?_
      rw [hm0]
      show jetNorm e.toFun 4 (-S (W 0) - halfReSq 0) ≤ _
      have h1 : halfReSq (0 : M → ℍ[ℝ]) = 0 := funext fun x => by simp [halfReSq]
      rw [h1, sub_zero, jetNorm_neg_eq 4 (hSs _ (hW hz))]
      refine (hCsb _ (hW hz)).trans ?_
      have h := mul_le_mul_of_nonneg_left (hC₂b a ha.closed 0 hz) hCs
      rw [hz0, hz0] at h
      nlinarith [mul_le_mul_of_nonneg_left has (mul_nonneg hCs hC₂)])
    (fun u v hu hv hub hvb => by
      rw [hmsub]
      refine (hmle 4 ((hΦ (hm hu)).sub (hΦ (hm hv)))).trans ?_
      refine (hlip a ha.closed r hr1 (has.trans hsr) _ _ (hm hu) (hm hv) ((hmle 4 hu).trans hub)
        ((hmle 4 hv).trans hvb)).trans ?_
      rw [hmsub]
      exact mul_le_mul ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL₂) hr.le).trans hrL)
        (hmle 4 (hu.sub hv)) (jetNorm_nonneg _ _) (by norm_num))
    (fun j hj B hB => (hgrow a ha.closed j hj B hB).imp fun C hC u hu hub huB => by
      refine (hmle _ (hΦ (hm hu))).trans ((hC _ (hm hu) ((hmle _ hu).trans huB)).trans
        (add_le_add (mul_le_mul ?_ (hmle _ hu) (jetNorm_nonneg _ _) (by norm_num)) le_rfl))
      exact (mul_le_mul (le_add_of_nonneg_left hL₁) ((hmle 4 hu).trans hub) (jetNorm_nonneg _ _)
        hL).trans hrL)
  have huq : IsTwisted q u := hfix ▸ ht.isTwisted_twistedMean _
  have hSW := hS _ (hW hu)
  have hWm : (fun i => twistedMean q (W u i)) = W u := funext fun i =>
    (isTwisted_coulombTerm ht hα ha hu huq i).twistedMean_eq ht.ne_zero
  have hux : u = -twistedMean q (S (W u)) - halfReSq u := by
    have h1 : coulombStep e S α a u = fun x => (-1 : ℝ) • (S (W u) + halfReSq u) x := by
      rw [coulombStep]
      ext1 x
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, neg_one_smul]
      abel
    have h2 := twistedMean_add (q := q) (S (W u)) (halfReSq u)
    rw [(isTwisted_halfReSq ht.norm_eq_one huq).twistedMean_eq ht.ne_zero] at h2
    conv_lhs => rw [← hfix, huq.twistedMean_eq ht.ne_zero, h1, twistedMean_smul]
    ext1 x
    have h3 := congrFun h2 x
    simp only [Pi.add_def] at h3 ⊢
    rw [h3]
    simp only [Pi.sub_apply, Pi.neg_apply, neg_one_smul]
    abel
  have hWu : ∑ i, jetNorm e.toFun 3 (W u i) ≤ C₂ * 5 * r := by
    refine (hC₂b a ha.closed u hu).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₂
    have hU := (jetNorm_mono (show 3 ≤ 4 by norm_num) u).trans hur
    have hU0 := jetNorm_nonneg (e := e.toFun) 3 u
    nlinarith [mul_le_mul (pow_le_pow_left₀ (by linarith) (show 1 + jetNorm e.toFun 3 u ≤ 2 by
      linarith) 2) (has.trans hsr) ha0 (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
      pow_le_pow_left₀ (jetNorm_nonneg (e := e.toFun) (3 + 1) u) hur 2]
  refine ⟨u, twistedMean q (S (W u)), hu, huq, hm hSW.1, re_twistedMean ht.ne_zero hSW.2.1,
    fun x => congrFun hux x, ?_, hur.trans hrε, ?_, ?_⟩
  · have h1 : InstantonFloer.Closed.covDeriv e α (twistedMean q (S (W u))) = fun i =>
        twistedMean q (InstantonFloer.Closed.covDeriv e α (S (W u)) i) := funext fun i =>
      ht.covDeriv_twistedMean hα hSW.1 i
    rw [h1, ht.covAdjoint_twistedMean hα fun i => contMDiff_covDeriv e hαc hSW.1 i, hSW.2.2,
      ← ht.covAdjoint_twistedMean hα fun i => (hW hu i).1, hWm]
  · refine ((hmle 4 hSW.1).trans ((hCsb _ (hW hu)).trans
      (mul_le_mul_of_nonneg_left hWu hCs))).trans (le_trans ?_ hrX)
    nlinarith [mul_nonneg hC₂ hr.le]
  · refine hWu.trans (le_trans ?_ hrX)
    nlinarith [mul_nonneg (mul_nonneg hCs hC₂) hr.le]

/-- **The slice at a twisted critical point.**  A twisted connection near the critical point is
carried into the slice by a twisted gauge transformation. -/
theorem exists_twisted_coulombGauge [Finite G] (ht : IsTwist e.toFun q)
    (hα : IsConnection (𝓡 3) q α) (hα0 : vectorField P π α = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ A, IsConnection (𝓡 3) q A → (∀ i, jetNorm e.toFun 3 (A i - α i) ≤ ρ) →
      ∃ w ∈ gaugeGroup (𝓡 3) q, covAdjoint e α (gaugeTransform e.toFun w A - α) = 0 ∧
        ∀ i, jetNorm e.toFun 3 (gaugeTransform e.toFun w A i - α i) ≤ ε := by
  have hαc := hα.closed
  obtain ⟨D, hD, hDb⟩ := exists_jetNorm_covDeriv_le (e := e) hαc (m := 3) (by norm_num)
  obtain ⟨ρ, hρ, hsol⟩ := exists_twisted_coulombSolution ht hα hα0 (ε := ε / (2 + D))
    (by positivity)
  refine ⟨ρ, hρ, fun A hA hnear => ?_⟩
  have ha : IsConnection (𝓡 3) q (A - α) := fun i => ⟨(hA i).1.sub (hα i).1, fun x => by
    simp [(hA i).2.1 x, (hα i).2.1 x], (hA i).2.2.sub (hα i).2.2⟩
  obtain ⟨u, v, hu, huq, hv, hvre, hux, hlap, hu4, hv4, hWu⟩ := hsol _ ha hnear
  have hW := isConnection_coulombTerm (e := e) hαc ha.closed hu
  have him : (fun x => imCLM (u x)) = -v := funext fun x => by
    conv_lhs => rw [hux x]
    simp only [map_sub, map_neg, halfReCLM_apply, map_smul, imCLM_of_re_eq_zero (hvre x),
      imCLM_of_re_eq_zero (re_imCLM _), sub_self, smul_zero, sub_zero]
    rfl
  have hn : ∀ x, ‖1 + u x‖ = 1 := fun x => by
    have h1 := congrArg QuaternionAlgebra.re (hux x)
    simp only [halfReCLM_apply, starMulCLM_apply, Quaternion.re_sub, Quaternion.re_neg,
      Quaternion.re_smul, re_imCLM, hvre x, Quaternion.star_mul_self, Quaternion.re_coe,
      smul_eq_mul] at h1
    have h2 : ‖1 + u x‖ * ‖1 + u x‖ = 1 * 1 := by
      rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      rw [Quaternion.normSq_def'] at h1
      simp
      nlinarith
    exact (mul_self_inj_of_nonneg (norm_nonneg _) zero_le_one).1 h2
  have hg : (fun x => 1 + u x) ∈ InstantonFloer.Closed.gaugeGroup M := ⟨contMDiff_const.add hu, hn⟩
  have hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (0 : M → ℍ[ℝ]) := contMDiff_const
  have hT : gaugeTransform e.toFun (fun x => 1 + u x) A - α =
      coulombTerm e α (A - α) u - fun i => InstantonFloer.Closed.covDeriv e α v i := by
    funext i x
    refine (gaugeTransform_sub_eq hαc hA.closed hu hg i x).trans ?_
    rw [him, show -v = (0 : M → ℍ[ℝ]) - v from (zero_sub _).symm, covDeriv_sub' α hz hv]
    simp [InstantonFloer.Closed.covDeriv, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def,
      mfderiv_const, Ring.lie_def]
    abel
  have hcd : InstantonFloer.Closed.IsConnection
      (fun i => InstantonFloer.Closed.covDeriv e α v i) := fun i =>
    ⟨contMDiff_covDeriv e hαc hv i, fun x => by
      have h := imCLM_covDeriv (e := e) hαc hv i x
      rw [show (fun y => imCLM (v y)) = v from
        funext fun y => imCLM_of_re_eq_zero (hvre y)] at h
      show (InstantonFloer.Closed.covDeriv e α v i x).re = 0
      rw [← h]
      exact re_imCLM _⟩
  refine ⟨fun x => 1 + u x, ⟨hg.1, hn, fun g x => ?_⟩, ?_, fun i => ?_⟩
  · rw [((isTwisted_one ht.ne_zero).add huq) g x, inv_mul_cancel_right₀ (ht.ne_zero g)]
  · rw [hT, covAdjoint_sub' α hW hcd, sub_eq_zero]
    exact hlap.symm
  · have h3 := congrFun hT i
    rw [show gaugeTransform e.toFun (fun x => 1 + u x) A i - α i = _ from h3, Pi.sub_apply]
    refine (jetNorm_sub_le e.isFrame 3 (hW i).1 (hcd i).1).trans ?_
    have h1 : jetNorm e.toFun 3 (coulombTerm e α (A - α) u i) ≤ _ := (Finset.single_le_sum
      (f := fun j => jetNorm e.toFun 3 (coulombTerm e α (A - α) u j))
      (fun j _ => jetNorm_nonneg _ _) (Finset.mem_univ i)).trans hWu
    have h2 := (hDb _ hv i).trans (add_le_add hv4
      (mul_le_mul_of_nonneg_left ((jetNorm_mono (show 3 ≤ 4 by norm_num) _).trans hv4) hD))
    have h3 : (2 + D) * (ε / (2 + D)) = ε := by field_simp
    linarith

end FurtherProofs.PropertyP
