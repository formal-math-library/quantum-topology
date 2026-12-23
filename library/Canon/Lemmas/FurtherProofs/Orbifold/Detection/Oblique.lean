/-
Perturbations whose gradient is not an eigenform of the Hessian at the critical connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.NewtonStep
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceMean
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.NearDecay

/-!
# Oblique perturbations

A perturbation of the Chern-Simons function detects the trajectories which move along its own
gradient only where this gradient and the one of the perturbed function are independent.  A
perturbation is oblique when its gradient at every critical connection is non-zero and not an
eigenform of the Hessian of the perturbed function.  Then the two gradients are independent at most
times along a trajectory near this connection: otherwise the trajectory moves along the gradient of
the perturbation, and the derivative of the relation between the two gradients makes this gradient
an eigenform in the limit.

## Main definitions

* `FurtherProofs.Orbifold.SliceTerm.IsOblique`: oblique perturbations.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsConnectionPath.hasDerivAt_formPair`: the derivative
  of a path of one-forms in the space of pairs.
* `FurtherProofs.Orbifold.SliceTerm.IsOblique.eventually_frequently`: the gradients are
  independent near a critical connection.
-/

open scoped Manifold Quaternion Topology NNReal RealInnerProductSpace
open Filter MeasureTheory
open FurtherProofs.InstantonKnot (pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}

/-- At every critical connection the Hessian of the perturbed Chern-Simons function takes the
gradient of the perturbation to none of its multiples: this gradient is non-zero and not an
eigenform. -/
def SliceTerm.IsOblique (S : SliceTerm F) : Prop :=
  ∀ b, S.IsCritical b → ∀ r : ℝ, (fun x => WithLp.toLp 2 fun i =>
    F.covExtDeriv b (S.toFun b) (i + 1) (i + 2) x + S.deriv b (S.toFun b) x i) ≠ r • S.toFun b

variable [I.Boundaryless] [CompactSpace N]

/-- The gradient of an oblique perturbation does not vanish at a critical connection. -/
theorem SliceTerm.IsOblique.toFun_ne_zero (hS : S.IsOblique)
    {b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : S.IsCritical b) : S.toFun b ≠ 0 := fun h => by
  have h0 : formPair (S.isConnection hb.1) = 0 :=
    DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl (congrFun h x)))
  refine hS b hb 0 (funext fun x => PiLp.ext fun i => ?_)
  refine (S.hessian_formPair_snd hb.1 (S.isConnection hb.1) x i).symm.trans ?_
  rw [h0, map_zero, zero_smul]
  rfl

omit [MeasurableSpace N] [BorelSpace N] in
/-- **The derivative of a path of one-forms**, as a path of pairs. -/
theorem QuaternionBundle.IsConnectionPath.hasDerivAt_formPair
    {v : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hv : F.IsConnectionPath v) (t : ℝ) :
    HasDerivAt (fun s => formPair (hv.isConnection s))
      (formPair (hv.velocity.isConnection t)) t := by
  have hu := hv.isConnection_pathForm.isSmooth_pair
  refine (hu.hasDerivAt_path t).congr_deriv (DFunLike.ext _ _ fun x => Subtype.ext ?_)
  have h1 := (InstantonKnot.pairsIn InstantonKnot.imaginary
      (InstantonKnot.valuesIn 3 InstantonKnot.imaginary)).subtypeL.hasFDerivAt.comp_hasDerivAt t
        (MetricBundle.hasDerivAt_cylinder (hu.isDiffAt (t, x)))
  have h2 := (MetricBundle.hasDerivAt_cylinder
    (hv.isSmooth.isDiffAt (t, x))).differentiableAt.hasDerivAt
  exact h1.unique (((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ]
    (PiLp 2 fun _ : Fin 3 => ℍ[ℝ])).symm.toContinuousLinearMap.comp
      (.inr ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]))).hasFDerivAt.comp_hasDerivAt t h2)

/-- The inner product with a one-form sees only the second part of a pair. -/
theorem inner_formPair_of_snd_eq {f g : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hf : F.IsConnection f)
    (hg : F.IsConnection g) {u : SmoothSection F.imaginaryPairs} (h : ∀ x, (u x).1.snd = g x) :
    ⟪u, formPair hf⟫ = ⟪formPair hg, formPair hf⟫ := by
  rw [SmoothSection.inner_def, SmoothSection.inner_def]
  refine integral_congr_ae (.of_forall fun x => ?_)
  refine (WithLp.prod_inner_apply _ _).trans (Eq.trans ?_ (WithLp.prod_inner_apply _ _).symm)
  refine congrArg₂ (· + ·) ((inner_zero_right _).trans (inner_zero_right _).symm) ?_
  exact congrArg (⟪·, f x⟫) (h x)

/-- Where the two gradients are dependent along a path which moves along the gradient of the
perturbation. -/
private theorem inner_hessian_mul_inner [T2Space N] {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.IsConnectionPath a) {t m : ℝ} (hm : m ≠ 0)
    (hv : pathVelocity a t = m • S.toFun (a t))
    (hd : ∀ᶠ s in 𝓝 t, ¬ LinearIndependent ℝ ![S.gradient (a s), S.toFun (a s)])
    {f g : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hf : F.IsConnection f) (hg : F.IsConnection g) :
    ⟪formPair (S.isConnection (ha.isConnection t)), S.hessian (ha.isConnection t) (formPair hf)⟫ *
        ⟪formPair (S.isConnection (ha.isConnection t)), formPair hg⟫ +
      ⟪formPair (S.isConnection_gradient (ha.isConnection t)), formPair hf⟫ *
        ⟪formPair (S.isConnection_deriv (ha.isConnection t) (S.isConnection (ha.isConnection t))),
          formPair hg⟫ =
    ⟪formPair (S.isConnection (ha.isConnection t)), S.hessian (ha.isConnection t) (formPair hg)⟫ *
        ⟪formPair (S.isConnection (ha.isConnection t)), formPair hf⟫ +
      ⟪formPair (S.isConnection_gradient (ha.isConnection t)), formPair hg⟫ *
        ⟪formPair (S.isConnection_deriv (ha.isConnection t) (S.isConnection (ha.isConnection t))),
          formPair hf⟫ := by
  set γ := fun s => formPair (S.isConnection_gradient (ha.isConnection s))
  set κ := fun s => formPair (S.isConnection (ha.isConnection s))
  set δ := formPair (S.isConnection_deriv (ha.isConnection t) (S.isConnection (ha.isConnection t)))
  have hγ := (S.isConnectionPath_gradient ha).hasDerivAt_formPair t
  have hκ := (S.isConnectionPath ha).hasDerivAt_formPair t
  have h1 : ∀ᶠ s in 𝓝 t, ⟪γ s, formPair hf⟫ * ⟪κ s, formPair hg⟫ -
      ⟪γ s, formPair hg⟫ * ⟪κ s, formPair hf⟫ = 0 := by
    filter_upwards [hd] with s hs
    rw [LinearIndependent.pair_iff] at hs
    push Not at hs
    obtain ⟨c, d, h1, h2⟩ := hs
    have h3 : c • γ s + d • κ s = 0 := DFunLike.ext _ _ fun x => Subtype.ext
      (WithLp.ofLp_injective 2 (Prod.ext (show c • (0 : ℍ[ℝ]) + d • (0 : ℍ[ℝ]) = 0 by simp)
        (congrFun h1 x)))
    have h4 (u : SmoothSection F.imaginaryPairs) : c * ⟪γ s, u⟫ + d * ⟪κ s, u⟫ = 0 := by
      rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, h3, inner_zero_left]
    have h5 := h4 (formPair hf)
    have h6 := h4 (formPair hg)
    refine by_contra fun h7 => h2 ((mul_eq_zero.1 ?_).resolve_right h7)
      ((mul_eq_zero.1 ?_).resolve_right h7)
    · linear_combination ⟪κ s, formPair hg⟫ * h5 - ⟪κ s, formPair hf⟫ * h6
    · linear_combination ⟪γ s, formPair hf⟫ * h6 - ⟪γ s, formPair hg⟫ * h5
  have h2 (f : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (hf : F.IsConnection f) :
      ⟪formPair ((S.isConnectionPath_gradient ha).velocity.isConnection t), formPair hf⟫ =
        m * ⟪κ t, S.hessian (ha.isConnection t) (formPair hf)⟫ := by
    rw [← S.isSymmetric_hessian, ← real_inner_smul_left, ← map_smul]
    refine (inner_formPair_of_snd_eq hf _ fun x => ?_).symm
    have h4 : m • κ t = formPair (ha.velocity.isConnection t) :=
      DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext
        (smul_zero m) (congrFun hv x).symm))
    rw [h4]
    exact Eq.trans (PiLp.ext fun i => S.hessian_formPair_snd _ _ x i)
      (S.hasDerivAt_gradient ha t x).deriv.symm
  have h3 : formPair ((S.isConnectionPath ha).velocity.isConnection t) = m • δ := by
    refine DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext
      (smul_zero m).symm ((S.hasDerivAt t x ha).deriv.trans ?_)))
    refine (congrArg (fun v => S.deriv (a t) v x) hv).trans ?_
    exact congrFun (S.deriv_smul m (ha.isConnection t) (S.isConnection (ha.isConnection t))) x
  have h4 := ((hγ.inner ℝ (hasDerivAt_const t (formPair hf))).mul
    (hκ.inner ℝ (hasDerivAt_const t (formPair hg)))).sub
      ((hγ.inner ℝ (hasDerivAt_const t (formPair hg))).mul
        (hκ.inner ℝ (hasDerivAt_const t (formPair hf))))
  have h5 := h4.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h1)
  simp only [inner_zero_right, zero_add, h2, h3, real_inner_smul_left] at h5
  refine mul_left_cancel₀ hm ?_
  linear_combination h5

omit [MeasurableSpace N] [BorelSpace N] in
/-- One-forms which converge uniformly to zero, as pairs. -/
private theorem tendsto_formPair {f : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hf : ∀ t, F.IsConnection (f t)) {l : Filter ℝ}
    (h : ∀ ε > 0, ∀ᶠ t in l, ∀ x, ‖f t x‖ ≤ ε) : Tendsto (fun t => formPair (hf t)) l (𝓝 0) := by
  obtain ⟨C, hC, hC'⟩ := SmoothSection.exists_norm_le F.imaginaryPairs
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_
  filter_upwards [h (ε / (2 * C)) (by positivity)] with t ht
  have h1 : ‖formPair (hf t)‖ ≤ C * (ε / (2 * C)) :=
    hC' _ _ (by positivity) fun x => (WithLp.norm_toLp_snd 2 _ _ _).trans_le (ht x)
  have h2 : C * (ε / (2 * C)) = ε / 2 := by field_simp
  exact h1.trans_lt (h2.trans_lt (half_lt_self hε))

/-- **Near a critical connection** the two gradients are independent along a path. -/
theorem SliceTerm.IsOblique.eventually_frequently [T2Space N] (hS : S.IsOblique)
    {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : F.IsConnectionPath a)
    {b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : S.IsCritical b) {φ : ℝ → ℝ} {l : Filter ℝ}
    (hl : ∀ ε > 0, ∀ᶠ t in l, ∀ x, ‖a t x - b x‖ ≤ ε)
    (hv : ∀ᶠ t in l, ∀ᶠ s in 𝓝 t, ∀ x, pathVelocity a s x = -(φ s • S).gradient (a s) x)
    (hg : ∀ ε > 0, ∀ᶠ t in l, ∀ x, ‖S.gradient (a t) x‖ ≤ ε) :
    ∀ᶠ t in l, pathVelocity a t ≠ 0 →
      ∃ᶠ s in 𝓝 t, LinearIndependent ℝ ![S.gradient (a s), S.toFun (a s)] := by
  set κ := fun s => formPair (S.isConnection (ha.isConnection s))
  set γ := fun s => formPair (S.isConnection_gradient (ha.isConnection s))
  set δ := fun s => formPair (S.isConnection_deriv (ha.isConnection s)
    (S.isConnection (ha.isConnection s)))
  set k := formPair (S.isConnection hb.1)
  have hS' (r : ℝ) : ¬ ∀ x, (S.hessian hb.1 k x).1.snd = r • S.toFun b x := fun h =>
    hS b hb r (funext fun x => Eq.trans (PiLp.ext fun i =>
      (S.hessian_formPair_snd hb.1 (S.isConnection hb.1) x i).symm) (h x))
  have hk : k ≠ 0 := fun h => hS.toFun_ne_zero hb (funext fun x =>
    congrArg (fun v : SmoothSection F.imaginaryPairs => (v x).1.snd) h)
  have hκ : Tendsto κ l (𝓝 k) := by
    have h1 (t : ℝ) : formPair ((S.isConnection (ha.isConnection t)).sub (S.isConnection hb.1)) =
        κ t - k := DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext
          (sub_zero (0 : ℍ[ℝ])).symm rfl))
    refine tendsto_sub_nhds_zero_iff.1 ((tendsto_formPair _ fun ε hε => ?_).congr h1)
    lift ε to ℝ≥0 using hε.le
    have hε : 0 < ε := hε
    filter_upwards [hl (ε / (S.bound + 1) : ℝ≥0) (by positivity)] with t ht x
    have h2 := (enorm_toFun_add_sub_le (S := S) hb.1 ((ha.isConnection t).sub hb.1) x).trans
      (S.majorant_le (fun y => enorm_le_coe.2 (ht y)) x)
    rw [add_sub_cancel, ← ENNReal.coe_mul] at h2
    refine (enorm_le_coe.1 h2).trans (NNReal.coe_le_coe.2 ?_)
    rw [div_mul_eq_mul_div]
    exact div_le_of_le_mul₀ zero_le zero_le (mul_le_mul_right le_self_add _)
  have hγ : Tendsto γ l (𝓝 0) := tendsto_formPair _ hg
  have hδ : ∃ C, ∀ s, ‖δ s‖ ≤ C := by
    obtain ⟨C, hC, hC'⟩ := SmoothSection.exists_norm_le F.imaginaryPairs
    exact ⟨_, fun s => hC' _ (S.bound * S.bound) (by positivity) fun x =>
      (WithLp.norm_toLp_snd 2 _ _ _).trans_le (S.norm_deriv_le (ha.isConnection s)
        (S.isConnection (ha.isConnection s)) (fun y => enorm_le_coe.1 (S.enorm_le y
          (ha.isConnection s))) x)⟩
  have hH (u : SmoothSection F.imaginaryPairs) :
      Tendsto (fun t => S.hessian (ha.isConnection t) u) l (𝓝 (S.hessian hb.1 u)) := by
    obtain ⟨C, hC, hC'⟩ := S.exists_norm_hessian_sub_le
    refine tendsto_sub_nhds_zero_iff.1 (NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_)
    filter_upwards [hl (ε / (C * (‖u‖ + 1))) (by positivity)] with t ht
    refine (hC' _ _ (ha.isConnection t) hb.1 _ ht u).trans_lt ?_
    have h1 : C * (ε / (C * (‖u‖ + 1))) * ‖u‖ = ε * ‖u‖ / (‖u‖ + 1) := by field_simp
    rw [h1, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (lt_add_one _) hε
  by_contra h
  have h1 (f g : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (hf : F.IsConnection f)
      (hg : F.IsConnection g) : ⟪k, S.hessian hb.1 (formPair hf)⟫ * ⟪k, formPair hg⟫ =
        ⟪k, S.hessian hb.1 (formPair hg)⟫ * ⟪k, formPair hf⟫ := by
    have h2 (f g : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (hf : F.IsConnection f)
        (hg : F.IsConnection g) : Tendsto (fun t => ⟪κ t, S.hessian (ha.isConnection t)
          (formPair hf)⟫ * ⟪κ t, formPair hg⟫ + ⟪γ t, formPair hf⟫ * ⟪δ t, formPair hg⟫) l
            (𝓝 (⟪k, S.hessian hb.1 (formPair hf)⟫ * ⟪k, formPair hg⟫)) := by
      obtain ⟨C, hC⟩ := hδ
      have h3 : IsBoundedUnder (· ≤ ·) l fun t => ‖⟪δ t, formPair hg⟫‖ :=
        isBoundedUnder_of ⟨C * ‖formPair hg‖, fun t => (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _))⟩
      have h4 : Tendsto (fun t => ⟪γ t, formPair hf⟫) l (𝓝 0) := by
        simpa only [inner_zero_left] using hγ.inner (tendsto_const_nhds (x := formPair hf))
      simpa only [add_zero] using ((hκ.inner (hH (formPair hf))).mul
        (hκ.inner (tendsto_const_nhds (x := formPair hg)))).add (h4.zero_mul_isBoundedUnder_le h3)
    refine sub_eq_zero.1 (isClosed_singleton.mem_of_frequently_of_tendsto ?_
      ((h2 f g hf hg).sub (h2 g f hg hf)))
    refine ((not_eventually.1 h).and_eventually ((hκ.eventually_ne hk).and hv)).mono ?_
    rintro t ⟨h3, h4, h5⟩
    push Not at h3
    obtain ⟨h3, h6⟩ := h3
    refine sub_eq_zero.2 ?_
    obtain ⟨m, hm⟩ : ∃ m : ℝ, pathVelocity a t = m • S.toFun (a t) := by
      have h7 := h6.self_of_nhds
      rw [LinearIndependent.pair_iff] at h7
      push Not at h7
      obtain ⟨c, d, h7, h8⟩ := h7
      have hc : c ≠ 0 := by
        rintro rfl
        rw [zero_smul, zero_add] at h7
        have h9 := (smul_eq_zero.1 h7).resolve_left (h8 rfl)
        exact h4 (DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl
          (congrFun h9 x))))
      refine ⟨d / c + (1 - φ t), funext fun x => (h5.self_of_nhds x).trans ?_⟩
      have h9 : (φ t • S).gradient (a t) x = S.gradient (a t) x + (φ t - 1) • S.toFun (a t) x :=
        PiLp.ext fun i => by
          show _ + φ t • S.toFun (a t) x i = _ + S.toFun (a t) x i + (φ t - 1) • S.toFun (a t) x i
          module
      have h10 : S.gradient (a t) x = -(d / c) • S.toFun (a t) x := by
        have h11 : c • S.gradient (a t) x + d • S.toFun (a t) x = 0 := congrFun h7 x
        refine smul_right_injective _ hc ((eq_neg_of_add_eq_zero_left h11).trans ?_)
        show _ = c • -(d / c) • S.toFun (a t) x
        rw [smul_smul, mul_neg, mul_div_cancel₀ _ hc, neg_smul]
      rw [h9, h10, Pi.smul_apply]
      module
    refine inner_hessian_mul_inner ha (m := m) ?_ hm h6 hf hg
    rintro rfl
    exact h3 (hm.trans (zero_smul _ _))
  set r := ⟪k, S.hessian hb.1 k⟫ / ⟪k, k⟫
  set u := S.hessian hb.1 k - r • k
  have hu := isConnection_snd u
  have h2 : ⟪u, formPair hu⟫ = 0 := by
    have h3 := h1 _ _ hu (S.isConnection hb.1)
    rw [← S.isSymmetric_hessian] at h3
    rw [inner_sub_left, real_inner_smul_left, div_mul_eq_mul_div, ← h3, mul_div_cancel_right₀ _
      (inner_self_ne_zero.2 hk), sub_self]
  rw [inner_formPair_of_snd_eq hu hu fun x => rfl, inner_self_eq_zero] at h2
  refine hS' r fun x => sub_eq_zero.1 ?_
  exact congrArg (fun v : SmoothSection F.imaginaryPairs => (v x).1.snd) h2

end FurtherProofs.Orbifold
