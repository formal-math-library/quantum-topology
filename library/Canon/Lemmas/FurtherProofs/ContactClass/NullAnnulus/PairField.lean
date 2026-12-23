/-
The field that turns the pages of an open book with two more binding circles.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.PairAngle

/-!
# Turning the pages with two more binding circles

The pages of an open book with two more binding circles are turned by a field.  Far from the new
circles it is the old one.  Between them it is the rotation of the half plane about the two zeros of
the pair function.

## Main definitions

* `FurtherProofs.ContactClass.ringVelocity T j t₀ σ`: the velocity of the rotation.
* `FurtherProofs.ContactClass.turnVelocity H`: the velocities of the old turn.

## Main results

* `FurtherProofs.ContactClass.hasDerivAt_turn_pairPoint`: the equation of the rotation.
* `FurtherProofs.ContactClass.exists_pairField`: the field.
-/

open Set Function Filter Topology Metric
open scoped ContDiff Manifold Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {j : Fin n} {t₀ σ : ℝ}

/-- The velocity of the rotation of the half plane about the two zeros, at constant angle. -/
def ringVelocity (T : Knot.Tube L) (j : Fin n) (t₀ σ : ℝ) (ζ : ℂ) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (fun p : ℂ × ℝ => roundMap T j t₀ σ p.1 p.2) (ζ, θ)
    ((-(1 + ζ ^ 2) / 2, 0) : ℂ × ℝ)

omit [IsManifold (𝓡 3) ∞ M] in
/-- A curve that solves the equation of the rotation has this velocity. -/
theorem hasMFDerivAt_ring {c : ℝ → ℂ} {u θ : ℝ} {ζ : ℂ} (hu : c u = ζ)
    (hc : HasDerivAt c (-(1 + ζ ^ 2) / 2) u) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun u => roundMap T j t₀ σ (c u) θ) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (ringVelocity T j t₀ σ ζ θ)) := by
  subst hu
  have h1 := hc.hasFDerivAt.prodMk (hasFDerivAt_const θ u)
  refine (((contMDiff_roundMap (T := T) (j := j) (t₀ := t₀) (σ := σ)).mdifferentiableAt
    (by simp) (x := (c u, θ))).hasMFDerivAt.comp u h1.hasMFDerivAt).congr_mfderiv
      (ContinuousLinearMap.ext_ring ?_)
  refine (congrArg (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (fun p : ℂ × ℝ => roundMap T j t₀ σ p.1 p.2)
    (c u, θ)) ?_).trans (one_smul ℝ _).symm
  exact Prod.ext (one_smul ℝ _) rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- The velocity depends on the direction alone. -/
theorem ringVelocity_congr {θ θ' : ℝ}
    (h : Complex.exp (θ * Complex.I) = Complex.exp (θ' * Complex.I)) (ζ : ℂ) :
    ringVelocity T j t₀ σ ζ θ = ringVelocity T j t₀ σ ζ θ' := by
  have hc : HasDerivAt (fun u : ℝ => ζ + u * (-(1 + ζ ^ 2) / 2)) (-(1 + ζ ^ 2) / 2) 0 := by
    refine (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const _).const_add ζ).congr_deriv ?_
    rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul]
  have h1 := hasMFDerivAt_ring (T := T) (j := j) (t₀ := t₀) (σ := σ) (θ := θ) (by simp) hc
  have h2 := hasMFDerivAt_ring (T := T) (j := j) (t₀ := t₀) (σ := σ) (θ := θ') (by simp) hc
  have h3 : ∀ ζ, roundMap T j t₀ σ ζ θ = roundMap T j t₀ σ ζ θ' := fun ζ => by
    rw [roundMap, h, roundMap]
  have h4 := DFunLike.congr_fun (hasMFDerivAt_unique h1
    (h2.congr_of_eventuallyEq (.of_forall fun u => h3 _))) (1 : ℝ)
  exact (one_smul ℝ _).symm.trans (h4.trans (one_smul ℝ _))

/-- The velocity of the orbit of a point. -/
def turnVelocity (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (x : M) : EuclideanSpace ℝ (Fin 3) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u => H u x) 0 (1 : ℝ)

variable {ρ : M → ℂ} {o : Manifold.Orientation (𝓡 3) M} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- The velocities of the orbits are a smooth field. -/
theorem contMDiff_turnVelocity (h : IsTurnedBook o T ρ H) : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun x => (⟨x, turnVelocity H x⟩ : TangentBundle (𝓡 3) M) := by
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ).tangent ∞
      fun _ : M => (⟨0, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) := contMDiff_const
  have h2 : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x : M => (⟨x, 0⟩ : TangentBundle (𝓡 3) M) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : M → Type _)
  have h3 := (h.contMDiff.contMDiff_tangentMap (m := ∞) le_rfl).comp
    (contMDiff_equivTangentBundleProd_symm.comp (h1.prodMk h2))
  refine h3.congr fun x => ?_
  refine Bundle.TotalSpace.ext (h.turn_zero x).symm (heq_of_eq ?_)
  have h4 := (h.contMDiff.mdifferentiableAt (by simp) (x := ((0 : ℝ), x))).hasMFDerivAt.comp
    (0 : ℝ) ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) (0 : ℝ)).prodMk
      (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) x (0 : ℝ)))
  exact DFunLike.congr_fun h4.mfderiv (1 : ℝ)

/-- The orbits are integral curves of their velocities. -/
theorem IsTurnedBook.isMIntegralCurve_turn (h : IsTurnedBook o T ρ H) (x : M) :
    IsMIntegralCurve (I := 𝓡 3) (fun u => H u x) (turnVelocity H) := fun u => by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => s - u) u (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id u).sub_const u).hasMFDerivAt
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => H s (H u x)) (u - u) :=
    (h.contMDiff_orbit (H u x)).mdifferentiableAt (by simp)
  have h3 : (fun s => H s x) = (fun s => H s (H u x)) ∘ fun s => s - u := funext fun s => by
    rw [comp_apply, ← h.map_add, sub_add_cancel]
  have h4 : turnVelocity H (H (u - u) (H u x)) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => H s (H u x)) (u - u) (1 : ℝ) := by
    rw [sub_self, h.turn_zero]
    rfl
  rw [h3]
  exact (HasMFDerivAt.comp (f := fun s => s - u) u h2.hasMFDerivAt h1).congr_mfderiv
    (ContinuousLinearMap.ext_ring (h4.symm.trans (one_smul ℝ _).symm))

omit [IsManifold (𝓡 3) ∞ M] in
/-- Along a curve on which a function turns at unit speed its derivative is a quarter turn. -/
theorem mfderiv_apply_of_turn {f : M → ℂ} {γ : ℝ → M} {x : M} {v : EuclideanSpace ℝ (Fin 3)}
    (hx : γ 0 = x) (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) f x)
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v))
    (he : ∀ᶠ u : ℝ in 𝓝 0, f (γ u) = Complex.exp (u * Complex.I) * f x) :
    (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f x v) = Complex.I * f x := by
  subst hx
  have h1 := HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := ℂ)
    (hasMFDerivAt_iff_hasFDerivAt.1 (hf.hasMFDerivAt.comp (0 : ℝ) hγ))
  have h2 : HasDerivAt (fun u : ℝ => Complex.exp (u * Complex.I) * f (γ 0))
      (Complex.I * f (γ 0)) 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
      Complex.I).cexp.mul_const (f (γ 0))
  refine Eq.trans ?_ (h1.unique (h2.congr_of_eventuallyEq he))
  exact congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (γ 0)) (one_smul ℝ v).symm

/-- In the coordinates the velocity of the rotation is a smooth field. -/
theorem exists_local_ring (hσ : 0 < σ) {p : ℂ × ℝ} (hp : ‖p.1‖ < 4) :
    ∃ U ∈ 𝓝 (roundMap T j t₀ σ p.1 p.2), ∃ g : M → ℂ × ℝ,
      (∀ y ∈ U, ‖(g y).1‖ < 4 ∧ roundMap T j t₀ σ (g y).1 (g y).2 = y) ∧
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞
        (fun y => (⟨y, ringVelocity T j t₀ σ (g y).1 (g y).2⟩ : TangentBundle (𝓡 3) M)) U := by
  have h := isLocalDiffeomorphAt_roundMap (T := T) (j := j) (t₀ := t₀) (p := p) hσ.ne'
    (mem_pairBox (hp.trans (by norm_num))).2
  have hg : ContinuousAt h.localInverse (roundMap T j t₀ σ p.1 p.2) :=
    h.localInverse_contMDiffAt.continuousAt
  have h1 : h.localInverse ⁻¹' {q | ‖q.1‖ < 4} ∈ 𝓝 (roundMap T j t₀ σ p.1 p.2) := by
    refine hg.preimage_mem_nhds ((isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_)
    rw [h.localInverse_left_inv h.localInverse_mem_target]
    exact hp
  refine ⟨_, inter_mem (h.localInverse.open_source.mem_nhds h.localInverse_mem_source) h1,
    h.localInverse, fun y hy => ⟨hy.2, h.localInverse_right_inv hy.1⟩, ?_⟩
  have h2 : ContMDiff 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ).tangent ∞ fun q : ℂ × ℝ =>
      (⟨q, ((-(1 + q.1 ^ 2) / 2, 0) : ℂ × ℝ)⟩ : TangentBundle 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.2 (((contDiff_const.add (contDiff_fst.pow 2)).neg.div_const
      2).prodMk contDiff_const)
  have h3 := (((contMDiff_roundMap (T := T) (j := j) (t₀ := t₀) (σ := σ)).contMDiff_tangentMap
    (m := ∞) le_rfl).comp h2).comp_contMDiffOn h.localInverse_contMDiffOn
  refine (h3.mono inter_subset_left).congr fun y hy => ?_
  exact Bundle.TotalSpace.ext (h.localInverse_right_inv hy.1).symm (heq_of_eq rfl)

/-- The rotation solves its equation. -/
theorem hasDerivAt_turn_pairPoint {m : ℂ} (hm : m ≠ 1) {c : ℝ → ℂ} {u : ℝ} (hu : c u = m)
    (hc : HasDerivAt c (Complex.I * m) u) :
    HasDerivAt (fun u => pairPoint (c u)) (-(1 + pairPoint m ^ 2) / 2) u := by
  subst hu
  refine ((hasDerivAt_pairPoint hm).comp u hc).congr_deriv ?_
  have h1 := sub_ne_zero.2 hm
  rw [pairPoint]
  field_simp
  linear_combination (1 - 2 * c u + c u ^ 2) * Complex.I_sq

/-- Every point but one zero has a coordinate. -/
theorem exists_pairPoint_eq {ζ : ℂ} (h : ζ ≠ Complex.I) : ∃ m ≠ 1, pairPoint m = ζ := by
  have h1 := sub_ne_zero.2 h
  have h2 : (ζ + Complex.I) / (ζ - Complex.I) - 1 = 2 * Complex.I / (ζ - Complex.I) := by
    field_simp
    ring
  have h3 : (ζ + Complex.I) / (ζ - Complex.I) - 1 ≠ 0 := by
    rw [h2]
    exact div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) h1
  refine ⟨_, sub_ne_zero.1 h3, ?_⟩
  rw [pairPoint, h2]
  field_simp
  ring

/-- Along the rotation the new angle grows with the time. -/
theorem mfderiv_pairAngle_ring [T2Space M] (h : IsTurnedBook o T ρ H) (hσ : 0 < σ)
    (hσ1 : 76 * σ ≤ 1) {ζ : ℂ} (hζ : ‖ζ‖ < 4) {θ : ℝ} (hL : roundMap T j t₀ σ ζ θ ∉ L.carrier)
    (h0 : roundMap T j t₀ σ ζ θ ∉ roundImage T j t₀ σ {Complex.I, -Complex.I}) :
    (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (pairAngle T j t₀ σ ρ) (roundMap T j t₀ σ ζ θ)
      (ringVelocity T j t₀ σ ζ θ)) = Complex.I * pairAngle T j t₀ σ ρ (roundMap T j t₀ σ ζ θ) := by
  obtain ⟨m, hm, rfl⟩ := exists_pairPoint_eq fun h1 => h0 ⟨ζ, Or.inl h1, θ, rfl⟩
  have hc : HasDerivAt (fun u : ℝ => Complex.exp (u * Complex.I) * m) (Complex.I * m) 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
      Complex.I).cexp.mul_const m
  have h1 := hasDerivAt_turn_pairPoint hm (by simp) hc
  refine mfderiv_apply_of_turn (by simp)
    ((contMDiffAt_pairAngle h hσ hσ1 hL h0).1.mdifferentiableAt (by simp))
    (hasMFDerivAt_ring (by simp) h1) ?_
  have h2 : ∀ᶠ u : ℝ in 𝓝 0, ‖pairPoint (Complex.exp (u * Complex.I) * m)‖ < 4 :=
    h1.continuousAt.norm.eventually_lt continuousAt_const (by simpa using hζ)
  have h3 : ∀ᶠ u : ℝ in 𝓝 0, Complex.exp (u * Complex.I) * m ≠ 1 :=
    hc.continuousAt.eventually_ne (by simpa using hm)
  filter_upwards [h2, h3] with u hu hu'
  rw [pairAngle_pairPoint h hσ hσ1 hu' hu.le, pairAngle_pairPoint h hσ hσ1 hm hζ.le, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  ring

/-- **A turning field for the new book.**  It is the rotation between the new circles and the old
turn far from them. -/
theorem exists_pairField [T2Space M] [CompactSpace M] (h : IsTurnedBook o T ρ H) (hσ : 0 < σ)
    (hσ1 : 76 * σ ≤ 1) : ∃ v : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ ζ θ, ‖ζ‖ ≤ 15 / 4 → v (roundMap T j t₀ σ ζ θ) = ringVelocity T j t₀ σ ζ θ) ∧
      (∀ x ∉ roundImage T j t₀ σ (closedBall 0 4), v x = turnVelocity H x) ∧
      ∀ x ∉ L.carrier, x ∉ roundImage T j t₀ σ {Complex.I, -Complex.I} →
        (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (pairAngle T j t₀ σ ρ) x (v x)) =
          Complex.I * pairAngle T j t₀ σ ρ x := by
  refine (exists_contMDiffSection_forall_mem_convex_of_local (n := ⊤) (𝓡 3)
    (F_fiber := EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3) : M → Type _)
    (fun x => {v | (∀ ζ θ, ‖ζ‖ ≤ 15 / 4 → roundMap T j t₀ σ ζ θ = x →
        v = ringVelocity T j t₀ σ ζ θ) ∧
      (x ∉ roundImage T j t₀ σ (closedBall 0 4) → v = turnVelocity H x) ∧
      (x ∉ L.carrier → x ∉ roundImage T j t₀ σ {Complex.I, -Complex.I} →
        (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (pairAngle T j t₀ σ ρ) x v) =
          Complex.I * pairAngle T j t₀ σ ρ x)})
    (fun x => ?_) (fun x₀ => ?_)).elim fun v hv =>
      ⟨v, v.contMDiff, fun ζ θ hζ => (hv _).1 ζ θ hζ rfl, fun x => (hv x).2.1, fun x => (hv x).2.2⟩
  · rintro v ⟨h1, h2, h3⟩ v' ⟨h1', h2', h3'⟩ a b - - hab
    refine ⟨fun ζ θ hζ hx => ?_, fun hx => ?_, fun hx hx' => ?_⟩
    · rw [h1 ζ θ hζ hx, h1' ζ θ hζ hx]
      exact Convex.combo_self hab (ringVelocity T j t₀ σ ζ θ)
    · rw [h2 hx, h2' hx]
      exact Convex.combo_self hab (turnVelocity H x)
    · show mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (pairAngle T j t₀ σ ρ) x (a • v + b • v') = _
      rw [map_add, map_smul, map_smul]
      show a • (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (pairAngle T j t₀ σ ρ) x v) +
        b • (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (pairAngle T j t₀ σ ρ) x v') = _
      rw [h3 hx hx', h3' hx hx', ← add_smul, hab, one_smul]
  · by_cases hx₀ : x₀ ∈ roundImage T j t₀ σ (ball 0 4)
    · obtain ⟨ζ₀, hζ₀, θ₀, rfl⟩ := hx₀
      obtain ⟨U, hU, g, hg, hgs⟩ := exists_local_ring (T := T) (j := j) (t₀ := t₀)
        (p := (ζ₀, θ₀)) hσ (mem_ball_zero_iff.1 hζ₀)
      refine ⟨U, hU, _, hgs, fun y hy => ?_⟩
      obtain ⟨h1, h2⟩ := hg y hy
      have h3 := mem_pairBox (h1.trans (by norm_num : (4 : ℝ) < 36))
      refine ⟨fun ζ θ hζ hx => ?_, fun hx => ?_, fun hx hx' => ?_⟩
      · have h4 := mem_pairBox (hζ.trans_lt (by norm_num : (15 / 4 : ℝ) < 36))
        obtain ⟨h5, h6⟩ := (roundMap_eq_iff hσ hσ1 h3.1 h4.1 h3.2 h4.2).1 (h2.trans hx.symm)
        rw [h5]
        exact ringVelocity_congr h6 ζ
      · exact absurd ⟨_, ball_subset_closedBall (mem_ball_zero_iff.2 h1), _, h2⟩ hx
      · have key : ∀ z, z = y → (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (pairAngle T j t₀ σ ρ) z
              (ringVelocity T j t₀ σ (g y).1 (g y).2)) = Complex.I * pairAngle T j t₀ σ ρ z →
            (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (pairAngle T j t₀ σ ρ) y
              (ringVelocity T j t₀ σ (g y).1 (g y).2)) = Complex.I * pairAngle T j t₀ σ ρ y := by
          rintro z rfl h
          exact h
        exact key _ h2 (mfderiv_pairAngle_ring h hσ hσ1 h1 (by rwa [h2]) (by rwa [h2]))
    · have h1 := (isCompact_roundImage T j t₀ σ (isCompact_closedBall (0 : ℂ) (15 / 4))).isClosed
      refine ⟨_, h1.isOpen_compl.mem_nhds fun h2 => hx₀ ?_, fun x => turnVelocity H x,
        (contMDiff_turnVelocity h).contMDiffOn, fun y hy => ⟨fun ζ θ hζ hx => ?_, fun _ => rfl,
          fun hx hx' => ?_⟩⟩
      · obtain ⟨ζ, hζ, θ, h3⟩ := h2
        exact ⟨ζ, closedBall_subset_ball (by norm_num) hζ, θ, h3⟩
      · exact absurd ⟨ζ, mem_closedBall_zero_iff.2 hζ, θ, hx⟩ hy
      · refine mfderiv_apply_of_turn (γ := fun u => H u y) (h.turn_zero y)
          ((contMDiffAt_pairAngle h hσ hσ1 hx hx').1.mdifferentiableAt (by simp)) ?_
          (.of_forall fun u => pairAngle_turn h hσ hσ1 u hx)
        exact ((h.contMDiff_orbit y).mdifferentiableAt (by simp)).hasMFDerivAt.congr_mfderiv
          (ContinuousLinearMap.ext_ring (one_smul ℝ _).symm)

end FurtherProofs.ContactClass
