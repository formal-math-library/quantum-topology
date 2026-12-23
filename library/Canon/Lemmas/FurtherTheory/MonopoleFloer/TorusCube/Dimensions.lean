/-
The pairs of critical classes with rigid reducible trajectories on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Kinds
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Values

/-!
# The dimensions of the reducible moduli spaces

The times at which the components of the one-form change their signs are independent parameters of
a reducible trajectory, and a moving spinor has two more.  So the rigid reducible trajectories lie
over the edges of the cube, and those on which a section vanishes are the turns of the spinor.

## Main results

* `TorusCube.exists_edge_of_nonempty`: the rigid reducible trajectories.
* `TorusCube.exists_turn_of_nonempty`: those cut out by a section.
* `TorusCube.rigidTrajectories_eq`, `TorusCube.cutTrajectories_eq`: for some parameters there are no
  others.
* `TorusCube.mem_unstableClasses_of_isTrajectory`: the types of the ends.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter

noncomputable section

namespace FurtherTheory.TorusCube

variable {ν : Fin 3 → ℝ} {β : ℝ} {m : ℝ → Fin 3 → ℝ} {p : ℝ → ℍ[ℝ]}

/-- **Independent solutions bound the dimension** from below. -/
theorem card_le_of_hasReducibleDimension (hF : IsCubePath ν β m (fun _ => 0) p) {n : ℕ}
    (h : HasReducibleDimension isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (fun t => cubePoint (m t) 0 (p t)) n) {ι : Type*} [Fintype ι] {X : ι → ℝ → Fin 3 → ℝ}
    {N : ι → ℝ → ℍ[ℝ]}
    (hX : ∀ i, IsDecaying isLocalFrameOn_torus (torusFrame 0) (fun t => cubePoint (m t) 0 (p t))
        (fun t => cubeTangent (X i t) 0 (N i t)) ∧
      linearisedFlow isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (fun t => cubePoint (m t) 0 (p t)) (fun t => cubeTangent (X i t) 0 (N i t)) = 0)
    (hi : ∀ (c : ι → ℝ) (d : ℝ), ∑ i, c i • X i 0 = 0 →
      ∑ i, c i • N i 0 = d • (p 0 * unitI) → c = 0) : Fintype.card ι ≤ n := by
  obtain ⟨v, hv, hu⟩ := h
  have h1 (i : ι) := (hu _ (fun _ => rfl) (hX i).1 (hX i).2).exists
  choose a f hf ha using h1
  have h2 (j : Fin n) := exists_isCubeVariation hF (hv j).2.1 (hv j).2.2
  choose x ρ y _ hy using h2
  have h3 (i : ι) (z : FlatTorus 3) : X i 0 = ∑ j, a i j • x j 0 +
      fun l => -2 * frameDeriv torusFrame l (f i) z := by
    have h := congrFun (congrArg (fun v => v.1) (ha i 0)) z
    simpa [hy, cubeTangent, gaugeDirection, Prod.fst_sum] using h
  have h4 (i : ι) : N i 0 = ∑ j, a i j • y j 0 - f i 0 • (p 0 * unitI) := by
    have h := congrFun (congrArg (fun v => v.2.2) (ha i 0)) 0
    simpa [hy, cubeTangent, gaugeDirection, Prod.snd_sum, spinorSMul_I_torus, cubePoint,
      ← sub_eq_add_neg] using h
  have h5 (i : ι) : X i 0 = ∑ j, a i j • x j 0 := by
    refine (h3 i 0).trans (add_eq_left.2 (funext fun l => ?_))
    have h6 := integral_frameDeriv_eq_zero (hf i) (i := l)
    have h7 : frameDeriv torusFrame l (f i) = fun _ => frameDeriv torusFrame l (f i) 0 :=
      funext fun z => by
        have h := congrFun (add_left_cancel ((h3 i z).symm.trans (h3 i 0))) l
        simpa using h
    rw [h7] at h6
    simpa using h6
  have hL : Function.Injective (Matrix.of a).vecMulLinear := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun c hc => ?_)
    have h6 (j : Fin n) : ∑ i, c i * a i j = 0 := congrFun hc j
    refine hi c (-∑ i, c i * f i 0) ?_ ?_
    · simp_rw [h5, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, h6, zero_smul, Finset.sum_const_zero]
    · simp_rw [h4, smul_sub, Finset.smul_sum, smul_smul, Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, h6, zero_smul, Finset.sum_const_zero]
      rw [zero_sub, neg_smul]
  simpa using LinearMap.finrank_le_finrank_of_injective hL

/-- The component `k` of the one-form moves from `-1` to `1`. -/
def Crosses (m : ℝ → Fin 3 → ℝ) (k : Fin 3) : Prop := ∃ τ, ∀ t, m t k = crossForm (t + τ)

/-- A component of the one-form may move earlier or later. -/
theorem Crosses.exists_solution (hF : IsCubePath ν β m (fun _ => 0) p) {m₀ m₁ : Fin 3 → ℝ}
    {p₀ p₁ : ℍ[ℝ]} (hm0 : Tendsto m atBot (𝓝 m₀)) (hm1 : Tendsto m atTop (𝓝 m₁))
    (hp0 : Tendsto p atBot (𝓝 p₀)) (hp1 : Tendsto p atTop (𝓝 p₁)) {k : Fin 3} (hk : Crosses m k) :
    ∃ f : ℝ → ℝ, 0 < f 0 ∧ IsDecaying isLocalFrameOn_torus (torusFrame 0)
        (fun t => cubePoint (m t) 0 (p t)) (fun t => cubeTangent (Pi.single k (f t)) 0 0) ∧
      linearisedFlow isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (fun t => cubePoint (m t) 0 (p t)) (fun t => cubeTangent (Pi.single k (f t)) 0 0) = 0 := by
  obtain ⟨τ, hk⟩ := hk
  have h1 : ContDiff ℝ ∞ fun t => (flowUnstable (t + τ) * flowStable (t + τ)) ^ 2 :=
    ((contDiff_flowUnstable.mul contDiff_flowStable).pow 2).comp (contDiff_id.add contDiff_const)
  have h2 : IsCubeVariation ν β m (fun _ => 0) p
      (fun t => Pi.single k ((flowUnstable (t + τ) * flowStable (t + τ)) ^ 2)) (fun _ => 0)
      fun _ => 0 := by
    refine ⟨⟨(ContinuousLinearMap.single ℝ (fun _ => ℝ) k).contDiff.comp h1, contDiff_const,
      contDiff_const⟩, fun _ => inner_zero_right _, fun t j => ?_,
      fun t => (hasDerivAt_const t 0).congr_deriv (by simp),
      fun t => (hasDerivAt_const t 0).congr_deriv (by simp)⟩
    by_cases h : j = k
    · subst h
      simp only [Pi.single_eq_same, hk]
      exact (hasDerivAt_crossVelocity (t + τ)).comp_add_const t τ
    · simpa [Pi.single_eq_of_ne h] using hasDerivAt_const t (0 : ℝ)
  have hend {l l' : Filter ℝ} {P S : ℝ} {m' : Fin 3 → ℝ} {p' : ℍ[ℝ]} (hm : Tendsto m l (𝓝 m'))
      (hp : Tendsto p l (𝓝 p')) (hl : Tendsto (· + τ) l l') (hP : Tendsto flowUnstable l' (𝓝 P))
      (hS : Tendsto flowStable l' (𝓝 S)) (h : P * S = 0) :
      HasOrbitEnd l m (fun _ => 0) p
        (fun t => Pi.single k ((flowUnstable (t + τ) * flowStable (t + τ)) ^ 2)) (fun _ => 0)
        fun _ => 0 := by
    have h3 := (((hP.comp hl).mul (hS.comp hl)).pow 2)
    rw [h, zero_pow two_ne_zero] at h3
    refine ⟨_, 0, _, 0, hm, tendsto_const_nhds, hp, ?_, tendsto_const_nhds,
      by simpa using tendsto_const_nhds⟩
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) k).continuous.tendsto 0).comp h3
  exact ⟨_, pow_pos (mul_pos (flowUnstable_pos _) (flowStable_pos _)) 2, h2.isDecaying hF
    (hend hm0 hp0 (tendsto_atBot_add_const_right atBot τ tendsto_id) tendsto_flow_atBot.1
      tendsto_flow_atBot.2 (by simp))
    (hend hm1 hp1 (tendsto_atTop_add_const_right atTop τ tendsto_id) tendsto_flow_atTop.1
      tendsto_flow_atTop.2 (by simp))⟩

/-- **The components of the one-form move independently.** -/
theorem card_le_of_crosses (hF : IsCubePath ν β m (fun _ => 0) p) {m₀ m₁ : Fin 3 → ℝ}
    {p₀ p₁ : ℍ[ℝ]} (hm0 : Tendsto m atBot (𝓝 m₀)) (hm1 : Tendsto m atTop (𝓝 m₁))
    (hp0 : Tendsto p atBot (𝓝 p₀)) (hp1 : Tendsto p atTop (𝓝 p₁)) {S : Finset (Fin 3)}
    (hS : ∀ k ∈ S, Crosses m k) {n : ℕ} (h : HasReducibleDimension isLocalFrameOn_torus
      (torusFrame 0) (cubePerturbation ν β) (fun t => cubePoint (m t) 0 (p t)) n) :
    S.card ≤ n := by
  choose! f h0 hf using fun k hk => (hS k hk).exists_solution hF hm0 hm1 hp0 hp1
  have h2 := card_le_of_hasReducibleDimension hF h (ι := S)
    (X := fun k t => Pi.single k.1 (f k t)) (N := 0) (fun k => hf k k.2) fun c d hc _ => ?_
  · simpa using h2
  · funext k
    have h3 := congrFun hc k
    simpa [Finset.sum_apply, Pi.single_apply, (h0 k k.2).ne'] using h3

/-- **A moving spinor has two more parameters.** -/
theorem card_add_two_le_of_turn {x y : ℍ[ℝ]} (ex : unitI * x * unitI = x)
    (ey : unitI * y * unitI = -y) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {τ : ℝ}
    (hF : IsCubePath ν β m (fun _ => 0) fun t => turnSpinor x y (t + τ)) {m₀ m₁ : Fin 3 → ℝ}
    (hm0 : Tendsto m atBot (𝓝 m₀)) (hm1 : Tendsto m atTop (𝓝 m₁)) {S : Finset (Fin 3)}
    (hS : ∀ k ∈ S, Crosses m k) {n : ℕ} (h : HasReducibleDimension isLocalFrameOn_torus
      (torusFrame 0) (cubePerturbation ν β)
        (fun t => cubePoint (m t) 0 (turnSpinor x y (t + τ))) n) :
    S.card + 2 ≤ n := by
  have hp := tendsto_turnSpinor (x := x) (y := y) (τ := τ) 0
  choose! f h0 hf using fun k hk => (hS k hk).exists_solution hF hm0 hm1 hp.1.1 hp.2.1
  have h2 := card_le_of_hasReducibleDimension hF h (ι := S ⊕ Fin 2)
    (X := Sum.elim (fun k t => Pi.single k.1 (f k t)) 0)
    (N := Sum.elim 0 fun i t => turnVariation x y (![![1, 0, 0], ![0, 0, 1]] i) (t + τ))
    (fun i => ?_) fun c d hc hc' => ?_
  · simpa using h2
  · rcases i with k | i
    · exact hf k k.2
    · exact isDecaying_turnVariation ex ey hx hy hF hm0 hm1 _
  · have k (c : Fin 3 → ℝ) := inner_turnVariation ex ey hx hy c (0 + τ)
    rw [show turnSpinor x y (0 + τ) * unitI = turnVariation x y ![1, 1, 0] (0 + τ) by
      simp [turnSpinor, turnVariation, add_mul]] at hc'
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, smul_zero,
      Finset.sum_const_zero, zero_add, add_zero, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hc hc' k
    have h3 (q : ℍ[ℝ]) := congrArg (fun n => ⟪q, n⟫) hc'
    simp only [inner_add_right, real_inner_smul_right] at h3
    have k1 := h3 (y * unitI)
    have k2 := h3 (x * unitI)
    have k3 := h3 x
    simp only [(k _).1, (k _).2.1, (k _).2.2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, zero_mul, mul_zero, one_mul, zero_add, add_zero] at k1 k2 k3
    have hS := (flowStable_pos τ).ne'
    have hP := (flowUnstable_pos τ).ne'
    obtain rfl : d = 0 := by simpa [hP] using k1.symm
    funext i
    rcases i with k | i
    · have h3 := congrFun hc k
      simpa [Finset.sum_apply, Pi.single_apply, (h0 k k.2).ne'] using h3
    · fin_cases i
      · simpa [hS] using k2
      · simpa [hS, hP] using k3

variable {a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)}

/-- The class of constant data depends on the eigenspace alone. -/
theorem isRepresentedBy_of_eigenvalue (h0 : HasRates ν β) {m : Fin 3 → ℝ} {s : ℝ} {p q : ℍ[ℝ]}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (e : unitI * p * unitI = s • p) (e' : unitI * q * unitI = s • q)
    (ha : a.IsRepresentedBy _ _ _ (cubePoint m 0 p)) :
    a.IsRepresentedBy _ _ _ (cubePoint m 0 q) := by
  obtain ⟨z, hz, rfl⟩ := exists_eq_mul_phase hp hq e e'
  obtain ⟨hc, rfl⟩ := ha
  have hm := (exists_eigenvalue h0 hc).1
  have hc' := (isCriticalPoint_cube_iff h0).2 ⟨m, s, p * phase z, hm, hq, e', rfl⟩
  exact ⟨hc', (Quot.sound ⟨_, FurtherProofs.MonopoleKnot.const_mem_gaugeGroup hz,
    (gauge_cubePoint m 0 p z).symm⟩).symm⟩

/-- **The reducible trajectories** and bounds for their dimensions: the components in `S` of the
one-form move, and so does the spinor if its eigenspaces differ. -/
theorem exists_of_isTrajectory (h0 : HasRates ν β) {γ : ℝ → BlownUp (FlatTorus 3)}
    (hγ : IsTrajectory isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) a b γ)
    (hr : ∀ t, (γ t).radius = 0) :
    ∃ (m : Fin 3 → ℝ) (p q : ℍ[ℝ]) (S : Finset (Fin 3)), (∀ k, m k ^ 2 = 1) ∧
      (∀ k ∈ S, m k = -1) ∧ ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ a.IsRepresentedBy _ _ _ (cubePoint m 0 p) ∧
      b.IsRepresentedBy _ _ _ (cubePoint (S.piecewise 1 m) 0 q) ∧
      ((p = q ∧ (∃ s : ℝ, s ^ 2 = 1 ∧ unitI * p * unitI = s • p) ∧
          (∀ t, (γ t).spinor = fun _ => p) ∧ (S = ∅ → ∀ t, γ t = γ 0) ∧
          ∀ {n}, HasReducibleDimension isLocalFrameOn_torus (torusFrame 0)
            (cubePerturbation ν β) γ n → S.card ≤ n) ∨
        unitI * p * unitI = p ∧ unitI * q * unitI = -q ∧
          ∀ {n}, HasReducibleDimension isLocalFrameOn_torus (torusFrame 0)
            (cubePerturbation ν β) γ n → S.card + 2 ≤ n) := by
  classical
  obtain ⟨m, r, p, hF, ⟨m₀, p₀, ha, hm0, -, hp0⟩, ⟨m₁, p₁, hb, hm1, -, hp1⟩, rfl⟩ :=
    exists_isCubePath_of_isTrajectory h0 hγ
  obtain rfl : r = fun _ => 0 := funext hr
  obtain ⟨k0, n0, s₀, hs₀, e0⟩ := exists_eigenvalue h0 ha.1
  obtain ⟨-, n1, s₁, -, e1⟩ := exists_eigenvalue h0 hb.1
  have hk (k : Fin 3) := eq_const_or_eq_crossForm (fun t => hF.hasDerivAt_form t k)
    (tendsto_pi_nhds.1 hm0 k) (tendsto_pi_nhds.1 hm1 k)
  have hS (k : Fin 3) (h : k ∈ Finset.univ.filter fun k => m₁ k ≠ m₀ k) :
      m₀ k = -1 ∧ m₁ k = 1 ∧ Crosses m k :=
    (hk k).resolve_left fun h' => (Finset.mem_filter.1 h).2 h'.1
  have h1 : (Finset.univ.filter fun k => m₁ k ≠ m₀ k).piecewise 1 m₀ = m₁ := funext fun k => by
    by_cases h : k ∈ Finset.univ.filter fun k => m₁ k ≠ m₀ k
    · rw [Finset.piecewise_eq_of_mem _ _ _ h, (hS k h).2.1, Pi.one_apply]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ h]
      simpa [eq_comm] using h
  have hc (k : Fin 3) (h : k ∈ Finset.univ.filter fun k => m₁ k ≠ m₀ k) : Crosses m k :=
    (hS k h).2.2
  refine ⟨m₀, p₀, p₁, _, k0, fun k hk => (hS k hk).1, n0, n1, ha, by rwa [h1], ?_⟩
  rcases eq_const_or_eq_flow hF.norm_eq_one hF.hasDerivAt_spinor hp0 hp1 e0 e1 with
    ⟨-, h2⟩ | ⟨rfl, rfl, τ, h2⟩
  · refine .inl ⟨?_, ⟨s₀, hs₀, e0⟩, fun t => funext fun _ => h2 t, fun hS t => ?_,
      card_le_of_crosses hF hm0 hm1 hp0 hp1 hc⟩
    · exact tendsto_nhds_unique (tendsto_const_nhds.congr fun t => (h2 t).symm) hp1
    · have h3 (t : ℝ) : m t = m₀ := funext fun k => by
        have h4 : m₁ k = m₀ k := by
          by_contra h
          exact (Finset.notMem_empty k) (hS ▸ Finset.mem_filter.2 ⟨Finset.mem_univ k, h⟩)
        exact ((hk k).resolve_right fun h => by linarith [h.1, h.2.1]).2 t
      show cubePoint (m t) 0 (p t) = cubePoint (m 0) 0 (p 0)
      rw [h3, h3, h2, h2]
  · rw [one_smul] at e0
    rw [neg_one_smul] at e1
    obtain rfl : p = fun t => turnSpinor p₀ p₁ (t + τ) := funext h2
    exact .inr ⟨e0, e1, card_add_two_le_of_turn e0 e1 n0 n1 hF hm0 hm1 hc⟩

/-- **The rigid reducible trajectories** lie over the edges of the cube. -/
theorem exists_edge_of_nonempty (h0 : HasRates ν β) {m : Fin 3 → ℝ} {p : ℍ[ℝ]} {s : ℝ}
    (hp : ‖p‖ = 1) (hs : unitI * p * unitI = s • p) (ha : a.IsRepresentedBy _ _ _ (cubePoint m 0 p))
    (h : (rigidReducibleTrajectories isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      a b).Nonempty) :
    ∃ k, m k = -1 ∧ b.IsRepresentedBy _ _ _ (cubePoint (Function.update m k 1) 0 p) := by
  obtain ⟨_, γ, hγ, hc, hr, hd, -⟩ := h
  obtain ⟨m', q, q', S, -, hS, hq, -, ha', hb, ⟨rfl, -, -, h1, hn⟩ | ⟨-, -, h⟩⟩ :=
    exists_of_isTrajectory h0 hγ hr
  · obtain ⟨k, rfl⟩ : ∃ k, S = {k} := by
      refine Finset.card_eq_one.1 (le_antisymm (hn hd) (Finset.card_pos.2 ?_))
      by_contra hS
      have h2 := h1 (Finset.not_nonempty_iff_eq_empty.1 hS)
      refine hc fun t => ?_
      rw [h2 t]
      exact (FurtherProofs.MonopoleKnot.equivalence_areGaugeEquivalent
        (he := isLocalFrameOn_torus) (u := torusFrame (d := 3) 0) (torusFrame_ne_zero 0)).refl _
    obtain ⟨rfl, z, -, rfl⟩ := exists_phase_of_isRepresentedBy hp ha ha'
    rw [Finset.piecewise_singleton, Pi.one_apply] at hb
    exact ⟨k, hS k (Finset.mem_singleton_self k), isRepresentedBy_of_eigenvalue h0 hq hp
      (by rw [unitI_mul_mul_phase, hs, smul_mul_assoc]) hs hb⟩
  · have := h hd
    omega

section Reducible

variable (hν : ν ≤ 0) (h0 : HasRates ν β)
include hν h0

/-- **No trajectory leads from an unstable to a stable class** if the rate does not grow with the
form. -/
theorem mem_unstableClasses_of_isTrajectory {γ : ℝ → BlownUp (FlatTorus 3)}
    (hγ : IsTrajectory isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) a b γ)
    (ha : a ∈ unstableClasses isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)) :
    b ∈ unstableClasses isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) := by
  obtain ⟨m, p, q, S, -, hS, hp, hq, ha', hb, h⟩ := exists_of_isTrajectory h0 hγ
    (radius_eq_zero_of_isTrajectory hν h0 hγ)
  have h1 : ν ⬝ᵥ S.piecewise 1 m ≤ ν ⬝ᵥ m := Finset.sum_le_sum fun k _ => by
    refine mul_le_mul_of_nonpos_left ?_ (hν k)
    by_cases hk : k ∈ S
    · simp [hk, hS k hk]
    · simp [hk]
  rcases h with ⟨rfl, ⟨s, -, e⟩, -⟩ | ⟨ep, eq, -⟩
  · rw [mem_unstableClasses_iff hp e ha' h0] at ha
    rw [mem_unstableClasses_iff hp e hb h0]
    linarith
  · rw [mem_unstableClasses_iff hp (ep.trans (one_smul ℝ p).symm) ha' h0] at ha
    rw [mem_unstableClasses_iff hq (eq.trans (neg_one_smul ℝ q).symm) hb h0]
    linarith

/-- **All rigid trajectories are reducible** if the rate does not grow with the form. -/
theorem rigidTrajectories_eq :
    rigidTrajectories isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) a b =
      rigidReducibleTrajectories isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) a b :=
  Set.ext fun _ => exists_congr fun _ => and_congr_right fun hγ => and_congr_right fun _ => by
    rw [hasDimension_iff hν h0 hγ]
    exact (and_iff_right (radius_eq_zero_of_isTrajectory hν h0 hγ)).symm

/-- **All trajectories cut out by a section are reducible** if the rate does not grow with the
form. -/
theorem cutTrajectories_eq (σ : BlownUp (FlatTorus 3) → ℂ) :
    cutTrajectories isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) σ a b =
      cutReducibleTrajectories isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) σ a b :=
  Set.ext fun _ => exists_congr fun _ => and_congr_right fun hγ => by
    rw [hasDimension_iff hν h0 hγ]
    exact (and_iff_right (radius_eq_zero_of_isTrajectory hν h0 hγ)).symm

end Reducible

variable {x y : ℍ[ℝ]} (ex : unitI * x * unitI = x) (ey : unitI * y * unitI = -y) (hx : ‖x‖ = 1)
  (hy : ‖y‖ = 1)
include ex ey hx hy

/-- **The reducible trajectories on which the section vanishes** lie between the eigenspaces. -/
theorem exists_turn_of_nonempty (h0 : HasRates ν β) (h : (cutReducibleTrajectories
      isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) (valueSection (x - y))
        a b).Nonempty) :
    ∃ m : Fin 3 → ℝ, (∀ j, m j ^ 2 = 1) ∧ a.IsRepresentedBy _ _ _ (cubePoint m 0 x) ∧
      b.IsRepresentedBy _ _ _ (cubePoint m 0 y) := by
  obtain ⟨_, γ, hγ, hr, hd, hz, -⟩ := h
  obtain ⟨m, p, q, S, hm, -, hp, hq, ha, hb, ⟨rfl, ⟨s, hs, e⟩, h1, -⟩ | ⟨ep, eq, h⟩⟩ :=
    exists_of_isTrajectory h0 hγ hr
  · have h2 : pairing (x - y) p = 0 := by
      rw [← hz, valueSection_eq, h1]
    obtain ⟨hX, hY⟩ := pairing_sub ex ey hx hy
    rcases mul_self_eq_one_iff.1 ((sq s).symm.trans hs) with rfl | rfl
    · obtain ⟨w, hw, rfl⟩ := exists_eq_mul_phase hx hp (by rw [ex, one_smul]) e
      rw [pairing_mul_phase, hX, mul_one] at h2
      simp [h2] at hw
    · obtain ⟨w, hw, rfl⟩ := exists_eq_mul_phase hy hp (by rw [ey, neg_one_smul]) e
      rw [pairing_mul_phase, hY, mul_neg_one, neg_eq_zero] at h2
      simp [h2] at hw
  · obtain rfl : S = ∅ := Finset.card_eq_zero.1 (by have := h hd; omega)
    rw [Finset.piecewise_empty] at hb
    exact ⟨m, hm, isRepresentedBy_of_eigenvalue h0 hp hx (s := 1) (by rw [ep, one_smul])
      (by rw [ex, one_smul]) ha, isRepresentedBy_of_eigenvalue h0 hq hy (s := -1)
        (by rw [eq, neg_one_smul]) (by rw [ey, neg_one_smul]) hb⟩

end FurtherTheory.TorusCube
