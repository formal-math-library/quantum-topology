/-
The two sides of a crossing and the moves of its twisted family.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.Cone
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.Setup
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.SlideTubes
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.Twist
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.FamilyChange
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Reparam

/-!
# The sides of a crossing as moved circles

Two families through one field make one family of the pairs of small parameters.  For a crossing
and its twisted family the two moving parameters change the real part of the normal coordinate in
opposite senses, as do the two directions of time.  So each side of the crossing is one step from
the member which moves the circle to the same side.

## Main results

* `HandleCalculus.Cerf.IsOrderedFamily.exists_joint`: two families through one field;
* `HandleCalculus.Cerf.IsTwist.exists_flow_shift`: the orbit of the crossing under a shift;
* `HandleCalculus.Cerf.IsTwist.eventually_isFieldStep_compare`: the two sides.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

open GeneralPosition Rechart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {m : ℕ} {g : M → ℝ} {a b : ℝ}
  {c : Fin m → ℂ × ℂ → M}

/-- Two families with common boxes through one field make, near it, one family of the pairs of
parameters. -/
theorem IsOrderedFamily.exists_joint {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {W : P → M → EuclideanSpace ℝ (Fin 4)} {ψ : P → ℝ → M → M}
    {V : Q → M → EuclideanSpace ℝ (Fin 4)} {φ : Q → ℝ → M → M}
    (F : IsOrderedFamily g a b W ψ c) (G : IsOrderedFamily g a b V φ c) {u₀ : P}
    (h0 : V 0 = W u₀) :
    ∃ (Φ : P × Q → M → EuclideanSpace ℝ (Fin 4)) (Ψ : P × Q → ℝ → M → M),
      IsOrderedFamily g a b Φ Ψ c ∧ Φ 0 = W u₀ ∧
      (∀ᶠ x in 𝓝 (0 : P), Φ (x, 0) = W (u₀ + x)) ∧ ∀ᶠ q in 𝓝 (0 : Q), Φ (0, q) = V q := by
  set X := W u₀
  set U : P × Q → M → EuclideanSpace ℝ (Fin 4) := fun z x =>
    W (u₀ + z.1) x + (V z.2 x + -X x)
  have hU : IsSmoothFieldFamily U :=
    (IsSmoothFieldFamily.comp F.smooth (contDiff_const.add contDiff_fst)).add
      ((IsSmoothFieldFamily.comp G.smooth contDiff_snd).add
        (isSmoothFieldFamily_const (F.pseudo u₀).contMDiff_field.neg_section))
  have hU0 : U 0 = X := funext fun x => by simp [U, h0, X]
  have hcrit : ∀ p, IsCriticalPoint (𝓡 4) g p → ∀ᶠ x in 𝓝 p, ∀ z, U z x = X x := fun p hp => by
    filter_upwards [F.eventuallyEq p hp, G.eventuallyEq p hp] with x hx hx' z
    simp only [U, X]
    rw [hx, hx u₀, hx' z.2, h0]
    simp [X, hx u₀]
  have hrate : Continuous fun q : (P × Q) × M =>
      differential (𝓡 4) 𝓘(ℝ, ℝ) g q.2 (U q.1 q.2) :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := ∞)).continuous.comp
      ((F.isMorse.1.continuous_tangentMap (by simp)).comp (contMDiff_family_field hU).continuous)
  have hpos : ∀ᶠ z : P × Q in 𝓝 0, ∀ x ∈ (univ : Set M),
      IsCriticalPoint (𝓡 4) g x ∨ 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) g x (U z x) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun z x => IsCriticalPoint (𝓡 4) g x ∨
        0 < differential (𝓡 4) 𝓘(ℝ, ℝ) g x (U z x)) fun x _ => ?_
    by_cases hx : IsCriticalPoint (𝓡 4) g x
    · refine (continuousAt_snd.eventually (hcrit x hx)).mono fun q hq => ?_
      by_cases hq' : IsCriticalPoint (𝓡 4) g q.2
      · exact .inl hq'
      · exact .inr (by rw [hq q.1]; exact (F.pseudo u₀).pos _ hq')
    · refine (hrate.continuousAt.eventually (eventually_gt_nhds ?_)).mono fun q hq => .inr hq
      show 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) g x (U 0 x)
      rw [hU0]
      exact (F.pseudo u₀).pos x hx
  obtain ⟨ε, hε, hεU⟩ := Metric.eventually_nhds_iff_ball.1 hpos
  let β : ContDiffBump (0 : P × Q) := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  set σ : P × Q → P × Q := fun z => β z • z
  have hσ : ContDiff ℝ ∞ σ := β.contDiff.smul contDiff_id
  have hσball : ∀ z, σ z ∈ ball (0 : P × Q) ε := fun z => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg β.nonneg]
    rcases lt_or_ge ‖z‖ (ε / 2) with hz | hz
    · exact (mul_le_of_le_one_left (norm_nonneg z) β.le_one).trans_lt (by linarith)
    · rw [β.zero_of_le_dist (by rwa [dist_zero_right]), zero_mul]
      exact hε
  have hσ1 : ∀ᶠ z in 𝓝 (0 : P × Q), σ z = z :=
    β.eventuallyEq_one.mono fun z hz => by simp [σ, hz]
  have hσ0 : U (σ 0) = X := by simp [σ, hU0]
  have hpg : ∀ z, IsPseudoGradient g (U (σ z)) := fun z =>
    ⟨hU.contMDiff_field _, fun p hp =>
      ((hcrit p hp).self_of_nhds _).trans ((F.pseudo u₀).eq_zero p hp),
      fun x hx => (hεU _ (hσball z) x (mem_univ x)).resolve_left hx⟩
  choose Ψ hΨ using fun z => exists_isFlowOf (hpg z).contMDiff_field
  obtain ⟨j, hj, hv⟩ := F.exists_index
  refine ⟨fun z => U (σ z), Ψ, ⟨F.isMorse, IsSmoothFieldFamily.comp hU hσ, hΨ, hpg,
    ⟨j, fun z q => (hj u₀ q).congr ((hcrit q.1 q.2).mono fun x hx => hx _), hv⟩,
    fun p hp => (hcrit p hp).mono fun x hx z => (hx _).trans (hx _).symm,
    fun z i => isFlowBox_of_eqOn (F.isFlowBox u₀ i) (F.isFlow u₀) (hΨ z)
      (hpg z).contMDiff_field fun x hx => ?_, F.disjoint,
    fun p => by rw [hσ0]; exact F.centre' u₀ p⟩, hσ0, ?_, ?_⟩
  · show W (u₀ + (σ z).1) x + (V (σ z).2 x + -X x) = X x
    rw [eqOn_of_isFlowBox (F.isFlow _) (F.isFlow u₀) (F.isFlowBox _ i) (F.isFlowBox u₀ i) hx,
      eqOn_of_isFlowBox (G.isFlow _) (G.isFlow 0) (G.isFlowBox _ i) (G.isFlowBox 0 i) hx, h0]
    simp [X]
  · have hc : Tendsto (fun x : P => (x, (0 : Q))) (𝓝 0) (𝓝 0) :=
      (continuous_id.prodMk continuous_const).tendsto' _ _ rfl
    filter_upwards [hc.eventually hσ1] with x hx
    funext y
    simp [hx, U, h0, X]
  · have hc : Tendsto (fun q : Q => ((0 : P), q)) (𝓝 0) (𝓝 0) :=
      (continuous_const.prodMk continuous_id).tendsto' _ _ rfl
    filter_upwards [hc.eventually hσ1] with q hq
    funext y
    simp only [hq, U, add_zero, X]
    abel

namespace IsTwist

variable {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {l k : Fin m} {v v' : ℝ}
  {D : TwistData M} (T : IsTwist g a b X φ c l k v v' D)
include T

omit [T2Space M] [CompactSpace M] in
/-- An orbit from below the band through the middle of the circle of the end meets its side,
under a member which shifts this circle, at the shifted place. -/
theorem exists_flow_shift {x : M} (hx : g x < v) {t : ℝ} (ht : φ t x = c k (1, 0))
    {p : Fin 4 → ℝ} (hp : ∀ i, |p i| ≤ 1) (hp0 : p 0 = 0) (hp3 : p 3 = 0)
    (h2 : |twistGraph p 0| ≤ 2) (hs : |D.scale * twistGraph p 0| < D.side) :
    ∃ t', D.flow p t' x = c k (1, ((-(D.scale * twistGraph p 0) : ℝ) : ℂ)) := by
  set r := twistGraph p 0
  set q : ℂ × ℝ := (⟨0, -r⟩, 0)
  have hq : D.coord q = (0, ((-(D.scale * r) : ℝ) : ℂ)) := by
    simp [q, TwistData.coord, crossingChart]
  have hqd : q ∈ D.domain := by
    show |(D.coord q).1| < 3 ∧ ‖(D.coord q).2‖ < D.side
    rw [hq, Complex.norm_real, norm_neg, Real.norm_eq_abs]
    exact ⟨by norm_num, hs⟩
  have hmove : D.move p q = 0 := by
    rw [T.move_eq p hp q (by simpa [hp3, T.straighten_zero, q] using h2)
      (by simp [hp3, T.straighten_zero, q]), hp0, hp3, T.untwist_zero, T.straighten_zero]
    refine Prod.ext (Complex.ext (by simp [twistShift, q]) ?_) (by simp [twistShift, q])
    show -r + twistGraph p 0 = 0
    simp [r]
  have h0d : (0 : ℂ × ℝ) ∈ D.domain := hmove ▸ T.move_mem hqd
  set e := D.point φ (fun x => g x - v) (c k)
  -- up to the band
  obtain ⟨s, hs0⟩ := T.exists_flow_point 0
  have hc0 : D.coord 0 = (0, 0) := by simp [TwistData.coord, crossingChart]
  rw [hc0, Circle.exp_zero, Circle.coe_one, ← ht] at hs0
  have hup : φ (t - s) x = e 0 := by
    rw [show t - s = -s + t by ring, T.isFlow.map_add, ← hs0, T.isFlow.neg_apply]
  have hτ : 0 ≤ t - s := by
    by_contra hlt
    have h1 := monotone_height T.pseudo T.isFlow T.family.isMorse.1 x (le_of_lt (not_le.1 hlt))
    simp only [T.isFlow.map_zero, hup, e, T.apply_point h0d] at h1
    exact hx.not_ge h1
  have hup' : D.flow p (t - s) x = e 0 := by
    have h1 := T.flow_below p (-(t - s)) (e 0) (T.apply_point h0d).le (neg_nonpos.2 hτ)
    have h2 : φ (-(t - s)) (e 0) = x := by rw [← hup, T.isFlow.neg_apply]
    conv_lhs => rw [← h2, ← h1]
    exact (T.family.isFlow p).apply_neg _ _
  -- through the band and out at the side
  have htr := T.transfer p q hqd
  rw [hmove] at htr
  obtain ⟨s', hs'⟩ := T.exists_flow_point q
  rw [hq, Circle.exp_zero, Circle.coe_one] at hs'
  have hside : v' < g (c k (1, ((-(D.scale * r) : ℝ) : ℂ))) := by
    refine T.lt_endBox ⟨by simp, ?_⟩
    rw [Complex.norm_real, norm_neg, Real.norm_eq_abs]
    exact (hs.trans_le T.side_mem.2).trans one_lt_two
  have htop : g (φ (v' - v) (e q)) = v' := by
    rw [height_eq_add T.pseudo T.isFlow T.family.isMorse.1 T.unit (T.apply_point hqd)
      ⟨by linarith [T.lt'], le_rfl⟩]
    ring
  have hle : v' - v ≤ s' := by
    by_contra hlt
    have h1 := monotone_height T.pseudo T.isFlow T.family.isMorse.1 (e q)
      (le_of_lt (not_le.1 hlt))
    simp only [e] at h1 htop
    simp only [hs', htop] at h1
    exact h1.not_gt hside
  refine ⟨s' - (v' - v) + ((v' - v) + (t - s)), ?_⟩
  rw [(T.family.isFlow p).map_add, (T.family.isFlow p).map_add, hup', htr,
    T.flow_above p _ _ htop.ge (by linarith), ← T.isFlow.map_add, sub_add_cancel, hs']

end IsTwist

/-- **The sides of a crossing**: each is one step from the member of the twisted family which
moves the circle of the end to its side. -/
theorem IsTwist.eventually_isFieldStep_compare {W : ℝ → M → EuclideanSpace ℝ (Fin 4)}
    {ψ : ℝ → ℝ → M → M} {u₀ : ℝ} {l k : Fin m} {v v' : ℝ} {G : ℝ × ℂ → ℝ × ℂ} {D : TwistData M}
    (C : IsCrossing g a b W ψ c u₀ l k v v' G)
    (T : IsTwist g a b (W u₀) (ψ u₀) c l k v v' D) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ),
      (IsFieldStep (W (u₀ + x)) (D.field (Pi.single 1 x)) ∧
        IsFieldStep (W (u₀ - x)) (D.field (Pi.single 2 x))) ∨
      (IsFieldStep (W (u₀ - x)) (D.field (Pi.single 1 x)) ∧
        IsFieldStep (W (u₀ + x)) (D.field (Pi.single 2 x))) := by
  obtain ⟨Φ, Ψ, H, hΦ0, hΦx, hΦp⟩ := C.family.exists_joint T.family T.zero
  have hflow : ∀ {z : ℝ × (Fin 4 → ℝ)} {χ : ℝ → M → M}, IsFlowOf χ (Φ z) → Ψ z = χ :=
    fun {z χ} hχ => by
      funext t x
      exact hχ.eq_of_forall_eq (H.isFlow z) (H.pseudo z).contMDiff_field (fun s => rfl) t
  have hΨ0 : Ψ 0 = ψ u₀ := hflow (hΦ0.symm ▸ C.family.isFlow u₀)
  have honly : ∀ l' k' e, IsConnection (Ψ 0) (c l') (c k') e →
      l' = l ∧ k' = k ∧ e = (Circle.exp 0 : ℂ) := fun l' k' e h => by
    simpa using C.only l' k' e (hΨ0 ▸ h)
  obtain ⟨t₀, γ, hγ, hγd, hγ2, hγ1, hev, hiff⟩ := H.exists_connection_coord (u₀ := 0) (θ₀ := 0)
    (l := l) (k := k) (by simpa [hΨ0] using C.connection)
  set p₀ : (ℝ × (Fin 4 → ℝ)) × ℝ := (0, 0)
  have hγ1' : (γ p₀).1 ≠ 0 := norm_ne_zero_iff.1 (by rw [hγ1]; exact one_ne_zero)
  set N : (ℝ × (Fin 4 → ℝ)) × ℝ → ℂ := fun q => ‖(γ q).1‖ • (γ q).2
  set DN := fderiv ℝ N p₀
  have hN : HasFDerivAt N DN p₀ :=
    (((hγ.fst.norm ℝ hγ1').smul hγ.snd).differentiableAt (by simp)).hasFDerivAt
  have hN0 : N p₀ = 0 := by simp [N, hγ2]
  have hiff' : ∀ᶠ q in 𝓝 p₀,
      IsConnection (Ψ q.1) (c l) (c k) (Circle.exp q.2 : ℂ) → N q = 0 :=
    hiff.mono fun q hq hc => by simp [N, hq.1 hc]
  obtain ⟨t₁, γ', D', hγ', hγ'0, hev', hD', hD1, hD2, hD3⟩ := C.coord
  -- along the time and the angle
  have hsl : ∀ z : ℝ × ℝ, DN ((z.1, 0), z.2) = D' z := by
    set L : ℝ × ℝ →L[ℝ] (ℝ × (Fin 4 → ℝ)) × ℝ :=
      ((ContinuousLinearMap.inl ℝ ℝ (Fin 4 → ℝ)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)
    set sh : ℝ × ℝ → ℝ × ℝ := fun q => (u₀ + q.1, q.2)
    have hsh0 : sh 0 = (u₀, 0) := by simp [sh]
    have hsh : HasFDerivAt sh (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 :=
      ((hasFDerivAt_fst.const_add u₀).prodMk hasFDerivAt_snd).congr_fderiv (by ext <;> simp)
    have hL0 : L 0 = p₀ := map_zero L
    have hval : (fun q => N (L q)) =ᶠ[𝓝 0] fun q => ‖(γ' (sh q)).1‖ • (γ' (sh q)).2 := by
      have hcL : ContinuousAt (fun q => γ (L q)) 0 :=
        ContinuousAt.comp (g := γ) (by rw [hL0]; exact hγ.continuousAt) L.continuous.continuousAt
      have hcs : ContinuousAt (fun q => γ' (sh q)) 0 :=
        ContinuousAt.comp (g := γ') (by rw [hsh0]; exact hγ'.continuousAt) hsh.continuousAt
      refine (H.eventually_invariant_eq k (u := fun q : ℝ × ℝ => (q.1, (0 : Fin 4 → ℝ))) hcL hcs
        (by rw [hL0]; exact hγd) (by rw [hsh0, hγ'0]; simp [boxDomain])
        (by rw [hL0]; exact hγ1') (by rw [hsh0, hγ'0]; exact one_ne_zero) (by rw [hL0]; exact hγ2)
        (by rw [hsh0, hγ'0]) ?_).mono fun q hq => hq.1
      filter_upwards [(L.continuous.tendsto' 0 p₀ hL0).eventually hev,
        hsh.continuousAt.eventually (p := fun z : ℝ × ℝ =>
          c k (γ' z) = ψ z.1 t₁ (c l (0, (Circle.exp z.2 : ℂ)))) (by rw [hsh0]; exact hev'),
        (continuous_fst.tendsto' (0 : ℝ × ℝ) 0 rfl).eventually hΦx] with q h1 h2 h3
      refine ⟨t₁ - t₀, ?_⟩
      have e : Ψ (q.1, 0) = ψ (u₀ + q.1) := hflow (h3.symm ▸ C.family.isFlow _)
      rw [h1, h2, show (L q).1 = (q.1, (0 : Fin 4 → ℝ)) from rfl, e,
        ← (C.family.isFlow _).map_add, sub_add_cancel]
      rfl
    have h1 : HasFDerivAt (fun q => N (L q)) (DN.comp L) 0 :=
      HasFDerivAt.comp (g := N) 0 (by rw [hL0]; exact hN) L.hasFDerivAt
    have h2 : HasFDerivAt (fun q => ‖(γ' q).1‖ • (γ' q).2) D' (u₀, 0) :=
      (hasFDerivAt_smul_of_eq_zero ((hγ'.fst.norm ℝ (by rw [hγ'0]; exact one_ne_zero))
        |>.differentiableAt (by simp)) hD' (by rw [hγ'0])).congr_fderiv (by simp [hγ'0])
    have h3 : HasFDerivAt (fun q => ‖(γ' (sh q)).1‖ • (γ' (sh q)).2) D' 0 :=
      (HasFDerivAt.comp (g := fun q => ‖(γ' q).1‖ • (γ' q).2) 0 (by rw [hsh0]; exact h2)
        hsh).congr_fderiv (ContinuousLinearMap.comp_id _)
    exact fun z => DFunLike.congr_fun ((h1.congr_of_eventuallyEq hval.symm).unique h3) z
  -- along a shift
  have hmove : ∀ (i : Fin 4) (κ : ℝ), i ≠ 0 → i ≠ 3 →
      (∀ t, twistGraph (Pi.single i t) 0 = κ * t) →
      DN ((0, Pi.single i 1), 0) = ((-(D.scale * κ) : ℝ) : ℂ) := by
    intro i κ hi0 hi3 hκ
    set d : (ℝ × (Fin 4 → ℝ)) × ℝ := ((0, Pi.single i 1), 0)
    set L : ℝ →L[ℝ] (ℝ × (Fin 4 → ℝ)) × ℝ := (1 : ℝ →L[ℝ] ℝ).smulRight d
    have hL : ∀ t, L t = ((0, Pi.single i t), 0) := fun t => by
      simp [L, d, ← Pi.single_smul]
    have hL0 : L 0 = p₀ := map_zero L
    have hx₀ : g (c l (0, 1)) < v := by
      refine (T.box_sides l).elim (fun h => h _ ⟨by simp, by simp⟩) fun h => ?_
      linarith [h 0 (by simp [boxDomain]), T.below, T.lt']
    have horig : ψ u₀ t₁ (c l (0, 1)) = c k (1, 0) := by
      rw [← hγ'0, hev'.self_of_nhds]
      simp
    have hval : (fun t => N (L t)) =ᶠ[𝓝 0] fun t => t • ((-(D.scale * κ) : ℝ) : ℂ) := by
      have hcL : ContinuousAt (fun t => γ (L t)) 0 :=
        ContinuousAt.comp (g := γ) (by rw [hL0]; exact hγ.continuousAt) L.continuous.continuousAt
      have hs : Tendsto (fun t : ℝ => Pi.single i t) (𝓝 0) (𝓝 (0 : Fin 4 → ℝ)) :=
        (continuous_single i).tendsto' _ _ (Pi.single_zero i)
      have hk : Tendsto (fun t : ℝ => |κ * t|) (𝓝 0) (𝓝 0) :=
        (continuous_const.mul continuous_id).abs.tendsto' _ _ (by simp)
      have hk' : Tendsto (fun t : ℝ => |D.scale * (κ * t)|) (𝓝 0) (𝓝 0) :=
        (continuous_const.mul (continuous_const.mul continuous_id)).abs.tendsto' _ _ (by simp)
      have hone : ∀ᶠ t in 𝓝 (0 : ℝ), |t| ≤ 1 :=
        continuous_abs.continuousAt.eventually (eventually_le_nhds (by simp))
      refine (H.eventually_invariant_eq k
        (u := fun t : ℝ => ((0 : ℝ), (Pi.single i t : Fin 4 → ℝ)))
        (β := fun t : ℝ => ((1 : ℂ), ((-(D.scale * (κ * t)) : ℝ) : ℂ))) hcL
        (by fun_prop) (by rw [hL0]; exact hγd) (by simp [boxDomain]) (by rw [hL0]; exact hγ1')
        one_ne_zero (by rw [hL0]; exact hγ2) (by simp) ?_).mono fun t ht => ?_
      · filter_upwards [(L.continuous.tendsto' 0 p₀ hL0).eventually hev, hs.eventually hΦp, hone,
          hk.eventually (eventually_le_nhds zero_lt_two),
          hk'.eventually (eventually_lt_nhds T.side_mem.1)] with t h1 h2 h3 h4 h5
        obtain ⟨t', ht'⟩ := T.exists_flow_shift hx₀ horig (p := Pi.single i t)
          (fun j => by by_cases hj : j = i <;> simp [hj, h3])
          (Pi.single_eq_of_ne (M := fun _ : Fin 4 => ℝ) hi0.symm t)
          (Pi.single_eq_of_ne (M := fun _ : Fin 4 => ℝ) hi3.symm t)
          (by rw [hκ]; exact h4) (by rw [hκ]; exact h5)
        have e : Ψ (0, Pi.single i t) = D.flow (Pi.single i t) :=
          hflow (h2.symm ▸ T.family.isFlow _)
        refine ⟨t' - t₀, ?_⟩
        show Ψ (0, Pi.single i t) _ (c k (γ (L t))) = _
        rw [h1, hL, e, ← (T.family.isFlow _).map_add, sub_add_cancel]
        simpa [hκ] using ht'
      · show ‖(γ (L t)).1‖ • (γ (L t)).2 = _
        rw [ht.1]
        simp only [norm_one, one_smul, Complex.real_smul]
        push_cast
        ring
    have h1 : HasDerivAt (fun t => N (L t)) (DN (L 1)) 0 :=
      (HasFDerivAt.comp (g := N) 0 (by rw [hL0]; exact hN) L.hasFDerivAt).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => t • ((-(D.scale * κ) : ℝ) : ℂ))
        ((-(D.scale * κ) : ℝ) : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const ((-(D.scale * κ) : ℝ) : ℂ)
    rw [← (h1.congr_of_eventuallyEq hval.symm).unique h2, hL]
  have hre : (DN (0, 1)).re = 0 := by rw [← hD2, ← hsl]; rfl
  have hne : DN (0, 1) ≠ 0 := fun h => hD3 (by rw [← hsl]; exact h)
  have h1 : (DN ((0, Pi.single 1 1), 0)).re = 3 * D.scale := by
    rw [hmove 1 (-3) (by decide) (by decide) fun t => by
      rw [twistGraph_zero, Pi.single_eq_same, Pi.single_eq_of_ne (by decide)]; ring,
      Complex.ofReal_re]
    ring
  have h2 : (DN ((0, Pi.single 2 1), 0)).re = -6 * D.scale := by
    rw [hmove 2 6 (by decide) (by decide) fun t => by
      rw [twistGraph_zero, Pi.single_eq_same, Pi.single_eq_of_ne (by decide)]; ring,
      Complex.ofReal_re]
    ring
  set r := (D' (1, 0)).re
  have hplus : (DN ((1, 0), 0)).re = r := congrArg Complex.re (hsl (1, 0))
  have hminus : (DN ((-1, 0), 0)).re = -r := by
    rw [hsl (-1, 0), show ((-1, 0) : ℝ × ℝ) = -(1, 0) by simp, map_neg, Complex.neg_re]
  -- steps from the members in two directions
  have hstep : ∀ (s : ℝ) (i : Fin 4),
      0 < (DN ((s, 0), 0)).re * (DN ((0, Pi.single i 1), 0)).re →
      ∀ᶠ x in 𝓝[>] (0 : ℝ), IsFieldStep (W (u₀ + x * s)) (D.field (Pi.single i x)) := by
    intro s i h
    have hd := H.eventually_isFieldStep_dir hN hN0 hiff' honly hre hne h
    have hs : Tendsto (fun x : ℝ => x * s) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_id.mul continuous_const).tendsto' _ _ (zero_mul s)).mono_left nhdsWithin_le_nhds
    have hp : Tendsto (fun x : ℝ => Pi.single i x) (𝓝[>] 0) (𝓝 (0 : Fin 4 → ℝ)) :=
      ((continuous_single i).tendsto' _ _ (Pi.single_zero i)).mono_left nhdsWithin_le_nhds
    filter_upwards [hd, hs.eventually hΦx, hp.eventually hΦp] with x hx h1 h2
    simp only [zero_add, Prod.smul_mk, smul_eq_mul, smul_zero, mul_zero, mul_one,
      ← Pi.single_smul] at hx
    rwa [h1, h2] at hx
  have hscale := T.scale_pos
  rcases lt_or_gt_of_ne hD1 with hneg | hpos
  · filter_upwards [hstep (-1) 1 (by rw [hminus, h1]; nlinarith),
      hstep 1 2 (by rw [hplus, h2]; nlinarith)] with x hx1 hx2
    exact .inr ⟨by simpa [sub_eq_add_neg] using hx1, by simpa using hx2⟩
  · filter_upwards [hstep 1 1 (by rw [hplus, h1]; nlinarith),
      hstep (-1) 2 (by rw [hminus, h2]; nlinarith)] with x hx1 hx2
    exact .inl ⟨by simpa using hx1, by simpa [sub_eq_add_neg] using hx2⟩

end HandleCalculus.Cerf

end
