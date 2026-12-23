/-
Power sums of the branch divisor on the model curves.
-/
import Canon.Lemmas.GromovWitten.BranchMap.PowerSum
import Canon.Lemmas.GromovWitten.Functions.MarkDisc

/-!
# Power sums of the branch divisor on a model curve

The auxiliary function by which the model curves `D(w)` are made serves for all of them.  By it the
power sums of a branch divisor are sums over the distinguished points of the cut discs, of the same
form whether a node is smoothed or not.

## Main results

* `GromovWitten.finsum_ramification_coverFun`.
* `GromovWitten.isLocalDiffeomorphAt_discPoint`: the discs of the marks are coordinates.
* `GromovWitten.IsPolarFunction.powerSum_branchDivisor_curve`.
-/

open Set Filter Topology Function Metric
open StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C} {f₀ : C.carrier → ℂ}
  {P : Finset C.carrier} {r : ℂ} (hF : F.Normalises f₀ P r) {w : Param F.crit C.nodes n}
  (hw : ‖w‖ < 1 / 8)

open scoped Classical in
/-- The values of a function at the critical points and poles of the cover by a model curve and at
its nodes, for a function that agrees at the two branches of each node. -/
theorem finsum_ramification_coverFun {G : F.Carrier w hw → ℂ}
    (hG : ∀ k, G (F.node w hw k).1 = G (F.node w hw k).2) :
    let _ := F.riemannSurface_carrier w hw
    ∑ᶠ x, (StableMappingClass.Moduli.ramification (F.coverFun f₀ r w hw) x : ℂ) * G x +
        ∑ k, 2 * G (F.node w hw k).1 =
      ∑ s : Cut F.crit C.nodes, G (F.specialPoint w hw s) -
        2 * ∑ p : P, G (F.ofCore w hw ⟨p.1, hF.mem_core p.2⟩) := by
  intro _
  set pt : P ⊕ Cut F.crit C.nodes → F.Carrier w hw :=
    Sum.elim (fun p : P => F.ofCore w hw ⟨p.1, hF.mem_core p.2⟩) (F.specialPoint w hw) with hpt
  have hinj : Injective pt := by
    refine Sum.elim_injective.2 ⟨fun p q h => ?_, F.specialPoint_injective w hw,
      fun p s => F.specialPoint_ne_ofCore w hw s _⟩
    exact Subtype.ext (congrArg (fun a : F.core => (a : C.carrier))
      ((F.model w hw).inl_injective h))
  have hspec : ∀ s, StableMappingClass.Moduli.ramification (F.coverFun f₀ r w hw)
      (F.specialPoint w hw s) = if ∀ k b, s = .inr (k, b) → (w.2.1 k).2 ≠ 0 then 1 else 0 :=
    fun s => (hF.ramification_ofPiece hw (F.specialPiece w hw s)).2.trans <| if_congr
      ⟨fun ⟨s', h', he⟩ => by
        rwa [F.specialPoint_injective w hw (congrArg (F.ofPiece w hw) he)],
        fun h => ⟨s, h, rfl⟩⟩ rfl rfl
  have hzero : ∀ x ∉ range pt,
      StableMappingClass.Moduli.ramification (F.coverFun f₀ r w hw) x = 0 := fun x hx => by
    obtain ⟨a | y, rfl⟩ := (F.model w hw).surjective_proj x
    · refine (hF.ramification_ofCore hw a).2.trans ((hF.ramification_core a.2).2.1 fun ha => hx ?_)
      exact ⟨.inl ⟨a, ha⟩, rfl⟩
    · exact (hF.ramification_ofPiece hw y).2.trans <| if_neg fun ⟨s, _, he⟩ =>
        hx ⟨.inr s, congrArg (F.ofPiece w hw) he.symm⟩
  have hnode : ∑ k, 2 * G (F.node w hw k).1 = ∑ s : Cut F.crit C.nodes,
      if ∀ k b, s = .inr (k, b) → (w.2.1 k).2 ≠ 0 then 0 else G (F.specialPoint w hw s) := by
    have hk : ∀ k b, (∀ k' b', (.inr (k, b) : Cut F.crit C.nodes) = .inr (k', b') →
        (w.2.1 k').2 ≠ 0) ↔ (w.2.1 k).2 ≠ 0 := fun k b => by simp
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [hk, ite_not, reduceCtorEq, false_implies, implies_true, if_true,
      Finset.sum_const_zero, zero_add, Fintype.sum_bool]
    have hs : ∀ k, 2 * G (F.node w hw k).1 = G (F.specialPoint w hw (.inr ((F.keptEquiv w k).1,
        true))) + G (F.specialPoint w hw (.inr ((F.keptEquiv w k).1, false))) := fun k => by
      rw [two_mul]
      nth_rw 1 [hG k]
      rfl
    rw [Finset.sum_congr rfl fun k _ => hs k, (F.keptEquiv w).sum_comp fun k : F.keptNode w =>
      G (F.specialPoint w hw (.inr (k.1, true))) + G (F.specialPoint w hw (.inr (k.1, false))),
      ← Finset.sum_subtype {k | (w.2.1 k).2 = 0} (fun k => by simp) fun k =>
        G (F.specialPoint w hw (.inr (k, true))) + G (F.specialPoint w hw (.inr (k, false))),
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image pt) _ fun x hx => by
      by_contra h
      exact hx (by simp [hzero x (by simpa using h)]),
    Finset.sum_image hinj.injOn, Fintype.sum_sum_type, hnode, add_assoc, ← Finset.sum_add_distrib]
  simp only [hpt, Sum.elim_inl, Sum.elim_inr, hspec]
  rw [sub_eq_neg_add, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => ?_) (Finset.sum_congr rfl fun s _ => ?_)
  · rw [(hF.ramification_ofCore hw _).2, (hF.ramification_core (hF.mem_core p.2)).2.2 p.2]
    push_cast
    ring
  · split_ifs <;> simp

/-- The disc of a mark, with the mark in its middle, is a coordinate. -/
theorem isLocalDiffeomorphAt_discPoint (i : Fin n) : let _ := F.riemannSurface_carrier w hw
    IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (fun ζ => discPoint F w hw i (w.2.2 i + ζ)) 0 := by
  intro _
  set S : Set ℂ := (w.2.2 i + ·) ⁻¹' ball 0 2 with hS
  have hSo : IsOpen S := isOpen_ball.preimage (by fun_prop)
  have h2 : ∀ ζ ∈ S, ‖w.2.2 i + ζ‖ < 2 := fun ζ hζ => mem_ball_zero_iff.1 hζ
  have hinv : ∀ ζ ∈ S, markCoord F w hw i (discPoint F w hw i (w.2.2 i + ζ)) - w.2.2 i = ζ :=
    fun ζ hζ => by rw [markCoord_discPoint hw (h2 ζ hζ).le, add_sub_cancel_left]
  have hopen : IsOpen ((fun ζ => discPoint F w hw i (w.2.2 i + ζ)) '' S) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    filter_upwards [eventually_discPoint hw (i := i) (h2 ζ hζ)
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (h2 ζ hζ)))] with P hP
    obtain ⟨v, hv, rfl⟩ := hP
    exact ⟨v - w.2.2 i, by simpa [hS] using hv, by simp⟩
  refine ⟨{ toFun := fun ζ => discPoint F w hw i (w.2.2 i + ζ)
            invFun := fun P => markCoord F w hw i P - w.2.2 i
            source := S
            target := (fun ζ => discPoint F w hw i (w.2.2 i + ζ)) '' S
            map_source' := fun ζ hζ => ⟨ζ, hζ, rfl⟩
            map_target' := ?_
            left_inv' := hinv
            right_inv' := ?_
            open_source := hSo
            open_target := hopen
            contMDiffOn_toFun := contMDiffOn_omega_of_mdifferentiableOn hSo fun ζ hζ => ?_
            contMDiffOn_invFun := contMDiffOn_omega_of_mdifferentiableOn hopen ?_ }, ?_,
    fun _ _ => rfl⟩
  · rintro _ ⟨ζ, hζ, rfl⟩
    rwa [hinv ζ hζ]
  · rintro _ ⟨ζ, hζ, rfl⟩
    rw [hinv ζ hζ]
  · exact ((mdifferentiableAt_discPoint hw (h2 ζ hζ)).comp ζ
      (f := fun ζ => w.2.2 i + ζ) (mdifferentiableAt_iff_differentiableAt.2
        (by fun_prop))).mdifferentiableWithinAt
  · rintro _ ⟨ζ, hζ, rfl⟩
    exact ((mdifferentiableAt_markCoord hw (h2 ζ hζ).le).sub
      mdifferentiableAt_const).mdifferentiableWithinAt
  · simpa [hS] using (Param.norm_mark_lt hw i).trans (by norm_num)

/-- **The power sums of the branch divisor on a model curve**: values at the distinguished points of
the cut discs and at the poles of the auxiliary function, and contributions of the marks.  The
coordinate `t i` at the mark `i` is a function of that of its disc. -/
theorem IsPolarFunction.powerSum_branchDivisor_curve {hN : ∃ f P r, F.Normalises f P r}
    {Q : Fin n → Polynomial ℂ} {u : Fin n → ℂ} {t : Fin n → ℂ → ℂ} {f : F.Carrier w hw → ℂ}
    (h : IsPolarFunction (F.curve w hN hw)
      (fun i P => polarPart (Q i) (u i) (t i) (markCoord F w hw i P)) f)
    (hQ : ∀ i, (Q i).Monic ∧ 0 < (Q i).natDegree ∧ (Q i).eval 0 = 0)
    {k : Fin n → ℂ → ℂ} (hk : ∀ i, AnalyticAt ℂ (k i) 0 ∧ k i 0 ≠ 0)
    (ht : ∀ i ζ, t i (w.2.2 i + ζ) = ζ * k i ζ) (m : ℕ) :
    powerSum m (branchDivisor (F.curve w hN hw) Q u f) =
      ∑ s : Cut F.crit C.nodes, f (F.specialPoint w hw s) ^ m -
        2 * ∑ p : P, f (F.ofCore w hw ⟨p.1, hF.mem_core p.2⟩) ^ m +
      ∑ i, markPowerSum m fun s => (Q i).eval (1 / (s * k i (u i * s))) +
        (f (discPoint F w hw i (w.2.2 i + u i * s)) -
          polarPart (Q i) (u i) (t i) (w.2.2 i + u i * s)) := by
  let _ := F.riemannSurface_carrier w hw
  have hneg : ∀ p ∈ CoverDiscs.poleSet hw hF, RiemannSurface.order (F.coverFun f₀ r w hw) p < 0 :=
    fun p hp => by
      rw [hF.order_pole_coverFun hw p hp]
      exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  have hne : ∀ x, RiemannSurface.order
      (fun y => F.coverFun f₀ r w hw y - F.coverFun f₀ r w hw x) x ≠ ⊤ := by
    intro x
    obtain ⟨a | y, rfl⟩ := (F.model w hw).surjective_proj x
    exacts [(hF.ramification_ofCore hw a).1, (hF.ramification_ofPiece hw y).1]
  have hmark : ∀ i, F.markPoint w hw i ∉ CoverDiscs.poleSet hw hF := fun i hi =>
    hF.pole_notMem _ ((CoverDiscs.ofCore_mem_poleSet hw hF).1 hi) (.inr i) ⟨w.2.2 i,
      mem_closedBall_zero_iff.2 ((Param.norm_mark_lt hw i).le.trans (by norm_num)), rfl⟩
  have hd : ∀ i, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (fun ζ => discPoint F w hw i (w.2.2 i + ζ)) 0 ∧
      discPoint F w hw i (w.2.2 i + 0) = F.markPoint w hw i := fun i =>
    ⟨isLocalDiffeomorphAt_discPoint hw i,
      (congrArg (discPoint F w hw i) (add_zero _)).trans (discPoint_mark hw)⟩
  have hdisc : ∀ i, ∀ᶠ ζ in 𝓝 (0 : ℂ), ‖w.2.2 i + ζ‖ ≤ 2 := fun i => by
    have h0 : ContinuousAt (fun ζ : ℂ => ‖w.2.2 i + ζ‖) 0 := by fun_prop
    have h1 : ‖w.2.2 i + 0‖ < 2 := by
      rw [add_zero]
      exact (Param.norm_mark_lt hw i).trans (by norm_num)
    exact (h0.eventually (gt_mem_nhds h1)).mono fun ζ hζ => le_of_lt hζ
  have hz : ∀ i, ∀ᶠ ζ in 𝓝 0,
      t i (markCoord F w hw i (discPoint F w hw i (w.2.2 i + ζ))) = ζ * k i ζ := fun i =>
    (hdisc i).mono fun ζ hζ => by rw [markCoord_discPoint hw hζ, ht]
  have hf₀ : ∀ i, ∃ c r' : ℂ, r' ≠ 0 ∧
      ∀ᶠ ζ in 𝓝 0, F.coverFun f₀ r w hw (discPoint F w hw i (w.2.2 i + ζ)) = c + r' * ζ := fun i =>
    ⟨f₀ (F.center (.inr i)) + r * w.2.2 i, r, hF.scale_ne_zero, (hdisc i).mono fun ζ hζ => by
      rw [discPoint_eq hw hζ, CoverDiscs.coverFun_ofCore]
      exact (hF.mark_eq i _ hζ).trans (by ring)⟩
  rw [IsPolarFunction.powerSum_branchDivisor (C := F.curve w hN hw)
    (z := fun i P => t i (markCoord F w hw i P)) h hQ hd hk hz
    (hF.mdifferentiableAt_coverFun hw) hneg hne hmark hf₀ m]
  refine congrArg₂ (· + ·) (finsum_ramification_coverFun hF hw (G := fun x => f x ^ m)
    fun k => congrArg (· ^ m) (h.node_eq k)) (Finset.sum_congr rfl fun i _ =>
      markPowerSum_congr ?_ m)
  have hlim : Tendsto (fun s : ℂ => u i * s) (𝓝 0) (𝓝 0) :=
    (continuous_const.mul continuous_id).tendsto' _ _ (mul_zero _)
  filter_upwards [nhdsWithin_le_nhds (hlim.eventually (hdisc i))] with s hs
  exact congrArg (fun v => (Q i).eval (1 / (s * k i (u i * s))) +
    (f (discPoint F w hw i (w.2.2 i + u i * s)) - polarPart (Q i) (u i) (t i) v))
      (markCoord_discPoint hw hs)

end GromovWitten
