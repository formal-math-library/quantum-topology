/-
Solutions for small multiples of a perturbation on spaces with circles.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.TorusSolutions
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleCokernel
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.EmptyHalf

/-!
# Small multiples of a perturbation

On a space with circles let a perturbation by the holonomies along the circles detect a form in the
cokernel of the deformation operator of the connection zero.  Then the solutions for small multiples
of the perturbation have positive charge: otherwise there were small solutions near a flat
connection, and these are obstructed.

## Main result

* `FurtherProofs.PropertyP.IsCircleMotion.exists_forall_charge_pos`
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {X : TwistedSpace} {p : Fin 4} {ℓ : ℝ} {γ γ' : Fin 2 → ℤˣ} {Ξ : ℝ → X → X}
  {h0 : IsConnection (𝓡 4) pairTwist (0 : Fin 4 → X → ℍ[ℝ])}
  {hm0 : MemLp (deformationPotential X.isLocalFrameOn 0) ∞ (frameVolume X.frame)}
  {R : Perturbation (I := 𝓡 4) X.frame pairTwist}

/-- The multiples of a perturbation are a path. -/
theorem isPerturbationPath_smul (hR : frameVolume X.frame R.support ≠ ⊤) :
    IsPerturbationPath (fun s : ℝ => s • R) (fun _ : Unit => R) fun _ s => s where
  toFun_eq t t' A _ := by
    simp [Perturbation.smul_toFun, sub_smul]
  contDiff _ := contDiff_id
  support_ne_top _ := hR

/-- **The limit of solutions for small multiples** of a perturbation, whose charge is not positive,
is flat. -/
theorem exists_tendsto_of_charge_nonpos (hX : X.IsConnected)
    (hR : frameVolume X.frame R.support ≠ ⊤) (hRd : R.HasCompactDomain) {r : ℝ}
    (hRr : R.support ⊆ {x | X.time x ≤ r}) {s : ℕ → ℝ} (hs : ∀ n, s n ∈ Icc (0 : ℝ) 1)
    (hs0 : Tendsto s atTop (𝓝 0)) {A : ℕ → Fin 4 → X → ℍ[ℝ]}
    (hA : ∀ n, IsSolution X.isLocalFrameOn (s n • R) (A n))
    (hA0 : ∀ n, charge X.isLocalFrameOn (A n) ≤ 0) :
    ∃ (B : Fin 4 → X → ℍ[ℝ]) (z : SolutionSpace X.isLocalFrameOn (fun s : ℝ => s • R) B)
      (y : ℕ → SolutionSpace X.isLocalFrameOn (fun s : ℝ => s • R) B) (φ : ℕ → ℕ),
      (∃ b : ℝ, ∀ i x, ‖B i x‖ ≤ b) ∧ (∀ i j x, curvature X.isLocalFrameOn z.form i j x = 0) ∧
      z.time = 0 ∧ (∀ n, (y n).time = s (φ n)) ∧ Tendsto y atTop (𝓝 z) := by
  have := hX.preconnectedSpace
  have : Nonempty (Fin X.card) := ⟨0, hX.1⟩
  have : Fact (IsTwist X.frame pairTwist) := ⟨X.isTwist⟩
  have hP := isPerturbationPath_smul hR
  let C : Insertions X.frame (Fin 2 → ℤˣ) (Fin 0) (Fin 0) ℂ :=
    ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  have hC : C.IsFamily (Z := ℝ) 1 isEmptyElim (fun _ => isEmptyElim) fun _ => isEmptyElim :=
    ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  obtain ⟨φ, t, x', B, hφ, -, ht, -, hB, hBb, h1⟩ :=
    X.isEndSystem.exists_isClose_or_charge_add_lt (he := X.isLocalFrameOn) hasNoInvariants_pairTwist
      hP (fun s => hRd.smul s) (fun s => hRr) (fun _ => hRr) isCompact_Icc hC
      (L := isEmptyElim) (T := isEmptyElim) isEmptyElim isEmptyElim (fun x => by
        rw [eq_empty_of_isEmpty {i : Fin 0 | _}, ncard_empty]
        exact Nat.card_pos) hs hA hA0 (J := ∅) (x := fun _ => isEmptyElim) (by simp) (by simp)
  obtain rfl : t = 0 := tendsto_nhds_unique ht (hs0.comp hφ.tendsto_atTop)
  have hB0 : IsSolution X.isLocalFrameOn (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) B :=
    hB.congr (by simp [Perturbation.smul_toFun])
  obtain ⟨-, g, hg⟩ | ⟨J, hJ, -, h2⟩ := h1
  · have hAB (n : ℕ) : IsNear X.frame (gaugeTransform X.frame (g n) (A (φ n))) B := by
      obtain ⟨L, hL⟩ := (hg n).2
      exact hL.isNear (by finiteness)
        ((hA _).isConnection.gaugeTransform X.isTwist X.isLocalFrameOn (hg n).1) hB.isConnection
    let z : SolutionSpace X.isLocalFrameOn (fun s : ℝ => s • R) B := ⟨0, B, hB, .refl B⟩
    let y (n : ℕ) : SolutionSpace X.isLocalFrameOn (fun s : ℝ => s • R) B :=
      ⟨s (φ n), gaugeTransform X.frame (g n) (A (φ n)), (hA _).gaugeTransform (hg n).1 X.isTwist,
        hAB n⟩
    have h2 := (hAB 0).charge_eq X.isExhaustion (y 0).isSolution.isConnection hB.isConnection
      (y 0).isSolution.integrable hB.integrable
    rw [charge_gaugeTransform (hg 0).1 (hA _).isConnection] at h2
    have h3 : charge X.isLocalFrameOn B = 0 := le_antisymm (h2 ▸ hA0 _) hB0.charge_nonneg
    refine ⟨B, z, y, φ, hBb, hB0.curvature_eq_zero_of_charge h3, rfl, fun _ => rfl,
      tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (((tendsto_iff_edist_tendsto_0.1 ht).max
          (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.one_half_lt_one)).trans_eq
            (by rw [max_self])) (fun _ => zero_le) fun n => ?_)⟩
    obtain ⟨L, hL⟩ := (hg n).2
    rw [SolutionSpace.edist_def]
    exact max_le_max le_rfl (max_le (hL.eLpNorm_le 2 (by simp)) (hL.eLpNorm_le 4 (by simp)))
  · rw [Finset.subset_empty.1 hJ] at h2
    simp only [Finset.card_empty, Nat.cast_zero, add_zero] at h2
    exact absurd hB0.charge_nonneg h2.not_ge

/-- **The solutions for small multiples have positive charge**, if the perturbation is given by the
holonomies along the circles on an end and detects a form in the cokernel. -/
theorem IsCircleMotion.exists_forall_charge_pos (h : IsCircleMotion (𝓡 4) X.frame univ p ℓ γ Ξ)
    (hX : X.IsConnected) (hp : IsParallelField X.isLocalFrameOn p)
    (hγ : pairTwist γ' * pairTwist γ = -(pairTwist γ * pairTwist γ')) {k : Fin X.card} {t : ℝ}
    (h2 : 2 ≤ t) (hg : (X.ends k).step γ ≠ 0) (hRk : R.IsTorusTerm (X.ends k) (Icc (t - 1) (t + 1)))
    (hR : frameVolume X.frame R.support ≠ ⊤) {w : Fin 3 → (Fin 4 → ℝ) → ℝ}
    (hRw : ∀ A, R.toFun A = ((X.ends k).segments h2 hg).term pairTwist w
      (((X.ends k).segments h2 hg).holonomy pairTwist A))
    {ψ : TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume X.frame)}
    (hψ : ∀ K, ⟪ψ, deformationOperator X.isTwist h0 hm0 K⟫ = 0)
    (hψR : ⟪ψ, perturbationForm h0 hR⟫ ≠ 0) :
    ∃ δ > 0, ∀ s ∈ Ioo (0 : ℝ) δ, ∀ A, IsSolution X.isLocalFrameOn (s • R) A →
      0 < charge X.isLocalFrameOn A := by
  have := hX.preconnectedSpace
  have := hX.preconnectedSpace_carrier
  have : Nonempty (Fin X.card) := ⟨k⟩
  have : Fact (IsTwist X.frame pairTwist) := ⟨X.isTwist⟩
  have hP := isPerturbationPath_smul hR
  have hRr : R.support ⊆ {x | X.time x ≤ t + 1} := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hRk.support_subset hx
    exact (X.isEndSystem.toIsTorusTime.apply_coord k (by linarith [hy.1])).trans_le hy.2
  by_contra! H
  choose s hs A hA hA0 using fun n : ℕ => H (1 / (n + 1)) (by positivity)
  have hs1 : ∀ n, s n ∈ Icc (0 : ℝ) 1 := fun n => ⟨(hs n).1.le, (hs n).2.le.trans
    (div_le_one_of_le₀ (by simp) (by positivity))⟩
  have hs0 : Tendsto s atTop (𝓝 0) := squeeze_zero (fun n => (hs n).1.le) (fun n => (hs n).2.le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨B, z, y, φ, hB, hF, hz, hy, hlim⟩ :=
    exists_tendsto_of_charge_nonpos hX hR hRk.hasCompactDomain hRr hs1 hs0 hA hA0
  obtain ⟨N, hN⟩ := id X.exists_structureFunction_le
  obtain ⟨C, hC⟩ := X.exists_isEmbedded
  obtain ⟨V, hV⟩ := X.isEndSystem.exists_frameVolume_le X.isLocalFrameOn
  obtain ⟨χ, hχ⟩ := X.isExhaustion.exists_isSlowCutoff X.isEndSystem.smul hV
  obtain ⟨C₀, hgap⟩ := z.exists_hasGap X.isEndSystem X.isTwist hasNoInvariants_pairTwist
    (R := t + 1) fun _ => hRr
  obtain ⟨K, hK⟩ := z.exists_smul_norm_le hP X.exists_structureFunction_le hB X.isTwist hC
    X.denseRange_smoothJet hχ X.isExhaustion hgap one_pos fun s J _ _ h => z.exists_isSmoothJet
      X.isEndSystem X.exists_structureFunction_le hB hC X.denseRange_smoothJet
        finrank_euclideanSpace_fin X.isTwist hP h
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hlim.eventually hK)
  choose g' w' J hJ hJK hJf hJ0 using fun n => hm (n + m) le_add_self
  -- the parallel unit of the limit
  have hA₁ := z.isSolution.isConnection
  have hb := z.exists_norm_form_le hB
  obtain ⟨n, n1, n2, n3, n4, hd⟩ := exists_parallel_of_motion X.isLocalFrameOn X.isTwist isOpen_univ
    isPreconnected_univ (fun _ _ _ => mem_univ _) h.contMDiffOn h.mem h.zero h.one h.smul
    h.mfderiv_eq hγ hA₁ fun x _ i j => hF i j x
  have hn : IsParallelUnit X.frame pairTwist z.form univ γ n := ⟨n1, n2, n3, n4⟩
  have hγG := X.isTwist.exists_mul_eq_smul (fun k l => mul_comm k l) γ
  have hre := Quaternion.re_eq_zero_of_mul_self (X.isTwist.mul_self_eq_neg_one hγ)
  have hL := hn.isParallelMap_lineMap X.isTwist hγG hre
  have hS := hn.isParallelMap_offLine X.isTwist hγG
  have hLb := hL.isBoundedField hb ⟨0, by simp⟩
  have hSb := hS.isBoundedField hb hb
  have h0' : Continuous fun z : ℝ × X => Ξ z.1 z.2 := by
    simpa using h.contMDiffOn.continuousOn
  obtain ⟨K', hK0, hK'⟩ := hn.exists_norm_offLine_le X.isTwist (hB := hA₁)
    (hm := z.memLp_deformationPotential X.exists_structureFunction_le hB) hS hSb hp X.isExhaustion
    hN (fun i x => hF p i x) h0' (fun s => by simpa using h.measurePreserving s)
    fun f hf hfg x => hd f hf hfg x (mem_univ x)
  obtain ⟨σ, hσ, hσR⟩ := hn.exists_twistedField_perturbationForm (X.ends k) X.isTwist
    (by rw [hγ, neg_neg]) hA₁ hF (h0 := h0) hL hLb.memLp_top h2 hg hR hRw
  have hlim' : Tendsto (fun n => y (n + m)) atTop (𝓝 z) := hlim.comp (tendsto_add_atTop_nat m)
  have hJ1 : Tendsto J atTop (𝓝 0) := by
    have a1 := ENNReal.Tendsto.const_mul (tendsto_iff_edist_tendsto_0.1 hlim')
      (.inr (ENNReal.coe_ne_top (r := K)))
    rw [mul_zero] at a1
    exact tendsto_zero_iff_enorm_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds a1 (fun _ => zero_le) hJK)
  have key := hn.inner_eq_zero_of_tendsto hC X.isTwist hS hSb hL hLb hLb.memLp_top hSb.memLp_top hK0
    hK' (t := fun n => (y (n + m)).time - z.time)
    (F := fun n => perturbationMap R hA₁ hC X.isTwist X.denseRange_smoothJet (J n) +
      perturbationForm hA₁ hR) (F₀ := perturbationForm hA₁ hR) hJ1 (fun n => ?_) ?_ ?_ (fun n => ?_)
        hψ
  · rw [hσR, inner_smul_right] at key
    exact hψR ((mul_eq_zero.1 key).resolve_left hσ)
  · rw [hz, hy, sub_zero]
    exact (hs _).1.ne'
  · have a1 := (SolutionSpace.continuous_time.tendsto z).comp hlim'
    simpa using a1.sub_const z.time
  · have a1 := ((contDiff_perturbationMap X.isTwist hA₁ hC X.denseRange_smoothJet
      R).continuous.tendsto 0).comp hJ1
    rw [perturbationMap_zero] at a1
    simpa using a1.add_const (perturbationForm hA₁ hR)
  · have a1 := perturbationMap_eq_add X.isTwist hA₁ hC X.denseRange_smoothJet (P := z.time • R)
      (P' := z.time • R) (Q := fun _ : Unit => z.time • R) (b := fun _ => 1) (fun {A} _ => by
        simp [Perturbation.smul_toFun, hz]) (J n)
    rw [Fintype.sum_unique, one_smul, left_eq_add] at a1
    refine Eq.trans ?_ (hJ0 n)
    rw [SolutionSpace.equation, pathMap, sliceMap, Fintype.sum_unique, a1, add_zero, add_sub_cancel]

end FurtherProofs.PropertyP
