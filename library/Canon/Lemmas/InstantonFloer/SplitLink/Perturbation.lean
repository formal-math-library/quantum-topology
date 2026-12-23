/-
A holonomy perturbation over the complement of a split link with an arc whose gradient is not zero.
-/
import Canon.Lemmas.InstantonFloer.SplitLink.Basic
import Canon.Lemmas.InstantonFloer.TameSpace
import Canon.Lemmas.FurtherNotions.SingularFamilies.CircleTubes
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.BanachSpace

/-!
# A perturbation with a non-zero gradient

The average of the real part of the holonomy around the circles of a tube takes different values on
the singular connections of a link with an arc, so that its gradient is not zero everywhere.

## Main results

* `SingularInstanton.exists_variation_ne_zero`: functions that are not constant.
* `SingularInstanton.exists_isTame_of_complement_eq`, `SingularInstanton.exists_isTame_split`: such
  a perturbation for two unlinked circles.
-/

open scoped Manifold Quaternion ContDiff RealInnerProductSpace
open Metric

noncomputable section

namespace SingularInstanton

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {G : Gram} {A₀ : Form}

/-- A function with a gradient that depends on the connection over a compact subset only, and takes
two values on the singular connections, has a gradient that is not zero everywhere. -/
theorem exists_variation_ne_zero (hG : IsOrbifoldMetric Γ G) (hA : IsSingularModel Γ A₀)
    {p : Form → ℝ} (hp : HasDifferentiableGradient Γ.complement G A₀ p) {K : Set ℍ[ℝ]}
    (hK : IsCompact K) (hKΓ : K ⊆ Γ.complement)
    (hpK : ∀ B B' : Form, (∀ a, ∀ x ∈ K, B a x = B' a x) → p B = p B') {B : Form}
    (hB : B ∈ configurationSpace Γ.complement G A₀) (hne : p B ≠ p A₀) :
    ∃ B ∈ configurationSpace Γ.complement G A₀, ∃ a, ∃ x ∈ Γ.complement,
      variation Γ.complement p B a x ≠ 0 := by
  classical
  by_contra! h0
  have hU := Γ.isClosed_singularSet.isOpen_compl
  have hV := Γ.complement_eq_inter
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU fun x hx => (hV ▸ hKΓ hx).1
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℍ[ℝ])
    (n := ⊤) hK.isClosed hKL
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let ψ (s : ℝ) (a : Fin 3) (t : ℝ) (x : ℍ[ℝ]) : ℍ[ℝ] :=
    if ‖x‖ = 1 then (s * (φ t * χ x)) • (B a x - A₀ a x) else 0
  have hψ (s : ℝ) (a : Fin 3) : ψ s a ∈ testFunctions Γ.complement := by
    have hL0 (t : ℝ) {x : ℍ[ℝ]} (hx : x ∉ L) : ψ s a t x = 0 := by simp [ψ, hχ0 x hx]
    refine ⟨fun p hp => ContDiffAt.contDiffWithinAt ?_, fun t x => ?_,
      closedBall 0 2 ×ˢ (L ∩ sphere 0 1), (isCompact_closedBall _ _).prod
        (hL.inter_right isClosed_sphere), fun q hq => hV ▸ ⟨hLU hq.2.1, hq.2.2⟩,
      fun t x htx => ?_⟩
    · have hr : ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => ‖q.2‖⁻¹ • q.2) p :=
        (contDiffAt_inv_norm_smul hp).comp p contDiffAt_snd
      by_cases hu : ‖p.2‖⁻¹ • p.2 ∈ L
      · have e : (fun q : ℝ × ℍ[ℝ] => (s * (φ q.1 * χ (‖q.2‖⁻¹ • q.2))) •
            (B - A₀) a (‖q.2‖⁻¹ • q.2)) =ᶠ[nhds p] fun q => ψ s a q.1 (‖q.2‖⁻¹ • q.2) := by
          filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hp] with q hq
          exact (if_pos (norm_inv_norm_smul hq)).symm
        refine ContDiffAt.congr_of_eventuallyEq ?_ e.symm
        refine (contDiffAt_const.mul ((φ.contDiff.contDiffAt.comp p contDiffAt_fst).mul
          (χ.contMDiff.contDiff.contDiffAt.comp p hr))).smul ?_
        exact (hB.2.1 a).contDiffAt_cylinder hU hV p
          (hV ▸ ⟨hLU hu, mem_sphere_zero_iff_norm.2 (norm_inv_norm_smul hp)⟩)
      · refine contDiffAt_const (c := (0 : ℍ[ℝ])) |>.congr_of_eventuallyEq ?_
        filter_upwards [hr.continuousAt.preimage_mem_nhds (hL.isClosed.isOpen_compl.mem_nhds hu)]
          with q hq
        exact hL0 _ hq
    · by_cases hx : x ∈ L
      · dsimp only [ψ]
        split_ifs with h
        · have h1 := (hB.2.2.1 x (hV ▸ ⟨hLU hx, mem_sphere_zero_iff_norm.2 h⟩)).2 a
          rw [Quaternion.re_smul, show (B a x - A₀ a x).re = 0 from h1, smul_zero]
        · rfl
      · rw [hL0 t hx, Quaternion.re_zero]
    · by_cases ht : t ∈ closedBall (0 : ℝ) 2
      · by_cases hx : x ∈ L
        · exact if_neg fun h => htx ⟨ht, hx, mem_sphere_zero_iff_norm.2 h⟩
        · exact hL0 t hx
      · have h1 : φ t = 0 := φ.zero_of_le_dist (not_le.1 ht).le
        simp [ψ, h1]
  set b : Form := fun a => ψ 1 a 0 with hb
  have hsb (s : ℝ) : A₀ + s • b ∈ configurationSpace Γ.complement G A₀ := by
    have h1 := isOrbifoldSmooth_of_mem_testPairs hU hV
      (GaugeAnalysis.InstantonChain.smoothOn_of_isOrbifoldMetric hG)
      (fun y hy => (GaugeAnalysis.InstantonChain.posDef_of_isOrbifoldMetric hG hy).det_pos) hA.1
      (φ := fun t => (0, fun a => ψ s a t)) ⟨zero_mem_testFunctions, hψ s⟩ 0
    rw [configurationSpace, Set.mem_ofPred_eq, add_sub_cancel_left]
    have e : s • b = fun a => ψ s a 0 := by
      funext a x
      simp only [hb, ψ, Pi.smul_apply]
      split_ifs <;> simp [smul_smul]
    exact e ▸ h1
  have hbL (a : Fin 3) (x : ℍ[ℝ]) (hx : x ∉ L ∩ sphere 0 1) : b a x = 0 := by
    by_cases h : ‖x‖ = 1
    · simp [hb, ψ, hχ0 x fun hL => hx ⟨hL, mem_sphere_zero_iff_norm.2 h⟩]
    · exact if_neg h
  have hd (s : ℝ) : HasDerivAt (fun r => p (A₀ + r • b)) 0 s := by
    have hν : IsVariation Γ.complement p (A₀ + s • b) (variation Γ.complement p (A₀ + s • b)) := by
      rw [variation, dif_pos (hp _ (hsb s)).1]
      exact Classical.choose_spec (hp _ (hsb s)).1
    have h1 := hν.2.2.2 b (fun a => smoothOn_of_mem_testFunctions (hψ 1 a) 0)
      (fun a x => (hψ 1 a).2.1 0 x) ⟨L ∩ sphere 0 1, fun x hx => hV ▸ ⟨hLU hx.1, hx.2⟩,
        hL.inter_right isClosed_sphere, hbL⟩
    have h2 (a : Fin 3) (x : ℍ[ℝ]) : variation Γ.complement p (A₀ + s • b) a x = 0 := by
      by_cases hx : x ∈ Γ.complement
      · exact h0 _ (hsb s) a x hx
      · exact hν.2.2.1 a x hx
    simp only [h2, inner_zero_left, Finset.sum_const_zero] at h1
    rw [show (sphereIntegral fun _ => (0 : ℝ)) = 0 by simp [sphereIntegral]] at h1
    have h3 : HasDerivAt (fun r => p (A₀ + s • b + r • b)) 0 (s - s) := by rwa [sub_self]
    refine (h3.comp_sub_const s s).congr_of_eventuallyEq (.of_forall fun r => congrArg p ?_)
    rw [add_assoc, ← add_smul, add_sub_cancel]
  have h1 :=
    is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) 1 0
  refine hne ?_
  rw [one_smul, zero_smul, add_zero] at h1
  refine (hpK _ _ fun a x hx => ?_).trans h1
  have h2 : φ 0 = 1 := φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)
  have h3 : ‖x‖ = 1 := (hKΓ hx).1
  simp [hb, ψ, h2, h3, hχ1.self_of_nhdsSet x hx]

/-- **A perturbation with a non-zero gradient** for every link with an arc that lies where two
unlinked circles with an arc do, and for every metric. -/
theorem exists_isTame_of_complement_eq : ∃ p, ∀ {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {G A₀},
    Γ.complement = splitArcLink.complement → IsOrbifoldMetric Γ G → IsSingularModel Γ A₀ →
      IsTame Γ.complement G A₀ p ∧ IsHolonomyPerturbation Γ.complement G A₀ p ∧
      ∃ B ∈ configurationSpace Γ.complement G A₀, ∃ a, ∃ x ∈ Γ.complement,
        variation Γ.complement p B a x ≠ 0 := by
  have hb : Orthonormal ℝ ![imUnit 2, (1 : ℍ[ℝ]), imUnit 0, imUnit 1] := by
    refine orthonormal_iff_ite.2 fun i j => ?_
    rw [inner_eq_components]
    fin_cases i <;> fin_cases j <;> simp [imUnit]
  set b := ![imUnit 2, (1 : ℍ[ℝ]), imUnit 0, imUnit 1]
  have hV (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (hy : ‖y‖ ≤ 1) :
      circleTube b 0 (1 / 3) 0 τ y ∈ splitArcLink.complement := by
    have h2 := (inner_circleTube hb (s := 0) (r := 1 / 3) 0 τ y).1
    have h3 := abs_le.1 ((PiLp.norm_apply_le y 0).trans hy)
    have h4 := abs_le.1 ((PiLp.norm_apply_le y 1).trans hy)
    have h5 : 0 < Real.cos (0 + y 1 / 4) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have h6 : 1 / 2 < (1 + (1 / 3 * (2 + y 0)) ^ 2 / 4)⁻¹ := by
      rw [one_div, inv_lt_inv₀ two_pos (by positivity)]
      nlinarith
    have h7 : (circleTube b 0 (1 / 3) 0 τ y).imK ≠ 0 := by
      generalize circleTube b 0 (1 / 3) 0 τ y = q at h2
      have h8 : inner ℝ (b 0) q = q.imK := by
        rw [inner_eq_components]
        simp [b, imUnit]
      exact (h8.symm.trans h2).trans_ne (mul_pos (by linarith) h5).ne'
    exact mem_complement_splitArcLink_iff.2 ⟨norm_circleTube hb 0 τ y, fun h => h7 h.2,
      fun h => h7 h.2.1⟩
  obtain ⟨μ, hμ⟩ := isCylinder_circleTube hb (by norm_num) le_rfl hV
  set p := cylinderFunctional (circleTube b 0 (1 / 3)) (fun w => (w 0).re) μ
  refine ⟨p, fun {n Γ G A₀} hΓ hG hA => ?_⟩
  rw [← hΓ] at hμ
  simp only [← hΓ] at hV
  obtain ⟨C, hC⟩ := exists_forall_isTameSpace hG hA (F := fun _ => p) fun _ =>
    ⟨1, _, _, μ, hμ, ⟨1, one_pos, fun j j' _ _ _ _ => by rw [Subsingleton.elim j j']⟩, rfl⟩
  replace hC := hC C fun _ => le_rfl
  have hs : Pi.single 0 1 ∈ perturbationSequences C :=
    summable_of_ne_finset_zero (s := {0}) fun k hk => by simp [Finset.notMem_singleton.1 hk]
  have e (B : Form) : p B = ∑' i, (Pi.single 0 1 : ℕ → ℝ) i * p B := by
    rw [tsum_eq_single 0 fun k hk => by rw [Pi.single_eq_of_ne hk, zero_mul], Pi.single_eq_same,
      one_mul]
  have hp : IsTame Γ.complement G A₀ p :=
    ⟨⟨n, _, rfl, hG, hA⟩, _, C, hC, _, hs, fun B _ => e B⟩
  let K : Set ℍ[ℝ] := (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => circleTube b 0 (1 / 3) 0 p.1 p.2) ''
    Set.Icc 0 (2 * Real.pi) ×ˢ closedBall 0 1
  have hK (τ : ℝ) {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) :
      circleTube b 0 (1 / 3) 0 τ y ∈ K := by
    obtain ⟨t, ht, e⟩ := (hμ.2.1 0 y).exists_mem_Ico₀ Real.two_pi_pos τ
    exact ⟨(t, y), ⟨Set.Ico_subset_Icc_self ht, mem_closedBall_zero_iff.2 hy⟩, e.symm⟩
  have hμK : IsCylinder K (circleTube b 0 (1 / 3)) (fun w => (w 0).re) μ :=
    ⟨hμ.1, hμ.2.1, fun j τ y hy => ⟨Subsingleton.elim 0 j ▸ hK τ hy, (hμ.2.2.1 j τ y hy).2⟩,
      hμ.2.2.2⟩
  obtain ⟨B, hB, hne⟩ : ∃ B ∈ configurationSpace Γ.complement G A₀, p B ≠ p A₀ := by
    obtain ⟨B, hB, h1⟩ := exists_cylinderFunctional_circleTube hG hA hb (by norm_num) hμ 0
    obtain ⟨B', hB', h2⟩ := exists_cylinderFunctional_circleTube hG hA hb (by norm_num) hμ (1 / 2)
    by_contra! h
    have h3 := (h B hB).trans (h B' hB').symm
    rw [show p B = _ from h1, show p B' = _ from h2, zero_mul, Real.cos_zero,
      show 1 / 2 * (2 * Real.pi) = Real.pi by ring, Real.cos_pi] at h3
    norm_num at h3
  exact ⟨hp, ⟨_, C, hC.isPerturbationSpace hG hA, _, hs, funext e⟩,
    exists_variation_ne_zero hG hA hp.hasDifferentiableGradient
      ((isCompact_Icc.prod (isCompact_closedBall _ _)).image
        (contDiff_circleTube b 0 (1 / 3) 0).continuous)
      (by
        rintro _ ⟨q, hq, rfl⟩
        exact hV q.1 q.2 (mem_closedBall_zero_iff.1 hq.2))
      (fun B B' h => cylinderFunctional_congr hμK h) hB hne⟩

/-- **A perturbation with a non-zero gradient** for two unlinked circles with an arc, for every
metric. -/
theorem exists_isTame_split : ∃ p, ∀ {G A₀}, IsOrbifoldMetric splitArcLink G →
    IsSingularModel splitArcLink A₀ → IsTame splitArcLink.complement G A₀ p ∧
      IsHolonomyPerturbation splitArcLink.complement G A₀ p ∧
      ∃ B ∈ configurationSpace splitArcLink.complement G A₀, ∃ a, ∃ x ∈ splitArcLink.complement,
        variation splitArcLink.complement p B a x ≠ 0 :=
  exists_isTame_of_complement_eq.imp fun _ h {_ _} => h rfl

end SingularInstanton
