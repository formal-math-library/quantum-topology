import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Symmetry.Carried

/-!
# The turns of the moved tethers

The correction at the base angles does not change when circles are reparametrised.  So the turns
of a symmetry along the tether of another, for any orientations, are those of the product less
those of the other, and along the standard tether they are the whole turns `tetherTurns`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.IsReparametrised.baseShift_eq`: the
  correction.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.tetherTurns_mul_two_pi`: **the
  standard tether**.
*
  `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.Symmetry.shiftedTurns_orientTether`:
  **any other**. -/

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.IND
  FloerAnalysis.Increment FloerAnalysis.TransverseField

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

section

variable {S : Type*} {d : ℕ}

/-- The signed angles are a change of parameter of the oriented circles. -/
theorem isReparametrised_orient_self (ε : Fin d → Bool) (g : Fin d → Circle → S) :
    IsReparametrised g (orient ε g) 1 fun k x => (signOf (ε k) : ℝ) * x where
  contDiff _ := contDiff_const.mul contDiff_id
  deriv_ne_zero k x := by cases ε k <;> simp [signOf]
  curve k x := by simp [orient_exp]

/-- It takes the signed angles back. -/
theorem reparamAngles_signAngle (ε : Fin d → Bool) (θ : Fin d → ℝ) :
    reparamAngles (1 : Equiv.Perm (Fin d)) (fun k x => (signOf (ε k) : ℝ) * x) (signAngle ε θ) = θ :=
  funext fun k => by
    simp [reparamAngles, signAngle_eq_mul, ← mul_assoc, signOf_mul_self_real, ← Equiv.Perm.inv_def]

variable [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **The correction of reparametrised circles.** -/
theorem IsReparametrised.baseShift_eq {g g' : Fin d → Circle → S} {ρ : Equiv.Perm (Fin d)}
    {H : Fin d → ℝ → ℝ} (h : IsReparametrised g g' ρ H) (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S)
    (σ : S → ℂ) (hg : IsCurveFamily g) (hg' : IsCurveFamily g')
    (hφ : IsCurveFamily fun k => φ ∘ g k) (hφ' : IsCurveFamily fun k => φ ∘ g' k)
    (h0 : ∀ k t, σ (g k t) ≠ 0) (h0' : ∀ k t, σ (φ (g k t)) ≠ 0) (θ : Fin d → ℝ) :
    baseShift φ σ g' θ = baseShift φ σ g (reparamAngles ρ H θ) := by
  have hm : IsReparametrised (fun k => φ ∘ g k) (fun k => φ ∘ g' k) ρ H :=
    ⟨h.contDiff, h.deriv_ne_zero, fun k x => congrArg φ (h.curve k x)⟩
  rw [baseShift, baseShift]
  conv_rhs => rw [← Equiv.sum_comp ρ]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [reparamAngles, Equiv.symm_apply_apply]
  have hr : 0 < deriv (H k) (θ k) ^ 4 := (by decide : Even 4).pow_pos (h.deriv_ne_zero k _)
  have q : velocityQuotient φ (g' k) (Circle.exp (θ k)) =
      velocityQuotient φ (g (ρ k)) (Circle.exp (H k (θ k))) := by
    rw [velocityQuotient, velocityQuotient, hm.velocity_eq hφ hφ', h.velocity_eq hg hg', h.curve,
      Complex.real_smul, Complex.real_smul, mul_left_comm,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 (h.deriv_ne_zero k _))]
  rw [q, hm.velocityRatio_eq hφ hφ', h.velocityRatio_eq hg hg', Complex.log_ofReal_mul hr
      (velocityRatio_ne_zero (hφ.velocity_ne_zero _) (h0' _) _),
    Complex.log_ofReal_mul hr (velocityRatio_ne_zero (hg.velocity_ne_zero _) (h0 _) _)]
  ring

end

namespace GradingModel

variable {n : ℕ} {M : GradingModel n}

/-- A diffeomorphism that fixes the disc is the identity near the basepoint. -/
theorem eventuallyEq_base {s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}
    (hs : s ∈ M.fixedGroup) : (s : M.Surface → M.Surface) =ᶠ[𝓝 M.base] id :=
  mem_of_superset M.disc_mem hs.2

/-- The shift is one at the basepoint. -/
theorem shiftRatio_base {s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}
    (hs : s ∈ M.fixedGroup) : shiftRatio s M.sect M.base = 1 := by
  by_cases h : M.sect M.base = 0
  · simp [shiftRatio, h]
  · have e : s M.base = M.base := hs.2 (mem_of_mem_nhds M.disc_mem)
    have e' := moveSection_apply (φ := s) (σ := M.sect) M.base
    rw [e, holFactor_eq_one (eventuallyEq_base hs), one_pow, one_mul] at e'
    rw [shiftRatio, if_neg h, e', div_self h]

/-- **The turns of the moved standard tether** are whole. -/
theorem tetherTurns_mul_two_pi {s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}
    (hs : s ∈ M.fixedGroup) : (M.tetherTurns s : ℂ) * (2 * π * Complex.I) =
      shiftedTurns s M.sect M.circle (M.tether fun _ => true) := by
  have hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) s p : ℂ →L[ℝ] ℂ).det :=
    fun p => hs.1 p (mem_univ p)
  have hφ := M.isFixedNearZeros hs
  have hg := M.circle_attaching.isCurveFamily
  have hc := continuous_shiftRatio M.sect_continuous hφ
  have hc0 := shiftRatio_ne_zero hdet hφ
  set e := shiftedTurns s M.sect M.circle (M.tether fun _ => true) with he
  have hval : e = ∑ k, (increment (fun t => shiftRatio s M.sect (s (M.stem k t))) 0 1 +
      Complex.log (velocity (M.circle k) (Circle.exp (M.baseAngle k)) ^ 4 /
        M.sect (M.basePoint k)) +
      4 * Complex.log (velocity (M.movedCircle s k) (Circle.exp (M.baseAngle k)) /
        (holFactor s (M.basePoint k) * velocity (M.circle k) (Circle.exp (M.baseAngle k)))) -
      Complex.log (velocity (M.movedCircle s k) (Circle.exp (M.baseAngle k)) ^ 4 /
        M.sect (s (M.basePoint k)))) := by
    simp only [e, shiftedTurns, baseShift, Tether.map, GradingModel.tether, signAngle_true,
      Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, map_sum, chainIncrement,
      Finsupp.linearCombination_single, one_smul, velocityRatio, velocityQuotient, movedCircle,
      basePoint, Function.comp_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  have hexp : Complex.exp e = 1 := by
    rw [hval, Complex.exp_sum]
    refine Finset.prod_eq_one fun k _ => ?_
    set t := Circle.exp (M.baseAngle k)
    have hv := hg.velocity_ne_zero k t
    have hv' : velocity (M.movedCircle s k) t ≠ 0 :=
      (M.isCurveFamily_movedCircle s).velocity_ne_zero k t
    have h1 : M.sect (M.basePoint k) ≠ 0 := M.sect_circle_ne_zero k t
    have h2 := hφ.apply_ne_zero h1
    have h3 := holFactor_ne_zero (hdet (M.basePoint k))
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add,
      Complex.exp_log (div_ne_zero (pow_ne_zero _ hv) h1),
      Complex.exp_log (div_ne_zero (pow_ne_zero _ hv') h2),
      show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul,
      Complex.exp_log (div_ne_zero hv' (mul_ne_zero h3 hv)),
      exp_increment (f := fun t => shiftRatio s M.sect (s (M.stem k t)))
        (hc.comp (s.continuous.comp (M.stem_continuous k))).continuousOn
        fun x _ => hc0 _, M.stem_of_nonpos k 0 le_rfl,
      show s M.base = M.base from hs.2 (mem_of_mem_nhds M.disc_mem), shiftRatio_base hs,
      M.stem_of_one_le k 1 le_rfl]
    change shiftRatio s M.sect (s (M.basePoint k)) / 1 * _ * _ / _ = 1
    rw [shiftRatio, if_neg h2, moveSection_apply]
    field_simp
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 hexp
  rw [show M.tetherTurns s = round (e / (2 * π * Complex.I)).re by rw [hval, tetherTurns], hm,
    mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero, Complex.intCast_re, round_intCast]

namespace Symmetry

/-- **The turns along the tether of a symmetry**, for any orientations: those of the composite
less those of the symmetry. -/
theorem shiftedTurns_orientTether {s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}
    (hs : s ∈ M.fixedGroup) (ε : Fin n → Bool) (a : Symmetry M) :
    shiftedTurns s M.sect (orient ε M.circle) (orientTether ε a) =
      ((M.tetherTurns (a.map.trans s) : ℂ) - M.tetherTurns a.map) * (2 * π * Complex.I) := by
  have hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) s p : ℂ →L[ℝ] ℂ).det :=
    fun p => hs.1 p (mem_univ p)
  have hdeta : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) a.map p : ℂ →L[ℝ] ℂ).det :=
    fun p => a.mem.1 p (mem_univ p)
  have hg := M.circle_attaching.isCurveFamily
  have hfix := M.isFixedNearZeros hs
  have hne : ∀ k t, M.sect (M.circle k t) ≠ 0 := M.sect_circle_ne_zero
  have hne' : ∀ k t, M.sect (s (M.circle k t)) ≠ 0 := fun k t =>
    hfix.apply_ne_zero (hne k t)
  have e₁ : shiftedTurns s M.sect (orient ε M.circle) (orientTether ε a) =
      shiftedTurns s M.sect M.circle a.tether := by
    rw [shiftedTurns, shiftedTurns, orientTether,
      (isReparametrised_orient_self ε M.circle).baseShift_eq s M.sect hg
        (isCurveFamily_orient hg ε) (M.isCurveFamily_movedCircle s)
        (isCurveFamily_comp s (isCurveFamily_orient hg ε) (contMDiff_orient
          (fun k => (M.circle_attaching.1 k).contMDiff) ε)) hne hne', reparamAngles_signAngle]
    rfl
  have e₂ : shiftedTurns s M.sect (fun k => a.map ∘ M.circle k)
      (Tether.map a.map (M.tether fun _ => true)) = shiftedTurns s M.sect M.circle a.tether := by
    rw [shiftedTurns, shiftedTurns, a.isReparametrised.baseShift_eq s M.sect hg
      (M.isCurveFamily_movedCircle a.map) (M.isCurveFamily_movedCircle s)
      (isCurveFamily_comp s (M.isCurveFamily_movedCircle a.map) fun k =>
        a.map.contMDiff.comp (M.circle_attaching.1 k).contMDiff) hne hne']
    simp [Tether.map, GradingModel.tether, tether, base, signAngle_true,
      Finsupp.mapDomain_finsetSum]
  have h := shiftedTurns_comp (φ := s) (ψ := a.map) (τ := M.tether fun _ => true)
    (g := M.circle) (z := M.base) hdet hdeta M.sect_continuous hfix (M.isFixedNearZeros a.mem) (by
      rw [compFactor, a.map_base,
        holFactor_eq_one (φ := a.map.trans s) (eventuallyEq_base (trans_mem_fixedGroup hs a.mem)),
        holFactor_eq_one (eventuallyEq_base hs), holFactor_eq_one (eventuallyEq_base a.mem)]
      norm_num)
    (fun k => (M.circle_attaching.1 k).contMDiff) hg.velocity_ne_zero (fun γ hγ => by
      classical
      obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hγ)
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hk)]
      exact M.stem_continuous k)
    (fun f => by
      rw [← tether_one, chainBoundary_tether]
      rfl)
  rw [e₁, sub_mul, tetherTurns_mul_two_pi (trans_mem_fixedGroup hs a.mem),
    tetherTurns_mul_two_pi a.mem, h, e₂]
  ring

end Symmetry

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
