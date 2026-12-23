/-
A fibre of odd degree does not separate the three-manifold.
-/
import Canon.Lemmas.Manifold.RegularValue
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.PairingParity
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Complement

/-!
# The complement of an odd fibre

If three maps of a closed three-manifold to the circle have together odd degree, none of them is the
exponential of a function: on a regular level of the first map the other two have an odd pairing.
So a connected regular fibre of the third map does not separate the manifold.

## Main results

* `FurtherProofs.PropertyP.IsOddFibre.not_exists_exp`
* `FurtherProofs.PropertyP.IsOddFibre.isPreconnected_mul_ne_one`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff Real ComplexConjugate

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {a b E : N → ℂ}

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]

/-- Close to the common points the maps take all values close by, an odd number of times. -/
theorem IsOddFibre.exists_nhds (H : IsOddFibre a b E) {α β ε : C(N, Circle)}
    (hα : ∀ x, (α x : ℂ) = a x) (hβ : ∀ x, (β x : ℂ) = b x) (hε : ∀ x, (ε x : ℂ) = -conj (E x)) :
    ∀ᶠ z in 𝓝 ((-1, -1, -1) : Circle × Circle × Circle), Odd {x | (α x, β x, ε x) = z}.ncard ∧
      ∀ x, (α x, β x, ε x) = z → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => ((a y).im, (b y).im, (E y).im)) x) := by
  have hneg : ∀ {θ : C(N, Circle)} {x}, θ x = -1 ↔ (θ x : ℂ) = -1 := fun {θ x} => by
    rw [← Circle.coe_inj]
    rfl
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun y => ((a y).im, (b y).im, (E y).im) :=
    (imCLM.contDiff.contMDiff.comp H.contMDiff_left).prodMk_space
      ((imCLM.contDiff.contMDiff.comp H.contMDiff_right).prodMk_space
        (imCLM.contDiff.contMDiff.comp H.contMDiff))
  have hP : ∀ x, (α x, β x, ε x) = (-1, -1, -1) ↔ E x = 1 ∧ a x = -1 ∧ b x = -1 := fun x => by
    rw [Prod.mk_inj, Prod.mk_inj, hneg, hneg, hneg, hα, hβ, hε, neg_inj, map_eq_one_iff _
      (starRingEnd ℂ).injective]
    tauto
  have hloc : ∀ x, (α x, β x, ε x) = (-1, -1, -1) → ∃ Φ : OpenPartialHomeomorph N (ℝ × ℝ × ℝ),
      x ∈ Φ.source ∧ ∀ y ∈ Φ.source, Φ y = ((a y).im, (b y).im, (E y).im) ∧
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => ((a y).im, (b y).im, (E y).im)) y) :=
    fun x hx => by
    obtain ⟨h1, h2, h3⟩ := (hP x).1 hx
    have h4 := H.surjective_mfderiv x h1 h2 h3
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => ((a y).im, (b y).im, (E y).im)) x
    obtain ⟨Φ, hΦ, h⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun y => hG y)
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
        (by simp)).2 h4, h4⟩
    exact ⟨Φ.toOpenPartialHomeomorph, hΦ, fun y hy => ⟨(h hy).symm,
      (IsLocalDiffeomorphAt.bijective_mfderiv ⟨Φ, hy, h⟩ (by simp)).2⟩⟩
  have hf : Continuous fun x => (α x, β x, ε x) := by fun_prop
  obtain ⟨U, hU, -, hUc⟩ := exists_isLocalHomeomorphOn_ncard hf (y := (-1, -1, -1)) (by
    refine IsLocalHomeomorphOn.of_comp_left (g := Prod.map (fun z : Circle => (z : ℂ).im)
      (Prod.map (fun z : Circle => (z : ℂ).im) fun z : Circle => (z : ℂ).im)) ?_ ?_
        fun x _ => hf.continuousAt
    · refine IsLocalHomeomorphOn.mk _ _ fun x hx => ?_
      obtain ⟨Φ, hΦ, h⟩ := hloc x hx
      exact ⟨Φ, hΦ, fun y hy => by simp [(h y hy).1, hα, hβ, hε]⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨Φ, hΦ, h⟩ := isLocalHomeomorphOn_im (-1) rfl
      exact ⟨Φ.prod (Φ.prod Φ), hx ▸ ⟨hΦ, hΦ, hΦ⟩, by rw [h]; rfl⟩)
  have hV : ∀ᶠ x in 𝓝ˢ ((fun x => (α x, β x, ε x)) ⁻¹' {(-1, -1, -1)}), Surjective (mfderiv (𝓡 3)
      𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => ((a y).im, (b y).im, (E y).im)) x) :=
    eventually_nhdsSet_iff_forall.2 fun x hx => by
      obtain ⟨Φ, hΦ, h⟩ := hloc x hx
      exact eventually_of_mem (Φ.open_source.mem_nhds hΦ) fun y hy => (h y hy).2
  rw [← hf.isClosedMap.comap_nhds_eq hf, eventually_comap] at hV
  filter_upwards [hU, hV] with z hz hz'
  refine ⟨?_, hz'⟩
  have h1 := (hUc z hz).2
  have h2 : (fun x => (α x, β x, ε x)) ⁻¹' {(-1, -1, -1)} = {x | E x = 1 ∧ a x = -1 ∧ b x = -1} :=
    Set.ext hP
  rw [h2] at h1
  exact h1 ▸ H.odd_ncard

/-- **Maps of odd degree have no logarithm.** -/
theorem IsOddFibre.not_exists_exp (o : Manifold.Orientation (𝓡 3) N) (H : IsOddFibre a b E) :
    ¬∃ η : N → ℝ, Continuous η ∧ ∀ x, E x = exp (2 * π * η x * I) := by
  rintro ⟨η, hη, hηE⟩
  have hn : ∀ {f : N → ℂ}, (∀ x, ‖f x‖ = 1) → ∀ x, f x ∈ Submonoid.unitSphere ℂ := fun h x =>
    mem_sphere_zero_iff_norm.2 (h x)
  have hE' : Continuous fun x => -conj (E x) := (continuous_conj.comp H.contMDiff.continuous).neg
  have hE1 : ∀ x, ‖-conj (E x)‖ = 1 := fun x => by
    rw [norm_neg, RCLike.norm_conj, H.norm_eq_one]
  let α : C(N, Circle) := ⟨fun x => ⟨a x, hn H.norm_left x⟩,
    H.contMDiff_left.continuous.subtype_mk _⟩
  let β : C(N, Circle) := ⟨fun x => ⟨b x, hn H.norm_right x⟩,
    H.contMDiff_right.continuous.subtype_mk _⟩
  let ε : C(N, Circle) := ⟨fun x => ⟨-conj (E x), hn hE1 x⟩, hE'.subtype_mk _⟩
  -- a regular value close to `-1` of the first map
  have hcont : ContinuousAt (fun c : ℝ => (Circle.exp (π - Real.arcsin c), (-1 : Circle),
      (-1 : Circle))) 0 :=
    ((Circle.exp.continuous.comp (continuous_const.sub Real.continuous_arcsin)).prodMk
      continuous_const).continuousAt
  have hπ : Circle.exp π = -1 := Circle.coe_inj.1 ((Circle.coe_exp _).trans exp_pi_mul_I)
  have hnear := hcont.eventually (p := fun z => Odd {x | (α x, β x, ε x) = z}.ncard ∧
    ∀ x, (α x, β x, ε x) = z → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => ((a y).im, (b y).im, (E y).im)) x)) (by
    beta_reduce
    rw [Real.arcsin_zero, sub_zero, hπ]
    exact H.exists_nhds (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1 hnear
  obtain ⟨c, hc, hreg⟩ := Manifold.exists_mem_Ioo_forall_mfderiv_ne_zero (I := 𝓡 3)
    (fun _ => BoundarylessManifold.isInteriorPoint) (f := fun x => (a x).im)
    (imCLM.contDiff.contMDiff.comp H.contMDiff_left) (lt_min hδ one_pos)
  obtain ⟨hodd, hsurj⟩ := hnear (y := c) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
    exact hc.2.trans_le (min_le_left _ _))
  obtain ⟨z, hz⟩ : ∃ z, z = Circle.exp (π - Real.arcsin c) := ⟨_, rfl⟩
  rw [← hz] at hodd hsurj
  have hzi : (z : ℂ).im = c := by
    rw [hz, Circle.coe_exp, exp_ofReal_mul_I_im, Real.sin_pi_sub, Real.sin_arcsin
      (by linarith [hc.1]) (hc.2.le.trans (min_le_right _ _))]
  have hzr : (z : ℂ).re ≠ 0 := fun h => by
    have h1 := Circle.normSq_coe z
    rw [normSq_apply, h, hzi] at h1
    nlinarith [hc.1, hc.2.trans_le (min_le_right _ _)]
  have hzz : (z : ℂ) * conj (z : ℂ) = 1 := by rw [mul_conj, Circle.normSq_coe, ofReal_one]
  -- the level of the first map, and its tube
  let A : N → ℂ := fun x => conj (z : ℂ) * a x
  have haA : ∀ x, a x = z * A x := fun x => by rw [← mul_assoc, hzz, one_mul]
  have hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ A :=
    (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun w : ℂ => conj (z : ℂ) * w).contMDiff.comp
      H.contMDiff_left
  have hA1 : ∀ x, ‖A x‖ = 1 := fun x => by
    rw [norm_mul, RCLike.norm_conj, Circle.norm_coe, one_mul, H.norm_left]
  have hAz : ∀ x, A x = 1 ↔ a x = z := fun x => by
    rw [haA]
    exact (mul_eq_left₀ (Circle.coe_ne_zero z)).symm
  have hAr : ∀ x, A x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) A x ≠ 0 := fun x hx h0 => by
    refine hreg x (by rw [(hAz x).1 hx, hzi]) ?_
    have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) A x 0 :=
      h0 ▸ (hA.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
    have h2 := (imCLM.comp (ContinuousLinearMap.mul ℝ ℂ z)).hasFDerivAt.hasMFDerivAt.comp x h1
    rw [show (fun x => (a x).im) = (imCLM.comp (ContinuousLinearMap.mul ℝ ℂ z)) ∘ A from
      funext fun x => congrArg im (haA x)]
    exact h2.mfderiv.trans (ContinuousLinearMap.comp_zero _)
  obtain ⟨S, _, _, _, _, _, J, ρ, hρ, hρπ, hJ, hJi, hJl, hJA, hJx⟩ := exists_fibreTube hA hA1 hAr
  have hJ : IsCollar A J ρ := ⟨hρ, hJ, hJi, hJl, hJA, hJx⟩
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.2 hρ, hρ⟩
  have hJ0 : ContMDiff (𝓡 2) (𝓡 3) ∞ fun s => J (s, 0) :=
    hJ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hneg : ∀ {θ : C(N, Circle)} {x}, θ x = -1 ↔ (θ x : ℂ) = -1 := fun {θ x} => by
    rw [← Circle.coe_inj]
    rfl
  have hmem : ∀ x, (α x, β x, ε x) = (z, -1, -1) ↔ A x = 1 ∧ -conj (E x) = -1 ∧ b x = -1 :=
    fun x => by
    rw [Prod.mk_inj, Prod.mk_inj, hAz, and_comm (a := -conj (E x) = -1)]
    exact and_congr Subtype.ext_iff (and_congr hneg hneg)
  have hbij : BijOn (fun s => J (s, 0)) {s | -conj (E (J (s, 0))) = -1 ∧ b (J (s, 0)) = -1}
      {x | (α x, β x, ε x) = (z, -1, -1)} := by
    refine ⟨fun s hs => (hmem _).2 ⟨by simp [hJ.apply_eq s 0 h0], hs⟩, fun s _ t _ hst =>
      (Prod.mk.inj (hJ.injOn ⟨mem_univ s, h0⟩ ⟨mem_univ t, h0⟩ hst)).1, fun x hx => ?_⟩
    obtain ⟨h1, h2⟩ := (hmem x).1 hx
    obtain ⟨s, hs⟩ := hJ.exists_eq x (by simpa [h1] using hJ.pos)
    rw [h1, arg_one] at hs
    exact ⟨s, by simpa [hs] using h2, hs⟩
  obtain ⟨s₀, -⟩ : {s | -conj (E (J (s, 0))) = -1 ∧ b (J (s, 0)) = -1}.Nonempty := by
    rw [← hbij.ncard_eq] at hodd
    exact nonempty_of_ncard_ne_zero hodd.pos.ne'
  have : Nonempty S := ⟨s₀⟩
  obtain ⟨o'⟩ := hJ.nonempty_orientation hρπ.le hA o
  have hηs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => 2 * π * η x :=
    contMDiff_of_mul_exp_eq (g := fun _ => 1) contMDiff_const H.contMDiff (fun _ => one_ne_zero)
      (continuous_const.mul hη) fun x => by
        rw [one_mul, hηE]
        push_cast
        rfl
  have hpair : circlePairing o' (fun s => -conj (E (J (s, 0)))) (fun s => b (J (s, 0))) =
      ((0 : ℤ) : ℝ) := by
    refine Eq.trans (congrArg (circlePairing o' · _) (funext fun s => ?_))
      ((circlePairing_exp_left o' (η := fun s => π - 2 * π * η (J (s, 0)))
        (contMDiff_const.sub (hηs.comp hJ0)) (H.contMDiff_right.comp hJ0)
          fun s => H.norm_right _).trans Int.cast_zero.symm)
    rw [hηE, ← exp_conj]
    push_cast
    rw [sub_mul, Complex.exp_sub, exp_pi_mul_I]
    simp [exp_neg, div_eq_mul_inv, map_ofNat]
  have heven := even_ncard_add_of_circlePairing_eq o' (a := fun s => -conj (E (J (s, 0))))
    (b := fun s => b (J (s, 0))) ?_ (fun s => hE1 _) (H.contMDiff_right.comp hJ0)
    (fun s => H.norm_right _) (fun s h1 h2 => ?_) hpair
  · rw [add_zero, Int.even_coe_nat, hbij.ncard_eq] at heven
    exact Nat.not_even_iff_odd.2 hodd heven
  · exact (conjCLE.contDiff.neg.contMDiff.comp H.contMDiff).comp hJ0
  · have h1 : (α (J (s, 0)), β (J (s, 0)), ε (J (s, 0))) = (z, -1, -1) := hbij.mapsTo ⟨h1, h2⟩
    have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun y => ((a y).im, (b y).im, (E y).im) :=
      (imCLM.contDiff.contMDiff.comp H.contMDiff_left).prodMk_space
        ((imCLM.contDiff.contMDiff.comp H.contMDiff_right).prodMk_space
          (imCLM.contDiff.contMDiff.comp H.contMDiff))
    have hGs := (hG.mdifferentiableAt (x := J (s, 0)) (by simp)).hasMFDerivAt
    intro u
    obtain ⟨w, hw⟩ := hsurj _ h1 (0, u.2, u.1)
    have h3 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.hasMFDerivAt.comp (J (s, 0)) hGs
    have hφ : HasDerivAt (fun t : ℝ => (z * exp (t * I)).im) (z : ℂ).re 0 :=
      (imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (((ofRealCLM.hasDerivAt (x := 0)).mul_const I).cexp.const_mul (z : ℂ))).congr_deriv
          (by simp)
    obtain ⟨v, rfl⟩ := hJ.exists_mfderiv_eq (s := s) (g := fun x => (a x).im) (w := w)
      h3.mdifferentiableAt hφ hzr (fun s t ht => by rw [haA, hJ.apply_eq s t ht])
      ((DFunLike.congr_fun h3.mfderiv w).trans (congrArg Prod.fst hw))
    have h4 := (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).hasFDerivAt.hasMFDerivAt.comp (J (s, 0)) hGs
    have h5 := h4.comp s (hJ0.mdifferentiableAt (x := s) (by simp)).hasMFDerivAt
    have h6 : (fun y => ((-conj (E (J (y, 0)))).im, (b (J (y, 0))).im)) =
        fun y => ((E (J (y, 0))).im, (b (J (y, 0))).im) := funext fun y => by simp
    rw [h6]
    exact ⟨v, (DFunLike.congr_fun h5.mfderiv v).trans
      (congrArg (fun z : ℝ × ℝ × ℝ => (z.2.2, z.2.1)) hw)⟩

/-- **Connected fibres of maps of odd degree do not separate the manifold.** -/
theorem IsOddFibre.isPreconnected_mul_ne_one [ConnectedSpace N] (o : Manifold.Orientation (𝓡 3) N)
    (H : IsOddFibre a b E) {c : ℂ} (hc : ‖c‖ = 1) {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [ConnectedSpace S] {J : S × ℝ → N} {ρ : ℝ}
    (hJ : IsCollar (fun x => E x * c) J ρ) (hρ : ρ < π) : IsPreconnected {x | E x * c ≠ 1} := by
  refine (hJ.isPreconnected_ne_one_or_exists_exp hρ (H.contMDiff.continuous.mul continuous_const)
    fun x => by rw [norm_mul, H.norm_eq_one, hc, one_mul]).resolve_right ?_
  rintro ⟨η, hη, h⟩
  refine H.not_exists_exp o ⟨fun x => η x - arg c / (2 * π), hη.sub continuous_const, fun x => ?_⟩
  have h1 := norm_mul_exp_arg_mul_I c
  rw [hc, ofReal_one, one_mul] at h1
  have h2 : (2 * π * (η x - arg c / (2 * π) : ℝ) * I : ℂ) = 2 * π * η x * I - arg c * I := by
    push_cast
    field_simp
  rw [h2, Complex.exp_sub, h1, ← h, mul_div_cancel_right₀ _ (norm_ne_zero_iff.1 (by simp [hc]))]

end FurtherProofs.PropertyP

end
