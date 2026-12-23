/-
Ends of coupled operators which move beside a partner.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CoupledRatios
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StaticSigns

/-!
# Partner paths which are joined

Two paths of limits are joined by paths which become complex linear beside a partner, too.  If
coherent signs are static along the beginnings of these paths, then both paths have the same sign
beside the partner.

## Main results

* `FurtherProofs.InstantonKnot.IsPathRatio.eq_one_of_arePartnerPaths`: **paths which are joined.**
* `FurtherProofs.InstantonKnot.IsPathRatio.eq_one_of_trans`: paths with a common first piece.
* `FurtherProofs.InstantonKnot.IsPathRatio.eq_one_of_isStaticSign`: the first piece may be left
  out if the signs are static along it.
* `FurtherProofs.InstantonKnot.IsPathRatio.eq_one_of_isLinearEnd`: **ends of coupled operators
  may move** before the coupling is switched on.
-/

open MeasureTheory Set
open ContinuousLinearMap (adjoint)

open private firstHalf lastHalf trans_firstHalf trans_lastHalf from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PartnerPaths

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {σ : ℝ}

/-- Coherent signs are static along a limit which does not move. -/
theorem IsGreenLine.isStaticSign_const [CompleteSpace H] {hσ : σ * σ = 1} {R : PathOperator H}
    {𝓛 : Type*} {β : 𝓛 → H →L[ℝ] H}
    {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)} (h : IsGreenLine hσ R β τ)
    (s : 𝓛) : IsStaticSign σ R (fun _ => β s) (τ s s) := by
  obtain ⟨D, hD⟩ := exists_isMoving_greenHull hσ (Z := unitInterval) (R := fun _ => R)
    continuous_const (fun _ => h.isGreen) (β₀ := fun _ => β s) (β₁ := fun _ => β s)
    continuous_const continuous_const (fun _ => h.isInvertible s) fun _ => h.isInvertible s
  refine ⟨fun _ => 0, fun _ => τ s s, ⟨⟨continuous_const, hD.isOperatorClass, fun hT _ => ?_⟩,
    fun _ => h.isSignedLine.orients s s, fun _ _ => .of_forall fun _ => ?_⟩, h.apply_const s,
      fun p q S _ _ => (one_mul _).symm⟩
  · rwa [sub_self, add_zero]
  · rw [moved, sub_self, add_zero, withCorner_corner]

variable [CompleteSpace H] [CompleteSpace H'] {R : PathOperator H}
  {R' : PathOperator H'} {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')}
  {q : unitInterval → H' →L[ℝ] H'}

/-- **Partner paths which are joined** have the same ratio. -/
theorem IsPathRatio.eq_one_of_arePartnerPaths (hσ : σ * σ = 1) (hR : IsGreen (greenSum R R'))
    (hJ : IsComplexFor (greenSum R R') J C) {p : unitInterval → unitInterval → H →L[ℝ] H}
    (hp : Continuous p.uncurry) (h : ∀ z, ArePartnerPaths R R' J C (p z) q)
    {τ : BorderFunction (SquarePaths (WithLp 2 (H × H'))) (SquarePaths (WithLp 2 (H × H')))}
    (hτ : IsStaticSign σ (greenSum R R') (fun z => termSum (p z 0) (q 0)) τ) {c : ℤ}
    (hc : IsPathRatio σ (greenSum R R') J C (besidePath J C (p 0) q) (besidePath J C (p 1) q) τ c) :
    c = 1 := by
  have h1 : (fun z => termSum (p z 0) (q 0)) = fun z => besidePath J C (p z) q 0 :=
    funext fun z => (besidePath_zero _ _).symm
  refine (h1 ▸ hτ).eq_one_of_isPathRatio (q := fun z => besidePath J C (p z) q) hσ hR hJ ?_
    (fun z w => (h z).isInvertible hJ w) (fun z => ?_) hc
  · have h2 (a : unitInterval → ℝ) (ha : Continuous a) :
        Continuous fun x : unitInterval × unitInterval => projIcc 0 1 zero_le_one (a x.2) :=
      continuous_projIcc.comp (ha.comp continuous_snd)
    have h3 := h2 (fun z => 2 * z) (by fun_prop)
    have h4 := continuous_termSum (hp.comp (continuous_fst.prodMk h3))
      ((h 0).continuous_snd.comp h3)
    exact h4.lineMap ((continuous_conjugateTerm J C).comp h4)
      ((continuous_subtype_val.comp (h2 (fun z => 2 * z - 1) (by fun_prop))).div_const 2)
  · rw [besidePath_one]
    exact hJ.conjugateTerm_linearTerm _

/-- **Paths with a common beginning** have the same ratio if they are joined after it. -/
theorem IsPathRatio.eq_one_of_trans (hσ : σ * σ = 1) (hR : IsGreen (greenSum R R'))
    (hJ : IsComplexFor (greenSum R R') J C) {b b' : H →L[ℝ] H} {e : unitInterval → H →L[ℝ] H}
    {γ : Path b b'} {δ : ∀ z, Path b' (e z)} (hδ : Continuous ↿δ)
    (hγ : ∀ z, (greenOperator R (.const ℝ (γ z))).IsInvertible)
    (h : ∀ z, ArePartnerPaths R R' J C (δ z) q)
    {τ : BorderFunction (SquarePaths (WithLp 2 (H × H'))) (SquarePaths (WithLp 2 (H × H')))}
    (hτ : IsStaticSign σ (greenSum R R') (fun _ => termSum b (q 0)) τ) {c : ℤ}
    (hc : IsPathRatio σ (greenSum R R') J C (besidePath J C (γ.trans (δ 0)) q)
      (besidePath J C (γ.trans (δ 1)) q) τ c) : c = 1 := by
  refine hc.eq_one_of_arePartnerPaths (p := fun z => γ.trans (δ z)) hσ hR hJ
    (Path.trans_continuous_family (fun _ => γ) (γ.continuous.comp continuous_snd) δ hδ) (fun z =>
      { continuous_fst := (γ.trans (δ z)).continuous
        continuous_snd := (h 0).continuous_snd
        isInvertible_fst := fun w => ?_
        isInvertible_snd := (h 0).isInvertible_snd
        isLinearBeside := ?_ }) ?_
  · rw [Path.trans_apply]
    split_ifs
    exacts [hγ _, (h z).isInvertible_fst _]
  · have h1 := (h z).isLinearBeside
    rwa [Path.target] at h1 ⊢
  · simpa using hτ

/-- **The first piece of a path** may be left out if the signs are static along it. -/
theorem IsPathRatio.eq_one_of_isStaticSign (hσ : σ * σ = 1) (hR : IsGreen (greenSum R R'))
    (hJ : IsComplexFor (greenSum R R') J C) {b b' b'' : H →L[ℝ] H} {γ : Path b b'} {δ : Path b' b''}
    (hγ : ∀ z, (greenOperator R (.const ℝ (γ z))).IsInvertible)
    (h : ArePartnerPaths R R' J C δ q)
    {τ : BorderFunction (SquarePaths (WithLp 2 (H × H'))) (SquarePaths (WithLp 2 (H × H')))}
    (hτ : IsStaticSign σ (greenSum R R') (fun z => termSum (γ z) (q 0)) τ) {c : ℤ}
    (hc : IsPathRatio σ (greenSum R R') J C (besidePath J C (γ.trans δ) q)
      (besidePath J C δ q) τ c) : c = 1 := by
  -- the path from the place `z / 2` on
  let φ (z w : unitInterval) : unitInterval := ⟨z / 2 + (1 - z / 2) * w, by
    have := z.2.1
    have := w.2.1
    have : (0 : ℝ) ≤ 1 - z / 2 := by linarith [z.2.2]
    positivity, by nlinarith [z.2.1, z.2.2, w.2.1, w.2.2]⟩
  have hφ : Continuous φ.uncurry := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have h0 : (fun w => γ.trans δ (φ 0 w)) = γ.trans δ := funext fun w =>
    congrArg (γ.trans δ) (Subtype.ext (by simp [φ]))
  have h1 : (fun w => γ.trans δ (φ 1 w)) = δ := funext fun w => by
    refine (congrArg (γ.trans δ) (Subtype.ext ?_)).trans (trans_lastHalf γ δ w)
    change (1 : ℝ) / 2 + (1 - 1 / 2) * w = (1 + w) / 2
    ring
  have h2 (z) : γ.trans δ (φ z 0) = γ z := by
    refine (congrArg (γ.trans δ) (Subtype.ext ?_)).trans (trans_firstHalf γ δ z)
    change (z : ℝ) / 2 + (1 - z / 2) * 0 = z / 2
    ring
  refine IsPathRatio.eq_one_of_arePartnerPaths (p := fun z w => γ.trans δ (φ z w)) (q := q) hσ hR hJ
    ((γ.trans δ).continuous.comp hφ) (fun z =>
      { continuous_fst :=
          (γ.trans δ).continuous.comp (hφ.comp (continuous_const.prodMk continuous_id))
        continuous_snd := h.continuous_snd
        isInvertible_fst := fun w => ?_
        isInvertible_snd := h.isInvertible_snd
        isLinearBeside := ?_ }) (τ := τ) ?_ ?_
  · rw [Path.trans_apply]
    split_ifs
    exacts [hγ _, h.isInvertible_fst _]
  · have h3 := h.isLinearBeside
    have h4 : φ z 1 = 1 := Subtype.ext (by simp [φ])
    rwa [h4, Path.target, ← δ.target]
  · simpa only [h2] using hτ
  · rwa [h0, h1]

/-- **Paths which are run through at another speed** have the same ratio. -/
theorem IsPathRatio.eq_one_of_reparam (hσ : σ * σ = 1) (hR : IsGreen (greenSum R R'))
    (hJ : IsComplexFor (greenSum R R') J C) {b b' : H →L[ℝ] H} {γ : Path b b'}
    {f : unitInterval → unitInterval} (hf : Continuous f) (hf₀ : f 0 = 0) (hf₁ : f 1 = 1)
    (h : ArePartnerPaths R R' J C γ q)
    {τ : BorderFunction (SquarePaths (WithLp 2 (H × H'))) (SquarePaths (WithLp 2 (H × H')))}
    (hτ : IsStaticSign σ (greenSum R R') (fun _ => termSum b (q 0)) τ) {c : ℤ}
    (hc : IsPathRatio σ (greenSum R R') J C (besidePath J C (γ.reparam f hf hf₀ hf₁) q)
      (besidePath J C γ q) τ c) : c = 1 := by
  let φ (z w : unitInterval) : unitInterval := ⟨AffineMap.lineMap (f w : ℝ) (w : ℝ) (z : ℝ),
    (convex_Icc (0 : ℝ) 1).lineMap_mem (f w).2 w.2 z.2⟩
  have hφ : Continuous φ.uncurry := by
    refine Continuous.subtype_mk ?_ _
    simp only [AffineMap.lineMap_apply_ring']
    fun_prop
  have h0 : (fun w => γ (φ 0 w)) = γ.reparam f hf hf₀ hf₁ := funext fun w =>
    congrArg γ (Subtype.ext (by simp [φ]))
  have h1 : (fun w => γ (φ 1 w)) = γ := funext fun w => congrArg γ (Subtype.ext (by simp [φ]))
  refine IsPathRatio.eq_one_of_arePartnerPaths (p := fun z w => γ (φ z w)) (q := q) hσ hR hJ
    (γ.continuous.comp hφ) (fun z =>
      { continuous_fst := γ.continuous.comp (hφ.comp (continuous_const.prodMk continuous_id))
        continuous_snd := h.continuous_snd
        isInvertible_fst := fun w => h.isInvertible_fst _
        isInvertible_snd := h.isInvertible_snd
        isLinearBeside := ?_ }) (τ := τ) ?_ (by rwa [h0, h1])
  · have h4 : φ z 1 = 1 := Subtype.ext (by simp [φ, hf₁])
    rw [h4]
    exact h.isLinearBeside
  · have h4 (z) : γ (φ z 0) = b := by
      rw [show φ z 0 = 0 from Subtype.ext (by simp [φ, hf₀]), γ.source]
    simpa only [h4] using hτ

section End

universe u

variable {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {R₁ : PathOperator H₁}
  {R₂ : PathOperator H₂} {κ : ℝ}
  {J C : WithLp 2 (WithLp 2 (H₁ × H₂) × H') →L[ℝ] WithLp 2 (WithLp 2 (H₁ × H₂) × H')}

/-- **Ends which move** have the same ratio. The end `s 0` moves to `s 1` before its coupling is
switched on. -/
theorem IsPathRatio.eq_one_of_isLinearEnd (hσ : σ * σ = 1)
    (hR : IsGreen (greenSum (greenSum R₁ (adjoint R₂)) R'))
    (hJ : IsComplexFor (greenSum (greenSum R₁ (adjoint R₂)) R') J C) (hκ : 0 < κ)
    {s : unitInterval → CoupledEnd H₁ H₂} (hs : Continuous fun x : unitInterval × unitInterval =>
      (s x.1).path κ x.2)
    (h₁ : ∀ z, (greenOperator R₁ (.const ℝ (s z).β₁)).IsInvertible)
    (h₂ : ∀ z, (greenOperator R₂ (.const ℝ (s z).β₂)).IsInvertible)
    (h : ∀ z, IsLinearEnd R₁ R₂ R' J C κ (s z) (q 1)) (hq : Continuous q)
    (hqi : ∀ z, (greenOperator R' (.const ℝ (q z))).IsInvertible)
    {b b' b'' e e' : WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)} {γ : Path b b'} {δ : Path b' e}
    {ω : Path b' b''} {δ' : Path b'' e'}
    (hγ : ∀ z, (greenOperator (greenSum R₁ (adjoint R₂)) (.const ℝ (γ z))).IsInvertible)
    (hδ : ⇑δ = (s 0).path κ) (hω : ∀ z, ω z = (s z).path κ 0) (hδ' : ⇑δ' = (s 1).path κ)
    {τ : BorderFunction (SquarePaths (WithLp 2 (WithLp 2 (H₁ × H₂) × H')))
      (SquarePaths (WithLp 2 (WithLp 2 (H₁ × H₂) × H')))}
    (hτ : IsStaticSign σ (greenSum (greenSum R₁ (adjoint R₂)) R') (fun _ => termSum b (q 0)) τ)
    {c : ℤ} (hc : IsPathRatio σ (greenSum (greenSum R₁ (adjoint R₂)) R') J C
      (besidePath J C (γ.trans δ) q) (besidePath J C (γ.trans (ω.trans δ')) q) τ c) : c = 1 := by
  obtain rfl : e = (s 0).path κ 1 := by rw [← hδ, δ.target]
  obtain rfl : e' = (s 1).path κ 1 := by rw [← hδ', δ'.target]
  have h3 (z) := (h z).arePartnerPaths hκ (h₁ z) (h₂ z) hq hqi
  -- the coupling is switched on while the end moves
  let φ (z w : unitInterval) : unitInterval × unitInterval :=
    (⟨z * min (2 * (w : ℝ)) 1, mul_nonneg z.2.1 (le_min (by linarith [w.2.1]) zero_le_one),
      mul_le_one₀ z.2.2 (le_min (by linarith [w.2.1]) zero_le_one) (min_le_right _ _)⟩,
    ⟨AffineMap.lineMap (w : ℝ) (max (2 * (w : ℝ) - 1) 0) (z : ℝ),
      (convex_Icc (0 : ℝ) 1).lineMap_mem w.2
        ⟨le_max_right _ _, max_le (by linarith [w.2.2]) zero_le_one⟩ z.2⟩)
  have hφ : Continuous φ.uncurry := by
    refine .prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · fun_prop
    · simp only [AffineMap.lineMap_apply_ring']
      fun_prop
  have hφ1 (z) : φ z 1 = (z, 1) := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp [φ]
    · simp [φ, AffineMap.lineMap_apply_ring']
      norm_num
  let ε (z : unitInterval) : Path b' ((s z).path κ 1) :=
    { toFun w := (s (φ z w).1).path κ (φ z w).2
      continuous_toFun := hs.comp (hφ.comp (continuous_const.prodMk continuous_id))
      source' := by
        have h4 : φ z 0 = (0, 0) := by
          refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> simp [φ]
        rw [h4, ← hδ, δ.source]
      target' := by rw [hφ1] }
  have h0 : δ = ε 0 := Path.ext <| funext fun w => by
    have h4 : φ 0 w = (0, w) := by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> simp [φ]
    rw [hδ]
    change _ = (s (φ 0 w).1).path κ (φ 0 w).2
    rw [h4]
  have h1 : ω.trans δ' = ε 1 := Path.ext <| funext fun w => by
    rw [Path.trans_apply]
    change _ = (s (φ 1 w).1).path κ (φ 1 w).2
    split_ifs with hw
    · have h4 : φ 1 w = (⟨2 * w, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨w.2.1, hw⟩⟩, 0) := by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change (1 : ℝ) * min (2 * (w : ℝ)) 1 = 2 * w
          rw [one_mul, min_eq_left (by linarith)]
        · change AffineMap.lineMap (w : ℝ) (max (2 * (w : ℝ) - 1) 0) (1 : ℝ) = 0
          rw [AffineMap.lineMap_apply_one, max_eq_right (by linarith)]
      rw [hω, h4]
    · have h4 : φ 1 w = (1, ⟨2 * w - 1, unitInterval.two_mul_sub_one_mem_iff.2
          ⟨(not_le.1 hw).le, w.2.2⟩⟩) := by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change (1 : ℝ) * min (2 * (w : ℝ)) 1 = 1
          rw [one_mul, min_eq_right (by linarith)]
        · change AffineMap.lineMap (w : ℝ) (max (2 * (w : ℝ) - 1) 0) (1 : ℝ) = 2 * w - 1
          rw [AffineMap.lineMap_apply_one, max_eq_left (by linarith)]
      rw [hδ', h4]
  rw [h0, h1] at hc
  refine hc.eq_one_of_trans hσ hR hJ (δ := ε) (hs.comp hφ) hγ (fun z =>
    { continuous_fst := (ε z).continuous
      continuous_snd := hq
      isInvertible_fst := fun w => (h3 _).isInvertible_fst _
      isInvertible_snd := hqi
      isLinearBeside := ?_ }) hτ
  have h4 := (h3 z).isLinearBeside
  rwa [← (ε z).target] at h4

end End

end FurtherProofs.InstantonKnot
