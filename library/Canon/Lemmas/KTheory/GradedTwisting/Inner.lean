/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Sections.Maps
import Canon.Lemmas.FurtherProofs.PushForward.FrameDegree.Lift
import Canon.Lemmas.Topology.ConstantCocycle

/-!
# Involutions of a twisting over a simply connected space

An involution of a bundle of algebras of compact operators is, in each fibre, the conjugation by a
self-adjoint unitary operator, which is unique up to its sign.  The two signs form a double covering
of the base, which is trivial over a simply connected space.

## Main results

* `KTheory.CompactOperatorBundle.IsBundleMap.exists_involution`: over a simply connected space an
  involution of a twisting is inner.
* `KTheory.CompactOperatorBundle.exists_mul_sections`: such operators multiply the sections.
-/

noncomputable section

open Set Filter Topology

namespace KTheory.CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}

omit [Nontrivial H] in
/-- Conjugation by unitary operators that differ by a phase is the same. -/
theorem star_mul_mul_phase (θ : UnitAddCircle) (e u : unitary (H →L[ℂ] H)) :
    star (phase θ * u) * e * (phase θ * u) = star u * e * u :=
  Subtype.ext (star_mul_mul_eq_of_eq_smul (coe_phase_mul θ u) e)

/-- A strongly continuous family of unitary operators whose squares are phases becomes a family of
involutions near each point, after multiplication with continuous phases. -/
theorem exists_phase_mul_involution {Y : Type*} [TopologicalSpace Y] {w : Y → unitary (H →L[ℂ] H)}
    {s : Set Y} (hs : IsOpen s) (hw : IsStrongOn w s) (h : ∀ y ∈ s, ∃ θ, w y * w y = phase θ)
    {y₀ : Y} (hy₀ : y₀ ∈ s) :
    ∃ O, IsOpen O ∧ y₀ ∈ O ∧ O ⊆ s ∧ ∃ θ : Y → UnitAddCircle, ContinuousOn θ O ∧
      ∀ y ∈ O, (phase (θ y) * w y) * (phase (θ y) * w y) = 1 := by
  obtain ⟨v, hv⟩ : ∃ v, inner ℂ v ((w y₀ : H →L[ℂ] H) v) ≠ 0 := by
    by_contra! h0
    have h1 : ((w y₀ : H →L[ℂ] H) : H →ₗ[ℂ] H) = 0 := (inner_map_self_eq_zero _).1 fun x => by
      rw [← inner_conj_symm]
      exact (congrArg _ (h0 x)).trans (map_zero _)
    obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
    have h2 : (w y₀ : H →L[ℂ] H) e = 0 := LinearMap.congr_fun h1 e
    have h3 := Unitary.norm_map (w y₀) e
    rw [h2, norm_zero, he] at h3
    exact zero_ne_one h3
  let a : Y → ℂ := fun y => inner ℂ v ((w y : H →L[ℂ] H) v)
  have ha : ContinuousOn a s := continuousOn_const.inner (𝕜 := ℂ) (hw v)
  have hk : ∀ y, ∃ θ : UnitAddCircle,
      a y ≠ 0 → (AddCircle.toCircle θ : ℂ) = ‖a y‖ / a y := fun y => by
    by_cases h0 : a y = 0
    · exact ⟨0, fun h => absurd h0 h⟩
    · obtain ⟨θ, hθ⟩ := exists_toCircle_eq (z := (‖a y‖ : ℂ) / a y) (by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)])
      exact ⟨θ, fun _ => hθ⟩
  choose θ hθ using hk
  refine ⟨s ∩ a ⁻¹' {0}ᶜ, ha.isOpen_inter_preimage hs isOpen_compl_singleton, ⟨hy₀, hv⟩,
    inter_subset_left, θ, continuousOn_of_toCircle (ContinuousOn.congr
      (((Complex.continuous_ofReal.comp_continuousOn ha.norm).mono inter_subset_left).div
        (ha.mono inter_subset_left) fun y hy => hy.2) fun y hy => hθ y hy.2), fun y hy => ?_⟩
  obtain ⟨ζ, hζ⟩ := h y hy.1
  have h0 : a y ≠ 0 := hy.2
  have hstar : star (w y) = star (phase ζ) * w y := by
    rw [← hζ, star_mul, mul_assoc, Unitary.star_mul_self, mul_one]
  have hconj : (starRingEnd ℂ) (a y) = (starRingEnd ℂ) (AddCircle.toCircle ζ : ℂ) * a y := by
    have h1 : (starRingEnd ℂ) (a y) = inner ℂ v ((star (w y) : H →L[ℂ] H) v) := by
      rw [inner_conj_symm, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    have h2 : ((star (w y) : H →L[ℂ] H)) =
        (starRingEnd ℂ) (AddCircle.toCircle ζ : ℂ) • (w y : H →L[ℂ] H) := by
      have h3 := congrArg (Subtype.val) hstar
      rw [Unitary.coe_star] at h3
      rw [h3, Submonoid.coe_mul, Unitary.coe_star, coe_phase, star_smul, star_one, smul_mul_assoc,
        one_mul]
      rfl
    rw [h1, h2, smul_apply, inner_smul_right]
  have hc : (AddCircle.toCircle (θ y + θ y + ζ) : ℂ) = 1 := by
    have hz : (AddCircle.toCircle ζ : ℂ) * (starRingEnd ℂ) (AddCircle.toCircle ζ : ℂ) = 1 := by
      rw [Complex.mul_conj', Circle.norm_coe]
      norm_num
    rw [AddCircle.toCircle_add, AddCircle.toCircle_add, Circle.coe_mul, Circle.coe_mul, hθ y h0,
      div_mul_div_comm, ← sq, ← Complex.mul_conj', hconj, div_mul_eq_mul_div,
      div_eq_one_iff_eq (mul_ne_zero h0 h0)]
    linear_combination a y * a y * hz
  have h4 : phase (θ y) * w y * (phase (θ y) * w y) = phase (H := H) (θ y + θ y + ζ) := by
    rw [mul_assoc, mul_phase_mul, ← mul_assoc, ← phase_add, hζ, ← phase_add]
  rw [h4, show θ y + θ y + ζ = 0 from AddCircle.injective_toCircle one_ne_zero
    (Subtype.ext (hc.trans (by simp))), phase_zero]

variable {D : P → P}

/-- An involution of a twisting moves the frames over a neighbourhood of each point by involutions
that depend on the frame equivariantly. -/
theorem exists_involution_near (hD : IsBundleMap τ τ id D) (hDD : ∀ p, D (D p) = p) (x₀ : X) :
    ∃ U, IsOpen U ∧ x₀ ∈ U ∧ ∃ e : P → unitary (H →L[ℂ] H), IsStrongOn e (τ.proj ⁻¹' U) ∧
      ∀ p ∈ τ.proj ⁻¹' U, τ.act p (e p) = D p ∧ e p * e p = 1 ∧
        ∀ u, e (τ.act p u) = star u * e p * u := by
  obtain ⟨V, hV, hxV, σ, hσ, hσp⟩ := τ.exists_section x₀
  obtain ⟨O, hO, hxO, hOV, w, hw, hwD⟩ := τ.exists_act_lift_near hV
    (hD.continuous_map.comp_continuousOn hσ) hσ (fun y _ => hD.proj_map (σ y)) hxV
  obtain ⟨U, hU, hxU, hUO, θ, hθ, hsq⟩ := exists_phase_mul_involution hO hw (fun y hy => by
    have h : τ.act (σ y) (w y * w y) = τ.act (σ y) 1 := by
      rw [← τ.act_mul, hwD y hy, Function.comp_apply, ← hD.map_act, hwD y hy, Function.comp_apply,
        hDD, τ.act_one]
    simpa using τ.exists_phase_of_act_eq h) hxO
  let ε : X → unitary (H →L[ℂ] H) := fun y => phase (θ y) * w y
  have hε : IsStrongOn ε U := (hw.mono hUO).phase_mul hθ
  have hεD : ∀ y ∈ U, τ.act (σ y) (ε y) = D (σ y) := fun y hy => by
    rw [τ.act_phase_mul, hwD y (hUO hy), Function.comp_apply]
  have hu : ∀ p, ∃ u, τ.proj p ∈ U → τ.act (σ (τ.proj p)) u = p := fun p => by
    by_cases hp : τ.proj p ∈ U
    · exact (τ.exists_act_eq (σ (τ.proj p)) p (hσp _ (hOV (hUO hp)))).imp fun u h _ => h
    · exact ⟨1, fun h => absurd h hp⟩
  choose u hu using hu
  let e : P → unitary (H →L[ℂ] H) := fun p => star (u p) * ε (τ.proj p) * u p
  have he : ∀ p, τ.proj p ∈ U → ∀ v, τ.act (σ (τ.proj p)) v = p →
      e p = star v * ε (τ.proj p) * v := fun p hp v hv => by
    obtain ⟨t, ht⟩ := τ.exists_phase_of_act_eq ((hu p hp).trans hv.symm)
    simp only [e, ht, star_mul_mul_phase]
  refine ⟨U, hU, hxU, e, fun v p hp => ?_, fun p hp => ⟨?_, ?_, fun v => ?_⟩⟩
  · obtain ⟨N, hN, hpN, hNU, r, hr, hrp⟩ := τ.exists_act_lift_near (f := id)
      (g := fun q => σ (τ.proj q)) (hU.preimage τ.continuous_proj) continuousOn_id
      (hσ.comp τ.continuous_proj.continuousOn fun q hq => hOV (hUO hq))
      (fun q hq => (hσp _ (hOV (hUO hq))).symm) hp
    have h : IsStrongOn e N := ((hr.star.mul (hε.comp τ.continuous_proj.continuousOn hNU)).mul
      hr).congr fun q hq => he q (hNU hq) (r q) (hrp q hq)
    exact ((h v).continuousAt (hN.mem_nhds hpN)).continuousWithinAt
  · have h := hu p hp
    calc τ.act p (e p) = τ.act (τ.act (σ (τ.proj p)) (u p)) (e p) := by rw [h]
      _ = τ.act (τ.act (σ (τ.proj p)) (ε (τ.proj p))) (u p) := by
          rw [τ.act_mul, τ.act_mul]
          simp only [e, ← mul_assoc, Unitary.mul_star_self, one_mul]
      _ = D p := by rw [hεD _ hp, ← hD.map_act, h]
  · calc e p * e p = star (u p) * (ε (τ.proj p) * (u p * star (u p)) * ε (τ.proj p)) * u p := by
          simp only [e, mul_assoc]
      _ = 1 := by
          rw [Unitary.mul_star_self, mul_one, hsq _ hp, mul_one, Unitary.star_mul_self]
  · rw [he (τ.act p v) (by rwa [τ.proj_act]) (u p * v) (by rw [τ.proj_act, ← τ.act_mul, hu p hp]),
      τ.proj_act, star_mul]
    simp only [e, mul_assoc]

/-- **An involution of a twisting of a simply connected space is inner**: it moves the frames by
involutions that depend on the frame continuously and equivariantly, and are invariant under a
connected group. -/
theorem IsBundleMap.exists_involution [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    [PreconnectedSpace G] (hD : IsBundleMap τ τ id D) (hDD : ∀ p, D (D p) = p) :
    ∃ e : P → unitary (H →L[ℂ] H), IsStrongOn e univ ∧ (∀ p, τ.act p (e p) = D p) ∧
      (∀ p, e p * e p = 1) ∧ (∀ p u, e (τ.act p u) = star u * e p * u) ∧
      ∀ (g : G) p, e (g • p) = e p := by
  choose U hU hxU e he heD using exists_involution_near hD hDD
  let T : AddSubgroup UnitAddCircle := (nsmulAddMonoidHom 2).ker
  have : Finite T := (AddCircle.finite_torsion (1 : ℝ) two_pos).to_subtype
  have hT : ∀ {p : P} {r r' : unitary (H →L[ℂ] H)}, τ.act p r = D p → r * r = 1 →
      τ.act p r' = D p → r' * r' = 1 → ∃ θ : T, r' = phase θ * r := fun {p r r'} h₁ h₂ h₃ h₄ => by
    obtain ⟨θ, rfl⟩ := τ.exists_phase_of_act_eq (h₃.trans h₁.symm)
    refine ⟨⟨θ, ?_⟩, rfl⟩
    rw [mul_assoc, mul_phase_mul, ← mul_assoc, ← phase_add, h₂, mul_one] at h₄
    refine (two_nsmul θ).trans (phase_mul_inj (u := (1 : unitary (H →L[ℂ] H))) ?_)
    rw [h₄, phase_zero]
  have hc : ∀ i j y, ∃ θ : T, y ∈ U i ∩ U j → ∀ p, τ.proj p = y → e j p = phase θ * e i p := by
    intro i j y
    by_cases hy : y ∈ U i ∩ U j
    · obtain ⟨p, rfl⟩ := τ.surjective_proj y
      obtain ⟨θ, hθ⟩ := hT (heD i p hy.1).1 (heD i p hy.1).2.1 (heD j p hy.2).1 (heD j p hy.2).2.1
      refine ⟨θ, fun _ q hq => ?_⟩
      obtain ⟨u, rfl⟩ := τ.exists_act_eq p q hq.symm
      rw [(heD i p hy.1).2.2, (heD j p hy.2).2.2, hθ, mul_phase_mul, mul_assoc]
    · exact ⟨0, fun h => absurd h hy⟩
  choose c hc using hc
  have hloc : ∀ i j, ∀ y ∈ U i ∩ U j, ∀ᶠ z in 𝓝 y, c i j z = c i j y := fun i j y hy => by
    obtain ⟨V, hV, hyV, σ, hσ, hσp⟩ := τ.exists_section y
    have hm : ∀ {k}, U i ∩ U j ⊆ U k → MapsTo σ (V ∩ (U i ∩ U j)) (τ.proj ⁻¹' U k) :=
      fun h z hz => by
        rw [mem_preimage, hσp z hz.1]
        exact h hz.2
    have hcont : ContinuousOn (fun z => (c i j z : UnitAddCircle)) (V ∩ (U i ∩ U j)) :=
      continuousOn_phase ((he j).comp (hσ.mono inter_subset_left) (hm inter_subset_right))
        ((he i).comp (hσ.mono inter_subset_left) (hm inter_subset_left)) fun z hz =>
          hc i j z hz.2 (σ z) (hσp z hz.1)
    exact ((IsInducing.subtypeVal.continuousOn_iff.2 hcont).continuousAt ((hV.inter ((hU i).inter
      (hU j))).mem_nhds ⟨hyV, hy⟩)).eventually ((isOpen_discrete {c i j y}).mem_nhds rfl)
  obtain ⟨f, hf, hfc⟩ := exists_locallyConstant_sub_eq_of_locallyConstant_cocycle U hU
    (fun y => ⟨y, hxU y⟩) c hloc fun i j k y hy => by
      obtain ⟨p, rfl⟩ := τ.surjective_proj y
      have h := hc i k (τ.proj p) ⟨hy.1.1, hy.2⟩ p rfl
      rw [hc j k _ ⟨hy.1.2, hy.2⟩ p rfl, hc i j _ hy.1 p rfl, ← mul_assoc, ← phase_add] at h
      exact Subtype.ext ((add_comm _ _).trans (phase_mul_inj h))
  have hfcont : ∀ i, ContinuousOn (fun p => (f i (τ.proj p) : UnitAddCircle)) (τ.proj ⁻¹' U i) :=
    fun i p hp => by
      have h : ∀ᶠ q in 𝓝 p, (f i (τ.proj p) : UnitAddCircle) = f i (τ.proj q) :=
        (τ.continuous_proj.continuousAt.eventually (hf i _ hp)).mono fun q hq => by rw [hq]
      exact (continuousAt_const.congr h).continuousWithinAt
  obtain ⟨ε, hε, hεe⟩ := exists_isStrongOn_univ (U := fun i => τ.proj ⁻¹' U i)
    (fun i => (hU i).preimage τ.continuous_proj) (fun p => ⟨τ.proj p, hxU _⟩) he hfcont
    fun i j p hp => by
      rw [hc i j _ hp p rfl, ← hfc i j _ hp, AddSubgroup.coe_add, add_sub_cancel_left]
  have hεp : ∀ p, ε p = phase (-(f (τ.proj p) (τ.proj p) : UnitAddCircle)) * e (τ.proj p) p :=
    fun p => hεe _ p (hxU _)
  have hεD : ∀ p, τ.act p (ε p) = D p := fun p => by
    rw [hεp, τ.act_phase_mul, (heD _ p (hxU _)).1]
  have hεε : ∀ p, ε p * ε p = 1 := fun p => by
    rw [hεp, mul_assoc, mul_phase_mul, (heD _ p (hxU _)).2.1, mul_one, ← phase_add, ← neg_add,
      ← two_nsmul, show 2 • (f (τ.proj p) (τ.proj p) : UnitAddCircle) = 0 from (f _ _).2, neg_zero,
      phase_zero]
  refine ⟨ε, hε, hεD, hεε, fun p u => ?_, fun g p => ?_⟩
  · rw [hεp, hεp, τ.proj_act, (heD _ p (hxU _)).2.2, mul_phase_mul]
    simp only [mul_assoc]
  · choose θ hθ using fun g : G => hT (p := g • p) (r := ε p) (by
      rw [← τ.smul_act, hεD, hD.map_smul]) (hεε p) (hεD (g • p)) (hεε (g • p))
    have hcont : Continuous θ := Continuous.subtype_mk (continuousOn_univ.1 (continuousOn_phase
      (hε.comp (τ.continuous_smul.comp (continuous_id.prodMk continuous_const)).continuousOn
        (mapsTo_univ _ _)) (isStrongOn_const (ε p) univ) fun g _ => hθ g)) _
    have h := hθ 1
    rw [one_smul] at h
    rw [hθ g, PreconnectedSpace.constant ‹_› hcont (y := 1), ← h]

/-- A family of unitary operators that depends on the frame continuously and equivariantly
multiplies the sections. -/
theorem exists_mul_sections {ε : P → unitary (H →L[ℂ] H)} (hε : IsStrongOn ε univ)
    (h : ∀ p u, ε (τ.act p u) = star u * ε p * u) :
    ∃ γ : τ.sectionAlgebra →ₗ[ℂ] τ.sectionAlgebra, ∀ a p, (γ a).1 p = ε p * a.1 p := by
  let γ (m : τ.sectionAlgebra) : τ.sectionAlgebra := ⟨fun p => ε p * m.1 p, by
    obtain ⟨hm, hk, ha, hv⟩ := m.2
    refine ⟨continuous_iff_continuousAt.2 fun p₀ => ?_, fun p => (hk p).clm_comp _, fun p u => ?_,
      fun δ hδ => (hv δ hδ).imp fun K hK => ⟨hK.1, fun p hp =>
        (CStarRing.norm_coe_unitary_mul _ _).trans_lt (hK.2 p hp)⟩⟩
    · have h := (tendsto_iff_norm_sub_tendsto_zero.1 (hm.tendsto p₀)).add
        (tendsto_iff_norm_sub_tendsto_zero.1 ((continuous_mul_of_isCompactOperator
          (fun p => norm_coe_unitary_le_one (ε p)) (fun v => continuousOn_univ.1 (hε v))
          (hk p₀)).tendsto p₀))
      rw [add_zero] at h
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
        (fun p => ?_) h)
      rw [← sub_add_sub_cancel _ ((ε p : H →L[ℂ] H) * m.1 p₀), ← mul_sub,
        ← CStarRing.norm_coe_unitary_mul (ε p) (m.1 p - m.1 p₀)]
      exact norm_add_le _ _
    · have h := congrArg Subtype.val (h p u)
      simp only [Submonoid.coe_mul, Unitary.coe_star] at h
      simp only [ha, h, mul_assoc]
      rw [← mul_assoc (u : H →L[ℂ] H) (star _), Unitary.mul_star_self_of_mem u.2, one_mul]⟩
  exact ⟨⟨⟨γ, fun a b => Subtype.ext (funext fun p => mul_add _ _ _)⟩, fun c a =>
    Subtype.ext (funext fun p => mul_smul_comm c (ε p : H →L[ℂ] H) (a.1 p))⟩, fun _ _ => rfl⟩

end KTheory.CompactOperatorBundle
