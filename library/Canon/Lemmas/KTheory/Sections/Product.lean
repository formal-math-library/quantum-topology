/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.SpaceAction
import Canon.Lemmas.KTheory.Sections.Maps

/-!
# Sections over a product

For a twisting on `X` and a space `Z` with an action, the frames times `Z` are a twisting on
`X × Z`.  Its sections are the functions on `Z` vanishing at infinity with values in the sections
on `X`, compatibly with the actions and with the maps of sections, so that the suspensions of the
algebra of sections are algebras of sections.

## Main results

* `KTheory.CompactOperatorBundle.prodSpace`: the twisting on a product.
* `KTheory.CompactOperatorBundle.IsBundleMap.prodMap`: the functoriality.
* `KTheory.CompactOperatorBundle.curry`, `KTheory.CompactOperatorBundle.uncurry`: the two maps.
* `KTheory.CompactOperatorBundle.k0EquivProd`: the isomorphism of equivariant `K_0`.
-/

open scoped Topology ZeroAtInfty

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
  (Z : Type*) [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]

/-- **The twisting on a product with a space**, with the diagonal action. -/
def prodSpace : CompactOperatorBundle G (X × Z) H (P × Z) where
  proj q := (τ.proj q.1, q.2)
  continuous_proj := (τ.continuous_proj.comp continuous_fst).prodMk continuous_snd
  act q u := (τ.act q.1 u, q.2)
  act_one q := by simp [τ.act_one]
  act_mul q u v := by simp [τ.act_mul]
  proj_act q u := by simp [τ.proj_act]
  exists_trivialization x := by
    obtain ⟨U, hU, hx, φ, hφ₁, hφ₂⟩ := τ.exists_trivialization x.1
    let W : Set (X × Z) := Prod.fst ⁻¹' U
    let pr : P × Z → X × Z := fun q => (τ.proj q.1, q.2)
    have hinv : ∀ w : W × Frame H,
        ((φ.symm (⟨w.1.1.1, w.1.2⟩, w.2)).1, w.1.1.2) ∈ pr ⁻¹' W := fun w =>
      (φ.symm (⟨w.1.1.1, w.1.2⟩, w.2)).2
    let e : pr ⁻¹' W ≃ₜ W × Frame H :=
      { toFun := fun q => (⟨pr q.1, q.2⟩, (φ ⟨q.1.1, q.2⟩).2)
        invFun := fun w => ⟨_, hinv w⟩
        left_inv := fun q => by
          have h : ((⟨τ.proj q.1.1, q.2⟩ : U), (φ ⟨q.1.1, q.2⟩).2) = φ ⟨q.1.1, q.2⟩ :=
            Prod.ext (Subtype.ext (hφ₁ ⟨q.1.1, q.2⟩).symm) rfl
          exact Subtype.ext (Prod.ext (by simp only [pr, h, φ.symm_apply_apply]) rfl)
        right_inv := fun w => by
          refine Prod.ext (Subtype.ext (Prod.ext ?_ rfl)) ?_
          · simp [pr, ← hφ₁]
          · simp
        continuous_toFun := (((τ.continuous_proj.comp continuous_fst).prodMk
          continuous_snd |>.comp continuous_subtype_val).subtype_mk _).prodMk
            (continuous_snd.comp (φ.continuous.comp
              ((continuous_fst.comp continuous_subtype_val).subtype_mk _)))
        continuous_invFun := ((continuous_subtype_val.comp (φ.symm.continuous.comp
          (((continuous_fst.comp (continuous_subtype_val.comp
            continuous_fst)).subtype_mk fun w => w.1.2).prodMk continuous_snd))).prodMk
              (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).subtype_mk
                hinv }
    exact ⟨W, hU.preimage continuous_fst, hx, e, fun q => rfl,
      fun q u h => hφ₂ ⟨q.1.1, q.2⟩ u h⟩
  proj_smul g q := by simp [τ.proj_smul]
  smul_act g q u := by simp [τ.smul_act]
  continuous_smul := (τ.continuous_smul.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_fst.smul (continuous_snd.comp continuous_snd))

variable {τ Z} {X' P' Z' : Type*} [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [TopologicalSpace P'] [MulAction G P'] [TopologicalSpace Z'] [MulAction G Z']
  [ContinuousSMul G Z'] {τ' : CompactOperatorBundle G X' H P'} {f : X' → X} {F : P' → P}

/-- A map of twistings and an equivariant map of spaces give a map of the twistings on the
products. -/
theorem IsBundleMap.prodMap (hb : IsBundleMap τ' τ f F) {φ : Z' → Z} (hφ : Continuous φ)
    (he : ∀ (g : G) z, φ (g • z) = g • φ z) :
    IsBundleMap (τ'.prodSpace Z') (τ.prodSpace Z) (Prod.map f φ) (Prod.map F φ) where
  continuous_map := hb.continuous_map.prodMap hφ
  proj_map q := Prod.ext (hb.proj_map q.1) rfl
  map_act q u := Prod.ext (hb.map_act q.1 u) rfl
  map_smul g q := Prod.ext (hb.map_smul g q.1) (he g q.2)

/-- The restriction of a section on the product to a copy of the base is a section. -/
theorem isSection_fibre (s : (τ.prodSpace Z).Sections) (z : Z) :
    τ.IsSection fun p => s (p, z) := by
  refine ⟨s.isSection.1.comp (Continuous.prodMk_left z), fun p => s.isSection.2.1 _,
    fun p u => s.isSection.2.2.1 (p, z) u, fun ε hε => ?_⟩
  obtain ⟨K, hK, hout⟩ := s.isSection.2.2.2 ε hε
  exact ⟨Prod.fst '' K, hK.image continuous_fst,
    fun p hp => hout (p, z) fun h => hp ⟨_, h, rfl⟩⟩

/-- The section on a copy of the base of a section on the product. -/
def fibreSection (s : (τ.prodSpace Z).Sections) (z : Z) : τ.Sections :=
  Sections.mk _ (isSection_fibre s z)

/-- The values on a copy of the base. -/
@[simp]
theorem fibreSection_apply (s : (τ.prodSpace Z).Sections) (z : Z) (p : P) :
    fibreSection s z p = s (p, z) := rfl

/-- The section on a copy of the base depends continuously on the copy. -/
theorem continuous_fibreSection (s : (τ.prodSpace Z).Sections) :
    Continuous (fibreSection s) := by
  refine continuous_iff_continuousAt.2 fun z₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  let D : P × Z → H →L[ℂ] H := fun q => s q - s (q.1, z₀)
  have hD : Continuous D :=
    s.isSection.1.sub (s.isSection.1.comp (continuous_fst.prodMk continuous_const))
  have he : ∀ (q : P × Z) (u : unitary (H →L[ℂ] H)),
      D ((τ.prodSpace Z).act q u) = star (u : H →L[ℂ] H) * D q * u := fun q u => by
    show s ((τ.prodSpace Z).act q u) - s ((τ.prodSpace Z).act (q.1, z₀) u) = _
    simp only [s.isSection.2.2.1, D, mul_sub, sub_mul]
  obtain ⟨N, hN, hNq⟩ := exists_continuous_norm_eq hD he
  obtain ⟨K, hK, hout⟩ := s.isSection.2.2.2 (ε / 4) (by positivity)
  have hev : ∀ x ∈ Prod.fst '' K, ∀ᶠ w : Z × X in 𝓝 (z₀, x), N (w.2, w.1) < ε / 2 := by
    intro x _
    obtain ⟨p, rfl⟩ := τ.surjective_proj x
    have h0 : N (τ.proj p, z₀) = 0 := by
      refine (hNq (p, z₀)).trans ?_
      simp [D]
    exact ((hN.comp continuous_swap).tendsto' (z₀, τ.proj p) 0 h0).eventually
      (gt_mem_nhds (half_pos hε))
  filter_upwards [(hK.image continuous_fst).eventually_forall_of_forall_eventually
    (P := fun z x => N (x, z) < ε / 2) hev] with z hz
  rw [dist_eq_norm]
  refine ((Sections.norm_le (half_pos hε).le).2 fun p => ?_).trans_lt (half_lt_self hε)
  rw [Sections.sub_apply, fibreSection_apply, fibreSection_apply]
  by_cases hp : τ.proj p ∈ Prod.fst '' K
  · exact (hNq (p, z)).symm.trans_le (hz _ hp).le
  · have h₁ := hout (p, z) fun h => hp ⟨_, h, rfl⟩
    have h₂ := hout (p, z₀) fun h => hp ⟨_, h, rfl⟩
    exact (norm_sub_le _ _).trans (by linarith)

/-- The sections on the copies of the base vanish at infinity. -/
theorem tendsto_fibreSection (s : (τ.prodSpace Z).Sections) :
    Filter.Tendsto (fibreSection s) (Filter.cocompact Z) (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.2 (Metric.tendsto_nhds.2 fun ε hε => ?_)
  obtain ⟨K, hK, hout⟩ := s.isSection.2.2.2 (ε / 2) (half_pos hε)
  refine Filter.mem_cocompact.2 ⟨Prod.snd '' K, hK.image continuous_snd, fun z hz => ?_⟩
  rw [Set.mem_ofPred_eq, dist_zero_right, norm_norm]
  exact ((Sections.norm_le (half_pos hε).le).2 fun p => by
    rw [fibreSection_apply]
    exact (hout (p, z) fun h => hz ⟨_, h, rfl⟩).le).trans_lt (half_lt_self hε)

/-- The function with values in the sections on the base of a section on the product. -/
def curryFun (s : (τ.prodSpace Z).Sections) : C₀(Z, τ.Sections) where
  toFun := fibreSection s
  continuous_toFun := continuous_fibreSection s
  zero_at_infty' := tendsto_fibreSection s

/-- A function with values in the sections on the base is a section on the product. -/
theorem isSection_uncurry (s : C₀(Z, τ.Sections)) :
    (τ.prodSpace Z).IsSection fun q : P × Z => s q.2 q.1 := by
  refine ⟨continuous_iff_continuousAt.2 fun ⟨p₀, z₀⟩ => Metric.tendsto_nhds.2 fun ε hε => ?_,
    fun q => (s q.2).isSection.2.1 q.1, fun q u => (s q.2).isSection.2.2.1 q.1 u,
    fun ε hε => ?_⟩
  · have h₁ : ∀ᶠ z in 𝓝 z₀, ‖s z - s z₀‖ < ε / 2 :=
      (((map_continuous s).sub continuous_const).norm.tendsto' _ 0 (by simp)).eventually
        (gt_mem_nhds (half_pos hε))
    have h₂ : ∀ᶠ p in 𝓝 p₀, ‖s z₀ p - s z₀ p₀‖ < ε / 2 :=
      (((s z₀).isSection.1.sub continuous_const).norm.tendsto' _ 0 (by simp)).eventually
        (gt_mem_nhds (half_pos hε))
    filter_upwards [prod_mem_nhds h₂ h₁] with q hq
    rw [dist_eq_norm, ← sub_add_sub_cancel (s q.2 q.1) (s z₀ q.1) (s z₀ p₀)]
    refine (norm_add_le _ _).trans_lt ?_
    have := ((s q.2 - s z₀).norm_apply_le q.1).trans_lt hq.2
    rw [Sections.sub_apply] at this
    have : ‖s z₀ q.1 - s z₀ p₀‖ < ε / 2 := hq.1
    linarith
  · obtain ⟨L, hL, hsL⟩ := AlgAction.exists_isCompact_norm_lt s hε
    have hloc : ∀ z ∈ L, ∃ V ∈ 𝓝 z, ∃ K : Set X, IsCompact K ∧
        ∀ z' ∈ V, ∀ p, τ.proj p ∉ K → ‖s z' p‖ < ε := fun z _ => by
      obtain ⟨K, hK, hout⟩ := (s z).isSection.2.2.2 (ε / 2) (half_pos hε)
      have hnear : ∀ᶠ z' in 𝓝 z, ‖s z' - s z‖ < ε / 2 :=
        (((map_continuous s).sub continuous_const).norm.tendsto' _ 0 (by simp)).eventually
          (gt_mem_nhds (half_pos hε))
      refine ⟨_, hnear, K, hK, fun z' hz' p hp => ?_⟩
      have := ((s z' - s z).norm_apply_le p).trans_lt hz'
      rw [Sections.sub_apply] at this
      linarith [norm_le_norm_sub_add (s z' p) (s z p), hout p hp]
    choose! V hV K hK hVK using hloc
    obtain ⟨t, htL, ht⟩ := hL.elim_nhds_subcover V hV
    refine ⟨(⋃ z ∈ t, K z) ×ˢ L,
      (t.isCompact_biUnion fun z hz => hK z (htL z hz)).prod hL, fun q hq => ?_⟩
    by_cases hqL : q.2 ∈ L
    · obtain ⟨z, hz, hzV⟩ := Set.mem_iUnion₂.1 (ht hqL)
      exact hVK z (htL z hz) _ hzV _ fun h => hq ⟨Set.mem_iUnion₂.2 ⟨z, hz, h⟩, hqL⟩
    · exact ((s q.2).norm_apply_le q.1).trans_lt (hsL _ hqL)

variable (τ Z)

/-- Sections on the product as functions with values in the sections on the base. -/
def curry : (τ.prodSpace Z).Sections →ₙₐ[ℂ] C₀(Z, τ.Sections) where
  toFun := curryFun
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Functions with values in the sections on the base as sections on the product. -/
def uncurry : C₀(Z, τ.Sections) →ₙₐ[ℂ] (τ.prodSpace Z).Sections where
  toFun s := Sections.mk _ (isSection_uncurry s)
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

variable {τ Z}

/-- The values of the function of a section on the product. -/
@[simp]
theorem curry_apply (s : (τ.prodSpace Z).Sections) (z : Z) (p : P) :
    τ.curry Z s z p = s (p, z) := rfl

/-- The values of the section of a function with values in sections. -/
@[simp]
theorem uncurry_apply (s : C₀(Z, τ.Sections)) (q : P × Z) : τ.uncurry Z s q = s q.2 q.1 := rfl

/-- Uncurrying undoes currying. -/
@[simp]
theorem uncurry_curry (s : (τ.prodSpace Z).Sections) : τ.uncurry Z (τ.curry Z s) = s :=
  Sections.ext fun _ => rfl

/-- Currying undoes uncurrying. -/
@[simp]
theorem curry_uncurry (s : C₀(Z, τ.Sections)) : τ.curry Z (τ.uncurry Z s) = s :=
  ZeroAtInftyContinuousMap.ext fun _ => Sections.ext fun _ => rfl

/-- Currying commutes with the maps of sections. -/
theorem curry_pullback (hb : IsBundleMap τ' τ f F) (hf : IsProperMap f) {φ : Z' → Z}
    (hφ : IsProperMap φ) (he : ∀ (g : G) z, φ (g • z) = g • φ z)
    (s : (τ.prodSpace Z).Sections) (z : Z') :
    τ'.curry Z' ((hb.prodMap hφ.continuous he).pullback (hf.prodMap hφ) s) z =
      hb.pullback hf (τ.curry Z s (φ z)) :=
  Sections.ext fun _ => rfl

variable [IsTopologicalGroup G] [CompactSpace G] [LocallyCompactSpace Z]

/-- Currying commutes with the actions. -/
theorem isEquivariant_curry : (τ.prodSpace Z).sectionsAction.IsEquivariant
    (τ.sectionsAction.zeroAtInftySpace Z) (τ.curry Z) := fun g s => by
  refine ZeroAtInftyContinuousMap.ext fun z => Sections.ext fun p => ?_
  simp [sectionsAction, AlgAction.zeroAtInftySpace]

/-- Uncurrying commutes with the actions. -/
theorem isEquivariant_uncurry : (τ.sectionsAction.zeroAtInftySpace Z).IsEquivariant
    (τ.prodSpace Z).sectionsAction (τ.uncurry Z) := fun g s => by
  refine Sections.ext fun q => ?_
  simp [sectionsAction, AlgAction.zeroAtInftySpace]

variable (τ Z)

/-- **`K_0` of the sections on a product is `K_0` of the functions vanishing at infinity with
values in the sections on the base.** -/
def k0EquivProd :
    (τ.prodSpace Z).sectionsAction.k0 ≃+ (τ.sectionsAction.zeroAtInftySpace Z).k0 :=
  AlgAction.k0Equiv (τ.curry Z) (τ.uncurry Z) isEquivariant_curry isEquivariant_uncurry
    uncurry_curry curry_uncurry

end KTheory.CompactOperatorBundle
