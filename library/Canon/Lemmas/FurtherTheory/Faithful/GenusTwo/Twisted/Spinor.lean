/-
Meromorphic spinors of rank two on a closed surface of genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Basic
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Twisted.Canonical

/-!
# Meromorphic spinors and their zeros

A meromorphic spinor of a flat unitary bundle of rank two on a closed surface is a meromorphic form
of weight one with values in the bundle.  On a surface of genus two a spinor without poles has at
most one zero.

## Main definitions

* `FurtherTheory.Faithful.IsTwistedForm`

## Main results

* `FurtherTheory.Faithful.meromorphicOrderAt_eq_top_of_norm_moebius`: the maximum principle.
* `FurtherTheory.Faithful.IsTwistedForm.eq_top_of_le`: a spinor with two zeros is zero.
-/

open Complex Set Filter Topology Module Matrix
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {a b z : ℂ}

section Order

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {f : ℂ → E} {n : ℤ}

/-- A meromorphic function of order at least `n` is a power times an analytic function. -/
theorem exists_analyticAt_of_le_order (hf : MeromorphicAt f z)
    (hn : (n : WithTop ℤ) ≤ meromorphicOrderAt f z) :
    ∃ g : ℂ → E, AnalyticAt ℂ g z ∧ ∀ᶠ w in 𝓝[≠] z, f w = (w - z) ^ n • g w := by
  cases hm : meromorphicOrderAt f z with
  | top => exact ⟨0, analyticAt_const, (meromorphicOrderAt_eq_top_iff.1 hm).mono fun w hw => by
      rw [hw, Pi.zero_apply, smul_zero]⟩
  | coe m =>
    rw [hm, WithTop.coe_le_coe] at hn
    obtain ⟨g, hg, -, hfg⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hm
    refine ⟨fun w => (w - z) ^ (m - n).toNat • g w, by fun_prop, ?_⟩
    filter_upwards [hfg, self_mem_nhdsWithin] with w hw hne
    rw [hw, smul_smul, ← zpow_natCast, ← zpow_add₀ (sub_ne_zero.2 hne),
      Int.toNat_of_nonneg (by omega), add_sub_cancel]

/-- A power times an analytic function is meromorphic of at least that order. -/
theorem le_order_of_analyticAt {g : ℂ → E} (hg : AnalyticAt ℂ g z)
    (hfg : ∀ᶠ w in 𝓝[≠] z, f w = (w - z) ^ n • g w) :
    MeromorphicAt f z ∧ (n : WithTop ℤ) ≤ meromorphicOrderAt f z := by
  have h1 : f =ᶠ[𝓝[≠] z] (fun w => (w - z) ^ n) • g := hfg
  have h2 : MeromorphicAt (fun w => (w - z) ^ n) z := by fun_prop
  refine ⟨(h2.smul hg.meromorphicAt).congr h1.symm, ?_⟩
  rw [meromorphicOrderAt_congr h1, meromorphicOrderAt_smul h2 hg.meromorphicAt,
    show meromorphicOrderAt (fun w => (w - z) ^ n) z = n from meromorphicOrderAt_zpow_id_sub_const]
  exact le_add_of_nonneg_right hg.meromorphicOrderAt_nonneg

/-- An analytic function that vanishes at a point has a positive order there. -/
theorem one_le_meromorphicOrderAt (hf : AnalyticAt ℂ f z) (h0 : f z = 0) :
    1 ≤ meromorphicOrderAt f z := by
  have h1 := (tendsto_zero_iff_meromorphicOrderAt_pos hf.meromorphicAt).1
    ((hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by rw [h0]))
  cases hm : meromorphicOrderAt f z with
  | top => exact le_top
  | coe m =>
    rw [hm] at h1
    exact_mod_cast h1

/-- A continuous linear map does not lower the order. -/
theorem meromorphicOrderAt_le_clm (L : E →L[ℂ] F) (hf : MeromorphicAt f z) :
    MeromorphicAt (fun w => L (f w)) z ∧
      meromorphicOrderAt f z ≤ meromorphicOrderAt (fun w => L (f w)) z := by
  cases hm : meromorphicOrderAt f z with
  | top =>
    have h1 : (fun w => L (f w)) =ᶠ[𝓝[≠] z] 0 := (meromorphicOrderAt_eq_top_iff.1 hm).mono
      fun w hw => (congrArg L hw).trans (map_zero L)
    exact ⟨(MeromorphicAt.const 0 z).congr h1.symm, (meromorphicOrderAt_eq_top_iff.2 h1).ge⟩
  | coe m =>
    obtain ⟨g, hg, hfg⟩ := exists_analyticAt_of_le_order hf hm.ge
    exact le_order_of_analyticAt ((L.analyticAt _).comp hg) (hfg.mono fun w hw => by
      rw [hw, map_smul, Function.comp_apply])

end Order

/-- **The maximum principle.**  A function without poles whose norm is invariant and that has a zero
is zero. -/
theorem meromorphicOrderAt_eq_top_of_norm_moebius (h : IsProperCocompact ι) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {G : ℂ → E}
    (hG : MeromorphicOn G upperHalfPlaneSet)
    (hinv : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, ‖G (moebius (ι γ) w)‖ = ‖G w‖)
    (h0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ meromorphicOrderAt G z) (ha : a ∈ upperHalfPlaneSet)
    (hpos : 0 < meromorphicOrderAt G a) (hz : z ∈ upperHalfPlaneSet) :
    meromorphicOrderAt G z = ⊤ := by
  set p := toMeromorphicNFOn G upperHalfPlaneSet with hp
  have hpG : ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, p w = G w := fun z hz =>
    hG.toMeromorphicNFOn_eq_self_on_nhdsNE hz
  have hpo : ∀ z ∈ upperHalfPlaneSet, meromorphicOrderAt p z = meromorphicOrderAt G z :=
    fun z hz => meromorphicOrderAt_toMeromorphicNFOn hG hz
  have hpa : ∀ z ∈ upperHalfPlaneSet, AnalyticAt ℂ p z := fun z hz =>
    ((meromorphicNFOn_toMeromorphicNFOn G upperHalfPlaneSet
      hz).meromorphicOrderAt_nonneg_iff_analyticAt).1 (by rw [hpo z hz]; exact h0 z hz)
  have hpinv : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ‖p (moebius (ι γ) z)‖ = ‖p z‖ := fun γ z hz => by
    have h1 : ContinuousAt (fun w => ‖p (moebius (ι γ) w)‖ - ‖p w‖) z :=
      (((hpa _ (moebius_mem _ hz)).continuousAt.comp
        (analyticAt_moebius (ι γ) hz).1.continuousAt).norm).sub (hpa z hz).continuousAt.norm
    have h2 : ∀ᶠ w in 𝓝[≠] z, ‖p (moebius (ι γ) w)‖ - ‖p w‖ = 0 := by
      filter_upwards [(tendsto_moebius_nhdsNE (ι γ) hz).eventually (hpG _ (moebius_mem _ hz)),
        hpG z hz, hinv γ z hz] with w h1 h2 h3
      rw [h1, h2, h3, sub_self]
    exact sub_eq_zero.1 (tendsto_nhds_unique (h1.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (h2.mono fun w hw => hw.symm)))
  obtain ⟨K, hK, hKU, hcov⟩ := h.2
  obtain ⟨γ₀, hγ₀⟩ := hcov a ha
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn ⟨_, hγ₀⟩
    (fun z hz => (hpa z (hKU hz)).continuousAt.norm.continuousWithinAt)
  have hconst := norm_eqOn_of_isPreconnected_of_isMaxOn
    (convex_halfSpace_im_gt 0).isPreconnected isOpen_upperHalfPlaneSet
    (fun z hz => (hpa z hz).differentiableAt.differentiableWithinAt) (hKU hz₀) (fun z hz => by
      obtain ⟨γ, hγ⟩ := hcov z hz
      exact (hpinv γ z hz).symm.le.trans (hmax hγ))
  have hpa0 : p a = 0 := tendsto_nhds_unique
    ((hpa a ha).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_zero_of_meromorphicOrderAt_pos (by rwa [hpo a ha]))
  have h1 : ∀ z ∈ upperHalfPlaneSet, p z = 0 := fun z hz => norm_eq_zero.1 <|
    ((hconst hz).trans (hconst ha).symm).trans (by simp [hpa0])
  rw [← hpo z hz, meromorphicOrderAt_eq_top_iff]
  filter_upwards [nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with w hw
  exact h1 w hw

/-- A meromorphic form of weight one with values in the flat bundle of `ρ`. -/
structure IsTwistedForm (ι : Γ →* SL(2, ℝ)) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (s : ℂ → Fin 2 → ℂ) : Prop where
  meromorphicOn : MeromorphicOn s upperHalfPlaneSet
  equivariant : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z,
    s (moebius (ι γ) w) = automorphyFactor (ι γ) w • (ρ γ).1.mulVec (s w)

/-! ### The square of a vector -/

/-- The sum of the squares of the absolute values is invariant under unitary matrices. -/
theorem sum_norm_sq_mulVec (U : specialUnitaryGroup (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    ∑ i, ‖U.1.mulVec v i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  have key : ∀ u : Fin 2 → ℂ, ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) = star u ⬝ᵥ u := fun u => by
    simp [dotProduct, Complex.conj_mul']
  refine ofReal_injective ?_
  rw [key, key, star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← star_eq_conjTranspose,
    mem_unitaryGroup_iff'.1 U.2.1, vecMul_one]

/-- The tensor square of a vector. -/
def tensorSquare (v : Fin 2 → ℂ) : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 fun i => v i.1 * v i.2

/-- Its norm. -/
theorem norm_tensorSquare (v : Fin 2 → ℂ) : ‖tensorSquare v‖ = ∑ i, ‖v i‖ ^ 2 := by
  refine (pow_left_inj₀ (norm_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    two_ne_zero).1 ?_
  rw [EuclideanSpace.norm_sq_eq, sq (∑ i, _), Finset.sum_mul_sum, Fintype.sum_prod_type]
  simp [tensorSquare, mul_pow]

/-- The square of a multiple. -/
theorem tensorSquare_smul (c : ℂ) (v : Fin 2 → ℂ) :
    tensorSquare (c • v) = c ^ 2 • tensorSquare v := by
  ext i
  simp only [tensorSquare, Pi.smul_apply, smul_eq_mul, PiLp.smul_apply]
  ring

/-- The order of the square of a function. -/
theorem two_mul_le_meromorphicOrderAt_tensorSquare {s : ℂ → Fin 2 → ℂ} (hs : MeromorphicAt s z)
    {n : ℤ} (hn : (n : WithTop ℤ) ≤ meromorphicOrderAt s z) :
    MeromorphicAt (fun w => tensorSquare (s w)) z ∧
      ((2 * n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun w => tensorSquare (s w)) z := by
  obtain ⟨g, hg, hsg⟩ := exists_analyticAt_of_le_order hs hn
  have h2 := analyticAt_pi_iff.1 hg
  refine le_order_of_analyticAt (g := fun w => tensorSquare (g w))
    ((ContinuousLinearMap.analyticAt (PiLp.continuousLinearEquiv 2 ℂ
      fun _ : Fin 2 × Fin 2 => ℂ).symm.toContinuousLinearMap _).comp
        (analyticAt_pi_iff.2 fun i => (h2 i.1).mul (h2 i.2))) ?_
  filter_upwards [hsg] with w hw
  rw [hw, tensorSquare_smul, ← zpow_natCast, ← _root_.zpow_mul, mul_comm n]
  rfl

namespace IsTwistedForm

variable {s t : ℂ → Fin 2 → ℂ}

/-- Sums of multiples of meromorphic spinors. -/
theorem smul_add_smul (hs : IsTwistedForm ι ρ s) (ht : IsTwistedForm ι ρ t) (a b : ℂ) :
    IsTwistedForm ι ρ (a • s + b • t) where
  meromorphicOn := (hs.meromorphicOn.const_smul a).add (ht.meromorphicOn.const_smul b)
  equivariant γ z hz := by
    filter_upwards [hs.equivariant γ z hz, ht.equivariant γ z hz] with w h1 h2
    simp only [Pi.add_apply, Pi.smul_apply, h1, h2, mulVec_add, mulVec_smul, smul_add,
      smul_comm a, smul_comm b]

/-- A meromorphic spinor has one order along an orbit. -/
theorem order_moebius (hs : IsTwistedForm ι ρ s) (γ : Γ) (hz : z ∈ upperHalfPlaneSet) :
    meromorphicOrderAt s (moebius (ι γ) z) = meromorphicOrderAt s z := by
  have key : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      meromorphicOrderAt s z ≤ meromorphicOrderAt s (moebius (ι γ) z) := fun γ z hz => by
    let L : (Fin 2 → ℂ) →L[ℂ] Fin 2 → ℂ := LinearMap.toContinuousLinearMap (mulVecLin (ρ γ).1)
    have h1 : AnalyticAt ℂ (automorphyFactor (ι γ)) z := by
      unfold automorphyFactor
      fun_prop
    rw [← meromorphicOrderAt_comp_of_deriv_ne_zero (analyticAt_moebius (ι γ) hz).1
      (analyticAt_moebius (ι γ) hz).2, meromorphicOrderAt_congr (f₁ := s ∘ moebius (ι γ))
        (f₂ := automorphyFactor (ι γ) • fun w => L (s w)) (hs.equivariant γ z hz),
      meromorphicOrderAt_smul_of_ne_zero h1 (automorphyFactor_ne_zero _ hz)]
    exact (meromorphicOrderAt_le_clm L (hs.meromorphicOn z hz)).2
  refine le_antisymm ?_ (key γ z hz)
  have h1 := key γ⁻¹ _ (moebius_mem (ι γ) hz)
  rwa [map_inv, moebius_inv_moebius _ hz] at h1

/-- **A spinor without poles and with two zeros is zero** on a surface of genus two. -/
theorem eq_top_of_le (hs : IsTwistedForm ι ρ s) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (h2 : finrank ℂ (differentials ι) = 2) (ha : a ∈ upperHalfPlaneSet) (hb : b ∈ upperHalfPlaneSet)
    (hab : ∀ z ∈ upperHalfPlaneSet,
      ((orbitDivisor ι a z + orbitDivisor ι b z : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt s z)
    (hz : z ∈ upperHalfPlaneSet) : meromorphicOrderAt s z = ⊤ := by
  obtain ⟨ω, x, hx, y, hy, hω⟩ := exists_differentials_order_le h hfree h2
  obtain ⟨F₁, f₁, h₁⟩ := exists_hasMultiplier_sub hfree h hx ha
  obtain ⟨F₂, f₂, h₂⟩ := exists_hasMultiplier_sub hfree h hy hb
  have hf := h₁.mul h₂
  set D := orbitDivisor ι x - orbitDivisor ι a + (orbitDivisor ι y - orbitDivisor ι b) with hD
  set f := f₁ * f₂
  set F := F₁ * F₂
  have hωm : ∀ z ∈ upperHalfPlaneSet, MeromorphicAt ω.1 z := fun z hz =>
    (analyticAt_differentials ω hz).meromorphicAt
  set G : ℂ → EuclideanSpace ℂ (Fin 2 × Fin 2) := (f / ω.1) • fun w => tensorSquare (s w) with hG
  have hT := fun z (hz : z ∈ upperHalfPlaneSet) =>
    two_mul_le_meromorphicOrderAt_tensorSquare (hs.meromorphicOn z hz) (hab z hz)
  have hfω : ∀ z ∈ upperHalfPlaneSet, MeromorphicAt (f / ω.1) z := fun z hz =>
    (hf.meromorphicOn z hz).div (hωm z hz)
  have hGm : MeromorphicOn G upperHalfPlaneSet := fun z hz => (hfω z hz).smul (hT z hz).1
  have hωtop : ∀ z ∈ upperHalfPlaneSet, meromorphicOrderAt ω.1 z ≠ ⊤ := fun z hz h0 => by
    have := hω z hz
    rw [h0, top_le_iff] at this
    exact WithTop.coe_ne_top this
  have hGo : ∀ z ∈ upperHalfPlaneSet,
      ((orbitDivisor ι a z + orbitDivisor ι b z : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt G z := by
    intro z hz
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (hωtop z hz)
    have h3 := hω z hz
    rw [← hm, WithTop.coe_le_coe] at h3
    rw [hG, meromorphicOrderAt_smul (hfω z hz) (hT z hz).1,
      meromorphicOrderAt_div (hf.meromorphicOn z hz) (hωm z hz), hf.order_eq z hz, ← hm]
    refine le_trans ?_ (add_le_add le_rfl (hT z hz).2)
    rw [← WithTop.LinearOrderedAddCommGroup.coe_sub, ← WithTop.coe_add, WithTop.coe_le_coe]
    simp only [hD, Pi.add_apply, Pi.sub_apply]
    omega
  have hGi : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, ‖G (moebius (ι γ) w)‖ = ‖G w‖ := by
    intro γ z hz
    filter_upwards [hf.apply_moebius γ z hz, hs.equivariant γ z hz,
      nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with w h3 h4 hw
    have h5 := norm_ne_zero_iff.2 (automorphyFactor_ne_zero (ι γ) hw)
    simp only [hG, Pi.smul_apply', Pi.div_apply, norm_smul, norm_div, h3, h4, ω.2.2.1 γ w hw,
      tensorSquare_smul, norm_mul, norm_pow, Circle.norm_coe, one_mul, norm_tensorSquare,
      sum_norm_sq_mulVec]
    field_simp
  have key := meromorphicOrderAt_eq_top_of_norm_moebius h hGm hGi (fun z hz =>
    le_trans (by exact_mod_cast add_nonneg (orbitDivisor_nonneg a z) (orbitDivisor_nonneg b z))
      (hGo z hz)) ha (lt_of_lt_of_le (by
        rw [orbitDivisor_self ha]
        exact_mod_cast (by have := orbitDivisor_nonneg (ι := ι) b a; omega)) (hGo a ha)) hz
  rw [meromorphicOrderAt_eq_top_iff] at key ⊢
  have h3 : ∀ᶠ w in 𝓝[≠] z, f w ≠ 0 := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
    (hf.meromorphicOn z hz)).1 (by rw [hf.order_eq z hz]; exact WithTop.coe_ne_top)
  have h4 : ∀ᶠ w in 𝓝[≠] z, ω.1 w ≠ 0 := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
    (hωm z hz)).1 (hωtop z hz)
  filter_upwards [key, h3, h4] with w h5 h6 h7
  rw [hG, Pi.smul_apply', Pi.div_apply, smul_eq_zero, or_iff_right (div_ne_zero h6 h7),
    ← norm_eq_zero, norm_tensorSquare,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _] at h5
  ext i
  simpa using h5 i (Finset.mem_univ i)

end IsTwistedForm

end FurtherTheory.Faithful
