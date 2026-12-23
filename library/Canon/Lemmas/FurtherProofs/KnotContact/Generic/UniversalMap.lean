/-
The universal equation is a smooth map between Banach spaces.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.EquationDerivative
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Superposition
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.UniversalTerm

/-!
# The universal equation

The maps near a given one that are holomorphic for one of the structures of a varied family are the
zeros of a smooth map between Banach spaces: the given map has to be holomorphic for one of the
structures, and the variations have to be small along it near its ends.

## Main result

* `KnotContact.IsVariedFamily.exists_isUniversalMap`: the smooth map.
-/

open MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

namespace KnotContact

open Compactness (Target IsFamily)
open Gluing (Motion slopeOf)
open ScaledHalfPlane (IsMarking IsWeight area scale)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {J' J W : Phase → Phase →L[ℝ] Phase}
  {μ : ℕ → Phase → Phase →L[ℝ] Phase} {T : Target} {X : Finset ℂ} {w : ℂ → ℝ} {C κ : ℝ}
  {u : ℂ → Phase} {U : Type} [Fintype U] {m : Motion U} {Z : Finset ℝ} {t₀ : Parameters}

/-- The slopes depend smoothly on the parts of the motions. -/
theorem hasUniformDerivBounds_slopeOf (ι : Type*) {r : ℝ} (hr : r ≤ 1 / 2) :
    FloerAnalysis.HasUniformDerivBounds ⊤ (fun (_ : ι) (p : Vec × ℂ × ℂ) => (slopeOf p.2, p.1))
        (ball 0 r) ∧ ∀ p ∈ ball (0 : Vec × ℂ × ℂ) r, ‖slopeOf p.2‖ ≤ 3 := by
  have h0 {p : Vec × ℂ × ℂ} (hp : ‖p‖ ≤ r) : ‖1 + p.2.1‖ ≤ 3 / 2 ∧ 1 / 2 ≤ ‖Complex.I + p.2.2‖ := by
    have h1 := (norm_snd_le p).trans (hp.trans hr)
    have h2 := norm_add_le 1 p.2.1
    have h3 := norm_le_norm_add_norm_sub (Complex.I + p.2.2) Complex.I
    rw [add_sub_cancel_left, Complex.norm_I] at h3
    rw [norm_one] at h2
    exact ⟨by linarith [norm_fst_le p.2], by linarith [norm_snd_le p.2]⟩
  constructor
  · have ho : IsOpen {p : Vec × ℂ × ℂ | Complex.I + p.2.2 ≠ 0} := isOpen_ne.preimage (by fun_prop)
    refine .of_contDiffOn_isCompact (t := {p | Complex.I + p.2.2 ≠ 0}) (fun p hp => ?_)
      ho.uniqueDiffOn (isCompact_closedBall 0 r) (fun p hp => ?_) ball_subset_closedBall
        isOpen_ball.uniqueDiffOn
    · have h1 : ContDiffAt ℝ ∞ (fun p : Vec × ℂ × ℂ => 1 + p.2.1) p := by fun_prop
      have h2 : ContDiffAt ℝ ∞ (fun p : Vec × ℂ × ℂ => Complex.I + p.2.2) p := by fun_prop
      have h3 := (h1.mul (h2.inv hp)).neg
      exact (h3.prodMk contDiffAt_fst).contDiffWithinAt
    · exact norm_pos_iff.1 (one_half_pos.trans_le (h0 (mem_closedBall_zero_iff.1 hp)).2)
  · intro p hp
    obtain ⟨h1, h2⟩ := h0 (mem_ball_zero_iff.1 hp).le
    rw [slopeOf, norm_neg, norm_div, div_le_iff₀ (one_half_pos.trans_le h2)]
    linarith

/-- Along a map that is holomorphic for one of the structures the equation is bounded by the
variations. -/
theorem IsVariedFamily.norm_universalTerm_le (h : IsVariedFamily J W μ)
    (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0}) {x X Y : Phase} (hx : x.2 ≠ 0) (ht₀ : ‖t₀‖ < 1)
    (hol : X + vary J (W + combine μ t₀) x Y = 0) {s g : ℝ}
    (hg : ∀ i, s * ‖(complexFrame J' x).inverse (μ i x (X - J x Y))‖ ≤ g) (hs : 0 ≤ s) :
    ‖universalTerm N J' J W μ ((x, s • X, s • Y), Complex.I, 0) (1, 0, 0)‖ ≤ g := by
  set b := universalTerm N J' J W μ ((x, s • X, s • Y), Complex.I, 0) (1, 0, 0)
  let f (i : ℕ) : Vec := s • (complexFrame J' x).inverse (μ i x (X - J x Y))
  have hf (i : ℕ) : ‖f i‖ ≤ g := by
    rw [norm_smul, Real.norm_of_nonneg hs]
    exact hg i
  have hg0 : 0 ≤ g := (norm_nonneg _).trans (hf 0)
  obtain ⟨C, hC⟩ := h.exists_norm_le hx
  have hol' : X + J x Y = W x (X - J x Y) + combine μ t₀ x (X - J x Y) :=
    ((h.isContraction t₀ ht₀ x hx).add_uncayley_eq_zero_iff X Y).1 hol
  have h1 (t : Parameters) : seriesMap f t =
      s • (complexFrame J' x).inverse (combine μ t x (X - J x Y)) := by
    rw [seriesMap_apply hf]
    have h2 := (hasSum_smul_lp t hC).1.mapL ((s • (complexFrame J' x).inverse) ∘L
      ContinuousLinearMap.apply ℝ Phase (X - J x Y))
    exact (h2.congr_fun fun i => (map_smul _ (t i) (μ i x)).symm).tsum_eq
  have h2 (t : Parameters) : b.1 + b.2 t = seriesMap f t₀ - seriesMap f t := by
    refine (h.variedEquation_eq_universalTerm (by rwa [nearby_zero]) t 0 0).symm.trans ?_
    rw [variedEquation_self, (hasFDerivAt_nearby_zero hN hx).fderiv, h1, h1, map_smul, ← smul_add,
      ← smul_sub, map_smul, ← smul_sub, map_smul, ← smul_sub, ← map_sub, hol', Pi.add_apply,
      add_apply, add_sub_add_left_eq_sub]
  have h3 : b.1 = seriesMap f t₀ := by simpa using h2 0
  have h4 : b.2 = -seriesMap f := ContinuousLinearMap.ext fun t => by
    have := h2 t
    rw [h3, sub_eq_add_neg] at this
    exact add_left_cancel this
  refine max_le ?_ ?_
  · rw [h3]
    refine ((seriesMap f).le_of_opNorm_le (norm_seriesMap_le hf) t₀).trans ?_
    exact mul_le_of_le_one_right hg0 ht₀.le
  · rw [h4, norm_neg]
    exact norm_seriesMap_le hf

/-- The composition of classes of maps with linear maps is bilinear and bounded. -/
theorem isBoundedBilinearMap_compLp {α E F : Type*} [MeasurableSpace α] (μ : Measure α)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    IsBoundedBilinearMap ℝ fun a : (E →L[ℝ] F) × Lp E 4 μ => a.1.compLp a.2 where
  add_left A B f := ContinuousLinearMap.add_compLp A B f
  smul_left c A f := ContinuousLinearMap.smul_compLp c A f
  add_right A f g := map_add (A.compLpL 4 μ) f g
  smul_right c A f := map_smul (A.compLpL 4 μ) c f
  bound := ⟨1, one_pos, fun A f => by
    rw [one_mul]
    exact A.norm_compLp_le f⟩

/-- **The universal equation is smooth** near a map that is holomorphic for one of the structures,
if the variations are small along it near its ends. -/
theorem IsVariedFamily.exists_isUniversalMap (h : IsVariedFamily J W μ) (h𝒯 : IsFamily 𝒯)
    (hN : IsRetraction L N) (hT : T ∈ 𝒯) (hX : IsMarking X) (hw : IsWeight X C w) (hκ : 0 < κ)
    (hκw : ∀ z ∈ upperHalf \ X, κ ≤ w z) (hu : IsBoundedMap L X C u) (hm : m.IsMotion Z)
    (hZ : ∀ a : ℝ, (a : ℂ) ∈ X → a ∈ Z) (ht₀ : ‖t₀‖ < 1)
    (hol : ∀ z ∈ upperHalf \ X, fderivWithin ℝ u upperHalf z 1 +
      vary J (W + combine μ t₀) (u z) (fderivWithin ℝ u upperHalf z Complex.I) = 0)
    (hdecay : ∃ g : ℂ → ℝ, MemLp g 4 (area X w) ∧ ∀ i, ∀ z ∈ upperHalf \ X,
      scale X z * ‖(complexFrame T.acs (u z)).inverse (μ i (u z) (fderivWithin ℝ u upperHalf z 1 -
        J (u z) (fderivWithin ℝ u upperHalf z Complex.I)))‖ ≤ g z)
    (F : ℝ → Submodule ℝ Vec) : ∃ ρ Φ, IsUniversalMap N T.acs J W μ X w F u m ρ Φ := by
  obtain ⟨ρ, hρ, h1⟩ := h.exists_universalTerm h𝒯 hN (|C| + 4)
  obtain ⟨hc, hb, hy⟩ := h1 T hT
  set r := min ρ (1 / 2)
  have hr : 0 < r := lt_min hρ one_half_pos
  have hmem (z : ↥(upperHalf \ (X : Set ℂ))) : pointData X u z ∈ valueDomain (|C| + 4) := by
    have h2 := hu.mem_pointDomain z.2 (R := |C| + 4) (ρ := 1) (b := 0)
      (by linarith [le_abs_self C]) ⟨mem_ball_self (by positivity), mem_ball_self one_pos⟩
    exact ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1⟩
  obtain ⟨hs, hs3⟩ := hasUniformDerivBounds_slopeOf ↥(upperHalf \ (X : Set ℂ))
    (min_le_right ρ (1 / 2))
  have hsm : ∀ p ∈ ball (0 : Vec × ℂ × ℂ) r, (slopeOf p.2, p.1) ∈
      ball (0 : ℂ) (|C| + 4) ×ˢ ball (0 : Vec) ρ := fun p hp =>
    ⟨mem_ball_zero_iff.2 ((hs3 p hp).trans_lt (by linarith [abs_nonneg C])), mem_ball_zero_iff.2
      ((norm_fst_le p).trans_lt ((mem_ball_zero_iff.1 hp).trans_le (min_le_left _ _)))⟩
  let g (z : ↥(upperHalf \ (X : Set ℂ))) (p : Vec × ℂ × ℂ) :=
    universalTerm N T.acs J W μ (pointData X u z, slopeOf p.2, p.1)
  have hg : FloerAnalysis.HasUniformDerivBounds ⊤ g (ball 0 r) :=
    (hb.comp_index fun z => ⟨_, hmem z⟩).comp hs (isOpen_ball.prod isOpen_ball).uniqueDiffOn
      isOpen_ball.uniqueDiffOn fun _ => hsm
  have hgc : ∀ p ∈ ball (0 : Vec × ℂ × ℂ) r, Continuous fun z => g z p := fun p hp => by
    have h2 := continuousOn_iff_continuous_domRestrict.1 (hu.continuousOn_pointData hX)
    refine continuous_iff_continuousAt.2 fun z => ContinuousAt.comp
      (g := universalTerm N T.acs J W μ) (hc _ (mk_mem_pointDomain (hmem z) (hsm p hp))) ?_
    exact h2.continuousAt.prodMk continuousAt_const
  have hu' : UniqueDiffOn ℝ (ball (0 : Vec × ℂ × ℂ) r) := isOpen_ball.uniqueDiffOn
  let A : (ℝ × Vec × Vec →L[ℝ] Vec × (Parameters →L[ℝ] Vec)) →L[ℝ]
      Vec × Vec →L[ℝ] Vec × (Parameters →L[ℝ] Vec) :=
    (ContinuousLinearMap.compL ℝ (Vec × Vec) (ℝ × Vec × Vec) (Vec × (Parameters →L[ℝ] Vec))).flip
      (ContinuousLinearMap.inr ℝ ℝ (Vec × Vec))
  let B : (ℝ × Vec × Vec →L[ℝ] Vec × (Parameters →L[ℝ] Vec)) →L[ℝ] Vec × (Parameters →L[ℝ] Vec) :=
    ContinuousLinearMap.apply ℝ (Vec × (Parameters →L[ℝ] Vec)) (1, 0)
  have h₀ : MemLp (fun z => B (g z 0)) 4 (pointArea X w) := by
    obtain ⟨k, hk, hk'⟩ := hdecay
    have h2 := hk.comp_measurePreserving (measurePreserving_pointArea X w)
    refine h2.mono (B.continuous.comp (hgc 0 (mem_ball_self hr))).aestronglyMeasurable
      (.of_forall fun z => le_trans ?_ (le_abs_self _))
    have h3 : slopeOf ((0 : Vec × ℂ × ℂ).2) = Complex.I := by simp [slopeOf]
    have h4 := h.norm_universalTerm_le (J' := T.acs) hN.contDiffOn (hu.fibre_ne_zero z z.2) ht₀
      (hol z z.2) (fun i => hk' i z z.2) (ScaledHalfPlane.scale_pos hX.1 z.2.2).le
    change
      ‖universalTerm N T.acs J W μ (pointData X u z, slopeOf (0 : Vec × ℂ × ℂ).2, 0) (1, 0)‖ ≤ _
    rw [h3]
    exact h4
  obtain ⟨ρ', hρ', Ψ, hΨ, hae⟩ := exists_superposition hX hw hκ hκw hm hZ F hr
    ((hg.clm_comp A hu').isSmoothFibreFamily fun p hp => A.continuous.comp (hgc p hp))
    ((hg.clm_comp B hu').isSmoothFibreFamily fun p hp => B.continuous.comp (hgc p hp)) h₀
  obtain ⟨M, hM, hM'⟩ := hm.exists_norm_part_le
  have hsmall (q : U → ℝ) (hq : ‖q‖ < (4 * (M + 1))⁻¹) : m.IsSmall q := fun z => by
    refine ((m.part z).le_of_opNorm_le (hM' z) q).trans
      ((mul_le_mul_of_nonneg_left hq.le hM).trans ?_)
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) four_pos]
    linarith
  let E (t : Parameters) : Vec × (Parameters →L[ℝ] Vec) →L[ℝ] Vec :=
    ContinuousLinearMap.fst ℝ Vec (Parameters →L[ℝ] Vec) +
      ContinuousLinearMap.apply ℝ Vec t ∘L ContinuousLinearMap.snd ℝ Vec (Parameters →L[ℝ] Vec)
  have hE : ContDiff ℝ ∞ E := by
    fun_prop
  refine ⟨min ρ' (4 * (M + 1))⁻¹, fun a => (E a.2).compLp (Ψ a.1), lt_min hρ' (by positivity), ?_,
    fun ξ q t hξ => ?_⟩
  · exact (isBoundedBilinearMap_compLp (area X w)).contDiff.comp_contDiffOn
      ((hE.comp contDiff_snd).contDiffOn.prodMk ((hΨ.mono (ball_subset_ball (min_le_left _ _))).comp
        contDiffOn_fst fun a (ha : a ∈ ball _ _ ×ˢ univ) => ha.1))
  · have h2 := hae (ξ, q) (hξ.trans_le (min_le_left _ _))
    have h3 := hsmall q ((norm_snd_le (ξ, q)).trans_lt (hξ.trans_le (min_le_right _ _)))
    refine ((E t).coeFn_compLp' (Ψ (ξ, q))).trans (ae_pointArea_iff.2 ?_)
    filter_upwards [h2] with z hz
    obtain ⟨h4, h5⟩ := hz
    have h6 := h.variedEquation_eq_universalTerm (hy _ (mk_mem_pointDomain (hmem z)
      (hsm ((ξ.1 z).1, m.part z q) h4))) t (ξ.1 z).2.1 (ξ.1 z).2.2
    rw [hm.slope_eq q h3 z z.2.1, h5]
    refine Eq.trans ?_ h6.symm
    have h7 : ((0, (ξ.1 z).2) + (1, 0) : ℝ × Vec × Vec) = (1, (ξ.1 z).2) :=
      Prod.ext (zero_add 1) (add_zero _)
    refine congrArg (E t) (a₂ := g z ((ξ.1 z).1, m.part z q) (1, (ξ.1 z).2)) ?_
    rw [← h7, map_add]
    rfl

end KnotContact

end
