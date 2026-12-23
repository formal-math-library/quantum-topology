/-
Curves near a map of the half plane and pairs of a section and a motion.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.NearSections
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.EndWeight
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MotionInverse
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.SectionJets
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Evaluation
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Near curves and pairs

A holomorphic curve near a given map of the half plane, up to a small motion of the punctures, is
the same as a pair of a small section along the map and of the motion.

## Main results

* `KnotContact.Gluing.exists_isNearby`: near curves are pairs.
* `KnotContact.Gluing.exists_isCurve_of_isNearby`: pairs are curves.
-/

open MeasureTheory Set Filter Topology Bornology Asymptotics
open scoped ContDiff ENNReal

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target IsFamily IsLagrangianCone IsCurve relDist)
open ScaledHalfPlane (IsMarking IsWeight)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase}

/-- The slope of a motion is the solution of its equation. -/
theorem Motion.IsMotion.fderivWithin_add_slope_mul {U : Type*} {m : Motion U} {Z : Finset ℝ}
    (h : m.IsMotion Z) {q : U → ℝ} (hq : m.IsSmall q) {z : ℂ} (hz : z ∈ upperHalf) :
    fderivWithin ℝ (m.map q) upperHalf z 1 +
      slope (m.map q) z * fderivWithin ℝ (m.map q) upperHalf z Complex.I = 0 := by
  have h1 : fderivWithin ℝ (m.map q) upperHalf z Complex.I ≠ 0 := fun h0 =>
    Complex.I_ne_zero (h.injective_fderivWithin q hq z hz (h0.trans (_root_.map_zero _).symm))
  rw [slope, neg_mul, div_mul_cancel₀ _ h1, add_neg_cancel]

/-- The section of a pair tends to zero at the marked points and at infinity. -/
theorem IsNearby.tendsto_zero {J : Phase → Phase →L[ℝ] Phase} {X : Finset ℂ} {C κ ρ : ℝ} {w : ℂ → ℝ}
    {u : ℂ → Phase} {U : Type*} {m : Motion U} {v : ℂ → Vec} {q : U → ℝ}
    (h : IsNearby N J X w u m ρ v q) (hX : IsMarking X) (hw : IsWeight X C w) (hκ : 0 < κ)
    (hκw : ∀ z ∈ upperHalf \ X, κ ≤ w z) :
    (∀ a ∈ X, Tendsto v (𝓝[upperHalf \ X] a) (𝓝 0)) ∧
      Tendsto v (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0) := by
  obtain ⟨ξ, hξ⟩ := ScaledHalfPlane.exists_section hX h.contDiffOn h.boundary h.memLp
  obtain ⟨_, _, hrep⟩ := ScaledHalfPlane.exists_representative 3 X.card C
  obtain ⟨v', hv', -, hξv', -, -, hK⟩ := hrep X w hX le_rfl hw _ ξ
  have heq : EqOn v' v (upperHalf \ X) := ScaledHalfPlane.eqOn_of_ae_eq hX hw hv'
    h.contDiffOn.continuousOn (hξv'.symm.trans (hξ.mono fun z hz => congrArg Prod.fst hz))
  have key : ∀ ε > 0, ∃ K ⊆ upperHalf \ (X : Set ℂ), IsCompact K ∧
      ∀ z ∈ upperHalf \ X, z ∉ K → ‖v z‖ ≤ ε := fun ε hε => by
    obtain ⟨K, hKX, hKc, hKε⟩ := hK (κ * ε) (by positivity)
    refine ⟨K, hKX, hKc, fun z hz hzK => le_of_mul_le_mul_left ?_ hκ⟩
    rw [← heq hz]
    exact (mul_le_mul_of_nonneg_right (hκw z hz) (norm_nonneg _)).trans (hKε z hz hzK)
  refine ⟨fun a ha => ?_, ?_⟩ <;> refine Metric.tendsto_nhds.2 fun ε hε => ?_ <;>
    obtain ⟨K, hKX, hKc, hKε⟩ := key (ε / 2) (half_pos hε)
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hKc.isClosed.isOpen_compl.mem_nhds fun h => (hKX h).2 ha)]
      with z hz hzK
    rw [dist_zero_right]
    exact (hKε z hz hzK).trans_lt (half_lt_self hε)
  · filter_upwards [mem_inf_of_right (mem_principal_self _),
      mem_inf_of_left (isBounded_def.1 hKc.isBounded),
      mem_inf_of_left (isBounded_def.1 X.finite_toSet.isBounded)] with z hz hzK hzX
    rw [dist_zero_right]
    exact (hKε z ⟨hz, hzX⟩ hzK).trans_lt (half_lt_self hε)

/-- The complement of the punctures after a motion. -/
theorem setOf_forall_ne_eq (X : Finset ℂ) (φ : ℂ → ℂ) :
    {z | ∀ a : ℝ, (a : ℂ) ∈ X → z ≠ φ a} =
      (((X.filter fun b => b.im = 0).image φ : Finset ℂ) : Set ℂ)ᶜ := by
  ext z
  simp only [mem_compl_iff, Finset.coe_image, Finset.coe_filter]
  constructor
  · rintro h ⟨b, ⟨hb, h0⟩, rfl⟩
    have h1 : ((b.re : ℝ) : ℂ) = b := Complex.ext rfl h0.symm
    exact h b.re (h1.symm ▸ hb) (by rw [h1])
  · rintro h a ha rfl
    exact h ⟨a, ⟨ha, Complex.ofReal_im a⟩, rfl⟩

/-- **Pairs are curves**, with the limits of the given map at the punctures and at infinity. -/
theorem exists_isCurve_of_isNearby (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hN : IsRetraction L N) (C : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ρ > 0, ∀ {U : Type*} (T) (_ : T ∈ 𝒯) (X : Finset ℂ) (Z : Finset ℝ) (w : ℂ → ℝ)
      (u : ℂ → Phase) (m : Motion U) (v : ℂ → Vec) (q : U → ℝ),
      IsMarking X → IsWeight X C w → (∀ z ∈ upperHalf \ X, κ ≤ w z) →
      IsBoundedMap L X C u → m.IsMotion Z → IsNearby N T.acs X w u m ρ v q →
      ∃ u' : ℂ → Phase, (∀ z ∈ upperHalf \ X, u' (m.map q z) = nearby N T.acs (u z) (v z)) ∧
        IsCurve T.acs L upperHalf {z | ∀ a : ℝ, (a : ℂ) ∈ X → z ≠ m.map q a} u' ∧
        (∀ a : ℝ, (a : ℂ) ∈ X → Tendsto (fun z => relDist (u' (m.map q z)) (u z))
          (𝓝[upperHalf \ X] (a : ℂ)) (𝓝 0)) ∧
        Tendsto (fun z => relDist (u' (m.map q z)) (u z)) (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0) := by
  obtain ⟨r, hr, K, hK, hchart⟩ := hN.exists_chart h𝒯 hL C
  refine ⟨min r (1 / 4), lt_min hr (by norm_num), fun T hT X Z w u m v q hX hw hκw hu hm h => ?_⟩
  have hq : m.IsSmall q := fun z => (h.norm_part_le z).trans (min_le_right _ _)
  obtain ⟨ψ, hψ⟩ := hm.exists_inverse
  obtain ⟨hψs, hψm, hψφ, hφψ, hψr⟩ := hψ q hq
  have hvr : ∀ z ∈ upperHalf \ X, ‖v z‖ ≤ r := fun z hz => (h.norm_le z hz).trans (min_le_left _ _)
  have hc := fun {z : ℂ} (hz : z ∈ upperHalf \ (X : Set ℂ)) =>
    hchart T hT (u z) (hu.fibre_ne_zero z hz) (hu.norm_le z hz)
  set D := {z | ∀ a : ℝ, (a : ℂ) ∈ X → z ≠ m.map q a} with hD
  have hψX : MapsTo (ψ q) (D ∩ upperHalf) (upperHalf \ X) := fun z hz => by
    refine ⟨hψm hz.2, fun hzX => ?_⟩
    have h0 : (ψ q z).im = 0 := le_antisymm (hX.2 _ hzX) (hψm hz.2)
    have h1 : (((ψ q z).re : ℝ) : ℂ) = ψ q z := Complex.ext rfl h0.symm
    exact hz.1 (ψ q z).re (h1.symm ▸ hzX) (by rw [h1, hφψ z hz.2])
  have hrel : ∀ z ∈ upperHalf \ X, relDist (nearby N T.acs (u z) (v z)) (u z) ≤ K * ‖v z‖ :=
    fun z hz => by
      have := ((hc hz).2.1 (v z) 0 (hvr z hz) (by simpa using hr.le)).2
      rwa [nearby_zero, sub_zero] at this
  have hu' : ∀ z ∈ upperHalf \ X, nearby N T.acs (u (ψ q (m.map q z))) (v (ψ q (m.map q z))) =
      nearby N T.acs (u z) (v z) := fun z hz => by rw [hψφ z hz.1]
  have hrel0 : ∀ x y : Phase, 0 ≤ relDist x y := fun x y =>
    add_nonneg (norm_nonneg _) (mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (norm_nonneg _))
  obtain ⟨hlim, hlim'⟩ := h.tendsto_zero hX hw hκ hκw
  have hsm : ContDiffOn ℝ ∞ (fun z => nearby N T.acs (u z) (v z)) (upperHalf \ X) := fun z hz =>
    ContDiffAt.comp_contDiffWithinAt (g := fun a : Phase × Vec => nearby N T.acs a.1 a.2)
      (f := fun z => (u z, v z)) z (contDiffAt_nearby hN.contDiffOn (h𝒯.contDiffOn_acs T hT)
        (hu.fibre_ne_zero z hz) ((hc hz).1 _ (hvr z hz)).1)
          ((hu.contDiffOn z hz).prodMk (h.contDiffOn z hz))
  refine ⟨fun z => nearby N T.acs (u (ψ q z)) (v (ψ q z)), hu', ⟨?_, ?_, ?_, ?_, ?_⟩,
    fun a ha => ?_, ?_⟩
  · rw [hD, setOf_forall_ne_eq]
    exact (Finset.finite_toSet _).isClosed.isOpen_compl
  · exact hsm.comp (hψs.mono inter_subset_right) hψX
  · exact fun z hz => ((hc (hψX hz)).1 _ (hvr _ (hψX hz))).2.1
  · intro z hz
    have hz' := hψX hz
    have h1 := (holomorphic_comp_iff (J := T.acs) (w := fun y => nearby N T.acs (u y) (v y)) hz'.1
      ((hm.contDiffOn q hq).differentiableOn (by simp) _ hz'.1)
      (hψs.differentiableOn (by simp) _ (hm.bijOn q hq |>.mapsTo hz'.1))
      (eventually_of_mem self_mem_nhdsWithin fun y hy => ⟨(hm.bijOn q hq).mapsTo hy, hψφ y hy⟩)
      (eventually_of_mem self_mem_nhdsWithin fun y hy => hψm hy)
      ((ScaledHalfPlane.contDiffWithinAt_of_sdiff hsm hz').differentiableWithinAt (by simp))
      (h𝒯.apply_apply T hT _ ((hc hz').1 _ (hvr _ hz')).2.1)
      (hm.fderivWithin_add_slope_mul hq hz'.1)).1 (h.equation _ hz')
    rwa [hφψ z hz.2] at h1
  · intro z hz
    have h0 : z.im = 0 := by
      have := hz.2
      rwa [upperHalf, Complex.frontier_setOfPred_le_im] at this
    have h1 : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl h0.symm
    have hz' := hψX ⟨hz.1, h0.ge⟩
    have h2 : (((ψ q z).re : ℝ) : ℂ) = ψ q z := Complex.ext rfl (by
      rw [← h1]
      exact (hψr z.re).symm)
    have h3 := h.boundary (ψ q z).re (h2.symm ▸ hz'.2)
    rw [h2] at h3
    exact ((hc hz').2.2.2 (by
      have := hu.boundary (ψ q z).re (h2.symm ▸ hz'.2)
      rwa [h2] at this) _ (hvr _ hz')).2 h3
  · exact squeeze_zero' (Eventually.of_forall fun z => hrel0 _ _) (eventually_of_mem
      self_mem_nhdsWithin fun z hz => (congrArg (relDist · (u z)) (hu' z hz)).trans_le (hrel z hz))
      (by simpa using (hlim a ha).norm.const_mul K)
  · refine squeeze_zero' (Eventually.of_forall fun z => hrel0 _ _) ?_
      (by simpa using hlim'.norm.const_mul K)
    filter_upwards [mem_inf_of_right (mem_principal_self _),
      mem_inf_of_left (isBounded_def.1 X.finite_toSet.isBounded)] with z hz hzX
    exact (congrArg (relDist · (u z)) (hu' z ⟨hz, hzX⟩)).trans_le (hrel z ⟨hz, hzX⟩)

/-- **Near curves are pairs.**  A curve that is near a map at all points after a small motion, and
tends to it at the punctures and at infinity, is a pair of a small section and of the motion. -/
theorem exists_isNearby (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L) (hN : IsRetraction L N) (C : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η > 0, ∀ {U : Type*} (T) (_ : T ∈ 𝒯) (X : Finset ℂ) (Z : Finset ℝ) (δ : ℝ)
      (u u' : ℂ → Phase) (m : Motion U) (q : U → ℝ),
      IsMarking X → IsBoundedMap L X C u → m.IsMotion Z → (∀ z, ‖m.part z q‖ ≤ η) →
      IsCurve T.acs L upperHalf {z | ∀ a : ℝ, (a : ℂ) ∈ X → z ≠ m.map q a} u' →
      (∀ z ∈ upperHalf \ X, relDist (u' (m.map q z)) (u z) ≤ η) →
      (∀ a : ℝ, (a : ℂ) ∈ X → ∃ ε > δ,
        (fun z => jetDist ‖z - a‖ u (fun y => u' (m.map q y)) z) =O[𝓝[upperHalf \ X] (a : ℂ)]
          fun z => ‖z - a‖ ^ ε) →
      (∃ ε > δ, (fun z => jetDist ‖z‖ u (fun y => u' (m.map q y)) z) =O[cobounded ℂ ⊓ 𝓟 upperHalf]
        fun z => ‖z‖ ^ (-ε)) →
      ∃ v : ℂ → Vec, IsNearby N T.acs X (endWeight X δ δ) u m ρ v q ∧
        ∀ z ∈ upperHalf \ X, nearby N T.acs (u z) (v z) = u' (m.map q z) := by
  obtain ⟨r₀, hr₀, K, hK, hchart⟩ := hN.exists_chart h𝒯 hL C
  obtain ⟨ρ₁, hρ₁, M, hsec⟩ := hN.exists_section h𝒯 hL C
  obtain ⟨ρ₂, hρ₂, hmem⟩ := hN.exists_memLp_jet h𝒯 hL C
  set ρ₀ := min ρ (min r₀ (ρ₂ / 2)) with hρ₀
  have hmin : 0 < ρ₀ := lt_min hρ (lt_min hr₀ (half_pos hρ₂))
  refine ⟨min (min ρ (1 / 4)) (min ρ₁ (ρ₀ / (|M| + 1))),
    lt_min (lt_min hρ (by norm_num)) (lt_min hρ₁ (by positivity)),
    fun T hT X Z δ u u' m q hX hu hm hq hu' hd ha htop => ?_⟩
  have hqs : m.IsSmall q := fun z => (hq z).trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨ψ, hψ⟩ := hm.exists_inverse
  obtain ⟨hψs, hψm, hψφ, hφψ, hψr⟩ := hψ q hqs
  set X' : Finset ℂ := (X.filter fun b => b.im = 0).image (m.map q) with hX'
  have hφX : MapsTo (m.map q) (upperHalf \ X) (upperHalf \ X') := fun z hz => by
    refine ⟨(hm.bijOn q hqs).mapsTo hz.1, fun h => ?_⟩
    obtain ⟨b, hb, hbz⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h)
    obtain ⟨hbX, hb0⟩ := Finset.mem_filter.1 hb
    exact hz.2 ((hm.bijOn q hqs).injOn hb0.ge hz.1 hbz ▸ hbX)
  have hψX : MapsTo (ψ q) (upperHalf \ X') (upperHalf \ X) := fun z hz =>
    ⟨hψm hz.1, fun h => hz.2 (Finset.mem_coe.2 (Finset.mem_image.2
      ⟨ψ q z, Finset.mem_filter.2 ⟨h, le_antisymm (hX.2 _ h) (hψm hz.1)⟩, hφψ z hz.1⟩))⟩
  rw [setOf_forall_ne_eq] at hu'
  obtain ⟨v, hv, hvb, hv'⟩ := hsec T hT X X' u u' (m.map q) (ψ q) (slope (m.map q)) hX hu
    (hm.contDiffOn q hqs) hψs hφX hψX (hm.im_eq_zero q hqs) (fun z hz => hψφ z hz.1)
    (fun z hz => hφψ z hz.1) (fun z hz => hm.fderivWithin_add_slope_mul hqs hz.1) hu'
    fun z hz => (hd z hz).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hvn : ∀ z ∈ upperHalf \ X, ‖v z‖ ≤ ρ₀ := fun z hz => by
    have h1 : relDist (u' (m.map q z)) (u z) ≤ ρ₀ / (|M| + 1) :=
      (hd z hz).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : 0 ≤ relDist (u' (m.map q z)) (u z) :=
      add_nonneg (norm_nonneg _) (mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (norm_nonneg _))
    refine (hv' z hz).1.trans ((mul_le_mul_of_nonneg_right ?_ h2).trans
      ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
        (mul_div_cancel₀ ρ₀ (by positivity : |M| + 1 ≠ 0))))
    exact (le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)
  have hjet : ∀ r, ∀ z ∈ upperHalf \ X, jetDist r u (fun y => u' (m.map q y)) z =
      jetDist r u (fun y => nearby N T.acs (u y) (v y)) z := fun r z hz =>
    jetDist_congr hz.1 (eventually_of_mem (ScaledHalfPlane.nhdsWithin_sdiff hz.2 ▸
      self_mem_nhdsWithin) fun y hy => (hv' y hy).2.1.symm) .rfl
  refine ⟨v, ⟨hv, hvb, ?_, fun z hz => (hvn z hz).trans (min_le_left _ _),
    fun z => (hq z).trans ((min_le_left _ _).trans (min_le_left _ _)), fun z hz => ?_⟩,
    fun z hz => (hv' z hz).2.1⟩
  · refine hmem T hT X δ δ u v hX hu hv (fun z hz => (hvn z hz).trans_lt
      ((min_le_right _ _).trans (min_le_right _ _) |>.trans_lt (half_lt_self hρ₂)))
      (fun a haX => ?_) ?_
    · obtain ⟨ε, hε, h⟩ := ha a haX
      exact ⟨ε, hε, h.congr' (eventually_of_mem self_mem_nhdsWithin fun z hz => hjet _ z hz) .rfl⟩
    · obtain ⟨ε, hε, h⟩ := htop
      refine ⟨ε, by linarith, h.congr' ?_ .rfl⟩
      filter_upwards [mem_inf_of_right (mem_principal_self _),
        mem_inf_of_left (isBounded_def.1 X.finite_toSet.isBounded)] with z hz hzX
      exact hjet _ z ⟨hz, hzX⟩
  · obtain ⟨h1, -⟩ := hchart T hT (u z) (hu.fibre_ne_zero z hz) (hu.norm_le z hz)
    obtain ⟨h2, -, h3⟩ := h1 (v z) ((hvn z hz).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hud := ScaledHalfPlane.contDiffWithinAt_of_sdiff hu.contDiffOn hz
    have hvd := ScaledHalfPlane.contDiffWithinAt_of_sdiff hv hz
    rw [equation_nearby hN.contDiffOn (h𝒯.contDiffOn_acs T hT) hz.1
      (hud.differentiableWithinAt (by simp)) (hvd.differentiableWithinAt (by simp))
      (hu.fibre_ne_zero z hz) h2 h3, (hv' z hz).2.2, map_zero]

end KnotContact.Gluing
