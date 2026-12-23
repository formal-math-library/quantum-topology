/-
Regular zeros of the universal equation are regular discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.SmallZeros
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.TransferNorms

/-!
# Regular zeros of the universal equation

Zeros of the universal equation near a disc are discs for other structures, after a motion of the
domain.  If the derivative of the universal equation for a fixed structure is onto at such a zero,
then so is the linearised equation of the disc with the motions of its ends.

## Main result

* `KnotContact.IsUniversalMap.exists_isOnto`: regular zeros are regular discs.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness (Target IsFamily IsLagrangianCone punctured)
open Gluing (MarkedDisc endWeight)
open ScaledHalfPlane (IsTest area jet operator scale sections)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {J W : Phase → Phase →L[ℝ] Phase}
  {μ : ℕ → Phase → Phase →L[ℝ] Phase} {k : ℕ} {C δ ρ : ℝ}

/-- A bound at each point gives a bound for two maps in `L⁴`. -/
theorem ae_norm_sub_le {m : Measure ℂ} {D : Set ℂ} (hD : ∀ᵐ z ∂m, z ∈ D) {σ σ' : ℂ → ℝ}
    {c : ℂ → ℂ} {R : ℂ → Vec →L[ℝ] Vec} {M : ℝ}
    (hR : ∀ z ∈ D, ∀ a : Vec, ‖σ' z • a‖ ≤ M * ‖σ z • R z (c z • a)‖) {G F : Lp Vec 4 m}
    {g f : ℂ → Vec} (hG : G =ᵐ[m] fun z => σ z • R z (c z • g z))
    (hF : F =ᵐ[m] fun z => σ z • R z (c z • f z)) :
    ∀ᵐ z ∂m, ‖σ' z • (g z - f z)‖ ≤ M * ‖(G - F) z‖ := by
  filter_upwards [hD, hG, hF, Lp.coeFn_sub G F] with z h1 h2 h3 h4
  rw [h4, Pi.sub_apply, h2, h3, ← smul_sub, ← map_sub, ← smul_sub]
  exact hR z h1 _

/-- A map that is bounded by the change of a value is small if the change of the argument is. -/
theorem eLpNorm_le_of_norm_sub_lt {V U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {m m' : Measure ℂ} (A : V × U →L[ℝ] Lp Vec 4 m) (s : U)
    {c ε : ℝ} (hc : 0 ≤ c) {ξ ξ' : V} {F : Lp Vec 4 m} (hF : A (ξ, s) = F)
    (hξ : ‖ξ' - ξ‖ < ε / (c * ‖A‖ + 1)) {f : ℂ → Vec}
    (hf : eLpNorm f 4 m' ≤ ENNReal.ofReal c * eLpNorm (A (ξ', s) - F) 4 m) :
    eLpNorm f 4 m' ≤ ENNReal.ofReal ε := by
  have h1 : A (ξ', s) - F = A (ξ' - ξ, 0) := by rw [← hF, ← map_sub, Prod.mk_sub_mk, sub_self]
  have h2 : ‖A (ξ', s) - F‖ ≤ ‖A‖ * ‖ξ' - ξ‖ := by
    rw [h1]
    exact (A.le_opNorm _).trans_eq (by simp [Prod.norm_def])
  have h3 : 0 < c * ‖A‖ + 1 := by positivity
  rw [lt_div_iff₀ h3] at hξ
  refine hf.trans ?_
  rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (A (ξ', s) - F)), ← Lp.norm_def,
    ← ENNReal.ofReal_mul hc]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [norm_nonneg (ξ' - ξ), mul_le_mul_of_nonneg_left h2 hc]

/-- The equation of a disc is onto if the derivative of the universal equation is. -/
theorem IsUniversalMap.isOnto_of_surjective (h : IsVariedFamily J W μ) (h𝒯 : IsFamily 𝒯)
    (hN : IsRetraction L N) {E E' : MarkedDisc k 0} (hE : E.target ∈ 𝒯) (hE' : E'.target ∈ 𝒯)
    (hs : E.IsSpread) (hs' : E'.IsSpread) (hδ : 0 < δ) (hu : IsBoundedMap L E.marks C E.map)
    {C' : ℝ} (hu' : IsBoundedMap L E'.marks C' E'.map)
    {Φ : (sections E.marks (endWeight E.marks δ δ)
      (fun s => boundarySpace N E.target.acs (E.map s)) × (Fin k × Fin 2 ⊕ Unit → ℝ)) × Parameters →
        Lp Vec 4 (area E.marks (endWeight E.marks δ δ))}
    (hΦ : IsUniversalMap N E.target.acs J W μ E.marks (endWeight E.marks δ δ)
      (fun s => boundarySpace N E.target.acs (E.map s)) E.map E.closedPiece.motion ρ Φ)
    {t : Parameters} (ht : ‖t‖ < 1)
    (hJ' : EqOn E'.target.acs (vary J (W + combine μ t)) punctured)
    (hol : ∀ z ∈ upperHalf \ E'.marks, fderivWithin ℝ E'.map upperHalf z 1 +
      E'.target.acs (E'.map z) (fderivWithin ℝ E'.map upperHalf z Complex.I) = 0)
    {ξ : sections E.marks (endWeight E.marks δ δ) fun s => boundarySpace N E.target.acs (E.map s)}
    {q : Fin k × Fin 2 ⊕ Unit → ℝ} {v : ℂ → Vec} (hξq : ‖(ξ, q)‖ < ρ) (hq : ‖q‖ < 1)
    (hqs : E.closedPiece.motion.IsSmall q)
    (hslope : ∀ z ∈ upperHalf, ‖Gluing.slope (E.closedPiece.motion.map q) z - Complex.I‖ ≤ 1 / 2)
    (hφ : ∀ z w, ‖E.closedPiece.motion.map q z - E.closedPiece.motion.map q w - (z - w)‖ ≤
      1 / 2 * ‖z - w‖)
    (hp : ∀ i, E.closedPiece.motion.map q (E.point i) = E'.point i)
    (hv : ContDiffOn ℝ ∞ v (upperHalf \ E.marks))
    (hξ : ξ.1 =ᵐ[area E.marks (endWeight E.marks δ δ)] jet E.marks v)
    (hvu : ∀ z ∈ upperHalf \ E.marks,
      nearby N E.target.acs (E.map z) (v z) = E'.map (E.closedPiece.motion.map q z)) {C₀ ρ₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (hvρ : ∀ z ∈ upperHalf \ E.marks, ‖v z‖ < ρ₀)
    (hchart : ∀ x : Phase, x.2 ≠ 0 → ‖x.1‖ ≤ C →
      (∀ v : Vec, ‖v‖ ≤ ρ₀ → (x + complexFrame E.target.acs x v).2 ≠ 0 ∧
        (nearby N E.target.acs x v).2 ≠ 0 ∧
        (fderiv ℝ (nearby N E.target.acs x) v).IsInvertible) ∧
      (∀ v v' : Vec, ‖v‖ ≤ ρ₀ → ‖v'‖ ≤ ρ₀ → Compactness.relDist (nearby N E.target.acs x v)
        (nearby N E.target.acs x v') ≤ C₀ * ‖v - v'‖) ∧
      (x ∈ L → ∀ v : Vec, ‖v‖ ≤ ρ₀ →
        (nearby N E.target.acs x v ∈ L ↔ v ∈ boundarySpace N E.target.acs x)))
    (hfred : (operator E'.marks (endWeight E'.marks δ δ)
      (fun s => boundarySpace N E'.target.acs (E'.map s))
      (linearTerm N E'.target.acs E'.map)).IsFredholm)
    (hsurj : Function.Surjective ((fderiv ℝ Φ ((ξ, q), t)).comp (.inl ℝ _ _))) :
    (E'.closedPiece.operator N (endWeight E'.marks δ δ)).IsOnto := by
  have hX := E.isMarking
  have hX' := E'.isMarking
  obtain ⟨Cw, hw⟩ := Gluing.isWeight_endWeight hX δ δ
  obtain ⟨Cw', hw'⟩ := Gluing.isWeight_endWeight hX' δ δ
  obtain ⟨M, hM⟩ := hN.exists_norm_linearTerm_le h𝒯 C'
  obtain ⟨hB, hBM⟩ := hM _ hE' _ _ hX' hu'
  have hJ₀ := h𝒯.contDiffOn_acs _ hE
  have hbij := hs.isMotion.bijOn q hqs
  have hφs := Gluing.MarkedDisc.contDiff_closedPiece_map hs q
  have hc (z : ℂ) (hz : z ∈ upperHalf \ E.marks) :=
    hchart _ (hu.fibre_ne_zero z hz) (hu.norm_le z hz)
  obtain ⟨M₁, hM₁, hR⟩ := h.exists_norm_le_transfer h𝒯 ht hE' hJ' hu' (hφs.differentiable (by simp))
    hbij.mapsTo hφ hslope hp hvu hC₀ fun z hz => ⟨((hc z hz).1 _ (hvρ z hz).le).2.2,
      norm_fderiv_nearby_le (hc z hz).2.1 (hvρ z hz) (((contDiffAt_nearby hN.contDiffOn hJ₀
        (hu.fibre_ne_zero z hz) ((hc z hz).1 _ (hvρ z hz).le).1).differentiableAt (by simp)).comp _
          ((differentiableAt_const _).prodMk differentiableAt_id))⟩
  obtain ⟨C₂, hC₂, hle⟩ := Gluing.MarkedDisc.exists_eLpNorm_le.{0, 0} hφ hbij
    (hφs.differentiable (by simp)) hp hδ.le
  have hKs (z : ℂ) (hz : z ∈ upperHalf \ (E.marks : Set ℂ)) :
      E.closedPiece.motion.map q z ∉ E'.marks := by
    obtain ⟨K, -, hK⟩ := Gluing.MarkedDisc.exists_scale_le hφ hbij.mapsTo hp
    exact (hK z hz).1
  have hRc : ContinuousOn (fun z => transferFactor N E.target.acs E'.target.acs (W + combine μ t)
      (E.map z) (v z)) (upperHalf \ E.marks) :=
    continuousOn_transferFactor hN.contDiffOn hJ₀ (h𝒯.contDiffOn_acs _ hE')
      (h.contDiffOn_base.continuousOn.add (h.contDiffOn_combine t).continuousOn)
      hu.contDiffOn.continuousOn hv.continuousOn hu.fibre_ne_zero
      fun z hz => (hc z hz).1 _ (hvρ z hz).le
  refine ScaledHalfPlane.BorderedOperator.isOnto_of_openTests hX' hw'
    (ScaledHalfPlane.isBoundedField_symbol hX' hB hBM) (memLp_vector h𝒯 hE' hs' hu' hw' N) hfred
    fun f hf ε hε => ?_
  have hF := memLp_transfer hs hw hqs hRc hf
  obtain ⟨⟨ξ₁, s⟩, hξ₁⟩ := hsurj hF.toLp
  set A := (fderiv ℝ Φ ((ξ, q), t)).comp (.inl ℝ _ _) with hA
  obtain ⟨ξ₂, η, hη, hξη, hξ₂⟩ := ScaledHalfPlane.exists_isTest_norm_sub_lt ξ₁
    (ε := ε / (C₂ * M₁ * ‖A‖ + 1)) (by positivity)
  have hb (x : ℝ) (hx : (x : ℂ) ∉ E.marks) : ∀ᶠ r in 𝓝 (0 : ℝ),
      nearby N E.target.acs (E.map x) (v x + r • η x) ∈ L := by
    have hx1 : (x : ℂ) ∈ upperHalf \ (E.marks : Set ℂ) := ⟨(Complex.ofReal_im x).ge, hx⟩
    have hv1 : v x ∈ boundarySpace N E.target.acs (E.map x) := by
      refine ((hc x hx1).2.2 (hu.boundary x hx) _ (hvρ x hx1).le).1 ?_
      have h1 := hKs x hx1
      have h2 : E.closedPiece.motion.map q x = ((E.closedPiece.motion.map q x).re : ℝ) :=
        Complex.ext (by simp) (by simp [Gluing.MarkedDisc.im_closedPiece_map])
      rw [hvu x hx1, h2]
      exact hu'.boundary _ (h2 ▸ h1)
    have h3 : ContinuousAt (fun r : ℝ => ‖v x + r • η x‖) 0 := by fun_prop
    filter_upwards [h3.eventually_lt_const (u := ρ₀) (by simpa using hvρ x hx1)] with r hr
    exact ((hc x hx1).2.2 (hu.boundary x hx) _ hr.le).2
      (add_mem hv1 (Submodule.smul_mem _ r (hη.boundary x)))
  obtain ⟨g, y, hg, hgD⟩ := exists_isTest_hasDerivAt h ht h𝒯 hN hE hE' hs hs' hu hu' hJ' hol hv
    (fun z hz => ⟨((hc z hz).1 _ (hvρ z hz).le).1, ((hc z hz).1 _ (hvρ z hz).le).2.2⟩) hq hqs hp hvu
    hη hb s (endWeight E'.marks δ δ)
  have hAη := hΦ.fderiv_ae_eq hξq hξ hξη s fun z hz => hgD z hz (scale E.marks z)
  refine ⟨g, y, hg, ?_⟩
  refine eLpNorm_le_of_norm_sub_lt A s (mul_nonneg hC₂ hM₁) hξ₁ hξ₂ (hle _ _ M₁ hM₁
    (ae_norm_sub_le (ScaledHalfPlane.ae_mem_area _ _) hR hAη hF.coeFn_toLp))

/-- Small sections are small at each point. -/
theorem exists_norm_lt_of_norm_lt {X : Finset ℂ} (hX : ScaledHalfPlane.IsMarking X) (hδ : 0 ≤ δ)
    {d : ℕ} (F : ℝ → Submodule ℝ (Fin d → ℂ)) {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ (ξ : sections X (endWeight X δ δ) F) (v : ℂ → Fin d → ℂ), ‖ξ‖ < ε →
      ContinuousOn v (upperHalf \ X) → ξ.1 =ᵐ[area X (endWeight X δ δ)] jet X v →
        ∀ z ∈ upperHalf \ X, ‖v z‖ < r := by
  obtain ⟨M, hw⟩ := Gluing.isWeight_endWeight hX δ δ
  obtain ⟨C, hC, h⟩ := ScaledHalfPlane.exists_evaluation d X.card M
  obtain ⟨κ, hκ, hκw⟩ := Gluing.exists_le_endWeight hX.1 hδ
  refine ⟨κ * r / (C + 1), by positivity, fun ξ v hξ hv hξv z hz => ?_⟩
  obtain ⟨A, hA, hAv⟩ := h X _ hX le_rfl hw F z hz
  have h1 := hAv ξ v hv (by filter_upwards [hξv] with z h1; rw [h1]; rfl)
  rw [← h1]
  refine lt_of_mul_lt_mul_left ?_ hκ.le
  rw [lt_div_iff₀ (by positivity)] at hξ
  calc κ * ‖A ξ‖ ≤ κ * (‖A‖ * ‖ξ‖) := by gcongr; exact A.le_opNorm ξ
    _ ≤ endWeight X δ δ z * ‖A‖ * ‖ξ‖ := by
      rw [← mul_assoc]
      gcongr
      exact hκw z hz
    _ ≤ C * ‖ξ‖ := by gcongr
    _ < κ * r := by nlinarith [norm_nonneg ξ]

/-- **Regular zeros are regular discs.**  If at a small zero of the universal equation near the disc
`E` the derivative for a fixed structure is onto, then the linearised equation of the disc `E'` of
the zero is onto with the motions of its ends. -/
theorem IsUniversalMap.exists_isOnto (h : IsVariedFamily J W μ) (h𝒯 : IsFamily 𝒯)
    (hL : IsLagrangianCone L) (hN : IsRetraction L N) {E : MarkedDisc k 0} (hE : E.target ∈ 𝒯)
    (hs : E.IsSpread) (hδ : 0 < δ) (hu : IsBoundedMap L E.marks C E.map)
    {Φ : (sections E.marks (endWeight E.marks δ δ)
      (fun s => boundarySpace N E.target.acs (E.map s)) × (Fin k × Fin 2 ⊕ Unit → ℝ)) × Parameters →
        Lp Vec 4 (area E.marks (endWeight E.marks δ δ))}
    (hΦ : IsUniversalMap N E.target.acs J W μ E.marks (endWeight E.marks δ δ)
      (fun s => boundarySpace N E.target.acs (E.map s)) E.map E.closedPiece.motion ρ Φ) :
    ∃ ε > 0, ∀ (E' : MarkedDisc k 0) (C' : ℝ) (t : Parameters) (ξ : sections E.marks
      (endWeight E.marks δ δ) fun s => boundarySpace N E.target.acs (E.map s))
      (q : Fin k × Fin 2 ⊕ Unit → ℝ) (v : ℂ → Vec),
      let P := E'.closedPiece.operator N (endWeight E'.marks δ δ)
      ‖t‖ < 1 → ‖(ξ, q)‖ < ε → ContDiffOn ℝ ∞ v (upperHalf \ E.marks) →
      ξ.1 =ᵐ[area E.marks (endWeight E.marks δ δ)] jet E.marks v →
      E'.target ∈ 𝒯 → EqOn E'.target.acs (vary J (W + combine μ t)) punctured → E'.IsSpread →
      IsBoundedMap L E'.marks C' E'.map →
      (∀ z ∈ upperHalf \ E'.marks, fderivWithin ℝ E'.map upperHalf z 1 +
        E'.target.acs (E'.map z) (fderivWithin ℝ E'.map upperHalf z Complex.I) = 0) →
      (∀ i, E.closedPiece.motion.map q (E.point i) = E'.point i) →
      (∀ z ∈ upperHalf \ E.marks,
        nearby N E.target.acs (E.map z) (v z) = E'.map (E.closedPiece.motion.map q z)) →
      (operator P.marks P.weight P.boundary P.term).IsFredholm →
      Function.Surjective ((fderiv ℝ Φ ((ξ, q), t)).comp (.inl ℝ _ _)) → P.IsOnto := by
  obtain ⟨ρ₀, hρ₀, C₀, hC₀, hc⟩ := hN.exists_chart h𝒯 hL C
  obtain ⟨ε₁, hε₁, hv⟩ := exists_norm_lt_of_norm_lt (δ := δ) E.isMarking hδ.le
    (fun s => boundarySpace N E.target.acs (E.map s)) hρ₀
  obtain ⟨ε₂, hε₂, hm⟩ := hs.isMotion.exists_norm_slope_sub_le (κ := 1 / 2) (by norm_num)
  obtain ⟨l, hl, hlq⟩ := Gluing.exists_norm_discMotion_le (x := E.point)
    hs.radius_pos (inv_pos.2 hs.radius_pos)
  refine ⟨min (min ρ 1) (min (min ε₁ ε₂) (1 / (2 * (l + 1)))),
    lt_min (lt_min hΦ.pos one_pos) (lt_min (lt_min hε₁ hε₂) (by positivity)),
    fun E' C' t ξ q v ht hξq hvs hξ hE' hJ' hs' hu' hol hp hvu hfred hsurj => ?_⟩
  simp only [lt_min_iff] at hξq
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hξq
  have hq := norm_snd_le (ξ, q)
  obtain ⟨h6, h7⟩ := hm q (hq.trans h4.le)
  refine hΦ.isOnto_of_surjective h h𝒯 hN hE hE' hs hs' hδ hu hu' ht hJ' hol h1 (hq.trans_lt h2) h6
    h7 (fun z w => (hlq q z w).trans ?_) hp hvs hξ hvu (C₀ := C₀) (by linarith)
    (hv ξ v ((norm_fst_le (ξ, q)).trans_lt h3) hvs.continuousOn hξ) (fun x hx hxC => ?_) hfred hsurj
  · rw [lt_div_iff₀ (by positivity)] at h5
    gcongr
    nlinarith [norm_nonneg q]
  · obtain ⟨h8, h9, -, h10⟩ := hc _ hE x hx hxC
    exact ⟨h8, fun v v' hv hv' => (h9 v v' hv hv').2, h10⟩

end KnotContact

end
