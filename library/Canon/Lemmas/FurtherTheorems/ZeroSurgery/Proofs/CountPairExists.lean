/-
Opposite sheets of large Euler characteristic exist.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CountBound
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.SameFilling

/-!
# Opposite sheets of large Euler characteristic exist

A taut piece with one filled suture, a class that vanishes there but not on the piece, and a filling
with onto germs has a pair of opposite sheets with copies of `R₊`, whose Euler characteristics add
up to at least that of the copies and the number of points on the sutures.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_isCountPair`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured
open FarFloer.FibredDetection
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ₀ φ : N → ℂ} {u o : N → ℝ} {e : N × ℝ → N} {δ ρ : ℝ} {k : ℕ}

/-- On the fibres of the band a map with copies of `R₊` climbs with them. -/
theorem apply_band_of_bandClimb (hδ : 0 ≤ δ) (he : P.IsBandChart δ e) (ho : P.IsSideChoice δ o)
    (hfib : ∀ x ∈ P.sutures, ∀ t ∈ Icc (-δ) δ, φ₀ (e (x, t)) = φ₀ x) (hρ : 0 < ρ)
    (hφ : ∀ x ∈ P.side, φ x = φ₀ x * (Circle.exp (2 * π * u x) : ℂ))
    (hu : ∀ x ∈ P.edge, u x = k * bandClimb ρ (o x) (P.sign x)) {y : N} (hy : y ∈ P.sutures)
    {t : ℝ} (ht : t ∈ Icc (-δ) δ) :
    φ (e (y, t)) = φ y * (Circle.exp (2 * π * (k * (bandClimb ρ (o y) t - o y))) : ℂ) := by
  have hE := he.mem_edge hy ht
  have h0 : bandClimb ρ (o y) 0 = o y := bandClimb_eq_self hρ _ (by rw [abs_zero]; positivity)
  rw [hφ _ (Piece.edge_subset_side hE), hu _ hE, hfib y hy t ht, he.sign y hy t ht,
    sideChoice_apply_band hδ he ho hy (mem_connectedComponentIn hy) ht,
    hφ y (Piece.edge_subset_side hy.1), hu y hy.1, hy.2, h0, mul_assoc (φ₀ y), ← Circle.coe_mul,
    ← Circle.exp_add]
  congr 3
  ring

/-- On the sutures it is the map itself. -/
theorem apply_suture_of_bandClimb (hδ : 0 ≤ δ) (ho : P.IsSideChoice δ o) (hρ : 0 < ρ)
    (hφ : ∀ x ∈ P.side, φ x = φ₀ x * (Circle.exp (2 * π * u x) : ℂ))
    (hu : ∀ x ∈ P.edge, u x = k * bandClimb ρ (o x) (P.sign x)) {y : N} (hy : y ∈ P.sutures) :
    φ y = φ₀ y := by
  have h0 : bandClimb ρ (o y) 0 = o y := bandClimb_eq_self hρ _ (by rw [abs_zero]; positivity)
  have h1 : Circle.exp (2 * π * (k * o y)) = 1 := by
    rcases ho.eq_zero_or_one hy.1 (by rwa [hy.2, abs_zero]) with h | h <;> rw [h]
    · simp
    · exact Circle.exp_eq_one.2 ⟨k, by push_cast; ring⟩
  rw [hφ y (Piece.edge_subset_side hy.1), hu y hy.1, hy.2, h0, h1, Circle.coe_one, mul_one]

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space N] [CompactSpace N]
  [SimplyConnectedSpace N] [IsManifold (𝓡 3) ∞ N] {ι : N → M} {γ : ℝ → M} {Q : Piece M}

/-- **A count pair.**  A taut piece with one filled suture and a class that vanishes there without
vanishing has a count pair whose class is not zero, with bands as narrow as one likes, if it has a
filling with onto germs and the fillings of the pieces that arise by normal sheets are taut. -/
theorem exists_isCountPair (oN : ManifoldOrientation (𝓡 3) N) (oM : ManifoldOrientation (𝓡 3) M)
    (hM : Chartwise.SpheresBoundBalls (univ : Set M)) (hP : P.IsTaut) (hE : IsConnected P.edge)
    (hf : IsConnected P.filled) (hoff : HasClassOffFilled P) (hQ : IsFilling ι γ P Q)
    (hI : Q.HasClassOutside) (hG : IsGermOnto Q.height Q.sign) (hclaim : Claim γ P)
    (hchild : ∀ φ P', P.IsSheet φ → P.MeetsEdge φ → P.HasNormalRim φ → P.HasBandRim φ →
      (∀ P', P.IsChild φ P' → P'.IsTaut) → (∀ P', P.IsChild φ P' → P'.sutures.Nonempty) →
      P.IsChild φ P' → Claim γ P') {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Ioc 0 r, ∃ o e k l φ ψ, IsCountPair P δ o e k l φ ψ ∧ ¬ IsNullSheet P φ := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hN := isOrientableManifold_of_manifoldOrientation oN
  obtain ⟨c, f, hc⟩ := exists_isOneCap hQ hf
  obtain ⟨Q', C, hs, hh, hQ', hC, hm₁, hm₂⟩ := exists_matched hQ hc
  replace hc := isOneCap_of_hasSameSets hs hc
  have hm : IsMatched ι P Q' c f C := ⟨hC, hm₁, hm₂⟩
  replace hI : Q'.HasClassOutside := by
    unfold Piece.HasClassOutside at hI ⊢
    rwa [hh]
  replace hG := isGermOnto_of_hasSameSets hs hG
  have hQt := hclaim ι Q' hQ' hI
  obtain ⟨r₀, hr₀, hcount⟩ := exists_eulerCharacteristic_le oN oM hM hQ' hc hm hf hI hG hQt
  obtain ⟨α, φ₁, u₁, δ₀, hb, hs₀, hφ₁, hαT, hχ⟩ := exists_isBasePair oM hQt hQ' hc hm hG hoff
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hδ₀ := hs₀.1
  obtain ⟨δ, hδ, ⟨hδr', hδr⟩, hδC⟩ : ∃ δ > 0, (δ ≤ r ∧ δ ≤ r₀) ∧ δ ≤ δ₀ / (2 * C) :=
    ⟨min (min r r₀) (δ₀ / (2 * C)), by positivity, le_min_iff.1 (min_le_left _ _),
      min_le_right _ _⟩
  -- the base sheet
  have hst : P.IsStraight φ₁ δ := isStraight_of_le
    ((isStraight_edgeMap hQ' hc hm hs₀).of_eqOn_edge hb.eqOn_edge) hδ hδC
  have hδ1 := hst.2.1
  obtain ⟨e, he, heC, hfib⟩ := exists_smoothChart hst
  have hS : EqOn φ₁ (edgeMap ι c α) P.sutures := fun x hx => hb.eqOn_edge hx.1
  have h0 := hasOneCurve_edgeMap hQ' hc (fun b w hw => (hb.cap b w hw).self_of_nhds) hb.hasOneCurve
  have hbase : IsBaseSheet P δ e φ₁ := by
    refine ⟨hφ₁, hst, he, hfib, (isTurningOnSutures_edgeMap hQ' hc hαT).congr hS, fun x hx => ?_,
      hasOneCurve_of_fibres he hfib (by positivity) (by linarith) ⟨fun b => ?_, fun b => ?_⟩⟩
    · have hSx : EqOn φ₁ (edgeMap ι c α) (connectedComponentIn P.sutures x) :=
        hS.mono (connectedComponentIn_subset _ _)
      obtain ⟨h1, h, θ, h2, h3, h4⟩ := turning_edgeMap hQ' hc hb.turning x hx
      exact ⟨fun h y hy => (hSx hy).trans (h1 (fun z hz => hSx hz ▸ h z hz) y hy),
        h, θ, h2, h3, fun t => (h4 t).trans (hSx (h.symm _).2).symm⟩
    · rw [show {x ∈ outerPart P 0 b | φ₁ x = 1} = {x ∈ outerPart P 0 b | edgeMap ι c α x = 1} from
        Set.ext fun x => and_congr_right fun hx => by rw [hb.eqOn_edge hx.1]]
      exact h0.isPreconnected b
    · rintro ⟨θ, hθ, hθe⟩
      exact h0.not_lift b ⟨θ, hθ, fun x hx => (hθe x hx).trans (hb.eqOn_edge hx.1)⟩
  -- the sides of the sutures
  obtain ⟨hQm, hQp⟩ := isGroupoidOnto_parts_of_isGermOnto Q' hG
  have hfs : ¬ P.HasFilledSphere := not_hasFilledSphere_of_filling oM hQ'
    (sphereFree_edge hb.isSheet hb.hasOneCurve fun b => by
      rw [outerPart_zero]
      cases b
      exacts [(hQm.isPathConnected (isPathConnected_side Q')).isConnected.isPreconnected,
        (hQp.isPathConnected (isPathConnected_side Q')).isConnected.isPreconnected])
  have htriv := Piece.noTrivialCircle_sutures_of_isEmpty_sphere hN hP fun x hx => ⟨fun g =>
    hP.not_hasClassOffFilled_of_sphere
      (Piece.nonempty_edge_homeomorph_sphere hP.spheresBoundBalls hx ⟨g⟩) hoff⟩
  obtain ⟨o, ho, -, hoP, hoM⟩ := Piece.exists_isSideChoice_away hN hfs hδ1
  have hoa : P.SidesAway o := by
    intro s x hx
    cases s
    exacts [hoM x hx, hoP x hx]
  have hne : P.sutures.Nonempty := hf.nonempty.mono P.filled_subset
  obtain ⟨k, φ, uφ, hk, hφ, huφ, hφu, hφe⟩ := hbase.exists_isCountSheet oN hP hE hne hfs htriv ho
    hoa hδ (by linarith) 1
  obtain ⟨l, ψ, uψ, hl, hψ, huψ, hψu, hψe⟩ := hbase.conj.exists_isCountSheet oN hP hE hne hfs htriv
    ho hoa (ρ := 2 * δ) (by positivity) le_rfl 1
  -- the count
  have hsC : Q'.IsStraight α (C * δ) := isStraight_of_le hs₀ (by positivity) (by
    rw [le_div_iff₀ (by positivity)] at hδC
    linarith)
  have hφχ := hcount δ ⟨hδ, hδr⟩ α φ₁ u₁ hb hsC o e φ uφ k δ ⟨hδ, by linarith⟩ hk ho hoa hφ huφ hφu
    hφe fun P' => hchild φ P' hφ.isSheet hφ.meetsEdge hφ.hasNormalRim hφ.isNormal.hasBandRim
      hφ.isTaut_child hφ.nonempty_sutures_child
  have hψχ := hcount δ ⟨hδ, hδr⟩ _ _ _ hb.conj (isStraight_conj hsC) o e ψ uψ l (2 * δ)
    ⟨by positivity, le_rfl⟩ hl ho hoa hψ huψ hψu hψe
    fun P' => hchild ψ P' hψ.isSheet hψ.meetsEdge hψ.hasNormalRim hψ.isNormal.hasBandRim
      hψ.isTaut_child hψ.nonempty_sutures_child
  have hcard : (P.rim φ ∩ P.sutures).ncard = (Q'.rim α ∩ Q'.sutures).ncard := by
    have hφS (x) (hx : x ∈ P.sutures) : φ x = edgeMap ι c α x :=
      (apply_suture_of_bandClimb hδ.le ho hδ hφu hφe hx).trans (hS hx)
    rw [← ((continuousOn_injOn_side hQ').2.mono fun x hx =>
      Piece.edge_subset_side hx.1.1 : InjOn ι (P.rim φ ∩ P.sutures)).ncard_image]
    congr 1
    ext y
    constructor
    · rintro ⟨x, ⟨⟨hxE, hx1⟩, hxS⟩, rfl⟩
      rw [hφS x hxS] at hx1
      have hxC : x ∈ coreEdge P c := by
        refine ⟨hxE, fun ⟨⟨z, t⟩, ⟨_, ht⟩, hzt⟩ => ?_⟩
        rw [← hzt, edgeMap_annulus ht] at hx1
        norm_num at hx1
      rw [edgeMap_of_mem hxC] at hx1
      have hxQ := (hc.image_sutures_diff_filled hQ').le
        (mem_image_of_mem ι (hc.sutures_diff_filled.ge ⟨hxC, hxS.2⟩))
      exact ⟨⟨hxQ.1, hx1⟩, hxQ⟩
    · rintro ⟨⟨-, hy1⟩, hyS⟩
      obtain ⟨x, hx, rfl⟩ := (hc.image_sutures_diff_filled hQ').ge hyS
      refine ⟨x, ⟨⟨hx.1.1, ?_⟩, hx.1⟩, rfl⟩
      rw [hφS x hx.1, edgeMap_of_mem (hc.sutures_diff_filled.le hx).1, hy1]
  have hsheet : Q'.sheet (fun x => starRingEnd ℂ (α x)) = Q'.sheet α := Set.ext fun x =>
    and_congr_right fun _ => by
      rw [← map_one (starRingEnd ℂ), (starRingEnd ℂ).injective.eq_iff, map_one]
  rw [hsheet] at hψχ
  refine ⟨δ, ⟨hδ, hδr'⟩, o, e, k, l, φ, ψ, ⟨hφ, hψ, ho, hoa, hfs, hk, hl, ⟨fun x => uφ x + uψ x,
    huφ.add huψ, fun x hx => ?_, fun x hx => congrArg₂ (· + ·) (hφe x hx) (hψe x hx)⟩, heC,
    fun y hy t ht => apply_band_of_bandClimb hδ.le he ho hfib hδ hφu hφe hy ht,
    fun y hy t ht => apply_band_of_bandClimb hδ.le he ho hbase.conj.fibres (by positivity) hψu hψe
      hy ht, ?_, ?_⟩, ?_⟩
  · have h1 : starRingEnd ℂ (ψ x) = φ₁ x * (Circle.exp (-(2 * π * uψ x)) : ℂ) := by
      rw [hψu x hx, map_mul (starRingEnd ℂ), Complex.conj_conj, Circle.exp_neg,
        Circle.coe_inv_eq_conj]
    rw [hφu x hx, h1, mul_assoc (φ₁ x), ← Circle.coe_mul, ← Circle.exp_add]
    congr 3
    ring
  · rw [hcard]
    exact (Int.even_coe_nat _).1 ⟨_, by rw [← hχ, two_mul]⟩
  · rw [hcard, ← hχ]
    linarith
  · rintro ⟨θ, hθ, hθφ⟩
    have hsub : outerPart P (δ / 4) true ⊆ P.side := fun x hx => Piece.edge_subset_side hx.1
    refine hbase.hasOneCurve.not_lift true ⟨fun x => θ x - 2 * π * uφ x,
      (hθ.sub (continuousOn_const.mul huφ)).mono hsub, fun x hx => ?_⟩
    rw [Circle.exp_sub, Circle.coe_div, Circle.coe_exp, hθφ x (hsub hx), hφu x (hsub hx),
      mul_div_cancel_right₀ _ (Circle.coe_ne_zero _)]

end FurtherTheorems.ZeroSurgery
