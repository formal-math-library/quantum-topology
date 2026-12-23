/-
Step sheets with copies of the positive part at given places of the bands.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.ProductRim
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CountPair
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.MovedCopies

/-!
# Step sheets with copies at given places

A sheet that turns on the sutures, is constant on the fibres of the band and has one curve in each
part of the edge off it, gives with sufficiently many copies of `R₊`, put at given places of the
bands, a sheet with taut children.

## Main definitions

* `FurtherTheorems.ZeroSurgery.IsBaseSheet`

## Main results

* `FurtherTheorems.ZeroSurgery.IsBaseSheet.conj`
* `FurtherTheorems.ZeroSurgery.IsBaseSheet.exists_isCountSheet`
-/

noncomputable section

open Set Function Real Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A sheet that turns on the sutures, is constant on the fibres of the band and has one curve in
each part of the edge off it. -/
structure IsBaseSheet (P : Piece N) (δ : ℝ) (e : N × ℝ → N) (φ₀ : N → ℂ) : Prop where
  isSheet : P.IsSheet φ₀
  isStraight : P.IsStraight φ₀ δ
  chart : P.IsBandChart δ e
  fibres : ∀ x ∈ P.sutures, ∀ t ∈ Icc (-δ) δ, φ₀ (e (x, t)) = φ₀ x
  isTurningOnSutures : P.IsTurningOnSutures φ₀
  turning : ∀ x ∈ P.sutures, ((∀ y ∈ connectedComponentIn P.sutures x, φ₀ y ≠ 1) →
      ∀ y ∈ connectedComponentIn P.sutures x, φ₀ y = -1) ∧
    ∃ (c : connectedComponentIn P.sutures x ≃ₜ Circle) (θ : ℝ → ℝ), Continuous θ ∧ Monotone θ ∧
      ∀ t, (Circle.exp (θ t) : ℂ) = φ₀ (c.symm (Circle.exp t))
  hasOneCurve : HasOneCurve P (δ / 4) φ₀

variable {P : Piece N} {φ₀ φ : N → ℂ} {δ w ρ : ℝ} {o : N → ℝ} {e : N × ℝ → N} {k : ℕ}

/-- A map constant on the fibres of a band is so on those of a narrower one. -/
theorem isStraight_of_le (hs : P.IsStraight φ₀ δ) (hw : 0 < w) (hwδ : w ≤ δ) :
    P.IsStraight φ₀ w := by
  obtain ⟨-, hδ1, U, E, hU, hSU, hE, hbij, hfib⟩ := hs
  have hI : Icc (-w) w ⊆ Icc (-δ) δ := Icc_subset_Icc (neg_le_neg hwδ) hwδ
  refine ⟨hw, hwδ.trans hδ1, U, E, hU, hSU, hE, ?_, fun x hx t ht => hfib x hx t (hI ht)⟩
  convert hbij.subset_right (r := {x | P.height x = 0 ∧ |P.sign x| ≤ w})
    fun x hx => ⟨hx.1, hx.2.trans hwδ⟩ using 1
  ext ⟨y, t⟩
  refine ⟨fun ⟨hy, ht⟩ => ?_, fun ⟨⟨hy, ht⟩, hz⟩ => ⟨hy, abs_le.1 ?_⟩⟩
  · exact ⟨⟨hy, hI ht⟩, (hbij.mapsTo (mk_mem_prod hy (hI ht))).1, by
      rw [(hfib y hy t (hI ht)).1]
      exact abs_le.2 ht⟩
  · rw [← (hfib y hy t ht).1]
    exact hz.2

/-- The conjugate has one curve where the map has. -/
theorem HasOneCurve.conj {r : ℝ} (h : HasOneCurve P r φ₀) :
    HasOneCurve P r fun x => starRingEnd ℂ (φ₀ x) := by
  have h1 (z : ℂ) : starRingEnd ℂ z = 1 ↔ z = 1 := by
    rw [← map_one (starRingEnd ℂ), (starRingEnd ℂ).injective.eq_iff, map_one]
  refine ⟨fun b => by simpa only [h1] using h.isPreconnected b, fun b ⟨θ, hθ, hθe⟩ =>
    h.not_lift b ⟨fun x => -θ x, hθ.neg, fun x hx => ?_⟩⟩
  rw [Circle.exp_neg, Circle.coe_inv_eq_conj, hθe x hx, Complex.conj_conj]

/-- The conjugate of a map constant on the fibres of a band is so. -/
theorem isStraight_conj (hs : P.IsStraight φ₀ δ) :
    P.IsStraight (fun x => starRingEnd ℂ (φ₀ x)) δ := by
  obtain ⟨h0, h1, U, E, hU, hSU, hE, hbij, hfib⟩ := hs
  exact ⟨h0, h1, U, E, hU, hSU, hE, hbij, fun x hx t ht =>
    ⟨(hfib x hx t ht).1, congrArg (starRingEnd ℂ) (hfib x hx t ht).2⟩⟩

/-- The conjugate of a map that turns in one direction along the sutures does so. -/
theorem turning_conj (h : ∀ x ∈ P.sutures,
      ((∀ y ∈ connectedComponentIn P.sutures x, φ₀ y ≠ 1) →
        ∀ y ∈ connectedComponentIn P.sutures x, φ₀ y = -1) ∧
      ∃ (c : connectedComponentIn P.sutures x ≃ₜ Circle) (θ : ℝ → ℝ), Continuous θ ∧ Monotone θ ∧
        ∀ t, (Circle.exp (θ t) : ℂ) = φ₀ (c.symm (Circle.exp t))) :
    ∀ x ∈ P.sutures, ((∀ y ∈ connectedComponentIn P.sutures x, starRingEnd ℂ (φ₀ y) ≠ 1) →
        ∀ y ∈ connectedComponentIn P.sutures x, starRingEnd ℂ (φ₀ y) = -1) ∧
      ∃ (c : connectedComponentIn P.sutures x ≃ₜ Circle) (θ : ℝ → ℝ), Continuous θ ∧ Monotone θ ∧
        ∀ t, (Circle.exp (θ t) : ℂ) = starRingEnd ℂ (φ₀ (c.symm (Circle.exp t))) := by
  refine fun x hx => ⟨fun hn y hy => ?_, ?_⟩
  · rw [(h x hx).1 (fun z hz h1 => hn z hz (by rw [h1, map_one])) y hy]
    simp
  · obtain ⟨c, θ, hθ, hm, hθe⟩ := (h x hx).2
    refine ⟨c.trans ⟨Equiv.inv Circle, continuous_inv, continuous_inv⟩, fun t => -θ (-t),
      (hθ.comp continuous_neg).neg, fun s t hst => neg_le_neg (hm (neg_le_neg hst)), fun t => ?_⟩
    rw [Circle.exp_neg, Circle.coe_inv_eq_conj, hθe, Circle.exp_neg]
    rfl

/-- The conjugate of a base sheet is one. -/
theorem IsBaseSheet.conj (h : IsBaseSheet P δ e φ₀) :
    IsBaseSheet P δ e fun x => starRingEnd ℂ (φ₀ x) := by
  have h1 (z : ℂ) : starRingEnd ℂ z = 1 ↔ z = 1 := by
    rw [← map_one (starRingEnd ℂ), (starRingEnd ℂ).injective.eq_iff, map_one]
  refine ⟨h.isSheet.conj, isStraight_conj h.isStraight, h.chart,
    fun x hx t ht => by rw [h.fibres x hx t ht], fun x hx => ?_, turning_conj h.turning,
    h.hasOneCurve.conj⟩
  refine (h.isTurningOnSutures x hx).imp (fun hn y hy => (h1 _).not.2 (hn y hy)) ?_
  rintro ⟨c, θ, hθ, hθe, hθ1⟩
  refine ⟨c, fun t => -θ t, hθ.neg, fun t => ?_, fun s t hst hs =>
    hθ1 s t (neg_injective hst) ((h1 _).1 hs)⟩
  rw [Circle.exp_neg, Circle.coe_inv_eq_conj, hθe]

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- With copies of `R₊` a base sheet keeps its position on the edge. -/
theorem IsBaseSheet.facts (h : IsBaseSheet P δ e φ₀) (hN : IsOrientableManifold 3 N)
    (hs : ¬ P.HasFilledSphere)
    (htriv : NoTrivialCircle (P.edge \ P.filled) (P.sutures \ P.filled))
    (ho : P.IsSideChoice δ o) (hoa : P.SidesAway o) (hφ : P.IsSheet φ)
    (hsh : P.IsShifted φ₀ (δ / 4) o k φ) :
    P.IsBanded δ o e φ ∧ HasOneCurve P (δ / 4) φ ∧ ¬ P.HasTrivialCircle (P.rim φ) ∧
      P.IsNormal φ ∧ P.HasNormalRim φ := by
  have hδ := h.isStraight.1
  have ho' : P.IsSideChoice (δ / 4) o := ⟨ho.contMDiff, ho.mem_Icc, fun x hx h' =>
    ho.eventually_eq x hx (h'.trans (by linarith))⟩
  obtain ⟨hb, hc⟩ := isBanded_of_isShifted h.isStraight.2.1 h.chart ho h.turning h.fibres
    h.hasOneCurve hφ ⟨by positivity, le_rfl⟩ hsh
  have ht := hb.not_hasTrivialCircle hN hφ ho hoa hs
  exact ⟨hb, hc, ht, hb.isNormal hN hφ ho hoa, (hsh.isTurningOnSutures ho' (by positivity)
    h.isTurningOnSutures).hasNormalRim hφ ht htriv (hb.hasCoherentRim hN hφ ho hoa)⟩

/-- A base sheet with enough copies of `R₊`, put at given places of the bands. -/
theorem IsBaseSheet.exists_isCountSheet [SimplyConnectedSpace N] (O : ManifoldOrientation (𝓡 3) N)
    (h : IsBaseSheet P δ e φ₀) (hP : P.IsTaut) (hE : IsConnected P.edge) (hne : P.sutures.Nonempty)
    (hs : ¬ P.HasFilledSphere)
    (htriv : NoTrivialCircle (P.edge \ P.filled) (P.sutures \ P.filled))
    (ho : P.IsSideChoice δ o) (hoa : P.SidesAway o) (hρ : 0 < ρ) (hρδ : ρ ≤ 2 * δ) (k₀ : ℕ) :
    ∃ k φ u, k₀ ≤ k ∧ IsCountSheet P δ o e φ ∧ ContinuousOn u P.side ∧
      (∀ x ∈ P.side, φ x = φ₀ x * (Circle.exp (2 * π * u x) : ℂ)) ∧
      ∀ x ∈ P.edge, u x = k * bandClimb ρ (o x) (P.sign x) := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hN := isOrientableManifold_of_manifoldOrientation O
  have hδ := h.isStraight.1
  have ho' : P.IsSideChoice (δ / 4) o := ⟨ho.contMDiff, ho.mem_Icc, fun x hx h' =>
    ho.eventually_eq x hx (h'.trans (by linarith))⟩
  obtain ⟨k, φ₁, hk, hφ₁, hstep⟩ := Piece.exists_isStepSheet hN hP hE.isPreconnected h.isSheet
    (isStraight_of_le h.isStraight (w := δ / 4) (by positivity) (by linarith)) ho' k₀
    fun k _ φ hφ hsh => (h.facts hN hs htriv ho hoa hφ hsh).2.2.1
  obtain ⟨-, -, -, hn₁, hr₁⟩ := h.facts hN hs htriv ho hoa hφ₁.isSheet hφ₁.isShifted
  have hgood : IsGoodSheet P φ₁ :=
    ⟨hφ₁.isSheet, hstep.1, hr₁, hn₁.hasBandRim, .inl ⟨hstep, hn₁, hne⟩⟩
  obtain ⟨φ, u, hmv, -, hu, hφu, hue⟩ := exists_movedCopies h.isSheet h.isStraight ho hφ₁.isSheet
    hφ₁.isShifted ⟨by positivity, by linarith⟩ hρ (by linarith)
  obtain ⟨hb, hc, ht, hn, hr⟩ := h.facts hN hs htriv ho hoa hmv.isSheet
    (isShifted_of_bandClimb hρ (by linarith) hu hφu hue)
  obtain ⟨ε, hε⟩ := hφ₁.isSheet.exists_isAdmissibleWidth one_pos
  have hchild (P') (hP' : P.IsChild φ P') : ∃ (E : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (R : Piece N),
      P.IsChild φ₁ R ∧ (P'.comap E).HasSameSets R := by
    obtain ⟨E, R, hR, hsets⟩ := hmv.exists_child P' hP' ε hε.2
    exact ⟨E, R, ⟨ε, hR⟩, hsets⟩
  refine ⟨k, φ, u, hk, ⟨hmv.isSheet, hmv.meetsEdge hstep.1, ?_, hb, hc, ht, hn, hr,
    fun P' hP' => ?_, fun P' hP' => ?_⟩, hu, hφu, hue⟩
  · obtain ⟨E, -, hE'⟩ := hmv.exists_motion
    exact hφ₁.sphereFree.of_homeomorph (E.toHomeomorph.subtype fun x => by rw [← hE']; rfl).symm
  · obtain ⟨E, R, hR, hsets⟩ := hchild P' hP'
    have := (hsets.symm.isTaut (hgood.isTaut_child O hP hE hR)).comap E.symm
    rwa [Piece.comap_comap_symm] at this
  · obtain ⟨E, R, hR, hsets⟩ := hchild P' hP'
    obtain ⟨x, hx⟩ := hgood.sutures_nonempty_child O hP hE hR
    rw [hsets.sutures_eq, Piece.comap_sutures] at hx
    exact ⟨_, hx⟩

end FurtherTheorems.ZeroSurgery
