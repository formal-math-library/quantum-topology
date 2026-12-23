/-
The angle of the closed manifold of a knot, squeezed to minus one on the first piece.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.ClosedSide
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.Squeeze

/-!
# The squeezed angle

On the first piece of the closed manifold of a knot the angle can be squeezed to `-1`, so that the
new map turns outside the piece.  Its fibres over `1` and `-1` are fibres of the angle.

## Main definitions and results

* `FurtherProofs.PropertyP.IsSqueezedAngle`
* `FurtherProofs.PropertyP.exists_isSqueezedAngle`
-/

noncomputable section

open Set Filter Function Topology Metric
open Canon Canon.Sutured GaugeAnalysis.KnotClosure
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {K : Canon.Knot} {F : SeifertSurface K.1}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}
  {L : _root_.Knot.Link (𝓡 3) SphereThree 1} (T : _root_.Knot.Tube L)

/-- The map `G` turns outside the cut of width `ε`, given by the height `h`.  It is the angle next
to the fibre over `1`, its fibre over `-1` is that of the angle at the half angle `q`, and on the
rest of the torus part it turns in proportion to the angle. -/
structure IsSqueezedAngle (E : Piece SphereThree) (φ : SphereThree → ℂ) (ε q : ℝ)
    (h : Closed T → ℝ) (G : Closed T → ℂ) : Prop where
  pos : 0 < ε
  mul_lt_four : ε * (1 + q ^ 2) < 4
  turnsOutside : TurnsOutside h G
  eq_cutHeight : ∀ x : exteriorInterior T, ε / 8 ≤ E.height x →
    h ((gluing T).inl x) = E.cutHeight φ ε x
  le_neg : ∀ x : exteriorInterior T, E.height x < ε / 8 → h ((gluing T).inl x) ≤ -(ε / 2)
  eventually_eq_neg : ∀ p ∉ range (gluing T).inl, h =ᶠ[𝓝 p] fun _ => -ε
  eventually_eq : ∀ p, closedAngle T φ p = 1 → G =ᶠ[𝓝 p] closedAngle T φ
  angle_eq_one : ∀ p, G p = 1 → closedAngle T φ p = 1
  eq_neg_one_iff : ∀ p, G p = -1 ↔ closedAngle T φ p = ofHalfAngle q
  exists_turn : ∀ p ∉ range (gluing T).inl, ∃ k > 0, ∀ v : EuclideanSpace ℝ (Fin 3),
    turnRate (fun _ => v) G p = k * turnRate (fun _ => v) (closedAngle T φ) p

/-- **The squeezed angle.** The first piece lies in the closed manifold of a knot as the side of a
height outside which a squeezed angle turns. -/
theorem exists_isSqueezedAngle (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    {g : ℕ} (hg : K.1.HasSeifertGenus g) (hF : F.HasGenus g) :
    ∃ (P : Piece SphereThree) (ε q : ℝ) (h : Closed T → ℝ) (G : Closed T → ℂ),
      (P.IsTaut ∧ IsConnected P.edge ∧ P.sutures.Nonempty ∧ P.filled = ∅) ∧
      IsSqueezedAngle T E φ ε q h G ∧
      IsMappedCopy P (exteriorInterior T) (gluing T).inl 1 h G := by
  obtain ⟨V, δ, hδ, hVs, hV⟩ := exists_outerField hX
  obtain ⟨ε, ⟨⟨P, hadm, hPh, hPs, -, htaut, hcon, hne, hfill⟩, hcross, hturn⟩, hε, hε5⟩ :=
    (((hX.eventually_exists_taut_unfilled hg hF).and
      (eventually_crossesEdge hX hδ hVs hV)).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 5 by norm_num))).exists
  have hmem := mem_exteriorInterior_iff T hX hT
  set ι := (gluing T).inl
  have hι : Injective ι := (gluing T).inl_injective
  have hιd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι := fun x =>
    (gluing T).isLocalDiffeomorphAt_inl (isSmooth_gluing T) x
  have hcut : Chartwise.IsCompactSide (E.cutHeight φ ε) := (hadm.2 ε ⟨hε, le_rfl⟩).1
  obtain ⟨h, hh, hin, hlow, hout⟩ := exists_closedHeight T hX hT hε
  have hside := isCompactSide_closedHeight T hX hε hcut hh hin hlow hout
  -- low points are outside the cut
  have hcl : ∀ x : exteriorInterior T, E.height x < ε / 8 → E.cutHeight φ ε x < 0 := fun x hx => by
    have h1 := (hmem x).1 x.2
    have h2 := cutGauge_le hX h1.le
    have h3 : 0 ≤ Piece.cutGauge φ x := Complex.normSq_nonneg _
    rw [Piece.cutHeight]
    nlinarith
  have hsign : ∀ x : exteriorInterior T, (0 ≤ h (ι x) ↔ 0 ≤ E.cutHeight φ ε x) ∧
      (h (ι x) ≤ 0 ↔ E.cutHeight φ ε x ≤ 0) ∧ (h (ι x) = 0 ↔ E.cutHeight φ ε x = 0) := fun x => by
    rcases le_or_gt (ε / 8) (E.height x) with h1 | h1
    · rw [hin x h1]
      exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
    · have h2 := hlow x h1
      have h3 := hcl x h1
      exact ⟨iff_of_false (by linarith) h3.not_ge, iff_of_true (by linarith) h3.le,
        iff_of_false (by linarith) h3.ne⟩
  have hrange : ∀ p, 0 ≤ h p → ∃ x, ι x = p := fun p hp => by
    by_contra hr
    have := (hout p hr).self_of_nhds
    linarith
  have hhigh : ∀ x : exteriorInterior T, 0 ≤ E.cutHeight φ ε x →
      ε / 8 < E.height x ∧ φ x ≠ 1 := fun x hx => by
    have h1 : ε ≤ Piece.cutGauge φ x * E.height x := sub_nonneg.1 hx
    have h2 := (hmem x).1 x.2
    have h3 := cutGauge_le hX h2.le
    refine ⟨by nlinarith, fun h4 => ?_⟩
    rw [Piece.cutGauge, h4, sub_self, map_zero, zero_mul] at h1
    linarith
  -- the field
  obtain ⟨X, hXs, hXV, hXt⟩ := exists_closedField T hX hT hVs
    (κ := min (ε / 8) (3 / 4)) (lt_min (by linarith) (by norm_num)) (min_le_right _ _)
  have hrate : ∀ x : exteriorInterior T, E.cutHeight φ ε x = 0 →
      rateAlong X h (ι x) = rateAlong V (E.cutHeight φ ε) x := fun x hx => by
    have h1 := (hhigh x hx.ge).1
    have h2 : h ∘ ι =ᶠ[𝓝 x] fun y : exteriorInterior T => E.cutHeight φ ε y := by
      filter_upwards [((E.isCompactSide.contMDiff.continuous.comp
        continuous_subtype_val).continuousAt.eventually_const_lt h1)] with y hy
      exact hin y hy.le
    have h3 := mfderiv_comp x (hh.mdifferentiableAt (by simp))
      ((hιd x).contMDiffAt.mdifferentiableAt (by simp))
    have h4 := mfderiv_comp x (hcut.contMDiff.mdifferentiableAt (by simp) (x := (x : SphereThree)))
      ((contMDiff_subtype_val (n := ∞) x).mdifferentiableAt (by simp))
    rw [Manifold.mfderiv_opens_subtype_val] at h4
    rw [rateAlong, hXV x ((min_le_left _ _).trans h1.le)]
    refine (DFunLike.congr_fun h3 (V x)).symm.trans ?_
    rw [h2.mfderiv_eq]
    exact DFunLike.congr_fun h4 (V x)
  obtain ⟨q, hq, hq4, hqs⟩ := exists_sutureAngle hε hε5
  set s : Closed T → ℝ := extend ι (fun x => E.cutSign φ x) 0
  have hs : ∀ x, s (ι x) = E.cutSign φ x := fun x => hι.extend_apply _ _ x
  obtain ⟨c, -, hc⟩ := hcross.rate_height
  obtain ⟨G, hG, hG1, hG2, hG3, hG4, hG5⟩ := exists_turnsOutside (s := s) (η := ε / 2) hside
    (contMDiff_closedAngle T hX hT) (norm_closedAngle T hX hT) hXs
    (fun p hp => by
      rw [hXt p fun x hx => ?_]
      · exact one_pos
      · exact hturn x ((hmem x).1 x.2).le ((hsign x).2.1.1 (by rwa [show ι x = p from hx])))
    (fun p hp => by
      obtain ⟨x, rfl⟩ := hrange p hp
      exact (hhigh x ((hsign x).1.1 hp)).2)
    (fun p hp => by
      obtain ⟨x, rfl⟩ := hrange p hp.ge
      have h1 := (hsign x).2.2.1 hp
      exact ⟨c x, (hc x h1).1, by rw [hrate x h1, hs]; exact (hc x h1).2⟩) hq.le
    (fun p hp => by
      obtain ⟨x, rfl⟩ := hrange p hp.ge
      have h1 := (hsign x).2.2.1 hp
      have h2 := hqs (φ x) (E.height x) (hX.isSheet.norm_eq_one _ ((hmem x).1 x.2).le)
        (hhigh x h1.ge).2 (sub_eq_zero.1 h1)
      rw [hs, Piece.cutSign, hX.sign_eq, mul_comm (Piece.cutGauge φ x)]
      exact h2) (half_pos hε)
  refine ⟨P, ε, q, h, G, ⟨htaut, hcon, hne, hfill⟩, ⟨hε, hq4, hG, hin, hlow, hout, hG1, hG2, hG3,
    fun p hp => hG5 p ?_⟩, ⟨fun x hx => ?_, hιd, hι, one_pow 2, fun x => ?_, fun x hx => ?_⟩⟩
  · rw [(hout p hp).self_of_nhds]
    linarith
  · have h1 : 0 ≤ E.cutHeight φ ε x := hPh ▸ hx
    rw [SetLike.mem_coe, hmem]
    have h2 : ε ≤ Piece.cutGauge φ x * E.height x := sub_nonneg.1 h1
    exact pos_of_mul_pos_right (hε.trans_le h2) (Complex.normSq_nonneg _)
  · rw [(hsign x).1, ← hPh]
    rfl
  · have h1 : E.cutHeight φ ε x = 0 := hPh ▸ hx
    rw [(hPs x hx).1, (hPs x hx).2, one_mul, ← hs]
    exact hG4 (ι x) ((hsign x).2.2.2 h1)

end FurtherProofs.PropertyP

end
