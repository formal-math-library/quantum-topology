/-
A saddle from the twisted fused knots to the twisted cut knot.
-/
import Canon.Lemmas.Knot.SphereCarrier
import Canon.Lemmas.FurtherProofs.HaydenSundberg.BandCut.Proofs.CutRounded
import Canon.Lemmas.FurtherProofs.HaydenSundberg.BandCut.Proofs.CutWindow
import Canon.Lemmas.FurtherProofs.HaydenSundberg.MovedWindow

/-!
# The saddle of the twisted fused knots

The window in which the band of the fused knot is cut is away from the rings.  So the twists at the
rings keep it, and there is a saddle from the twisted fused knot to the twisted cut knot.

## Main results

* `FurtherProofs.HaydenSundberg.exists_isSaddleStep_twisted`.
-/

noncomputable section

open Set Knot Knot.PolygonChain Diagram FarFloer.HaydenSundberg
open TopologicalFour.BallSurfaces hiding point
open scoped Manifold ContDiff

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### Tops of one band -/

section

variable {n m m' : ℕ} {c : ℝ} {L : Link (𝓡 3) E3 n} {T : Link (𝓡 3) E3 m}

/-- A top of a band with its components in another order is a top of the band. -/
theorem isWindowTop_sublink (hT : IsWindowTop L c T) (σ : Fin m' ≃ Fin m) :
    IsWindowTop L c (T.sublink σ.toEmbedding) where
  mem_carrier x := by
    rw [← hT.mem_carrier, Link.mem_carrier, Link.mem_carrier]
    exact σ.exists_congr_left.trans (exists_congr fun i => by simp)
  outside k s i θ h := hT.outside (σ k) s i θ h
  inside k s := hT.inside (σ k) s

/-- Two tops of one band are the same oriented link, up to the order of the components. -/
theorem exists_isotopicB_of_isWindowTop {T' : Link (𝓡 3) E3 m'} (hL : IsBandWindow L c)
    (hT : IsWindowTop L c T) (hT' : IsWindowTop L c T') :
    ∃ σ : Fin m' ≃ Fin m, (T.sublink σ.toEmbedding).IsotopicB T' := by
  have hc : T.carrier = T'.carrier :=
    Set.ext fun x => (hT.mem_carrier x).trans (hT'.mem_carrier x).symm
  obtain rfl := Link.eq_of_carrier_eq T T' hc
  refine Link.equivalent_of_carrier_eq T T' hc fun i => ?_
  have hx := (hT'.mem_carrier _).1 (T'.apply_mem_carrier i 0)
  obtain ⟨j, t, hj⟩ := mem_iUnion.1 ((hT.mem_carrier _).2 hx)
  refine ⟨j, 0, t, hj.symm, ?_⟩
  have key : ∀ v : E3, (∃ a : ℝ, 0 < a ∧ deriv (T' i) 0 = a • v) →
      (∃ b : ℝ, 0 < b ∧ deriv (T j) t = b • v) →
        ∃ c : ℝ, 0 < c ∧ deriv (T' i) 0 = c • deriv (T j) t := by
    rintro v ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    exact ⟨a / b, by positivity, by rw [h, h', smul_smul, div_mul_cancel₀ _ hb.ne']⟩
  by_cases hin : |T' i 0 0| < 1 ∧ |T' i 0 1| < 1
  · refine key _ (hT'.inside i 0 hin.1 hin.2) ?_
    rw [← hj] at hin ⊢
    exact hT.inside j t hin.1 hin.2
  · have hout : c < |T' i 0 0| ∨ 3 / 5 < |T' i 0 1| := by
      by_contra! hle
      exact hin ⟨hle.1.trans_lt hL.c_lt, by linarith [hle.2]⟩
    obtain ⟨k, θ, hk⟩ := mem_iUnion.1
      ((hL.mem_windowCarrier_iff_of_outside (p := (T' i 0, 1)) hout).1 hx)
    exact key _ (hT'.outside i 0 k θ hk.symm hout)
      (hT.outside j t k θ (hj.trans hk.symm) (by rwa [hj]))

end

/-! ### The rings -/

/-- The cylinders of the rings are higher than the knot near the window and not over it. -/
theorem ringSite_misses (i : Fin 4) {p : ℂ × ℝ} (hp : p ∈ twistCylinder) : 1 ≤ ringSite i p 2 ∧
    (1 + 1 / 64 < |windowCoord cutWindow (ringSite i p 0, ringSite i p 1) 0| ∨
      3 / 2 + 1 / 64 < |windowCoord cutWindow (ringSite i p 0, ringSite i p 1) 1|) := by
  obtain ⟨e0, e1⟩ := windowCoord_cutWindow (ringSite i p 0, ringSite i p 1)
  have h1 : p.1.re ^ 2 + p.1.im ^ 2 ≤ 1 := by
    have h := pow_le_one₀ (n := 2) (norm_nonneg _) (mem_closedBall_zero_iff.1 hp.1)
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    linarith
  have h2 := hp.2.1
  rw [e0, e1]
  constructor
  · fin_cases i <;> simp [ringSite, flatSite, ringCentre] <;> linarith
  · by_contra! h
    rw [abs_le, abs_le] at h
    fin_cases i <;> simp [ringSite, flatSite, ringCentre, ringRadius] at h
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith

/-- The points at the height of the window do not move under the twists. -/
theorem twist_ringSite_of_eq_zero (t : Fin 4 → ℤ) {x : E3} (hx : x 2 = 0) :
    twist ringSite t x = x := by
  refine twist_of_notMem t fun i hi => ?_
  obtain ⟨p, hp, rfl⟩ := hi
  linarith [(ringSite_misses i hp).1]

/-- No point comes to lie over the window. -/
theorem twist_ringSite_of_window (t : Fin 4 → ℤ) {x : E3}
    (h0 : |windowCoord cutWindow (twist ringSite t x 0, twist ringSite t x 1) 0| ≤ 1 + 1 / 64)
    (h1 : |windowCoord cutWindow (twist ringSite t x 0, twist ringSite t x 1) 1| ≤
      3 / 2 + 1 / 64) : twist ringSite t x = x := by
  rcases exists_mem_twistCylinder_or ringSite x with ⟨i, p, hp, rfl⟩ | h
  · rw [isTwistSites_ringSite.twist_apply t i hp] at h0 h1
    rcases (ringSite_misses i ((discTwist_mem_twistCylinder_iff _).2 hp)).2 with h | h
    · exact absurd h0 h.not_ge
    · exact absurd h1 h.not_ge
  · exact twist_of_notMem t h

/-- The twists as seen from the window. -/
def windowTwist (t : Fin 4 → ℤ) (x : E3) : E3 :=
  (windowPlacement cutWindow 0).symm (twist ringSite t (windowPlacement cutWindow 0 x))

/-- No point comes to lie over the window. -/
theorem windowTwist_eq_self (t : Fin 4 → ℤ) {x : E3} (h0 : |windowTwist t x 0| ≤ 1 + 1 / 64)
    (h1 : |windowTwist t x 1| ≤ 3 / 2 + 1 / 64) : windowTwist t x = x := by
  obtain ⟨e0, e1⟩ := symm_windowPlacement_apply (e := cutWindow) (z := 0)
    (twist ringSite t (windowPlacement cutWindow 0 x))
  rw [windowTwist, e0] at h0
  rw [windowTwist, e1] at h1
  rw [windowTwist, twist_ringSite_of_window t h0 h1]
  exact (windowPlacement cutWindow 0).symm_apply_apply x

theorem keepsWindow_windowTwist (t : Fin 4 → ℤ) {n : ℕ} (L : Link (𝓡 3) E3 n) :
    KeepsWindow (windowTwist t) L where
  apply_eq x hx _ _ := by
    rw [windowTwist, twist_ringSite_of_eq_zero t (by rw [windowPlacement_apply_two, hx, add_zero])]
    exact (windowPlacement cutWindow 0).symm_apply_apply x
  mem x _ h0 h1 := by
    have h := windowTwist_eq_self t (h0.trans (by norm_num)) (h1.trans (by norm_num))
    rw [h] at h0 h1
    exact ⟨h0, h1⟩

/-- A link in the class of the polygons of the cut knot avoids the rings. -/
theorem disjoint_twistCircles_of_isRoundedWithin {L : Link (𝓡 3) E3 2}
    (h : IsRoundedWithin (twistCircles ringSite)ᶜ (polyLink 2 1 cutPolygons) L) :
    Disjoint L.carrier (twistCircles ringSite) := by
  obtain ⟨F, -, h0, -, hF⟩ := h.isotopicWithin isOpen_compl_ringSite
    (isValid_cutPolygons.embedded one_pos rfl)
    (carrier_subset_compl_ringSite 2 (by decide +kernel)) h
  refine disjoint_left.2 fun x hx => ?_
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
  exact h0 ▸ hF 0 i t

/-- **The saddle of the twisted fused knots**, along a band in a window. -/
theorem exists_isSaddleStep_twisted (t : Fin 4 → ℤ) :
    ∃ (X Y : Σ P : PD, P.Orientation) (F : Frame X) (G : Frame Y) (E : LinkCobordism F.link G.link)
      (s : MovieStep X Y) (W : Link (𝓡 3) E3 1) (L : Link (𝓡 3) E3 2)
      (hL : Disjoint L.carrier (twistCircles ringSite)) (ρ : Fin 1 ≃ Fin F.n)
      (σ : Fin 2 ≃ Fin G.n), s.kind = .saddle ∧ IsSaddleStep F G E s ∧ IsBandWindow W (1 / 2) ∧
        (∀ x τ, (x, τ) ∈ E.carrier ↔
          ((windowPlacement cutWindow 0).symm x, τ) ∈ windowCarrier W (1 / 2)) ∧
        IsRoundedWithin (twistCircles ringSite)ᶜ (polyLink 2 1 cutPolygons) L ∧
        (twistedLink isTwistSites_ringSite disjoint_ringedKnot t).IsotopicB
          (F.link.sublink ρ.toEmbedding) ∧
        (twistedLink isTwistSites_ringSite hL t).IsotopicB (G.link.sublink σ.toEmbedding) := by
  obtain ⟨L₀, hL₀, hK⟩ := hasStrands_ringedKnot.exists_isBandWindow
  obtain ⟨m, T₀, hT₀⟩ := hL₀.exists_isWindowTop
  obtain ⟨σ₀, hσ₀⟩ := (isCut_placedLink hL₀ hT₀ hK).exists_isRoundedWithin
  have hL := disjoint_twistCircles_of_isRoundedWithin hσ₀
  have hT₁ := isWindowTop_sublink hT₀ σ₀
  -- the twisted window
  have key : ∀ x, windowPlacement cutWindow.symm (-0) (twist ringSite t (windowPlacement cutWindow 0
      x)) = windowTwist t x := fun x => windowPlacement_symm_apply _
  have hL' : ∀ i s, placedLink cutWindow.symm (-0)
      (twistedLink isTwistSites_ringSite disjoint_ringedKnot t) i s = windowTwist t (L₀ i s) :=
    fun i s => by rw [placedLink_apply, twistedLink_apply, hK, key]
  have hT' : ∀ i s, placedLink cutWindow.symm (-0) (twistedLink isTwistSites_ringSite hL t) i s =
      windowTwist t (T₀.sublink σ₀.toEmbedding i s) := fun i s => key _
  have hkeep := keepsWindow_windowTwist t L₀
  have hinj : Function.Injective (windowTwist t) := fun x y h =>
    (windowPlacement cutWindow 0).injective (isTwistSites_ringSite.injective_twist t
      ((windowPlacement cutWindow 0).symm.injective h))
  have hd : ∀ i s, DifferentiableAt ℝ (windowTwist t) (L₀ i s) := fun i s => by
    have h := isTwistSites_ringSite.contMDiffAt_twist t
      (notMem_twistCircles disjoint_ringedKnot i s)
    rw [hK] at h
    exact ((windowPlacement cutWindow 0).symm.contMDiff.contMDiffAt.comp _ (h.comp _
      (windowPlacement cutWindow 0).contMDiff.contMDiffAt)).contDiffAt.differentiableAt (by simp)
  have hW := isBandWindow_map hkeep hL₀ hL'
  have hWT := isWindowTop_map hkeep hL₀ hL' hinj hd hT₁ hT'
  obtain ⟨L'', T'', hLL, hTT, ⟨D, hD⟩, hW'', hWT''⟩ :=
    exists_isProjectionOf_isBandWindow hW hWT (ε := 1 / 64) (by norm_num) (by
      intro x hx h0 h1
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
      obtain rfl := Subsingleton.elim i 0
      have e := hL' 0 s
      rw [e] at h0 h1 ⊢
      have hfix := windowTwist_eq_self t h0 h1
      rw [hfix] at h0 h1 ⊢
      have h2 := symm_windowPlacement_apply (e := cutWindow) (z := 0) (ringedKnot 0 s)
      rw [hK, Diffeomorph.symm_apply_apply, ← hK] at h2
      rw [h2.1] at h0
      rw [h2.2] at h1
      obtain ⟨_, _, _, _, _, h3, -⟩ := exists_row (h0.trans (by norm_num)) (h1.trans (by norm_num))
      rw [hK] at h3
      have := congrArg (· 2) h3
      rw [windowPlacement_apply_two] at this
      simpa using this)
  -- the frames
  obtain ⟨D', hD'⟩ := (exists_isProjectionOf_placedLink_iff cutWindow 0 L'').2 ⟨D, hD⟩
  obtain ⟨Q, o, comp, par, hm⟩ := PD.exists_presents D'
  let F : Frame ⟨Q, o⟩ := ⟨1, placedLink cutWindow 0 L'', D', hD', comp, par, hm,
    (Finite.equivFinOfCardEq hm.2.2.2.2.2.2.symm).symm⟩
  obtain ⟨Y, G, E, s, hk, hs, hE, ⟨K, hKW, hG⟩, -⟩ :=
    hW''.exists_saddle F cutWindow 0 (placedLink_apply _ _ _)
  obtain ⟨σ, hσ⟩ := exists_isotopicB_of_isWindowTop hW'' hKW hWT''
  have back : ∀ {n : ℕ} (J : Link (𝓡 3) E3 n),
      placedLink cutWindow 0 (placedLink cutWindow.symm (-0) J) = J := fun J =>
    Link.ext fun i s => by
      rw [placedLink_apply, placedLink_apply, windowPlacement_symm_apply]
      exact (windowPlacement cutWindow 0).apply_symm_apply _
  refine ⟨_, Y, F, G, E, s, _, _, hL, Equiv.refl _, σ, hk, hs, hW'', hE, hσ₀, ?_, ?_⟩
  · exact back (twistedLink isTwistSites_ringSite disjoint_ringedKnot t) ▸ hLL.map _ _ _ _
  · have h : (twistedLink isTwistSites_ringSite hL t).IsotopicB (placedLink cutWindow 0 T'') :=
      back (twistedLink isTwistSites_ringSite hL t) ▸ hTT.map _ _ _ _
    have h' : (placedLink cutWindow 0 (K.sublink σ.toEmbedding)).IsotopicB
      (placedLink cutWindow 0 T'') := hσ.map _ _ _ _
    refine h.trans (h'.symm.trans (.of_eq (Link.ext fun i s => ?_)))
    exact (hG _ _).symm

end FurtherProofs.HaydenSundberg

end
