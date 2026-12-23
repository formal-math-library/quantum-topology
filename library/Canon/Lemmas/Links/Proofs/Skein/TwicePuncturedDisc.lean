/-
The two versions of the twice-punctured disc and their orientations.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.RadialShell
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDiscTrace
import Canon.Skein.TwicePuncturedDisc.Orientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The orientation of the twice-punctured disc, in two versions

`Canon.Skein.twicePuncturedDisc` is the open disc of radius `4` in the plane of pairs of real
numbers without the two points `(±2, 0)`.  `Skein.twicePuncturedDisc` is the closed disc of
radius `4` in the Euclidean plane without the two open discs of radius `1` about these points, and
its orientation lives on the interior.  The two open surfaces are diffeomorphic: each puncture is
opened radially to a hole.  This diffeomorphism carries the one orientation to the other.

## Main results

* `Published.Links.TwicePuncturedDisc.exists_diffeomorph`: the diffeomorphism.
* `Published.Links.TwicePuncturedDisc.orientation`: the two orientations correspond.
-/

open scoped Manifold ContDiff Topology
open Set TopologicalSpace Metric Manifold

noncomputable section

namespace Published.Links.TwicePuncturedDisc

/-- A radial map of the plane about `w` which opens the point `w` to the closed disc of radius `1`
and fixes every point at distance at least `3 / 2` from `w`, with its inverse. -/
theorem exists_openHole (w : ℂ) : ∃ f g : ℂ → ℂ,
    (∀ z, z ≠ w → ContDiffAt ℝ ∞ f z ∧ 1 < ‖f z - w‖ ∧ g (f z) = z ∧
      (f z = z ∨ ‖f z - w‖ < 3 / 2)) ∧
    (∀ z, 1 < ‖z - w‖ → ContDiffAt ℝ ∞ g z ∧ g z ≠ w ∧ f (g z) = z ∧
      (g z = z ∨ ‖g z - w‖ < 3 / 2)) ∧
    ∀ z, 3 / 2 ≤ ‖z - w‖ → f z = z := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => 1 + Real.arctan t / 8) (1 / (1 + t ^ 2) / 8) t :=
    fun t => ((Real.hasDerivAt_arctan t).div_const 8).const_add 1
  obtain ⟨u, v, hu, -, hfix, huv, hvu⟩ := exists_radiusBlend (h := fun t => 1 + Real.arctan t / 8)
    (r₀ := 1) (δ := 1 / 4) (contDiff_const.add (Real.contDiff_arctan.div_const 8))
    (fun t => by rw [(hd t).deriv]; positivity) zero_le_one (by norm_num) (by simp) fun t => by
      linarith [Real.arctan_lt_pi_div_two t, Real.pi_le_four]
  norm_num at hfix
  have hpos : ∀ z, z ≠ w → 0 < ‖z - w‖ := fun z hz => norm_pos_iff.2 (sub_ne_zero.2 hz)
  have hne : ∀ z : ℂ, 0 < ‖z - w‖ → z ≠ w := fun z hz e => by simp [e] at hz
  have hv : ∀ r, 3 / 2 ≤ r → v r = r := fun r hr => by
    have h := (huv r (by linarith)).2
    rwa [hfix r hr] at h
  have hf : ∀ z, 3 / 2 ≤ ‖z - w‖ → radialAbout w u z = z := fun z hz =>
    radialAbout_of_eq (hne z (by linarith)) (hfix _ hz)
  have hg : ∀ z, 3 / 2 ≤ ‖z - w‖ → radialAbout w v z = z := fun z hz =>
    radialAbout_of_eq (hne z (by linarith)) (hv _ hz)
  refine ⟨radialAbout w u, radialAbout w v, fun z hz => ?_, fun z hz => ?_, hf⟩
  · have h := huv _ (hpos z hz)
    have hgf := radialAbout_radialAbout hz (by linarith [h.1]) h.2
    refine ⟨contMDiffAt_iff_contDiffAt.1 (contMDiffAt_radialAbout hz hu.contDiffAt), ?_, hgf, ?_⟩
    · rw [norm_radialAbout_sub hz (by linarith [h.1])]
      exact h.1
    · exact (lt_or_ge _ _).symm.imp_left fun h' => (hg _ h').symm.trans hgf
  · have hz' := hne z (by linarith)
    have h := hvu _ hz
    have hfg := radialAbout_radialAbout hz' h.1 h.2.1
    refine ⟨contMDiffAt_iff_contDiffAt.1 (contMDiffAt_radialAbout hz' h.2.2), hne _ ?_, hfg, ?_⟩
    · rw [norm_radialAbout_sub hz' h.1.le]
      exact h.1
    · exact (lt_or_ge _ _).symm.imp_left fun h' => (hf _ h').symm.trans hfg

/-- The open disc of radius `4` without the points `2` and `-2` is carried onto the same disc
without the closed discs of radius `1` about these points. -/
theorem exists_openHoles : ∃ f g : ℂ → ℂ,
    (∀ z, ‖z‖ < 4 → z ≠ -2 → z ≠ 2 → ContDiffAt ℝ ∞ f z ∧
      (‖f z‖ < 4 ∧ 1 < ‖f z - -2‖ ∧ 1 < ‖f z - 2‖) ∧ g (f z) = z) ∧
    (∀ z, ‖z‖ < 4 → 1 < ‖z - -2‖ → 1 < ‖z - 2‖ → ContDiffAt ℝ ∞ g z ∧
      (‖g z‖ < 4 ∧ g z ≠ -2 ∧ g z ≠ 2) ∧ f (g z) = z) ∧
    ∀ z, 3 / 2 ≤ ‖z - -2‖ → 3 / 2 ≤ ‖z - 2‖ → f z = z := by
  obtain ⟨f₁, g₁, hf₁, hg₁, hfix₁⟩ := exists_openHole (-2)
  obtain ⟨f₂, g₂, hf₂, hg₂, hfix₂⟩ := exists_openHole 2
  have h4 : ∀ z : ℂ, 4 ≤ ‖z - -2‖ + ‖z - 2‖ := fun z => by
    have h := norm_sub_le (z - -2) (z - 2)
    rw [sub_sub_sub_cancel_left] at h
    norm_num at h ⊢
    exact h
  have h2 : ∀ z : ℂ, ‖z‖ ≤ ‖z - -2‖ + 2 ∧ ‖z‖ ≤ ‖z - 2‖ + 2 := fun z => by
    constructor
    · simpa using norm_add_le (z - -2) (-2)
    · simpa using norm_add_le (z - 2) 2
  have hne : ∀ z w : ℂ, 0 < ‖z - w‖ → z ≠ w := fun z w hz e => by simp [e] at hz
  refine ⟨f₂ ∘ f₁, g₁ ∘ g₂, fun z hz hz₁ hz₂ => ?_, fun z hz hz₁ hz₂ => ?_, fun z hz₁ hz₂ => ?_⟩
  · obtain ⟨hs, hl, hi, hc⟩ := hf₁ z hz₁
    have hy : ‖f₁ z‖ < 4 ∧ f₁ z ≠ 2 := by
      rcases hc with hc | hc
      · rw [hc]
        exact ⟨hz, hz₂⟩
      · exact ⟨by linarith [(h2 (f₁ z)).1], hne _ _ (by linarith [h4 (f₁ z)])⟩
    obtain ⟨hs', hl', hi', hc'⟩ := hf₂ _ hy.2
    refine ⟨hs'.comp z hs, ?_, by rw [Function.comp_apply, Function.comp_apply, hi', hi]⟩
    rw [Function.comp_apply]
    rcases hc' with hc' | hc'
    · exact ⟨by rw [hc']; exact hy.1, by rw [hc']; exact hl, hl'⟩
    · exact ⟨by linarith [(h2 (f₂ (f₁ z))).2], by linarith [h4 (f₂ (f₁ z))], hl'⟩
  · obtain ⟨hs, hl, hi, hc⟩ := hg₂ z hz₂
    have hy : ‖g₂ z‖ < 4 ∧ 1 < ‖g₂ z - -2‖ := by
      rcases hc with hc | hc
      · rw [hc]
        exact ⟨hz, hz₁⟩
      · exact ⟨by linarith [(h2 (g₂ z)).2], by linarith [h4 (g₂ z)]⟩
    obtain ⟨hs', hl', hi', hc'⟩ := hg₁ _ hy.2
    refine ⟨hs'.comp z hs, ?_, by rw [Function.comp_apply, Function.comp_apply, hi', hi]⟩
    rw [Function.comp_apply]
    rcases hc' with hc' | hc'
    · exact ⟨by rw [hc']; exact hy.1, hl', by rw [hc']; exact hl⟩
    · exact ⟨by linarith [(h2 (g₁ (g₂ z))).1], hl', hne _ _ (by linarith [h4 (g₁ (g₂ z))])⟩
  · rw [Function.comp_apply, hfix₁ z hz₁, hfix₂ z hz₂]

/-- The interior of the disc with two holes is the open disc of radius `4` without the two closed
discs of radius `1`. -/
theorem mem_interior_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ Opens.interior Skein.twicePuncturedDisc ↔
      ‖p‖ < 4 ∧ 1 < dist p !₂[-2, 0] ∧ 1 < dist p !₂[2, 0] := by
  have hset : Skein.twicePuncturedDisc =
      closedBall 0 4 ∩ ((ball !₂[-2, 0] 1)ᶜ ∩ (ball !₂[2, 0] 1)ᶜ) := by
    ext q
    simp [Skein.twicePuncturedDisc]
  change p ∈ interior Skein.twicePuncturedDisc ↔ _
  rw [hset, interior_inter, interior_inter, interior_closedBall _ (by norm_num), interior_compl,
    interior_compl, closure_ball _ one_ne_zero, closure_ball _ one_ne_zero]
  simp

/-- The complex plane as the plane of pairs of real numbers. -/
abbrev toPair : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM

/-- The complex plane as the Euclidean plane. -/
abbrev toEuclidean : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr

/-- The punctured disc in the complex coordinate. -/
theorem toPair_mem_iff {z : ℂ} :
    toPair z ∈ Canon.Skein.twicePuncturedDisc ↔ ‖z‖ < 4 ∧ z ≠ -2 ∧ z ≠ 2 := by
  have h1 : ‖z‖ < 4 ↔ z.re ^ 2 + z.im ^ 2 < 16 := by
    rw [← Complex.sq_norm_sub_sq_re]
    constructor <;> intro h <;> nlinarith [norm_nonneg z]
  have h2 : ∀ a : ℝ, toPair z = (a, 0) ↔ z = a := fun a => by
    simp [Complex.ext_iff, Prod.ext_iff]
  have h3 := h2 2
  have h4 := h2 (-2)
  push_cast at h3 h4
  rw [h1, ne_eq, ne_eq, ← h3, ← h4]
  change (_ ∧ ¬ (_ ∨ _)) ↔ _
  rw [not_or]
  exact and_congr_right fun _ => and_comm

/-- The disc with two holes in the complex coordinate. -/
theorem toEuclidean_mem_iff {z : ℂ} :
    toEuclidean z ∈ Opens.interior Skein.twicePuncturedDisc ↔
      ‖z‖ < 4 ∧ 1 < ‖z - -2‖ ∧ 1 < ‖z - 2‖ := by
  have h : ∀ a : ℝ, dist (toEuclidean z) !₂[a, 0] = ‖z - a‖ := fun a => by
    have : (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) = toEuclidean a := by
      ext i
      fin_cases i <;> simp
    rw [this, LinearIsometryEquiv.dist_map, dist_eq_norm]
  rw [mem_interior_iff, h, h, LinearIsometryEquiv.norm_map]
  push_cast
  rfl

/-- A map from the punctured disc to the disc with two holes that fixes every point at distance at
least `3 / 2` from both punctures. -/
def FixesFar (Φ : Canon.Skein.twicePuncturedDisc → Opens.interior Skein.twicePuncturedDisc) :
    Prop :=
  ∀ p : Canon.Skein.twicePuncturedDisc, 3 / 2 ≤ ‖toPair.symm p - -2‖ →
    3 / 2 ≤ ‖toPair.symm p - 2‖ → (Φ p : EuclideanSpace ℝ (Fin 2)) = !₂[p.1.1, p.1.2]

/-- The two discs are diffeomorphic: a diffeomorphism opens each puncture radially to a hole and
fixes the points at distance at least `3 / 2` from both punctures. -/
theorem exists_diffeomorph :
    ∃ Φ : Canon.Skein.twicePuncturedDisc ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓡 2⟯
      Opens.interior Skein.twicePuncturedDisc, FixesFar Φ := by
  obtain ⟨f, g, hf, hg, hfix⟩ := exists_openHoles
  have hp : ∀ p : Canon.Skein.twicePuncturedDisc,
      ‖toPair.symm p‖ < 4 ∧ toPair.symm p ≠ -2 ∧ toPair.symm p ≠ 2 := fun p => by
    rw [← toPair_mem_iff, ContinuousLinearEquiv.apply_symm_apply]
    exact p.2
  have hq : ∀ q : Opens.interior Skein.twicePuncturedDisc, ‖toEuclidean.symm q‖ < 4 ∧
      1 < ‖toEuclidean.symm q - -2‖ ∧ 1 < ‖toEuclidean.symm q - 2‖ := fun q => by
    rw [← toEuclidean_mem_iff, LinearIsometryEquiv.apply_symm_apply]
    exact q.2
  let F (p : Canon.Skein.twicePuncturedDisc) : Opens.interior Skein.twicePuncturedDisc :=
    ⟨toEuclidean (f (toPair.symm p)),
      toEuclidean_mem_iff.2 (hf _ (hp p).1 (hp p).2.1 (hp p).2.2).2.1⟩
  let G (q : Opens.interior Skein.twicePuncturedDisc) : Canon.Skein.twicePuncturedDisc :=
    ⟨toPair (g (toEuclidean.symm q)),
      toPair_mem_iff.2 (hg _ (hq q).1 (hq q).2.1 (hq q).2.2).2.1⟩
  refine ⟨⟨⟨F, G, fun p => ?_, fun q => ?_⟩, fun p => ?_, fun q => ?_⟩, fun p h₁ h₂ => ?_⟩
  · refine Subtype.ext ?_
    simp only [F, G, LinearIsometryEquiv.symm_apply_apply,
      (hf _ (hp p).1 (hp p).2.1 (hp p).2.2).2.2, ContinuousLinearEquiv.apply_symm_apply]
  · refine Subtype.ext ?_
    simp only [F, G, ContinuousLinearEquiv.symm_apply_apply,
      (hg _ (hq q).1 (hq q).2.1 (hq q).2.2).2.2, LinearIsometryEquiv.apply_symm_apply]
  · refine (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_
    have h1 : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => toEuclidean (f (toPair.symm x))) p :=
      toEuclidean.contDiff.contDiffAt.comp _
        ((hf _ (hp p).1 (hp p).2.1 (hp p).2.2).1.comp _ toPair.symm.contDiff.contDiffAt)
    exact h1.contMDiffAt.comp p contMDiff_subtype_val.contMDiffAt
  · refine (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_
    have h1 : ContDiffAt ℝ ∞ (fun x => toPair (g (toEuclidean.symm x)))
        (q : EuclideanSpace ℝ (Fin 2)) :=
      toPair.contDiff.contDiffAt.comp _
        ((hg _ (hq q).1 (hq q).2.1 (hq q).2.2).1.comp _ toEuclidean.symm.contDiff.contDiffAt)
    exact h1.contMDiffAt.comp q contMDiff_subtype_val.contMDiffAt
  · change toEuclidean (f (toPair.symm p)) = _
    rw [hfix _ h₁ h₂]
    ext i
    fin_cases i <;> simp

/-- A pair of real numbers as a point of the Euclidean plane. -/
abbrev pairToEuclidean : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  toPair.symm.trans toEuclidean.toContinuousLinearEquiv

/-- Writing a pair of real numbers as a point of the Euclidean plane preserves orientation. -/
theorem preserves_pairToEuclidean :
    (Orientation.ofOther Canon.Skein.Torus.planeManifoldOrientation).Preserves
      (Orientation.euclidean 2) pairToEuclidean := by
  have hb : (((Module.Basis.finTwoProd ℝ).reindex (finCongr (by simp))).map
      pairToEuclidean.toLinearEquiv).reindex (finCongr pairToEuclidean.toLinearEquiv.finrank_eq) =
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (finCongr (by simp)) := by
    refine Module.Basis.eq_of_apply_eq fun i => ?_
    obtain ⟨i, rfl⟩ := (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm).surjective i
    simp only [Module.Basis.reindex_apply, Module.Basis.map_apply]
    fin_cases i <;> ext j <;> fin_cases j <;> simp
  have h := congrArg Module.Basis.orientation hb
  rw [Module.Basis.orientation_reindex, Module.Basis.orientation_map,
    Module.Basis.orientation_reindex (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis] at h
  intro x
  refine ⟨pairToEuclidean.toLinearEquiv, fun v => ?_, h⟩
  rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
  rfl

/-- **The orientations of the twice-punctured disc agree.**
`Canon.Skein.TwicePuncturedDisc.orientation`, of the open disc without two points, is carried to
`Skein.TwicePuncturedDisc.orientation`, of the interior of the disc with two holes, by a
diffeomorphism of the two surfaces that fixes every point at distance at least `3 / 2` from both
punctures; and every diffeomorphism with this last property does so. -/
theorem orientation :
    (∃ Φ : Canon.Skein.twicePuncturedDisc ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓡 2⟯
        Opens.interior Skein.twicePuncturedDisc, FixesFar Φ) ∧
      ∀ Φ : Canon.Skein.twicePuncturedDisc ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓡 2⟯
        Opens.interior Skein.twicePuncturedDisc, FixesFar Φ →
          Canon.IsOrientationPreserving Canon.Skein.TwicePuncturedDisc.orientation
            Skein.TwicePuncturedDisc.orientation.toOther Φ := by
  refine ⟨exists_diffeomorph, fun Φ hΦ => ?_⟩
  have := Canon.Skein.TwicePuncturedDisc.pathConnectedSpace_twicePuncturedDisc
  rw [← Orientation.preserves_ofOther_iff, Orientation.ofOther_toOther]
  refine (Orientation.preserves_or_neg_of_diffeomorph _ _ Φ).resolve_right fun hneg => ?_
  have h0 : ((0, 0) : ℝ × ℝ) ∈ Canon.Skein.twicePuncturedDisc :=
    Canon.Skein.mem_twicePuncturedDisc_of (by norm_num) (by norm_num) (by norm_num)
  have h1 : (Orientation.ofOther Canon.Skein.TwicePuncturedDisc.orientation).Preserves
      (Orientation.ofOther Canon.Skein.Torus.planeManifoldOrientation) Subtype.val :=
    (Orientation.preserves_ofOther_iff _ _ _).2
      (Canon.ManifoldOrientation.isOrientationPreserving_comap _ _ _ _)
  have h2 := Orientation.PreservesAt.comp
    (preserves_pairToEuclidean (Subtype.val (⟨(0, 0), h0⟩ : Canon.Skein.twicePuncturedDisc)))
    (h1 ⟨(0, 0), h0⟩) (ContinuousLinearEquiv.differentiableAt _).mdifferentiableAt
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  have h3 : (-Skein.TwicePuncturedDisc.orientation).Preserves (-Orientation.euclidean 2)
      Subtype.val :=
    Orientation.preserves_neg_neg_iff.2 (Orientation.restrictOpens_preserves _ _)
  have h4 := Orientation.PreservesAt.comp (h3 (Φ ⟨(0, 0), h0⟩)) (hneg ⟨(0, 0), h0⟩)
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    (Φ.mdifferentiable (by simp) _)
  refine h2.not_neg (h4.congr_of_eventuallyEq ?_)
  have h5 : ∀ w : ℂ, ‖w‖ = 2 → ∀ᶠ p : Canon.Skein.twicePuncturedDisc in 𝓝 ⟨(0, 0), h0⟩,
      3 / 2 < ‖toPair.symm p - w‖ := fun w hw => by
    have hc : Continuous fun p : Canon.Skein.twicePuncturedDisc => ‖toPair.symm p - w‖ := by
      fun_prop
    refine hc.continuousAt.eventually (lt_mem_nhds ?_)
    have : toPair.symm (0, 0) = 0 := map_zero _
    simp only [this, zero_sub, norm_neg, hw]
    norm_num
  filter_upwards [h5 (-2) (by simp), h5 2 (by simp)] with p hp₁ hp₂
  refine (hΦ p hp₁.le hp₂.le).trans ?_
  ext i
  fin_cases i <;> simp

end Published.Links.TwicePuncturedDisc
