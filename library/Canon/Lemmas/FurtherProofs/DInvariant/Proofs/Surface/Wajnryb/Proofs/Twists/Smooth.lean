import Canon.Bridge.Proofs.Surface.DehnLickorish.SubSystem
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transfer
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Surface.CurveGraph.HomotopicIsotopic
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.CutSystem.Action.Proofs.CurveHomotopy
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.CutSystem.Action.Proofs.Curves
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Twists.Isotopic
import Canon.Surface.PositiveDehnTwist
import Canon.Surface.Wajnryb.Proofs.Twists.Disc

/-!
# Positive Dehn twists about isotopic smooth curves

On a closed oriented surface the positive Dehn twist about a smooth curve is determined by the
set of its points.  About two curves carried to one another by an isotopy, which need not be
smooth, the twists have one mapping class of homeomorphisms: either both curves bound discs and
both twists are isotopic to the identity, or a diffeomorphism isotopic to the identity carries
one curve onto the other and conjugates one twist to the other.

## Main results

* `FurtherProofs.DInvariant.Surface.isPositiveDehnTwist_image`: the twist about the image curve is
  the conjugate.
* `FurtherProofs.DInvariant.Surface.ClosedOriented.isPositiveDehnTwist_unique`
* `FurtherProofs.DInvariant.Surface.ClosedOriented.mk_eq_mk_of_isPositiveDehnTwist` -/

open Set Function Metric

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

open FurtherProofs.DInvariant

/-- A diffeomorphism carries the positive Dehn twist about a curve to that about the image curve,
by conjugation. -/
theorem isPositiveDehnTwist_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold J ∞ S] [T2Space S]
    {o : Manifold.Orientation J S} {c : Set S} {f : diffeoGroup o (∅ : Set S)}
    (h : IsPositiveDehnTwist o ∅ c (QuotientGroup.mk f)) (g : diffeoGroup o (∅ : Set S)) :
    IsPositiveDehnTwist o ∅ ((g : S ≃ₜ S) '' c) (QuotientGroup.mk (g * f * g⁻¹)) := by
  obtain ⟨e, f₁, he, hsm, hor, -, hc, hfe, hfo, hcl⟩ := h
  refine ⟨(g : S ≃ₜ S) ∘ e, g * f₁ * g⁻¹, (g : S ≃ₜ S).isEmbedding.comp he,
    (contMDiff_of_mem_diffeoGroup g.2).comp hsm, fun x => ?_, disjoint_empty _, ?_, fun p => ?_,
    fun x hx => ?_, ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (g.2.1.1.2.2 (e x)) (hor x)
      ((contMDiff_of_mem_diffeoGroup g.2).mdifferentiableAt (by simp))
      (hsm.mdifferentiableAt (by simp))
  · rw [← hc, image_image]
    rfl
  · change (g : S ≃ₜ S) ((f₁ : S ≃ₜ S) ((g : S ≃ₜ S).symm ((g : S ≃ₜ S) (e p)))) = _
    rw [Homeomorph.symm_apply_apply, hfe]
    rfl
  · change (g : S ≃ₜ S) ((f₁ : S ≃ₜ S) ((g : S ≃ₜ S).symm x)) = x
    rw [hfo _ fun ⟨p, hp⟩ => hx ⟨p, by simp [hp]⟩, Homeomorph.apply_symm_apply]
  · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, hcl]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_rev, inv_inv, mul_assoc]

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {o : Manifold.Orientation (𝓡 2) S}

omit [T2Space S] in
/-- A diffeomorphism that preserves the orientation as a homeomorphism preserves it. -/
theorem mem_diffeoGroup_of_homeomorphPreserves {u : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S}
    (hu : o.HomeomorphPreserves o u.toHomeomorph) :
    u.toHomeomorph ∈ diffeoGroup o (∅ : Set S) :=
  (mem_diffeoGroup_iff_other o ∅).2 ⟨⟨u.contMDiff, u.symm.contMDiff⟩, fun x =>
    ((o.homeomorphPreserves_toOther_iff o u.toHomeomorph).2 hu).preservesOrientation
      (u.mdifferentiable (by simp) x) (Canon.bijective_differential_of_leftInverse
        (u.mdifferentiable (by simp) x) (u.symm.mdifferentiable (by simp) _) u.left_inv),
    image_empty _⟩

omit [T2Space S] in
/-- Diffeomorphisms of one smooth mapping class are homeomorphisms of one mapping class. -/
theorem HomeoMod.mk_eq_mk_of_mod {f f' : diffeoGroup o (∅ : Set S)}
    {F F' : homeoGroup o (∅ : Set S)} (hF : (f : S ≃ₜ S) = F) (hF' : (f' : S ≃ₜ S) = F')
    (h : (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = QuotientGroup.mk f') :
    (QuotientGroup.mk F : HomeoMod o (∅ : Set S)) = QuotientGroup.mk F' := by
  refine HomeoMod.mk_eq_mk_iff.2 ?_
  rw [← hF, ← hF']
  obtain ⟨K, h0, h1, hK⟩ := Homeomorph.isotopicThrough_iff.1
    (SmoothIsotopicThrough.isotopicThrough (Mod.mk_eq_mk_iff.1 h))
  exact Homeomorph.isotopicThrough_iff.2 ⟨K, h0, h1, fun t => (hK t).imp fun _ hk =>
    ⟨diffeoGroup_le_homeoGroup ∅ hk.1, hk.2⟩⟩

namespace ClosedOriented

variable {g : ℕ}

/-- The positive Dehn twist about a smooth curve is determined by the curve. -/
theorem isPositiveDehnTwist_unique (Sg : ClosedOriented S g) {c : Set S}
    {φ ψ : Surface.Mod Sg.orientation (∅ : Set S)} (hφ : IsPositiveDehnTwist Sg.orientation ∅ c φ)
    (hψ : IsPositiveDehnTwist Sg.orientation ∅ c ψ) : φ = ψ := by
  obtain ⟨T, Φ, hΦ, -⟩ := Sg.exists_model_other
  obtain ⟨e, he, hp, hc, h1⟩ := exists_twistClass_of_isDehnTwist Φ hΦ hφ
  obtain ⟨e', he', hp', hc', h2⟩ := exists_twistClass_of_isDehnTwist Φ hΦ hψ
  refine inv_injective ((modEquivOtherOfDiffeomorph Φ hΦ).injective ?_)
  rw [h1, h2]
  exact DehnLickorish.twistClass_eq_of_range_core he he' hp hp' (hc.trans hc'.symm) 1

/-- The positive Dehn twist about a curve bounding a disc of a chart is isotopic to the
identity. -/
theorem mk_eq_one_of_isPositiveDehnTwist (Sg : ClosedOriented S g) [CompactSpace S] {c : Set S}
    {f : diffeoGroup Sg.orientation (∅ : Set S)} {F : homeoGroup Sg.orientation (∅ : Set S)}
    (hF : (f : S ≃ₜ S) = F) (h : IsPositiveDehnTwist Sg.orientation ∅ c (QuotientGroup.mk f))
    (e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))) (he : closedBall 0 1 ⊆ e.target)
    (hc : c = e.symm '' sphere 0 1) :
    (QuotientGroup.mk F : HomeoMod Sg.orientation (∅ : Set S)) = 1 := by
  obtain ⟨δ, hδ, hball⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    |>.exists_cthickening_subset_open e.open_target he
  rw [cthickening_closedBall hδ.le zero_le_one] at hball
  have hopen : IsOpen (e.symm '' ball 0 (δ + 1)) :=
    e.symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hball)
  have hcU : c ⊆ e.symm '' ball 0 (δ + 1) := hc ▸ image_mono fun z hz =>
    mem_ball_zero_iff.2 (by rw [mem_sphere_zero_iff_norm.1 hz]; linarith)
  obtain ⟨b, -, -, hbU, -, -, f₁, hf₁, hcl⟩ := exists_band_of_isDehnTwist h hopen hcU
  have hcl' : (QuotientGroup.mk f₁⁻¹ : Surface.Mod Sg.orientation
      (∅ : Set S)) = QuotientGroup.mk f := by
    rw [QuotientGroup.mk_inv, hcl, inv_inv]
  rw [HomeoMod.mk_eq_mk_of_mod hF
    (F' := ⟨(f₁⁻¹ : diffeoGroup Sg.orientation (∅ : Set S)), diffeoGroup_le_homeoGroup ∅ (f₁⁻¹).2⟩)
    rfl hcl'.symm]
  refine HomeoMod.mk_eq_mk_iff.2 (isotopicThrough_homeoGroup_of_top
    (Homeomorph.isotopicThrough_one_of_support_ball _ e (by linarith) hball fun x hx => ?_))
  show (f₁ : S ≃ₜ S).symm x = x
  rw [Homeomorph.symm_apply_eq, hf₁, Canon.Band.twist_of_notMem (fun h' => hx (hbU h'))]

/-- Positive Dehn twists about smooth curves, one carried onto the other by an isotopy, have one
mapping class of homeomorphisms. -/
theorem mk_eq_mk_of_isPositiveDehnTwist (Sg : ClosedOriented S g) [CompactSpace S] {c c' : Set S}
    {f f' : diffeoGroup Sg.orientation (∅ : Set S)}
    {F F' : homeoGroup Sg.orientation (∅ : Set S)} (hF : (f : S ≃ₜ S) = F)
    (hF' : (f' : S ≃ₜ S) = F')
    (h : IsPositiveDehnTwist Sg.orientation ∅ c (QuotientGroup.mk f))
    (h' : IsPositiveDehnTwist Sg.orientation ∅ c' (QuotientGroup.mk f'))
    {G : I → S ≃ₜ S} (hG : Continuous fun q : I × S => G q.1 q.2)
    (hG0 : G 0 = Homeomorph.refl S) (hG1 : G 1 '' c = c') :
    (QuotientGroup.mk F : HomeoMod Sg.orientation (∅ : Set S)) = QuotientGroup.mk F' := by
  obtain ⟨b, hb, -, -, -, hbc, -⟩ := exists_band_of_isDehnTwist h isOpen_univ (subset_univ c)
  obtain ⟨b', hb', -, -, -, hbc', -⟩ :=
    exists_band_of_isDehnTwist h' isOpen_univ (subset_univ c')
  have hcurve : range (fun t => G 1 ((hb.parallel 0).toFun t)) = (hb'.parallel 0).range := by
    change range (G 1 ∘ fun t => b (t, 0)) = range fun t => b' (t, 0)
    rw [range_comp, hbc, hbc', hG1]
  obtain ⟨ε, hε, hhom⟩ := exists_sign_loopHomotopic (hb'.parallel 0).contMDiff_toFun.continuous
    (hb'.parallel 0).periodic (hb'.parallel 0).injective_mod
    ((G 1).continuous.comp (hb.parallel 0).contMDiff_toFun.continuous)
    (fun t => congrArg (G 1) ((hb.parallel 0).periodic t))
    (fun s t hst => (hb.parallel 0).injective_mod s t ((G 1).injective hst)) hcurve.le
  have hloop : LoopHomotopic (hb.parallel 0).toFun fun s => (hb'.parallel 0).toFun (ε * s) :=
    (LoopHomotopic.of_family hG hG0 (hb.parallel 0).contMDiff_toFun.continuous
      (hb.parallel 0).periodic).trans hhom
  rcases exists_discs_or_exists_diffeomorph_isotopy Sg.orientation _ _ hε hloop with
    ⟨e, e', ⟨he, hec⟩, he', hec'⟩ | ⟨u, U, hU, hU0, hU1, huc⟩
  · rw [Sg.mk_eq_one_of_isPositiveDehnTwist hF h e he (hbc.symm.trans hec),
      Sg.mk_eq_one_of_isPositiveDehnTwist hF' h' e' he' (hbc'.symm.trans hec')]
  have huo : u.toHomeomorph ∈ homeoGroup Sg.orientation (∅ : Set S) := by
    rw [← hU1]
    exact mem_homeoGroup_empty (Manifold.Orientation.homeomorphPreserves_of_family hU hU0)
  have hud : u.toHomeomorph ∈ diffeoGroup Sg.orientation (∅ : Set S) :=
    mem_diffeoGroup_of_homeomorphPreserves huo.1
  have him : ((⟨u.toHomeomorph, hud⟩ : diffeoGroup Sg.orientation (∅ : Set S)) : S ≃ₜ S) '' c =
      c' := by
    rw [← hbc, ← hbc']
    exact huc
  have huc' := isPositiveDehnTwist_image h ⟨_, hud⟩
  rw [him] at huc'
  have hone : (QuotientGroup.mk (⟨u.toHomeomorph, huo⟩ : homeoGroup Sg.orientation (∅ : Set S)) :
      HomeoMod Sg.orientation (∅ : Set S)) = 1 :=
    (HomeoMod.mk_eq_mk_of_family (f := (1 : homeoGroup Sg.orientation (∅ : Set S)))
      (f' := ⟨_, huo⟩) hU hU0 fun z => DFunLike.congr_fun hU1 z).symm
  rw [← HomeoMod.mk_eq_mk_of_mod
    (F := ⟨u.toHomeomorph, huo⟩ * F * ⟨u.toHomeomorph, huo⟩⁻¹) ?_ hF'
    (Sg.isPositiveDehnTwist_unique huc' h'), QuotientGroup.mk_mul, QuotientGroup.mk_mul,
    QuotientGroup.mk_inv, hone]
  · simp
  · show _ = u.toHomeomorph * (F : S ≃ₜ S) * u.toHomeomorph⁻¹
    rw [← hF]
    rfl

end ClosedOriented

end FurtherProofs.DInvariant.Surface
