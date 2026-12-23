/-
One path that is joined to all short necks over the paths of a curve.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MovedSystems.Proofs.RestingPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.PositiveCurves.Proofs.LocalTransport
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.JoinedCurves
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MultiNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PlainNecksOver

/-!
# References for short necks

The short necks over a path on a marked surface are joined to one another.  So a fixed path over the
stabilised diagram is joined to all of them, and also to all short necks over the other paths of a
continuous curve.  Small translations of the disc give such curves.

## Main definitions

* `FurtherProofs.FloerNaturality.IsNeckReference`: a path that is joined to all short necks.

## Main results

* `FurtherProofs.FloerNaturality.exists_isNeckReference`: one for all paths of a curve.
* `FurtherProofs.FloerNaturality.eventually_exists_isNeckReference`: translations of the disc.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FloerAnalysis.FlavourLevels FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology NNReal ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {M N : NeckPlace D} {c : BoundaryCoordinates D.Surface 1}
  (hc : IsShrunkCoordinate c N.coord (1 / 2)) {S : Set D.Generator} {A : AnalyticData D}
  {Z : MarkedSurface D.Surface}

/-- The path `p` over the stabilised diagram is joined to all short necks over the path `J` on the
marked surface `Z`. -/
def IsNeckReference (A : AnalyticData D)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Z.Carrier D.d))
    (p : PositiveDatum (N.generators hc S)) : Prop :=
  ∀ U ∈ 𝓝 (AngleTorus.mk 1 1), ∀ (K : ℝ≥0), ∀ l ∈ Ioc (0 : ℝ) 1, ∀ P, IsTorusStructure P →
    ∃ δ > 0, ∀ b ∈ Ioo 0 δ, ∀ (X : MarkedSurface (N.model hc).Surface) R,
      IsNeckOver N hc A J U K l P b X R → ∀ (A' : AnalyticData (N.model hc))
        (h : (markedData X A').IsPath R), ∃ hp, p.IsJoined ⟨X, A', R, h, hp⟩

/-- **One path is joined to all short necks** over the paths of a curve. -/
theorem exists_isNeckReference (hA : N.IsQuiet A) {K : ℝ → MarkedSurface D.Surface}
    {J : ∀ t, EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (K t).Carrier D.d)}
    (hJ : ∀ t₀, IsContinuousCurve A.nearDiagonal (fun t => K (t₀ + t)) fun t => J (t₀ + t))
    (hJA : ∀ t, (markedData (K t) A).IsPath (J t)) (hK : ∀ t, N.IsKeptBy (K t))
    (hpos : ∀ t, IsPositivePath (D := markedDiagram D (K t)) (markedGenerator D (K t) '' S) (J t))
    (hk : D.k = 1) {B : ℕ} (hB : HasLowDomainBound D S B) :
    ∃ p : PositiveDatum (N.generators hc S), ∀ t, IsNeckReference hc A (J t) p := by
  have hP₀ := isTorusStructure_pulledStructure (φ := .refl 𝓘(ℝ, ℂ) AngleTorus ∞) fun _ _ => rfl
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  obtain ⟨U, hU, C, hne⟩ := exists_isNeckOver (hc := hc) hA hA (hK 0) (hJA 0) (hJA 0) hP₀
  obtain ⟨δ, hδ, hself⟩ := exists_isJoined_of_isNeckOver (hc := hc) hA hJ hJA hK hpos hk hB 0 0 hU
    hU C C h1 h1 hP₀ hP₀
  obtain ⟨b₁, hb₁, hb₁δ⟩ := exists_between (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 64))
  obtain ⟨hb₁δ, hb₁'⟩ := lt_min_iff.1 hb₁δ
  obtain ⟨X₀, R₀, hN₀, A₀, hA₀⟩ := hne b₁ ⟨hb₁, hb₁'.le⟩
  have hN₀ := (hN₀ b₁ ⟨le_rfl, hb₁'.le⟩).1
  obtain ⟨hp₀, _, _⟩ := hself b₁ ⟨hb₁, hb₁δ⟩ X₀ X₀ R₀ R₀ hN₀ hN₀ A₀ A₀ hA₀ hA₀
  refine ⟨⟨X₀, A₀, R₀, hA₀, hp₀⟩, fun t U' hU' K' l' hl' P' hP' => ?_⟩
  obtain ⟨δ', hδ', hj⟩ := exists_isJoined_of_isNeckOver (hc := hc) hA hJ hJA hK hpos hk hB 0 t hU
    hU' C K' h1 hl' hP₀ hP'
  refine ⟨min δ' b₁, lt_min hδ' hb₁, fun b ⟨hb, hbm⟩ X R hR A' h => ?_⟩
  obtain ⟨hbδ', hbb₁⟩ := lt_min_iff.1 hbm
  -- a neck that is short for both sizes
  obtain ⟨Y, T, hT, B', hB'⟩ := hne b ⟨hb, by linarith⟩
  obtain ⟨_, _, j₁⟩ := hself b₁ ⟨hb₁, hb₁δ⟩ X₀ Y R₀ T hN₀ (hT b₁ ⟨hbb₁.le, hb₁'.le⟩).1 A₀ B' hA₀ hB'
  obtain ⟨_, hp, j₂⟩ := hj b ⟨hb, hbδ'⟩ Y X T R (hT b ⟨le_rfl, by linarith⟩).1 hR B' A' hB' h
  exact ⟨hp, Relation.ReflTransGen.trans j₁ j₂⟩

/-- After a translation of the disc the marking is holomorphic on the smaller disc. -/
theorem NeckPlace.IsKeptBy.translated (hZ : M.IsKeptBy Z)
    (hN : IsShrunkCoordinate N.coord M.coord (1 / 2)) {p : ℂ}
    {τ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface} (hτ : IsDiscTranslation M.coord p τ) :
    N.IsKeptBy (markedThrough ⟨D.Surface, τ, hτ.1⟩ Z) := by
  obtain ⟨M', hM'⟩ := hZ.exists_isMatched
  have hs : ∀ x ∈ (N.coord.coord 0).source, x ∈ (M.coord.coord 0).source ∧
      ‖M.coord.coord 0 x‖ < 2 := fun x hx => by
    obtain ⟨h1, h2⟩ := (hN.mem_source x).1 hx
    exact ⟨h1, by linarith⟩
  intro x hx u
  refine mfderiv_smul_I_of_mdifferentiableAt ?_ u
  obtain ⟨h1, h2⟩ := hτ.coord_eq x (hs x hx).1 (hs x hx).2
  have hv : M.coord.coord 0 x + p ∈ (M'.coord.coord 0).target := by
    rw [← h2, ← hM'.coord_eq _ h1]
    exact (M'.coord.coord 0).map_source (hM'.mem_source _ h1)
  refine (((contMDiffOn_symm_of_mem_maximalAtlas (M'.coord.coord_mem 0)).contMDiffAt
    ((M'.coord.coord 0).open_target.mem_nhds hv)).comp x (((contMDiffOn_of_mem_maximalAtlas
      (M.coord.coord_mem 0)).contMDiffAt ((M.coord.coord 0).open_source.mem_nhds
        (hs x hx).1)).add contMDiffAt_const)).mdifferentiableAt (by simp)
          |>.congr_of_eventuallyEq ?_
  filter_upwards [(N.coord.coord 0).open_source.mem_nhds hx] with y hy
  obtain ⟨h1, h2⟩ := hτ.coord_eq y (hs y hy).1 (hs y hy).2
  refine ((M'.coord.coord 0).left_inv (hM'.mem_source _ h1)).symm.trans (congrArg _ ?_)
  exact (hM'.coord_eq _ h1).trans h2

/-- The points off the closed disc of radius three are an open set with the circles and all points
of the tuples off the open set of quiet data. -/
theorem NeckPlace.IsQuiet.exists_rest (hA : M.IsQuiet A) :
    ∃ O : Set D.Surface, IsOpen O ∧ (∀ x ∉ A.nearDiagonal, ∀ q ∈ SymmetricProductSpace.points x,
      q ∈ O) ∧ (∀ i t, D.lower i t ∈ O) ∧ (∀ i t, D.upper i t ∈ O) ∧
        ∀ x ∈ O, x ∉ (M.coord.coord 0).source ∨ 3 ≤ ‖M.coord.coord 0 x‖ := by
  let C : Set D.Surface := (M.coord.coord 0).symm '' closedBall 0 3
  have hC : IsClosed C := ((isCompact_closedBall (0 : ℂ) 3).image_of_continuousOn
    ((M.coord.coord 0).continuousOn_symm.mono
      (M.target ▸ closedBall_subset_ball (by norm_num)))).isClosed
  have hCM : C ⊆ (M.coord.coord 0).source := by
    rintro _ ⟨z, hz, rfl⟩
    exact (M.coord.coord 0).map_target (M.target ▸ closedBall_subset_ball (by norm_num) hz)
  refine ⟨Cᶜ, hC.isOpen_compl, fun x hx q hq hqC => hx (hA x ⟨q, hq, hCM hqC⟩),
    fun i t h => disjoint_left.1 M.disjoint (hCM h) (.inl (.inl (mem_iUnion.2 ⟨i, t, rfl⟩))),
    fun i t h => disjoint_left.1 M.disjoint (hCM h) (.inl (.inr (mem_iUnion.2 ⟨i, t, rfl⟩))),
    fun x hx => or_iff_not_imp_left.2 fun h => ?_⟩
  by_contra h3
  exact hx ⟨_, mem_closedBall_zero_iff.2 (not_le.1 h3).le, (M.coord.coord 0).left_inv (not_not.1 h)⟩

/-- **Translations of the disc**: one path is joined to all short necks over a path before and after
a small translation. -/
theorem eventually_exists_isNeckReference [Fact (1 ≤ (3 : ℝ≥0∞))]
    (hN : IsShrunkCoordinate N.coord M.coord (1 / 2)) (hA : M.IsQuiet A) (hZ : M.IsKeptBy Z)
    (J : LowPath A 3 S Z) (hk : D.k = 1) (hS : IsClassClosed D S) {B : ℕ}
    (hB : HasLowDomainBound D S B) {φ : ℂ → D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface}
    (hφ : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℂ × D.Surface => φ p.1 p.2))
    (h0 : ∀ x, φ 0 x = x) (hor : ∀ p, IsOrientationPreservingOn (φ p) univ)
    (hid : ∀ p x, x ∉ (M.coord.coord 0).source ∨ 3 ≤ ‖M.coord.coord 0 x‖ → φ p x = x)
    (hev : ∀ᶠ p in 𝓝 (0 : ℂ), ∀ x ∈ (M.coord.coord 0).source, ‖M.coord.coord 0 x‖ < 2 →
      φ p x ∈ (M.coord.coord 0).source ∧ M.coord.coord 0 (φ p x) = M.coord.coord 0 x + p) :
    ∀ᶠ p in 𝓝 (0 : ℂ), ∃ P : PositiveDatum (N.generators hc S), IsNeckReference hc A J.1 P ∧
      IsNeckReference hc A (Z := markedThrough ⟨D.Surface, φ p, hor p⟩ Z) J.1 P := by
  obtain ⟨O, hO, hAO, hl, hu, hOM⟩ := hA.exists_rest
  obtain ⟨ε, hε, hev⟩ := Metric.eventually_nhds_iff.1 hev
  refine Metric.eventually_nhds_iff.2 ⟨ε, hε, fun p hp => ?_⟩
  let r : ℝ → ℂ := fun t => Real.smoothTransition t • p
  have hr : ∀ t, dist (r t) 0 < ε := fun t => by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg t)]
    rw [dist_zero_right] at hp
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)).trans_lt hp
  have hrs : ContDiff ℝ ∞ r := Real.smoothTransition.contDiff.smul contDiff_const
  have he : ∀ p, ∀ x ∈ O, φ p x = x := fun p x hx => hid p x (hOM x hx)
  have hJ := fun t => isPath_of_rest hO hAO (hor (r t)) (he (r t)) Z J.2.1
  obtain ⟨P, hP⟩ := exists_isNeckReference (N := N) hc (A := A) (S := S)
    (fun x ⟨a, ha, has⟩ => hA x ⟨a, ha, ((hN.mem_source a).1 has).1⟩)
    (K := fun t => markedThrough ⟨D.Surface, φ (r t), hor _⟩ Z) (J := fun _ => J.1)
    (fun t₀ => isContinuousCurve_of_rest hO hAO (φ := fun t => φ (r (t₀ + t)))
      (hφ.comp ((hrs.contMDiff.comp (contMDiff_const.add contMDiff_fst)).prodMk contMDiff_snd))
      (fun t => hor _) (fun t => he _) Z J.2.1) hJ
    (fun t => hZ.translated hN ⟨hor _, hid _, hev (hr t)⟩)
    (fun t => LowPath.isPositivePath hS (X := markedThrough ⟨D.Surface, φ (r t), hor _⟩ Z) (A := A)
      ⟨J.1, hJ t, isLowRegular_of_rest hAO (hor _) (he _) Z hl hu J.2.2⟩) hk hB
  have k0 : ∀ (e : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface)
      (h : IsOrientationPreservingOn e univ), e = .refl _ _ _ →
        IsNeckReference hc A (Z := markedThrough ⟨D.Surface, e, h⟩ Z) J.1 P →
          IsNeckReference hc A J.1 P := by
    rintro _ _ rfl h
    exact h
  have k1 : ∀ z, z = p →
      IsNeckReference hc A (Z := markedThrough ⟨D.Surface, φ z, hor z⟩ Z) J.1 P →
        IsNeckReference hc A (Z := markedThrough ⟨D.Surface, φ p, hor p⟩ Z) J.1 P := by
    rintro _ rfl h
    exact h
  exact ⟨P, k0 _ _ (Diffeomorph.ext fun x => (congrArg (φ · x) (by simp [r])).trans (h0 x)) (hP 0),
    k1 _ (by simp [r]) (hP 1)⟩

end FurtherProofs.FloerNaturality
