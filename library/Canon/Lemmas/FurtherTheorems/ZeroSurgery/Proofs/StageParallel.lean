import Canon.Lemmas.Knot.SeifertNullHomologous
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CoreParallel
import Canon.Surgery.ZeroSurgery.Proofs.GenusBound

/-!
# Stages of the first piece of a knot

## Main results

* `FurtherTheorems.ZeroSurgery.exists_isCoreParallel`: with moved levels, a filled suture is parallel
  to the knot outside.
* `FurtherTheorems.ZeroSurgery.isNullHomologousCurve_of_isStage`: the knot is null-homologous outside
  each stage, as the Seifert surface lies there.
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured
open scoped Manifold ContDiff unitInterval

namespace FurtherTheorems.ZeroSurgery

/-- A stage lies in the first piece. -/
theorem side_subset_of_isStage {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {P₀ P : Piece N} (h : IsStage P₀ P) :
    P.side ⊆ P₀.side := by
  induction h with
  | refl => exact subset_rfl
  | child _ _ _ _ _ _ _ hc ih =>
    obtain ⟨ε, hc⟩ := hc
    exact fun x hx => ih (show (0 : ℝ) ≤ _ from le_of_lt (hc.side_subset hx).1)
  | demote _ hd ih =>
    simp only [Piece.side, hd.1] at ih ⊢
    exact ih

variable {K : Canon.Knot} {P : Piece SphereThree}

/-- A piece with moved levels in a window of a knot has a filled suture that is parallel to the knot
outside. -/
theorem exists_isCoreParallel {W : Window K} (h : HasMovedLevels W P) (hne : P.filled.Nonempty) :
    ∃ (f : Circle × ℂ → SphereThree) (w : ℂ), IsCoreParallel P f w ∧
      (range fun z => f (z, 0)) = K.1.sphereImage := by
  obtain ⟨Ψ, Q, hΨ, hPQ, ⟨points, V, H, S, hV, hsub, hfil, hHS, hH, hout, -⟩, -⟩ := h
  have hneQ : Q.filled.Nonempty := hPQ.filled_eq ▸ hne.preimage Ψ.surjective
  obtain ⟨w, hw⟩ : ∃ w, w ∈ points := by
    rw [hfil] at hneQ
    obtain ⟨_, ⟨θ, w⟩, ⟨-, hw⟩, -⟩ := hneQ
    exact ⟨w, hw⟩
  have hfilled (z : Circle) : W.tube (z, w) ∈ Q.sutures :=
    Q.filled_subset (hfil.ge ⟨(z, w), ⟨trivial, hw⟩, rfl⟩)
  have hsut (x) (hx : x ∈ Q.sutures) : Ψ x ∈ P.sutures := by
    rwa [hPQ.sutures_eq, Piece.comap_sutures] at hx
  refine ⟨Ψ ∘ W.tube, w, ⟨Ψ.toHomeomorph.isOpenEmbedding.comp W.seifert.1.isOpenEmbedding,
    (W.norm_tips w (hsub hw).2).1, fun z => hsut _ (hfilled z), fun z s hs hz => ?_, ?_⟩, ?_⟩
  · refine hout z w hw s hs ?_
    rw [hPQ.side_eq, Piece.comap_side]
    exact hz
  · have hH0 : H w = 0 := (hHS 1 w (hsub hw).1).1.symm.trans (hfilled 1).1
    have hray : HasDerivAt (fun s : ℝ => s • w) w 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const w
    have hHd : HasFDerivAt H (fderiv ℝ H w) ((1 : ℝ) • w) := by
      rw [one_smul]
      refine DifferentiableAt.hasFDerivAt (not_not.1 fun h0 => ?_)
      have := hH w hw
      rw [fderiv_zero_of_not_differentiableAt h0] at this
      exact lt_irrefl _ this
    have hd := hHd.comp_hasDerivAt (1 : ℝ) hray
    have hVs : ∀ᶠ s : ℝ in 𝓝 1, s • w ∈ V :=
      hray.continuousAt.eventually_mem (by simpa using hV.mem_nhds (hsub hw).1)
    filter_upwards [(eventually_nhdsWithin_sign_eq_of_deriv_pos (hd.deriv ▸ hH w hw)
      (by simpa using hH0)).filter_mono nhdsWithin_le_nhds, hVs.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with s hs hsV hs1 z
    refine (hPQ.height_pos_iff _).1 ?_
    rw [(hHS z _ hsV).1]
    rwa [sign_pos (sub_pos.2 hs1), sign_eq_one_iff] at hs
  · rw [← W.seifert.1.range_core]
    exact congrArg range (funext fun z => hΨ _ (W.seifert.1.range_core.le (mem_range_self z)))

/-- A Seifert surface of a knot of space is one in the sphere. -/
theorem exists_isSeifertSurface {M : Canon.Link} (hM : M.IsKnot) (F : SeifertSurface M) :
    ∃ L : _root_.Knot.Link (𝓡 3) SphereThree 1, L.carrier = M.sphereImage ∧
      _root_.Knot.IsSeifertSurface L (toSphereThree '' F.carrier) := by
  obtain ⟨n, γ, h₁, h₂, h₃, h₄⟩ := M
  obtain rfl : n = 1 := hM
  revert F
  rw [← _root_.Knot.Link.toPeriodOne_ofPeriodOne ⟨1, γ, h₁, h₂, h₃, h₄⟩]
  refine fun F => ⟨_, (_root_.Knot.Link.sphereImage_toPeriodOne _).symm, ?_⟩
  rw [_root_.Knot.toSphereThree_eq_stereoInv]
  exact (_root_.Knot.isOrientedSpan_seifertSurface F).isSeifertSurface.toSphere

/-- A closed curve that runs in the knot is null-homologous outside each stage of the exterior of a
Seifert surface. -/
theorem isNullHomologousCurve_of_isStage {F : SeifertSurface K.1}
    {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}
    (hX : IsSurfaceExterior F τ E φ) {ε : ℝ} (hε : 0 < ε) {P₀ : Piece SphereThree}
    (hP₀ : P₀.height = E.cutHeight φ ε) (hP : IsStage P₀ P) (c : C(Circle, ↥(P.side)ᶜ))
    (hc : ∀ z, (c z : SphereThree) ∈ K.1.sphereImage) : IsNullHomologousCurve c := by
  obtain ⟨L, hL, hF⟩ := exists_isSeifertSurface K.2 F
  refine hF.abelianization_eq_one_of_subset (B := (P.side)ᶜ) ?_ (circlePath.map c.continuous)
    fun t => hL.ge (hc _)
  rintro _ ⟨y, hy, rfl⟩ hxP
  have h : 0 ≤ P₀.height (toSphereThree y) := side_subset_of_isStage hP hxP
  rw [hP₀, Piece.cutHeight] at h
  by_cases hτ : y ∈ τ '' (univ ×ˢ ball 0 1)
  · have h1 : ¬ 0 ≤ E.height (toSphereThree y) := fun h' =>
      hX.side_eq.le h' (image_comp .. ▸ mem_image_of_mem _ hτ)
    nlinarith [Complex.normSq_nonneg (φ (toSphereThree y) - 1), not_le.1 h1,
      show Piece.cutGauge φ (toSphereThree y) = Complex.normSq (φ (toSphereThree y) - 1) from rfl]
  · have h1 : φ (toSphereThree y) = 1 := (hX.sheet_eq.ge (mem_image_of_mem _ ⟨hy, hτ⟩)).2
    rw [Piece.cutGauge, h1, sub_self, map_zero, zero_mul] at h
    linarith

end FurtherTheorems.ZeroSurgery
