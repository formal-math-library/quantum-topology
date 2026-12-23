/-
The side of a stage that contains the Seifert surface is not abelian.
-/
import Canon.Bridge.Proofs.Knot.SeifertGenus
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Knot.SeifertNullHomologous
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.OuterSide

/-!
# The side of the Seifert surface

The Seifert surface lies outside all stages of the first piece.  The knot bounds it, so the knot is
null-homotopic on the outer side of a stage if the group of that side is abelian.  But a stage with
something to fill lies, near a filled suture, outwards of a parallel of the knot, so the knot would
be an unknot.

## Main results

* `FurtherTheorems.ZeroSurgery.nullhomotopic_of_seifertSurface`
* `FurtherTheorems.ZeroSurgery.not_comm_outer`
-/

noncomputable section

open Set Metric Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

open FundamentalGroup in
/-- A knot is null-homotopic in every set with abelian groups that contains a Seifert surface. -/
theorem nullhomotopic_of_seifertSurface {K : Canon.Knot} (F : SeifertSurface K.1)
    {V : Set SphereThree} (hFV : toSphereThree '' F.carrier ⊆ V)
    (hV : ∀ (x : V) (a b : FundamentalGroup V x), a * b = b * a) (κ : C(Circle, V))
    (hκ : ∀ z, (κ z : SphereThree) ∈ K.1.sphereImage) : κ.Nullhomotopic := by
  obtain ⟨k, rfl⟩ : ∃ k : _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      k.toPeriodOneKnot = K := by
    obtain ⟨⟨m, c, h₁, h₂, h₃, h₄⟩, hm⟩ := K
    obtain rfl : m = 1 := hm
    exact ⟨.ofPeriodOne ⟨1, c, h₁, h₂, h₃, h₄⟩ (Equiv.refl _),
      Subtype.ext (_root_.Knot.Link.toPeriodOne_ofPeriodOne ⟨1, c, h₁, h₂, h₃, h₄⟩)⟩
  have hinv : ∀ z, toSphereThree (ofSphereThree (κ z)) = κ z := fun z =>
    toSphereThree_ofSphereThree fun h => k.toPeriodOne.northPole_notMem_sphereImage (h ▸ hκ z)
  let g : C(toSphereThree ⁻¹' V, V) := ⟨fun x => ⟨toSphereThree x, x.2⟩,
    (continuous_toSphereThree.comp continuous_subtype_val).subtype_mk _⟩
  let κ' : C(Circle, toSphereThree ⁻¹' V) :=
    ⟨fun z => ⟨ofSphereThree (κ z), (hinv z).symm.subst (motive := (· ∈ V)) (κ z).2⟩,
      Continuous.subtype_mk (isOpenEmbedding_toSphereThree.isInducing.continuous_iff.2 <| by
        simpa only [comp_def, hinv] using continuous_subtype_val.comp κ.continuous) _⟩
  have h1 := congrArg (Abelianization.map (map g _))
    ((_root_.Knot.isOrientedSpan_seifertSurface F).isSeifertSurface.abelianization_eq_one_of_subset
      (image_subset_iff.1 hFV) (circleLoop κ') fun t => ?_)
  · have h2 := (representsLoop_circleClass κ').map g
    rw [show g.comp κ' = κ from ContinuousMap.ext fun z => Subtype.ext (hinv z)] at h2
    refine h2.eq_one_iff_nullhomotopic.1 ?_
    let : CommGroup (FundamentalGroup V (g (κ' 1))) :=
      { (inferInstance : Group (FundamentalGroup V (g (κ' 1)))) with mul_comm := hV _ }
    exact (Abelianization.equivOfComm (H := FundamentalGroup V (g (κ' 1)))).injective
      (h1.trans ((map_one _).trans (map_one _).symm))
  · obtain ⟨p, hp, hpκ⟩ := hκ (Circle.exp (2 * Real.pi * t))
    rw [← _root_.Knot.Link.image_toPeriodOne]
    show ofSphereThree (κ (Circle.exp (2 * Real.pi * t))) ∈ k.toPeriodOne.image
    rwa [← hpκ, ofSphereThree_toSphereThree]

/-- The stages of a piece lie in it. -/
theorem side_subset_of_isStage {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {P₀ P : Piece N} (h : IsStage P₀ P) :
    P.side ⊆ P₀.side := by
  induction h with
  | refl => exact Subset.rfl
  | @child R _ _ _ _ _ _ _ _ _ hc ih =>
    obtain ⟨ε, hc⟩ := hc
    exact fun x hx => ih (show 0 ≤ R.height x from (hc.side_subset hx).1.le)
  | @demote R R' _ hd ih =>
    exact fun x (hx : 0 ≤ R'.height x) => ih (show 0 ≤ R.height x from hd.1 ▸ hx)

variable {K : Canon.Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E P₀ P : Piece SphereThree} {φ : SphereThree → ℂ} {ε : ℝ}

/-- The Seifert surface lies outside the stages of the first piece. -/
theorem height_neg_of_mem_carrier (hX : IsSurfaceExterior F τ E φ) (hε : 0 < ε)
    (hH : P₀.height = E.cutHeight φ ε) (hP : IsStage P₀ P) :
    toSphereThree '' F.carrier ⊆ {x | P.height x < 0} := by
  rintro _ ⟨x, hx, rfl⟩
  refine not_le.1 fun h : 0 ≤ P.height (toSphereThree x) => ?_
  have h0 : 0 ≤ E.cutHeight φ ε (toSphereThree x) := hH ▸ side_subset_of_isStage hP h
  have h1 : 0 < Piece.cutGauge φ (toSphereThree x) * E.height (toSphereThree x) :=
    hε.trans_le (sub_nonneg.1 h0)
  have h2 := pos_of_mul_pos_right h1 (Complex.normSq_nonneg _)
  have h3 : toSphereThree x ∈ E.sheet φ := by
    rw [hX.sheet_eq]
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    rintro ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    rw [hX.height_tube z w (by linarith)] at h2
    nlinarith [norm_nonneg w]
  simp [Piece.cutGauge, h3.2] at h1

/-- **The outer side.** If a stage of the first piece of a knotted knot has something to fill, its
negative side does not have abelian groups. -/
theorem not_comm_outer (hX : IsSurfaceExterior F τ E φ) (hε : 0 < ε)
    (hH : P₀.height = E.cutHeight φ ε) (hunk : ¬ IsUnknotInSphere K.1.sphereImage) (ht : P₀.IsTaut)
    {W : Window K} (hlev : HasMovedLevels W P₀) (hP : IsStage P₀ P) (hne : P.filled.Nonempty)
    (hc : ∀ (x : {x | P.height x < 0}) (a b : FundamentalGroup {x | P.height x < 0} x),
      a * b = b * a) : False := by
  obtain ⟨Ψ, Q, hΨ, hPQ, ⟨points, V, H, S, hVo, hsub, hfil, hHS, hrad, -⟩, -⟩ :=
    hasMovedLevels_of_stage ht hlev hP hne
  have hcore := W.seifert.1.range_core
  have hT0 : ∀ z, Ψ (W.tube (z, 0)) = W.tube (z, 0) := fun z => hΨ _ (hcore ▸ mem_range_self z)
  have hF := height_neg_of_mem_carrier hX hε hH hP
  have hK : ∀ z, Ψ (W.tube (z, 0)) ∈ K.1.sphereImage := fun z => by
    rw [hT0, ← hcore]
    exact mem_range_self z
  -- a point of the tube over which the piece is positive
  obtain ⟨w, hw1, hw⟩ : ∃ w : ℂ, ‖w‖ ≤ 1 ∧ ∀ z, 0 < P.height (Ψ (W.tube (z, w))) := by
    obtain ⟨y, hy⟩ : Q.filled.Nonempty := hPQ.filled_eq ▸ hne.preimage Ψ.surjective
    obtain ⟨⟨θ, w⟩, ⟨-, hw⟩, rfl⟩ := hfil.le hy
    have hw0 : H w = 0 := (hHS θ w (hsub hw).1).1.symm.trans (Q.filled_subset hy).1
    have hH : HasDerivAt (fun t : ℝ => H (t • w)) (fderiv ℝ H w w) 1 := by
      have h1 : HasFDerivAt H (fderiv ℝ H w) ((1 : ℝ) • w) := by
        rw [one_smul]
        refine DifferentiableAt.hasFDerivAt (by_contra fun h => (hrad w hw).ne' ?_)
        rw [fderiv_zero_of_not_differentiableAt h, zero_apply]
      have h2 := h1.comp_hasDerivAt 1 ((hasDerivAt_id' (1 : ℝ)).smul_const w)
      rwa [one_smul] at h2
    have h1 := eventually_nhdsWithin_sign_eq_of_deriv_pos (x₀ := 1) (hH.deriv ▸ hrad w hw)
      (by rw [one_smul, hw0])
    have h2 : Filter.Tendsto (fun t : ℝ => t • w) (𝓝 1) (𝓝 w) :=
      Continuous.tendsto' (by fun_prop) _ _ (one_smul ℝ w)
    obtain ⟨t, ⟨ht1, htV, htw⟩, ht0⟩ := ((h1.and ((h2.eventually (hVo.mem_nhds (hsub hw).1)).and
      (h2.norm.eventually (gt_mem_nhds (W.norm_tips w (hsub hw).2).2)))).filter_mono
        nhdsWithin_le_nhds |>.and self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (1 : ℝ), _).exists
    refine ⟨t • w, htw.le, fun z => ?_⟩
    have h3 := (hPQ.height_pos_iff (W.tube (z, t • w))).1
    rw [(hHS z _ htV).1] at h3
    exact h3 (sign_eq_one_iff.1 (ht1.trans (sign_pos (sub_pos.2 ht0))))
  have hT : IsOpenEmbedding (Ψ ∘ W.tube) :=
    Ψ.toHomeomorph.isOpenEmbedding.comp W.seifert.1.isOpenEmbedding
  have h1 := isUnknotInSphere_of_parallel hT
    (fun p => (W.seifert.1.isLocalDiffeomorph p).comp _ _ (Ψ.isLocalDiffeomorph _))
    (U := {x | P.height x < 0})
    ⟨fun z => ⟨Ψ (W.tube (z, 0)), hF (image_mono F.image_subset (hK z))⟩,
      Continuous.subtype_mk (hT.continuous.comp (by fun_prop)) _⟩ (fun z => rfl)
    (nullhomotopic_of_seifertSurface F hF hc _ hK) hw1 fun z hz => ?_
  · refine hunk ?_
    rw [← hcore]
    convert h1 using 1
    exact congrArg range (funext fun z => (hT0 z).symm)
  · exact (hw z).not_ge (closure_minimal (fun x hx => (show P.height x < 0 from hx).le)
      (isClosed_le P.isCompactSide.contMDiff.continuous continuous_const) hz)

end FurtherTheorems.ZeroSurgery

end
