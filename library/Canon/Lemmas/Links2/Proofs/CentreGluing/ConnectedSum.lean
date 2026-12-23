import Canon.Bordism.ProjectivePlaneStable
import Canon.Lemmas.Bordism.GluckCriterion.TwistSum
import Canon.Lemmas.Bordism.StableInvariance.SumUnique
import Canon.Lemmas.HandleCalculus.ProjectiveTrisection.Degree
import Canon.Lemmas.Manifold3.ConnectedSum.MapsInto

/-!
# Gluings at the centre are connected sums with the projective plane

The proof on the Gluck twist glues a 4-manifold and the complex projective plane along the inversion
of a ball of the manifold and the affine chart around the point `[0 : 0 : 1]` of the plane
(`Kirby.ProjectivePlane.IsCentreGluing`).  These gluings, when they respect the orientations, are
the connected sums with the plane in the official sense: by the disc theorem the choice of the ball
in the plane is no restriction.

## Main definitions

* `Published2.Links.CentreGluing.IsOrientedGluing`: a gluing that respects orientations and ends.

## Main results

* `Published2.Links.CentreGluing.isConnectedSum_iff`: closed 4-manifolds.
* `Published2.Links.CentreGluing.isProjectivePlaneSum_iff`: bordisms of dimension four.
-/

open Function Module
open scoped Manifold ContDiff

namespace Published2.Links.CentreGluing

open BordismB Kirby Kirby.ProjectivePlane

variable {A B : ClosedOrientedManifold 3} {W W' : BordismB A B}
  {o : Manifold.Orientation (𝓡 4) ProjectivePlane}

/-- The map `u₁` on the bordism `W` off the centre of the ball `i`, and the map `u₂` on the
projective plane off the point `[0 : 0 : 1]`, glue `W` and the plane to the bordism `W'`.  The ball
is a smooth open embedding of four-space, the two balls have opposite orientations when the plane
is oriented by `o`, the two maps preserve orientation, and `u₁` carries the ends of `W` to those of
`W'`. -/
structure IsOrientedGluing (o : Manifold.Orientation (𝓡 4) ProjectivePlane) (W W' : BordismB A B)
    (i : EuclideanSpace ℝ (Fin 4) → W.carrier) (u₁ : W.carrier → W'.carrier)
    (u₂ : ProjectivePlane → W'.carrier) : Prop where
  isCentreGluing : IsCentreGluing (𝓡∂ 4) i u₁ u₂
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ i
  injective : Injective i
  exists_orientation : ∃ oE : Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))),
    (Manifold.Orientation.ofModel (𝓡 4) oE).Preserves W.orientation i ∧
      (Manifold.Orientation.ofModel (𝓡 4) oE).Reverses o (chartInv 2)
  preserves₁ : ∀ p, p ≠ i 0 → W.orientation.PreservesAt W'.orientation u₁ p
  preserves₂ : ∀ q, q ≠ chartInv 2 0 → o.PreservesAt W'.orientation u₂ q
  map_inEnd : ∀ a, u₁ (W.inEnd a) = W'.inEnd a
  map_outEnd : ∀ b, u₁ (W.outEnd b) = W'.outEnd b

/-- A gluing that respects orientations and ends is an interior sum with every closed bordism that
is diffeomorphic to the plane. -/
theorem IsOrientedGluing.isInteriorSum {i : EuclideanSpace ℝ (Fin 4) → W.carrier}
    {u₁ : W.carrier → W'.carrier} {u₂ : ProjectivePlane → W'.carrier}
    (h : IsOrientedGluing o W W' i u₁ u₂)
    {S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡 4⟯ ProjectivePlane) (hψ : S.orientation.Preserves o ψ) :
    IsInteriorSum S W W' := by
  obtain ⟨oE, hp, hr⟩ := h.exists_orientation
  exact (h.isCentreGluing.isSumData (Diffeomorph.refl (𝓡∂ 4) W.carrier ∞)
    (fun x => Manifold.Orientation.preservesAt_id _ x) ψ hψ h.isLocalDiffeomorph h.injective hp hr
    h.preserves₁ h.preserves₂ h.map_inEnd h.map_outEnd).isInteriorSum

/-- The first ball of an interior sum may be taken positive for any orientation of four-space. -/
theorem exists_isSumData_of_orientation
    {S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
    (h : IsInteriorSum S W W') (oE : Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))) :
    ∃ i₁ i₂ j₁ j₂, IsSumData oE S W W' i₁ i₂ j₁ j₂ := by
  obtain ⟨o', i₁, i₂, j₁, j₂, hd⟩ := h.exists_sumData
  rcases Orientation.eq_or_eq_neg o' oE (Fintype.card_fin _) with rfl | rfl
  · exact ⟨_, _, _, _, hd⟩
  · have he : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by simp
    let r := (ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)))ᗮ.reflection
    have hr : Orientation.map _ r.symm.toLinearEquiv (-oE) = oE := by
      have e : Orientation.map _ r.toLinearEquiv oE = -oE := by
        refine (congrArg (fun F : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) =>
          Orientation.map _ F oE) ?_).trans
          (Manifold.Orientation.map_smul_reflection_eq_neg he one_ne_zero one_pos oE)
        ext v : 1
        simp [r]
      rw [Submodule.reflection_symm, Orientation.map_neg, e]
      exact neg_neg oE
    have := hd.comp_isometry r
    rw [hr] at this
    exact ⟨_, _, _, _, this⟩

/-- Two embeddings of four-space that reverse one orientation preserve the standard one up to the
sign of the orientation of the target. -/
theorem exists_euclidean_preserves {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    {oX : Manifold.Orientation (𝓡∂ 4) X} {i i' : EuclideanSpace ℝ (Fin 4) → X}
    {oE : Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))}
    (h : (Manifold.Orientation.ofModel (𝓡 4) oE).Reverses oX i)
    (h' : (Manifold.Orientation.ofModel (𝓡 4) oE).Reverses oX i') :
    ∃ oX' : Manifold.Orientation (𝓡∂ 4) X, (Manifold.Orientation.euclidean 4).Preserves oX' i ∧
      (Manifold.Orientation.euclidean 4).Preserves oX' i' := by
  rcases Orientation.eq_or_eq_neg oE stdOrientation (Fintype.card_fin _) with rfl | rfl
  · exact ⟨-oX, h, h'⟩
  · refine ⟨oX, fun v => ?_, fun v => ?_⟩
    · have := h v
      rw [← Manifold.Orientation.neg_ofModel] at this
      exact Manifold.Orientation.preservesAt_neg_neg_iff.1 this
    · have := h' v
      rw [← Manifold.Orientation.neg_ofModel] at this
      exact Manifold.Orientation.preservesAt_neg_neg_iff.1 this

/-- An interior sum with a closed bordism diffeomorphic to the plane is a gluing at the point
`[0 : 0 : 1]` of the plane. -/
theorem exists_isOrientedGluing
    {S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡 4⟯ ProjectivePlane) (hψ : S.orientation.Preserves o ψ)
    (h : IsInteriorSum S W W') : ∃ i u₁ u₂, IsOrientedGluing o W W' i u₁ u₂ := by
  have : ConnectedSpace ProjectivePlane := HandleCalculus.ProjectivePlane.connectedSpace
  have : ConnectedSpace S.carrier := ψ.symm.toHomeomorph.surjective.connectedSpace
    ψ.symm.toHomeomorph.continuous
  -- an orientation of four-space that the chart of the plane reverses
  obtain ⟨oC, hoC⟩ := Manifold.Orientation.exists_ofModel_preserves (n := ∞) (by simp)
    (isLocalDiffeomorph_chartInv 2) o
  have hrev : (Manifold.Orientation.ofModel (𝓡 4) (-oC)).Reverses o (chartInv 2) := fun v => by
    rw [← Manifold.Orientation.neg_ofModel]
    exact Manifold.Orientation.preserves_neg_neg_iff.2 hoC v
  obtain ⟨i, i₂, _, _, hd⟩ := exists_isSumData_of_orientation h (-oC)
  have hi₂ : (Manifold.Orientation.ofModel (𝓡 4) (-oC)).Reverses S.orientation
      (ψ.symm ∘ chartInv 2) := fun v => Manifold.Orientation.PreservesAt.comp
    (Manifold.Orientation.preserves_neg_neg_iff.2 hψ.diffeomorph_symm _) (hrev v)
    (ψ.symm.contMDiff.mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_chartInv 2 v).contMDiffAt.mdifferentiableAt (by simp))
  -- the sum at this ball and the standard ball of the plane
  obtain ⟨V, j₁, j₂, hV⟩ := exists_isSumData (o := -oC) (W := W) (S := S) (i₁ := i)
    (i₂ := ψ.symm ∘ chartInv 2) hd.left hd.left_inj
    (fun v => IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_chartInv 2 v)
      (ψ.symm.isLocalDiffeomorph _))
    (ψ.symm.injective.comp (LeftInverse.injective (chartFun_chartInv 2))) hd.preserves hi₂
  -- the disc theorem in the plane
  obtain ⟨oS, hS, hS'⟩ := exists_euclidean_preserves hd.reverses hi₂
  obtain ⟨g, hg, hgi⟩ := HandleCalculus.exists_diffeomorph_eqOn_two S oS hd.right hd.right_inj hS
    hV.right hV.right_inj hS'
  obtain ⟨χ, hχ, hin, hout⟩ := exists_boundary_fix (HandleCalculus.equiv_of_sumData_eqOn hV
    (hd.map_summand g hg.1) (Set.eqOn_refl _ _) hgi.symm)
  have hW' := hV.map_right χ hχ hin hout
  exact ⟨i, χ ∘ j₁, (χ ∘ j₂) ∘ ψ.symm,
    { isCentreGluing :=
        IsSumData.isCentreGluing (W := W) (Diffeomorph.refl (𝓡∂ 4) W.carrier ∞) ψ hW'
      isLocalDiffeomorph := hd.left
      injective := hd.left_inj
      exists_orientation := ⟨-oC, hd.preserves, hrev⟩
      preserves₁ := hW'.preserves₁
      preserves₂ := fun q hq => by
        have hne : ψ.symm q ≠ (ψ.symm ∘ chartInv 2) 0 := fun e => hq (ψ.symm.injective e)
        exact Manifold.Orientation.PreservesAt.comp (hW'.preserves₂ _ hne) (hψ.diffeomorph_symm q)
          ((hW'.smooth₂ ⟨_, hne⟩).contMDiffAt.mdifferentiableAt (by simp))
          (ψ.symm.contMDiff.mdifferentiableAt (by simp))
      map_inEnd := hW'.map_inEnd
      map_outEnd := hW'.map_outEnd }⟩

/-- **Gluings at the centre are connected sums with the projective plane.** Let `S` be a closed
4-manifold diffeomorphic to the complex projective plane with the orientation `o`, and let `W` and
`W'` be closed oriented 4-manifolds.  Then `W'` is an oriented connected sum of `W` and `S` in the
official sense exactly when some maps glue `W` and the plane at the point `[0 : 0 : 1]` to `W'` and
respect the orientations. -/
theorem isConnectedSum_iff
    {W S W' : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡 4⟯ ProjectivePlane)
    (hψ : S.orientation.Preserves o ψ) :
    Manifold3.IsConnectedSum W.orientation S.orientation W'.orientation ↔
      ∃ i u₁ u₂, IsOrientedGluing o W W' i u₁ u₂ := by
  rw [Manifold3.isConnectedSum_iff_mapsInto]
  constructor
  · rintro ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    exact exists_isOrientedGluing ψ hψ ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, h12, h13, h14, fun a => isEmptyElim a, fun b => isEmptyElim b⟩
  · rintro ⟨i, u₁, u₂, h⟩
    obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, -, -⟩ :=
      h.isInteriorSum ψ hψ
    exact ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- **Gluings at the centre and sums of bordisms.** A bordism `W'` is a connected sum of the bordism
`W`, in its interior, with the complex projective plane oriented by `o`, one of the sums by which
`CP²`-stable diffeomorphism is defined, exactly when some maps glue `W` and the plane at the point
`[0 : 0 : 1]` to `W'` and respect the orientations and the ends. -/
theorem isProjectivePlaneSum_iff :
    IsProjectivePlaneSum o W W' ↔ ∃ i u₁ u₂, IsOrientedGluing o W W' i u₁ u₂ := by
  constructor
  · rintro ⟨S, ψ, hψ, h⟩
    exact exists_isOrientedGluing ψ hψ h
  · rintro ⟨i, u₁, u₂, h⟩
    exact isProjectivePlaneSum_of_isInteriorSum
      (h.isInteriorSum _ (preserves_projectivePlaneModelDiffeo o))

end Published2.Links.CentreGluing
