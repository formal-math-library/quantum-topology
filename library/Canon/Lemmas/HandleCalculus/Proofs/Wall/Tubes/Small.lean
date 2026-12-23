/-
Contractible circle tubes in four-manifolds.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyModels
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Sweep.Homotopic
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Models

/-!
# Contractible circle tubes

In a closed four-manifold two circle tubes with homotopic cores are, near their cores, carried to
one another or to one another's twist by an ambient isotopy.  So every tube about a contractible
circle is that of a surgery, the result being the sum with `S² × S²` or that with the two
projective planes.  In a simply connected manifold this holds for all tubes, and the result is
simply connected either way.

## Main results

* `HandleCalculus.Wall.IsCircleTube.exists_isotopy_pair_of_homotopic`: two tubes.
* `HandleCalculus.Wall.IsExchange.exists_of_eq_near`: exchanges see germs only.
* `HandleCalculus.Wall.IsCircleTube.exists_exchange_of_nullhomotopic`: contractible tubes.
* `HandleCalculus.Wall.IsCircleTube.exists_exchange`: surgeries exist.
-/

open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {Z M : ClosedFour} {T U : CircleModel → Z.carrier} {F : SphereModel → M.carrier}
  {h : Z.carrier → M.carrier}

/-- The core of a circle tube, as a curve. -/
def IsCircleTube.coreMap (hT : IsCircleTube Z T) : C(Circle, Z.carrier) :=
  ⟨fun θ => T (0, θ), hT.isLocalDiffeomorph.contMDiff.continuous.comp (Continuous.prodMk_right 0)⟩

/-- The core of a circle tube is an embedded smooth curve. -/
theorem IsCircleTube.isEmbeddedLoop_coreMap (hT : IsCircleTube Z T) :
    ContMDiff (𝓡 1) (𝓡∂ 4) ∞ hT.coreMap ∧ IsEmbeddedLoop (𝓡∂ 4) hT.coreMap := by
  refine ⟨hT.isLocalDiffeomorph.contMDiff.comp (contMDiff_const.prodMk contMDiff_id),
    fun θ θ' h => (Prod.ext_iff.1 (hT.injective h)).2, fun s => ?_⟩
  have hcs := hT.bijective_mfderiv_cover ((0 : EuclideanSpace ℝ (Fin 3)), s)
  have hd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡∂ 4)
      (fun y => T (coverModel y)) ((0 : EuclideanSpace ℝ (Fin 3)), s) :=
    (hT.isLocalDiffeomorph.contMDiff.comp
      isLocalDiffeomorph_coverModel.contMDiff).mdifferentiableAt (by simp)
  have hi : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)
      (fun u : ℝ => ((0 : EuclideanSpace ℝ (Fin 3)), u)) s
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) :=
    (hasFDerivAt_prodMk_right (0 : EuclideanSpace ℝ (Fin 3)) s).hasMFDerivAt
  rw [IsRegularAt, show (fun u => hT.coreMap (Circle.exp u)) =
    (fun y => T (coverModel y)) ∘ fun u : ℝ => ((0 : EuclideanSpace ℝ (Fin 3)), u) from rfl,
    (hd.hasMFDerivAt.comp s hi).mfderiv]
  exact fun u v huv => (Prod.ext_iff.1 (hcs.1 huv)).2

/-- Closed curves in a simply connected space are homotopic. -/
theorem homotopic_of_simplyConnected {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    (γ γ' : C(Circle, X)) : γ.Homotopic γ' := by
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop (γ 1) γ
  obtain ⟨g', hg'⟩ := FundamentalGroup.exists_representsLoop (γ 1) γ'
  exact hg.homotopic (Subsingleton.elim g' g ▸ hg')

/-- **Two tubes with homotopic cores**: after an ambient isotopy they agree near the core, or one
is the twist of the other there. -/
theorem IsCircleTube.exists_isotopy_pair_of_homotopic (hT : IsCircleTube Z T)
    (hU : IsCircleTube Z U) (hc : hU.coreMap.Homotopic hT.coreMap) :
    ∃ (Φ : ℝ → Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier) (ε : ℝ), IsAmbientIsotopy Z univ Φ ∧ 0 < ε ∧
      ((∀ p : CircleModel, ‖p.1‖ ≤ ε → Φ 1 (U p) = T p) ∨
        ∀ p : CircleModel, ‖p.1‖ ≤ ε → Φ 1 (U p) = linearTube T axialTwist p) := by
  obtain ⟨hU1, hU2⟩ := hU.isEmbeddedLoop_coreMap
  obtain ⟨hT1, hT2⟩ := hT.isEmbeddedLoop_coreMap
  obtain ⟨Φ, hΦ, hc⟩ := exists_ambientIsotopy_of_homotopic hU1 hT1 hU2 hT2 hc
  have hU' : IsCircleTube Z (Φ 1 ∘ U) :=
    ⟨fun p => IsLocalDiffeomorphAt.comp _ _ (hU.isLocalDiffeomorph p) ((Φ 1).isLocalDiffeomorph _),
      (Φ 1).injective.comp hU.injective, fun p =>
        Manifold.Orientation.PreservesAt.comp (hΦ.preserves 1 _) (hU.preserves p)
          ((Φ 1).mdifferentiable (by simp) _)
          (hU.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))⟩
  obtain ⟨Ψ, ε, hΨ, -, hε, hend⟩ :=
    hT.exists_isotopy_or_twist hU' hc isOpen_univ (subset_univ _)
  exact ⟨_, ε, hΦ.trans hΨ, hε, hend⟩

/-- **Two tubes in a simply connected manifold**: after an ambient isotopy they agree near the
core, or one is the twist of the other there. -/
theorem IsCircleTube.exists_isotopy_pair [SimplyConnectedSpace Z.carrier] (hT : IsCircleTube Z T)
    (hU : IsCircleTube Z U) :
    ∃ (Φ : ℝ → Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier) (ε : ℝ), IsAmbientIsotopy Z univ Φ ∧ 0 < ε ∧
      ((∀ p : CircleModel, ‖p.1‖ ≤ ε → Φ 1 (U p) = T p) ∨
        ∀ p : CircleModel, ‖p.1‖ ≤ ε → Φ 1 (U p) = linearTube T axialTwist p) :=
  hT.exists_isotopy_pair_of_homotopic hU (homotopic_of_simplyConnected _ _)

/-- A circle in a ball is contractible. -/
theorem IsCircleTube.nullhomotopic_of_ball (hT : IsCircleTube Z T)
    {i : EuclideanSpace ℝ (Fin 4) → Z.carrier} (hi : Z.IsBall i)
    (h : ∀ θ, T (0, θ) ∈ range i) : hT.coreMap.Nullhomotopic := by
  have he : IsOpenEmbedding i := .of_continuous_injective_isOpenMap
    hi.1.contMDiff.continuous hi.2.1 hi.1.isOpenMap
  let e := he.isEmbedding.toHomeomorph
  let γ : C(Circle, EuclideanSpace ℝ (Fin 4)) :=
    ⟨fun θ => e.symm ⟨T (0, θ), h θ⟩,
      e.symm.continuous.comp (hT.coreMap.continuous.subtype_mk h)⟩
  have hγ : (⟨i, he.continuous⟩ : C(_, Z.carrier)).comp γ = hT.coreMap :=
    ContinuousMap.ext fun θ => congrArg Subtype.val (e.apply_symm_apply ⟨T (0, θ), h θ⟩)
  exact hγ ▸ ((id_nullhomotopic _).comp_left γ).comp_right _

/-- **Exchanges see germs only**: a positive diffeomorphism which carries a tube of an exchange
near the core to another tube gives an exchange along a thinner copy of that one. -/
theorem IsExchange.exists_of_eq_near (e : IsExchange Z M T F h)
    (φ : Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier) (hφ : Z.orientation.Preserves Z.orientation φ)
    {ε : ℝ} (hε : 0 < ε) (heq : ∀ p : CircleModel, ‖p.1‖ ≤ ε → φ (T p) = U p) :
    ∃ F' h', IsExchange Z M (thinCircle ε U) F' h' := by
  have he : φ ∘ thinCircle ε T = thinCircle ε U :=
    funext fun p => heq (squash ε p.1, p.2) (norm_squash_lt hε p.1).le
  exact ⟨_, _, he ▸ (e.thin hε).map_source φ hφ⟩

/-- The inverse of a map which carries a tube near the core to another carries that one back. -/
theorem symm_eq_near {φ : Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier} {ε : ℝ}
    (heq : ∀ p : CircleModel, ‖p.1‖ ≤ ε → φ (U p) = T p) :
    ∀ p : CircleModel, ‖p.1‖ ≤ ε → φ.symm (T p) = U p := fun p hp => by
  rw [← heq p hp, φ.symm_apply_apply]

/-- The twist keeps the distance from the core. -/
theorem norm_twistModel (p : CircleModel) : ‖(axialTwist p.2 p.1 : EuclideanSpace ℝ (Fin 3))‖ =
    ‖p.1‖ := by
  rw [axialTwist_apply, BordismB.norm_axialRotation]

/-- A model of the sum of the two projective planes, with its tubes. -/
theorem exists_planesModel :
    ∃ (B : ClosedFour) (Q Q₂ : SphereModel → B.carrier), SimplyConnectedSpace B.carrier ∧
      HasDiagForm B 1 1 ∧
      IsTwoTubeModel (fun p => (BordismB.gluckTwist p).1) B.orientation Q Q₂ := by
  obtain ⟨B, i₁, i₂, j₁, j₂, Q, Q₂, hd, hQ⟩ := BordismB.exists_projectivePlanesTubes
  have := simplyConnectedSpace_projectivePlaneModel Kirby.ProjectivePlane.orientation
  have := simplyConnectedSpace_projectivePlaneModel (-Kirby.ProjectivePlane.orientation)
  refine ⟨B, Q, Q₂, simplyConnectedSpace_interiorSum hd.isInteriorSum, ?_, hQ⟩
  obtain ⟨o, ho, h₁, h₂⟩ := hasDiagForm_projectivePlane
  rcases ho with rfl | rfl
  · exact h₁.sum hd.isInteriorSum h₂
  · rw [Manifold.Orientation.neg_neg] at h₂
    exact h₂.sum hd.isInteriorSum h₁

/-- Every contractible circle tube has, thinned, an exchange with the sum with `S² × S²` or with
that with a model of the twisted tube. -/
theorem IsCircleTube.exists_exchange_of_nullhomotopic [ConnectedSpace Z.carrier]
    (hU : IsCircleTube Z U) (hn : hU.coreMap.Nullhomotopic) {B : ClosedFour}
    {Q Q₂ : SphereModel → B.carrier}
    (hQ : IsTwoTubeModel (fun p => (BordismB.gluckTwist p).1) B.orientation Q Q₂) :
    ∃ (r : ℝ) (M : ClosedFour) (F : SphereModel → M.carrier) (h : Z.carrier → M.carrier), 0 < r ∧
      (BordismB.IsSphereProductSum Z M ∨ BordismB.IsInteriorSum B Z M) ∧
      IsExchange Z M (thinCircle r U) F h := by
  obtain ⟨x, hx⟩ := exists_isInteriorPoint Z
  obtain ⟨W, hW⟩ := BordismB.exists_isSphereProductSum Z hx
  obtain ⟨T, F, h, W', F', h', i, e, hW', e', hi, hTi⟩ := exists_smallTube_ball hW hQ
  obtain ⟨y, hy⟩ := hn
  obtain ⟨z, hz⟩ := e.circleTube.nullhomotopic_of_ball hi hTi
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 4) Z.carrier
  obtain ⟨Φ, ε, hΦ, hε, hcase⟩ := e.circleTube.exists_isotopy_pair_of_homotopic hU
    (hy.trans ((ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined y z)).trans hz.symm))
  have hpres := (hΦ.preserves 1).diffeomorph_symm
  rcases hcase with heq | heq
  · obtain ⟨G, k, hk⟩ := e.exists_of_eq_near (Φ 1).symm hpres hε (symm_eq_near heq)
    exact ⟨ε, W, G, k, hε, Or.inl hW, hk⟩
  · obtain ⟨G, k, hk⟩ := e'.exists_of_eq_near (Φ 1).symm hpres hε (symm_eq_near heq)
    exact ⟨ε, W', G, k, hε, Or.inr hW', hk⟩

/-- Every circle tube of a simply connected manifold has, thinned, an exchange with the sum with
`S² × S²` or with that with a model of the twisted tube. -/
theorem IsCircleTube.exists_exchange_of_model [SimplyConnectedSpace Z.carrier]
    (hU : IsCircleTube Z U) {B : ClosedFour} {Q Q₂ : SphereModel → B.carrier}
    (hQ : IsTwoTubeModel (fun p => (BordismB.gluckTwist p).1) B.orientation Q Q₂) :
    ∃ (r : ℝ) (M : ClosedFour) (F : SphereModel → M.carrier) (h : Z.carrier → M.carrier), 0 < r ∧
      (BordismB.IsSphereProductSum Z M ∨ BordismB.IsInteriorSum B Z M) ∧
      IsExchange Z M (thinCircle r U) F h :=
  hU.exists_exchange_of_nullhomotopic ⟨_, homotopic_of_simplyConnected _ (.const _ (U (0, 1)))⟩ hQ

/-- **Surgeries exist**: every circle tube of a simply connected manifold has, thinned, an
exchange with a simply connected manifold. -/
theorem IsCircleTube.exists_exchange [SimplyConnectedSpace Z.carrier] (hU : IsCircleTube Z U) :
    ∃ (r : ℝ) (M : ClosedFour) (F : SphereModel → M.carrier) (h : Z.carrier → M.carrier),
      0 < r ∧ SimplyConnectedSpace M.carrier ∧ IsExchange Z M (thinCircle r U) F h := by
  obtain ⟨B, Q, Q₂, hB, -, hQ⟩ := exists_planesModel
  obtain ⟨r, M, F, h, hr, hs, e⟩ := hU.exists_exchange_of_model hQ
  refine ⟨r, M, F, h, hr, ?_, e⟩
  rcases hs with ⟨S, ψ, -, hs⟩ | hs
  · have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := SimplyConnectedSpace.prod
    have : SimplyConnectedSpace S.carrier :=
      ψ.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
    exact simplyConnectedSpace_interiorSum hs
  · exact simplyConnectedSpace_interiorSum hs

end HandleCalculus.Wall
