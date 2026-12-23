/-
The orientation double covers of closed manifolds and of bordisms.
-/
import Canon.Lemmas.Links2.Proofs.Bordism.UnorientedComp
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.OrientationDouble
import Canon.Published2.Bordism.OrientationDouble

/-!
# Orientation double covers of closed manifolds and of bordisms

The orientation double cover of a closed manifold `X` is the closed oriented manifold of the pairs
of a point of `X` and an orientation of the tangent space there, both for the proofs
(`Canon.ClosedManifold.orientationDouble`) and officially (`Published2.Bordism.manifoldDouble`).
Keeping the pairs is a diffeomorphism of the two which preserves the orientations.

The double cover of a bordism from `X` to `Y` is a bordism between the double covers of `X` and `Y`,
both for the proofs (`Canon.UnorientedBordism.orientationDouble`) and officially
(`Published2.Bordism.bordismDouble`).  The two bordisms are diffeomorphic over the bordism.  The
diffeomorphism preserves the orientations, and it extends the diffeomorphisms of the ends along the
whole collars.

## Main definitions

* `Published2.Links.Bordism.manifoldDoubleDiffeomorph`: the diffeomorphism for a closed manifold.
* `Published2.Links.Bordism.bordismDoubleDiffeomorph`: the diffeomorphism for a bordism.

## Main results

* `Published2.Links.Bordism.existsUnique_manifoldDouble`
* `Published2.Links.Bordism.existsUnique_bordismDouble`
-/

open scoped Manifold ContDiff Topology
open Set Function Module
open Manifold.TwistedIBundle (Cover)
open Published2.Bordism (manifoldDouble bordismDouble)
open Published2.OrientationCover (lift preserves_lift isLocalDiffeomorph_lift bijective_lift
  eq_lift_apply eq_collarLift_apply)

noncomputable section

namespace Published2.Links.Bordism

/-! ### The double cover of the proofs over a diffeomorphic manifold -/

section Over

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {S : Type*} [TopologicalSpace S] [ChartedSpace G S]

/-- The projection of the orientation cover of the proofs, followed by a diffeomorphism, is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_comp_base (Q : M ≃ₘ^∞⟮I, J⟯ S) :
    IsLocalDiffeomorph I J ∞ (Q ∘ (Canon.OrientationCover.base (I := I) (M := M))) := fun q =>
  (Canon.OrientationCover.isLocalDiffeomorph_base q).comp _ _ (Q.isLocalDiffeomorph _)

variable [IsManifold J ∞ S] (Q : M ≃ₘ^∞⟮I, J⟯ S)
  (o : Manifold.Orientation I (Canon.OrientationCover I M))
  (ho : o.Reverses o Canon.OrientationCover.flip)

/-- The lift of a diffeomorphism to the orientation covers, for an orientation of the source which
the exchange of the sheets reverses. -/
def coverDiffeomorph : Canon.OrientationCover I M ≃ₘ^∞⟮I, J⟯ Cover J S :=
  (isLocalDiffeomorph_lift o _ (isLocalDiffeomorph_comp_base Q)).diffeomorphOfBijective
    (bijective_lift o _ _ ((Canon.OrientationCover.contMDiff_flip (n := 1)).mdifferentiable
      one_ne_zero) ho (fun _ => rfl)
      (fun _ _ h => Canon.OrientationCover.eq_or_eq_flip (Q.injective h))
      (Q.surjective.comp fun x => ⟨⟨x, (Module.finBasis ℝ E).orientation⟩, rfl⟩))

/-- The lift lies over the diffeomorphism. -/
theorem proj_coverDiffeomorph (q : Canon.OrientationCover I M) :
    Cover.proj (coverDiffeomorph Q o ho q) = Q q.base :=
  rfl

/-- The lift preserves the orientations. -/
theorem preserves_coverDiffeomorph : o.Preserves Cover.orientation (coverDiffeomorph Q o ho) :=
  preserves_lift o _ (isLocalDiffeomorph_comp_base Q)

/-- A map over the diffeomorphism which preserves the orientations is the lift. -/
theorem eq_coverDiffeomorph {g : Canon.OrientationCover I M → Cover J S}
    (hg : MDifferentiable I J g) (h : ∀ q, Cover.proj (g q) = Q q.base)
    (hgo : o.Preserves Cover.orientation g) : g = coverDiffeomorph Q o ho :=
  funext fun q => eq_lift_apply o _ (isLocalDiffeomorph_comp_base Q) (hg q)
    (Filter.Eventually.of_forall h) (hgo q)

end Over

/-- The exchange of the sheets reverses the orientation of the cover. -/
theorem reverses_flip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] :
    (Manifold.Orientation.ofOther (Canon.OrientationCover.orientation (I := I) (M := M))).Reverses
      (Manifold.Orientation.ofOther Canon.OrientationCover.orientation)
      Canon.OrientationCover.flip :=
  (Manifold.Orientation.reverses_toOther_iff _ _ _).1
    Canon.OrientationCover.isOrientationReversing_flip

variable {m : ℕ}

/-! ### Closed manifolds -/

section Closed

variable (X : Canon.ClosedManifold m)

/-- **The double cover of a closed manifold.**  Keeping the pairs of a point and an orientation is a
diffeomorphism from the double cover of the proofs to the official one. -/
def manifoldDoubleDiffeomorph :
    (BordismB.ClosedOrientedManifold.ofOther X.orientationDouble).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯
      (manifoldDouble (Unoriented.BordismB.ClosedManifold.ofOther X)).carrier :=
  coverDiffeomorph (Diffeomorph.refl (𝓡 m) X.carrier ∞) _ reverses_flip

/-- The diffeomorphism sends the pair of a point and an orientation there to the same pair. -/
theorem manifoldDoubleDiffeomorph_apply (q : X.orientationDouble.carrier) :
    manifoldDoubleDiffeomorph X q = (Cover.mk q.base q.orient : Cover (𝓡 m) X.carrier) := by
  refine Cover.ext rfl (Published2.OrientationCover.eq_of_carriesOrientation
    (Published2.OrientationCover.carriesOrientation_lift
      (Manifold.Orientation.ofOther Canon.OrientationCover.orientation) _
      (isLocalDiffeomorph_comp_base (Diffeomorph.refl (𝓡 m) X.carrier ∞)) q) ?_)
  exact (Canon.preservesOrientation_iff_exists_linearEquiv _ _ _).1
    (Canon.OrientationCover.preservesOrientation_base q)

/-- The diffeomorphism of the double covers preserves the orientations. -/
theorem preserves_manifoldDoubleDiffeomorph :
    (BordismB.ClosedOrientedManifold.ofOther X.orientationDouble).orientation.Preserves
      (manifoldDouble (Unoriented.BordismB.ClosedManifold.ofOther X)).orientation
      (manifoldDoubleDiffeomorph X) :=
  preserves_coverDiffeomorph _ _ _

/-- **The orientation double cover of a closed manifold.**  Exactly one diffeomorphism from the
double cover of the proofs to the official one keeps the points of the manifold and preserves the
orientations. -/
theorem existsUnique_manifoldDouble :
    ∃! Φ : (BordismB.ClosedOrientedManifold.ofOther X.orientationDouble).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯
        (manifoldDouble (Unoriented.BordismB.ClosedManifold.ofOther X)).carrier,
      (∀ q, Cover.proj (Φ q) = q.base) ∧
        (BordismB.ClosedOrientedManifold.ofOther X.orientationDouble).orientation.Preserves
          (manifoldDouble (Unoriented.BordismB.ClosedManifold.ofOther X)).orientation Φ :=
  ⟨manifoldDoubleDiffeomorph X, ⟨fun _ => rfl, preserves_manifoldDoubleDiffeomorph X⟩,
    fun Φ hΦ => Diffeomorph.ext fun q => congrFun (eq_coverDiffeomorph
      (Diffeomorph.refl (𝓡 m) X.carrier ∞) _ reverses_flip (Φ.mdifferentiable (by simp)) hΦ.1
      hΦ.2) q⟩

variable {X} in
/-- A map from `[0, ∞)` times the double cover of `X` which lies over a collar and preserves the
orientations is the lift of the collar. -/
theorem eq_collarLift {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace (m + 1)) S]
    [IsManifold (𝓡∂ (m + 1)) ∞ S] {c : EuclideanHalfSpace 1 × X.carrier → S}
    (o : Manifold.Orientation (𝓡∂ 1) (EuclideanHalfSpace 1))
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c)
    {g : EuclideanHalfSpace 1 × X.orientationDouble.carrier → Cover (𝓡∂ (m + 1)) S}
    (hg : MDifferentiable ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) g)
    (h : ∀ q, Cover.proj (g q) = c (q.1, q.2.base))
    (hgo : (o.prod (Manifold.Orientation.ofOther X.orientationDouble.orientation)).Preserves
      Cover.orientation g) (t : EuclideanHalfSpace 1) (ξ : X.orientationDouble.carrier) :
    g (t, ξ) = Published2.OrientationCover.collarLift o hc (t, manifoldDoubleDiffeomorph X ξ) := by
  set Φ := manifoldDoubleDiffeomorph X
  have hΦ : MDifferentiable ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m))
      (Prod.map (id : EuclideanHalfSpace 1 → _) Φ.symm) :=
    mdifferentiable_id.prodMap (Φ.symm.mdifferentiable (by simp))
  have key := eq_collarLift_apply o hc (g := g ∘ Prod.map id Φ.symm) (q := (t, Φ ξ))
    ((hg _).comp _ (hΦ _)) (Filter.Eventually.of_forall fun r => ?_) ?_
  · refine Eq.trans ?_ key
    exact congrArg (fun x => g (t, x)) (Φ.symm_apply_apply ξ).symm
  · refine (h _).trans (congrArg (fun x => c (r.1, x)) ?_)
    exact congrArg Cover.proj (Φ.apply_symm_apply r.2)
  · exact (hgo _).comp (Manifold.Orientation.Preserves.prodMap (fun x => o.preservesAt_id x)
      (preserves_manifoldDoubleDiffeomorph X).diffeomorph_symm mdifferentiable_id
      (Φ.symm.mdifferentiable (by simp)) _) (hg _) (hΦ _)

end Closed

/-! ### Bordisms -/

section Bordism

variable {X Y : Canon.ClosedManifold m} (W : Canon.UnorientedBordism X Y)

/-- The exchange of the sheets of the double cover also reverses the orientation with the sign
`(-1) ^ m`. -/
theorem reverses_flip_signed :
    (signed m (Manifold.Orientation.ofOther W.orientationDouble.orientation)).Reverses
      (signed m (Manifold.Orientation.ofOther W.orientationDouble.orientation))
      Canon.OrientationCover.flip := by
  have h := (preserves_signed_iff m).2 (reverses_flip (I := Canon.collarModel m) (M := W.carrier))
  rwa [signed_neg] at h

/-- **The double cover of a bordism.**  The diffeomorphism over the bordism `W` from the double
cover of the proofs to the official one which preserves the official orientations. -/
def bordismDoubleDiffeomorph :
    (official W.orientationDouble).carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯
      (bordismDouble (UnorientedBordism.official W)).carrier :=
  (officialDiffeomorph W.orientationDouble).symm.trans
    (coverDiffeomorph (UnorientedBordism.officialDiffeomorph W) _ (reverses_flip_signed W))

/-- The diffeomorphism lies over the bordism. -/
theorem proj_bordismDoubleDiffeomorph (q : W.orientationDouble.carrier) :
    Cover.proj (bordismDoubleDiffeomorph W (officialPoint W.orientationDouble q)) =
      UnorientedBordism.officialPoint W q.base :=
  rfl

/-- The diffeomorphism preserves the orientations. -/
theorem preserves_bordismDoubleDiffeomorph :
    (official W.orientationDouble).orientation.Preserves
      (bordismDouble (UnorientedBordism.official W)).orientation (bordismDoubleDiffeomorph W) :=
  fun w => (preserves_coverDiffeomorph (UnorientedBordism.officialDiffeomorph W) _
    (reverses_flip_signed W) _).comp
      (Manifold.ModelChange.preserves_equiv_symm _ _
        (signed m (Manifold.Orientation.ofOther W.orientationDouble.orientation)) w)
      ((coverDiffeomorph (UnorientedBordism.officialDiffeomorph W) _
        (reverses_flip_signed W)).mdifferentiable (by simp) _)
      ((officialDiffeomorph W.orientationDouble).symm.mdifferentiable (by simp) w)

/-- The diffeomorphism matches the incoming collars: along them it is the diffeomorphism of the
double covers of the incoming ends. -/
theorem bordismDoubleDiffeomorph_inCollar (t : EuclideanHalfSpace 1)
    (ξ : X.orientationDouble.carrier) :
    bordismDoubleDiffeomorph W ((official W.orientationDouble).inCollar (t, ξ)) =
      (bordismDouble (UnorientedBordism.official W)).inCollar
        (t, manifoldDoubleDiffeomorph X ξ) := by
  have h1 := (official W.orientationDouble).isLocalDiffeomorph_inCollar.mdifferentiable (by simp)
  have h2 := (bordismDoubleDiffeomorph W).mdifferentiable (by simp)
  exact eq_collarLift BordismB.halfLine (UnorientedBordism.official W).isLocalDiffeomorph_inCollar
    (g := bordismDoubleDiffeomorph W ∘ (official W.orientationDouble).inCollar) (h2.comp h1)
    (fun _ => rfl) (fun q => (preserves_bordismDoubleDiffeomorph W _).comp
      ((official W.orientationDouble).preserves_inCollar q) (h2 _) (h1 q)) t ξ

/-- The diffeomorphism matches the outgoing collars: along them it is the diffeomorphism of the
double covers of the outgoing ends. -/
theorem bordismDoubleDiffeomorph_outCollar (t : EuclideanHalfSpace 1)
    (ξ : Y.orientationDouble.carrier) :
    bordismDoubleDiffeomorph W ((official W.orientationDouble).outCollar (t, ξ)) =
      (bordismDouble (UnorientedBordism.official W)).outCollar
        (t, manifoldDoubleDiffeomorph Y ξ) := by
  have h1 := (official W.orientationDouble).isLocalDiffeomorph_outCollar.mdifferentiable (by simp)
  have h2 := (bordismDoubleDiffeomorph W).mdifferentiable (by simp)
  refine eq_collarLift (-BordismB.halfLine)
    (UnorientedBordism.official W).isLocalDiffeomorph_outCollar
    (g := bordismDoubleDiffeomorph W ∘ (official W.orientationDouble).outCollar) (h2.comp h1)
    (fun _ => rfl) (fun q => ?_) t ξ
  rw [Manifold.Orientation.neg_prod]
  exact Manifold.Orientation.preservesAt_neg_left_iff.2
    ((Manifold.Orientation.preservesAt_neg_neg_iff.2 (preserves_bordismDoubleDiffeomorph W _)).comp
      ((official W.orientationDouble).reverses_outCollar q) (h2 _) (h1 q))

/-- **The orientation double cover of a bordism.**  Exactly one diffeomorphism from the double cover
of the proofs to the official one keeps the points of the bordism and preserves the orientations.
It matches the collars along the diffeomorphisms of the double covers of the ends. -/
theorem existsUnique_bordismDouble :
    ∃! Ψ : (official W.orientationDouble).carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯
        (bordismDouble (UnorientedBordism.official W)).carrier,
      (∀ q : W.orientationDouble.carrier,
        Cover.proj (Ψ (officialPoint W.orientationDouble q)) =
          UnorientedBordism.officialPoint W q.base) ∧
      (official W.orientationDouble).orientation.Preserves
        (bordismDouble (UnorientedBordism.official W)).orientation Ψ ∧
      (∀ t ξ, Ψ ((official W.orientationDouble).inCollar (t, ξ)) =
        (bordismDouble (UnorientedBordism.official W)).inCollar
          (t, manifoldDoubleDiffeomorph X ξ)) ∧
      ∀ t ξ, Ψ ((official W.orientationDouble).outCollar (t, ξ)) =
        (bordismDouble (UnorientedBordism.official W)).outCollar
          (t, manifoldDoubleDiffeomorph Y ξ) := by
  refine ⟨bordismDoubleDiffeomorph W, ⟨proj_bordismDoubleDiffeomorph W,
    preserves_bordismDoubleDiffeomorph W, bordismDoubleDiffeomorph_inCollar W,
    bordismDoubleDiffeomorph_outCollar W⟩, fun Ψ ⟨hΨ, hΨo, _⟩ => ?_⟩
  have h := eq_coverDiffeomorph (UnorientedBordism.officialDiffeomorph W) _
    (reverses_flip_signed W) (g := Ψ ∘ officialPoint W.orientationDouble)
    ((Ψ.mdifferentiable (by simp)).comp
      ((officialDiffeomorph W.orientationDouble).mdifferentiable (by simp))) hΨ fun q =>
        (hΨo _).comp (Manifold.ModelChange.preserves_equiv _ _
          (signed m (Manifold.Orientation.ofOther W.orientationDouble.orientation)) q)
          (Ψ.mdifferentiable (by simp) _)
          ((officialDiffeomorph W.orientationDouble).mdifferentiable (by simp) q)
  refine Diffeomorph.ext fun w => ?_
  obtain ⟨q, rfl⟩ := (officialPoint W.orientationDouble).surjective w
  exact congrFun h q

end Bordism

end Published2.Links.Bordism
