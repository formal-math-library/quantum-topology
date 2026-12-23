/-
Lifting a collar to the orientation double covers.
-/
import Canon.Lemmas.Links2.Bordism.OrientationCoverLift
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.Prod

/-!
# Lifting a collar to the orientation double covers

Let `c : [0, ∞) × M → S` be a local diffeomorphism, for example a collar of a part `M` of the
boundary of `S`.  For each of the two orientations of `[0, ∞)` it lifts to a map from the product
of `[0, ∞)` and the orientation double cover of `M` to the orientation double cover of `S`.  The
lift is injective when `c` is, and its image is the preimage of the image of `c`.

## Main definitions and results

* `Published2.OrientationCover.collarLift`: the lift.
* `Published2.OrientationCover.isLocalDiffeomorph_collarLift`,
  `Published2.OrientationCover.preserves_collarLift`: it is a local diffeomorphism and preserves
  orientation.
* `Published2.OrientationCover.injective_collarLift`,
  `Published2.OrientationCover.image_collarLift`: its injectivity and its image.
-/

open Module Manifold Manifold.TwistedIBundle Set
open scoped Manifold Topology ContDiff

noncomputable section

namespace Published2.OrientationCover

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) S] [IsManifold (𝓡∂ (m + 1)) ∞ S]
  {c : EuclideanHalfSpace 1 × M → S}

omit [IsManifold (𝓡∂ (m + 1)) ∞ S] in
/-- A local diffeomorphism of `[0, ∞) × M` composed with the projection of the orientation double
cover of `M` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_comp_proj
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      fun q : EuclideanHalfSpace 1 × Cover (𝓡 m) M => c (q.1, Cover.proj q.2) := by
  have h : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞
      (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1)
        (Cover.proj : Cover (𝓡 m) M → M)) :=
    IsLocalDiffeomorph.prodMap (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
      Cover.isLocalDiffeomorph_proj
  exact fun q => IsLocalDiffeomorphAt.comp _ _ (h q) (hc _)

/-- The lift to the orientation double covers of a local diffeomorphism `c` from the product
`[0, ∞) × M`, for an orientation `o` of `[0, ∞)`: the pair of `t` and a local orientation `ω` of
`M` at `x` goes to `c (t, x)` with the image of the product of `o` and `ω` under the differential
of `c`. -/
def collarLift (o : Manifold.Orientation (𝓡∂ 1) (EuclideanHalfSpace 1))
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) :
    EuclideanHalfSpace 1 × Cover (𝓡 m) M → Cover (𝓡∂ (m + 1)) S :=
  lift (o.prod Cover.orientation) _ (isLocalDiffeomorph_comp_proj hc)

variable (o : Manifold.Orientation (𝓡∂ 1) (EuclideanHalfSpace 1))
  (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c)

/-- The lift lies over the collar. -/
theorem proj_collarLift (q : EuclideanHalfSpace 1 × Cover (𝓡 m) M) :
    Cover.proj (collarLift o hc q) = c (q.1, Cover.proj q.2) :=
  rfl

/-- The lift is a local diffeomorphism. -/
theorem isLocalDiffeomorph_collarLift :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ (collarLift o hc) :=
  isLocalDiffeomorph_lift _ _ _

/-- The lift preserves orientation. -/
theorem preserves_collarLift :
    (o.prod Cover.orientation).Preserves Cover.orientation (collarLift o hc) :=
  preserves_lift _ _ _

/-- A map between the double covers that lies over the collar near a point and preserves
orientation there agrees with the lift at this point. -/
theorem eq_collarLift_apply {g : EuclideanHalfSpace 1 × Cover (𝓡 m) M → Cover (𝓡∂ (m + 1)) S}
    {q : EuclideanHalfSpace 1 × Cover (𝓡 m) M}
    (hg : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) g q)
    (h : ∀ᶠ r in 𝓝 q, Cover.proj (g r) = c (r.1, Cover.proj r.2))
    (hgo : (o.prod Cover.orientation).PreservesAt Cover.orientation g q) :
    g q = collarLift o hc q :=
  eq_lift_apply _ _ _ hg h hgo

/-- The lift is compatible with the deck involutions. -/
theorem collarLift_deck (q : EuclideanHalfSpace 1 × Cover (𝓡 m) M) :
    collarLift o hc (q.1, Cover.deck q.2) = Cover.deck (collarLift o hc q) := by
  have h := Manifold.Orientation.Preserves.prodMap (fun x => o.preservesAt_id x)
    (Cover.reverses_deck (I := 𝓡 m) (S := M)) mdifferentiable_id
    ((Cover.contMDiff_deck (n := 1)).mdifferentiable one_ne_zero)
  rw [Manifold.Orientation.prod_neg] at h
  exact lift_apply_of_reverses _ _ _
    (mdifferentiable_id.prodMap ((Cover.contMDiff_deck (n := 1)).mdifferentiable one_ne_zero))
    h (fun _ => rfl) q

/-- The lift of an injective map is injective. -/
theorem injective_collarLift (hci : Function.Injective c) :
    Function.Injective (collarLift o hc) := by
  intro q r h
  have h1 : ((q.1, Cover.proj q.2) : EuclideanHalfSpace 1 × M) = (r.1, Cover.proj r.2) :=
    hci (congrArg Cover.proj h)
  rcases Cover.eq_or_eq_deck_of_proj_eq (Prod.mk.inj h1).2 with h2 | h2
  · exact Prod.ext (Prod.mk.inj h1).1 h2
  · have h3 : q = (r.1, Cover.deck r.2) := Prod.ext (Prod.mk.inj h1).1 h2
    rw [h3, collarLift_deck] at h
    exact absurd h (Cover.deck_ne _)

/-- The image under the lift of the part over a subset of `[0, ∞)` is the preimage of the image of
this part. -/
theorem image_collarLift (T : Set (EuclideanHalfSpace 1)) :
    collarLift o hc '' {q | q.1 ∈ T} = Cover.proj ⁻¹' (c '' {q | q.1 ∈ T}) := by
  ext ζ
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(q.1, Cover.proj q.2), hq, rfl⟩
  · rintro ⟨p, hp, h⟩
    obtain ⟨ξ, hξ⟩ := Cover.surjective_proj (I := 𝓡 m) p.2
    have h1 : Cover.proj ζ = Cover.proj (collarLift o hc (p.1, ξ)) := by
      rw [← h]
      exact congrArg c (Prod.ext rfl hξ.symm)
    rcases Cover.eq_or_eq_deck_of_proj_eq h1 with h2 | h2
    · exact ⟨(p.1, ξ), hp, h2.symm⟩
    · exact ⟨(p.1, Cover.deck ξ), hp, (collarLift_deck o hc (p.1, ξ)).trans h2.symm⟩

end Published2.OrientationCover

end
