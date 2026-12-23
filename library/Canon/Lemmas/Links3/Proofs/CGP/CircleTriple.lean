import Canon.Lemmas.Links3.Proofs.CGP.ColouredTriple
import Canon.Lemmas.Links3.Proofs.CGP.DrawnUnknot
import Canon.Lemmas.Links3.Proofs.CGP.SphereUnknot
import Canon.Published3.CGP.UnknotTriple

/-!
# The triple of the coloured circle in the sphere

The proofs on coloured triples put the coloured circle into the 3-sphere, with the class that has a
given value on its meridians.  This is the official triple of the coloured unknot
(`Published3.ColouredTriple.unknot`) with the class of that value, up to diffeomorphism: the
meridians of a triple of the proofs are meridians of the official ribbon graph, and those of the
circle generate the homology of its complement.

## Main results

* `Published3.Links.exists_isMeridian_of_isTripleReading`: meridians of triples.
* `Published3.Links.isDiffeomorphic_circleTriple`: the triple of the coloured circle.
-/

open CategoryTheory Set Function AlgebraicTopology QuantumGroup UnrolledSl2 Canon
open Canon.RibbonGraphExamples
open RibbonGraphB (InManifold)
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

attribute [local instance] CGP.Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

section Meridian

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {κ : Type*}
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}

/-- A meridian of a strand is one of a ribbon graph that has the velocities of the strand among its
tangent vectors. -/
private theorem exists_isMeridian {T : InManifold C o} {X : C}
    {G : EmbeddedRibbonGraph κ Coupon (𝓡 3) M} {e : G.Strand}
    (hG : ∀ t ∈ G.domain e, ∃ ν : TangentSpace (𝓡 3) (G.curve e t),
      (⟨G.curve e t, G.velocity e t, ν, X⟩ :
        Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈ T.strands)
    {γ : C(Circle, ↥(T.support)ᶜ)}
    (h : IsMeridianLoop o.toOther T.support (G.curve e) (G.domain e) γ) :
    ∃ e', T.IsMeridian e' γ := by
  have hvel : ∀ t ∈ interior (G.domain e),
      (mfderiv 𝓘(ℝ) (𝓡 3) (G.curve e) t (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) = G.velocity e t :=
    fun t ht => by
    rw [EmbeddedRibbonGraph.velocity, mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 ht)]
  have h0 : ∀ t ∈ G.domain e, (G.velocity e t : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun t ht => by
    rcases e with i | i
    · have h1 := (G.isFramedLinkBand.independent i t).ne_zero 0
      show (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun t => (G.loop i t).proj) univ t (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3)) ≠ 0
      rw [mfderivWithin_univ]
      exact h1
    · exact (G.independent_edge i t ht).ne_zero 0
  obtain ⟨e', -, he'⟩ := InManifold.exists_isMeridian_of_isMeridianLoop h (X := X)
    (by rcases e with i | i; exacts [ordConnected_univ, ordConnected_Icc])
    (fun t ht => (G.mdifferentiableWithinAt_curve e (interior_subset ht)).mdifferentiableAt
      (mem_interior_iff_mem_nhds.1 ht))
    (fun t ht hz => h0 t (interior_subset ht) ((hvel t ht).symm.trans hz)) fun t ht => by
      obtain ⟨ν, hν⟩ := hG t (interior_subset ht)
      exact ⟨ν, (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (⟨G.curve e t, v, ν, X⟩ :
        Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈ T.strands) (hvel t ht)).mpr hν⟩
  exact ⟨e', he'⟩

/-- The velocities of the strands of a drawing in normal form are tangent vectors of the ribbon
graph. -/
private theorem exists_mem_strands (P : InManifold.Drawing C o) (R : P.diagram.Realisation)
    (Λ : P.diagram.graph.Labelling κ Coupon)
    (e : (R.embedded Λ P.isEmbeddingOn P.support_subset_nhd P.diagram.not_isFree_empty).1.Strand) :
    ∃ X : C, ∀ t ∈ (R.embedded Λ P.isEmbeddingOn P.support_subset_nhd
        P.diagram.not_isFree_empty).1.domain e, ∃ ν : EuclideanSpace ℝ (Fin 3),
      (⟨(R.embedded Λ P.isEmbeddingOn P.support_subset_nhd P.diagram.not_isFree_empty).1.curve e t,
        (R.embedded Λ P.isEmbeddingOn P.support_subset_nhd
          P.diagram.not_isFree_empty).1.velocity e t, ν, X⟩ :
        Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈ P.graph.strands := by
  set ρ := R.strandRibbon Λ P.isEmbeddingOn P.support_subset_nhd P.diagram.not_isFree_empty e
  refine ⟨P.diagram.colouring.ribbon ρ, fun t ht => ?_⟩
  obtain ⟨s, hs, hf⟩ := P.diagram.exists_param (R.isParam_embedded Λ P.isEmbeddingOn
    P.support_subset_nhd P.diagram.not_isFree_empty ht)
  have h := hf (fun s => (P.diagram.strand ρ s, P.diagram.dirVel ρ s)) fun ha u =>
    Prod.ext ((P.diagram.annular_periodic ρ ha).1 u)
      (congrArg (RibbonGraphB.outward _ • ·) (P.diagram.annulus_deriv_periodic ha u))
  have hgen : ∀ (x : M) (v : EuclideanSpace ℝ (Fin 3)), x = P.chart (P.diagram.strand ρ s) →
      v = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) P.chart (P.diagram.strand ρ s) (P.diagram.dirVel ρ s) →
      ∃ ν : EuclideanSpace ℝ (Fin 3), (⟨x, v, ν, P.diagram.colouring.ribbon ρ⟩ :
        Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈ P.graph.strands := by
    rintro x v rfl rfl
    exact ⟨mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) P.chart (P.diagram.strand ρ s) (P.diagram.framing ρ s),
      (P.diagram.strand ρ s, P.diagram.dirVel ρ s, P.diagram.framing ρ s, _),
      ⟨ρ, s, hs, 1, one_pos, 1, one_pos, 0, by simp [RibbonGraphB.Diagram.dirVel]⟩, rfl⟩
  refine hgen _ _ ((R.curve_embedded Λ P.isEmbeddingOn _ _ e t).trans
    (congrArg P.chart (congrArg Prod.fst h).symm)) ((R.velocity_embedded Λ P.isEmbeddingOn _ _
      ht).trans ?_)
  exact congrArg (fun q : (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ =>
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) P.chart q.1 q.2 : EuclideanSpace ℝ (Fin 3))) h.symm

end Meridian

/-- **Meridians of a triple.**  Every meridian of a strand of a triple of the proofs is one of the
ribbon graph that it reads. -/
theorem exists_isMeridian_of_isTripleReading {Y : Canon.ColouredTriple r}
    {T : InManifold (WeightModuleB r) (Manifold.Orientation.ofOther Y.manifold.orientation)}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (hY : CGP.IsTripleReading Y T w) {e : Y.graph.Strand} {γ : C(Circle, ↥Y.graph.imageᶜ)}
    (hγ : IsMeridianLoop Y.manifold.orientation Y.graph.image (Y.graph.curve e)
      (Y.graph.domain e) γ) :
    ∃ e' μ, T.IsMeridian e' μ ∧ Y.omega (loopHomologyClass γ) =
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop μ) w := by
  have hi := hY.image_eq
  obtain ⟨P, R, rfl, hc, hω⟩ := hY
  obtain ⟨e', ρ, hρ, hρc, hm, -, hcur⟩ := hc.exists_strand e
  let μ : C(Circle, ↥(P.graph.support)ᶜ) :=
    ⟨fun z => ⟨γ z, fun h => (γ z).2 (hi.superset h)⟩,
      (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  obtain ⟨X, hX⟩ := exists_mem_strands P R (CGP.weightLabelling P.diagram.colouring) e'
  obtain ⟨e'', he''⟩ := exists_isMeridian hX (γ := μ) (by
    rw [Manifold.Orientation.toOther_ofOther]
    exact hγ.map_isLocalDiffeomorph (f := id)
      (Diffeomorph.refl (𝓡 3) Y.manifold.carrier ∞).isLocalDiffeomorph injective_id
      (isOrientationPreserving_id _) (fun x => by rw [hi]; rfl) hρ hρc hm hcur fun _ => rfl)
  exact ⟨e'', μ, he'', hω γ μ fun _ => rfl⟩

/-- The meridians of the coloured circle generate the homology of its complement. -/
private theorem hom_ext_sphereCircle {K : Set SphereThree} (hK : K = range sphereCircle) {A : Type*}
    [AddCommGroup A] {ω₁ ω₂ : singularHomology 1 ↥Kᶜ →+ A}
    (h : ∀ γ : C(Circle, ↥Kᶜ),
      IsMeridianLoop (ManifoldOrientation.sphere 3) K sphereCircle univ γ →
        ω₁ (loopHomologyClass γ) = ω₂ (loopHomologyClass γ)) : ω₁ = ω₂ := by
  obtain ⟨τ, hτ⟩ := DrawnUnknot.drawnCircle.exists_hasTubeFramings
  obtain rfl : K = DrawnUnknot.drawnCircle.toLink.sphereImage :=
    hK.trans ((range_comp toSphereThree circleCurve).trans (congrArg _
      (iUnion_const (ι := Fin 1) (range circleCurve)).symm))
  exact hτ.1.hom_ext_meridians fun _ => h

/-- **The triple of the coloured circle** is the official triple of the unknot, with the class that
has the same value on the meridians, up to diffeomorphism. -/
theorem isDiffeomorphic_circleTriple {X : WeightModuleB r}
    {w : singularCohomologyB ℤ ↥((RibbonGraph.toSphere (RibbonGraph.unknot X)).support)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hw : ∀ (e : Set _) μ, (RibbonGraph.toSphere (RibbonGraph.unknot X)).IsMeridian e μ →
      singularCohomologyB.evalLoop ℤ _ (FundamentalGroup.circleLoop μ) w = g)
    {Y : Canon.ColouredTriple r} (hY : IsSameTriple Y (ColouredTriple.unknot r X w)) :
    (circleTriple (CGP.Bridge.toOtherObj X) g).IsDiffeomorphic Y := by
  obtain ⟨T, w', h, hr⟩ := hY
  obtain ⟨N, G, hG, θ⟩ := Y
  obtain rfl : (BordismB.ClosedOrientedManifold.sphere 3).toOther = N :=
    congrArg (fun Y : Published3.ColouredTriple r => Y.manifold.toOther) h
  injection h with _ h1 h2
  subst h1
  obtain rfl := eq_of_heq h2
  have hY := hr ⟨toSphereThree 0⟩
  obtain ⟨P, R, hP, hc, -⟩ := id hY
  obtain ⟨Φ, hΦ, hcar⟩ := SpaceGraph.exists_diffeomorph_sphereGraph (X := X) ⟨P, R, hP, hc⟩
  have hK : Φ '' (sphereGraph (CGP.Bridge.toOtherObj X)).image = G.image := hcar.image_eq
  have hm : ∀ x, Φ x ∈ G.image ↔ x ∈ (sphereGraph (CGP.Bridge.toOtherObj X)).image := fun x => by
    rw [← hK]
    exact (EquivLike.injective Φ).mem_set_image
  let F : C(↥(sphereGraph (CGP.Bridge.toOtherObj X)).imageᶜ, ↥G.imageᶜ) :=
    ⟨fun p => ⟨Φ p, fun h => p.2 ((hm _).1 h)⟩,
      (Φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hΦ' : IsOrientationPreserving (ManifoldOrientation.sphere 3)
      (Manifold.sphereOrientation 3).toOther Φ := by
    rwa [Manifold.toOther_sphereOrientation]
  refine ⟨Φ, hΦ', hcar, F, fun _ => rfl, DFunLike.congr_fun (f := θ.comp (singularHomologyMap 1 F))
    (hom_ext_sphereCircle (image_sphereGraph _) fun γ hγ => ?_)⟩
  obtain ⟨e, ρ, hρ, hρc, hD, -, hcur⟩ := hcar.exists_strand (.inl (0 : Fin 1))
  obtain ⟨e', μ, hμ, h⟩ := exists_isMeridian_of_isTripleReading hY (e := e) (γ := F.comp γ)
    (hγ.map_isLocalDiffeomorph Φ.isLocalDiffeomorph (EquivLike.injective Φ) hΦ' hm hρ hρc hD hcur
      fun _ => rfl)
  exact (congrArg θ (singularHomologyMap_loopHomologyClass _ _)).trans
    ((h.trans (hw _ _ hμ)).trans (omega_meridian _ g hγ).symm)

end Published3.Links

end
