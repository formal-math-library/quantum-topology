/-
Local modifications of the proofs and official local modifications.
-/
import Canon.Bridge.Proofs.CGP.State.ValueModification.ModelTransfer
import Canon.Lemmas.Links2.Proofs.CGP.OfficialModification
import Canon.Lemmas.Links2.Proofs.CGP.TripleDiffeomorphism

/-!
# Local modifications of triples

The proofs modify a coloured triple `(M, T, ω)` at a strand of projective colour in a box of space
(`Canon.ColouredTriple.IsLocalModification`), the official notion
`CGP.IsProjectiveModification` does so in a coordinate cube of a manifold with the model of half
space. Up to diffeomorphism of triples both relate the same triples, for `r ≥ 2` and compatible
triples.

## Main results

* `Published2.Links.ColouredTriple.exists_isLocalModification_iff`
-/

open CategoryTheory Set AlgebraicTopology QuantumGroup UnrolledSl2 CGP
open scoped Manifold ContDiff
open Canon (CouponColour EmbeddedRibbonGraph)

noncomputable section

namespace Published2.Links.ColouredTriple

attribute [local instance] CGP.Bridge.weightRibbon

section Trans

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {A : Type*} [AddCommGroup A]
  {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {I'' : ModelWithCorners ℝ E'' H''}
  {M M' M'' : Type} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace M'']
  [ChartedSpace H M] [ChartedSpace H' M'] [ChartedSpace H'' M''] [IsManifold I ∞ M]
  [IsManifold I' ∞ M'] [IsManifold I'' ∞ M'']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
  {o'' : Manifold.Orientation I'' M''}
  {f : M ≃ₘ^∞⟮I, I'⟯ M'} {g : M' ≃ₘ^∞⟮I', I''⟯ M''}
  {T : RibbonGraphB.InManifold C o} {T' : RibbonGraphB.InManifold C o'}
  {T'' : RibbonGraphB.InManifold C o''}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ A 1} {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ A 1}
  {w'' : singularCohomologyB ℤ ↥(T''.support)ᶜ A 1}

/-- Diffeomorphisms of triples are composed. -/
theorem isTripleDiffeomorphism_trans (h : IsTripleDiffeomorphism f T w T' w')
    (h' : IsTripleDiffeomorphism g T' w' T'' w'') :
    IsTripleDiffeomorphism (f.trans g) T w T'' w'' := by
  obtain ⟨hf, hc, hm, hw⟩ := h
  obtain ⟨hg, hc', hm', hw'⟩ := h'
  refine ⟨Manifold.Orientation.Preserves.diffeomorph_trans hf hg,
    RibbonGraphB.InManifold.Carries.trans f.contMDiff g.contMDiff hc hc', hm'.comp hm, ?_⟩
  rw [← hw, ← hw', ← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
  rfl

end Trans

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {Z Z' : Canon.ColouredTriple r}

section Represents

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {o : Manifold.Orientation I X}
  {T : RibbonGraphB.InManifold (WeightModuleB r) o}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}

variable (Z T w) in
/-- A coloured triple represents an official triple, in a manifold with any model, when it reads a
triple that is diffeomorphic to it. -/
def Represents : Prop :=
  ∃ (f : X ≃ₘ^∞⟮I, 𝓡 3⟯ Z.manifold.carrier)
    (T₁ : RibbonGraphB.InManifold (WeightModuleB r)
      (Manifold.Orientation.ofOther Z.manifold.orientation))
    (w₁ : singularCohomologyB ℤ ↥(T₁.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
    IsTripleDiffeomorphism f T w T₁ w₁ ∧ IsTripleReading Z T₁ w₁

/-- Diffeomorphic coloured triples represent the same official triples. -/
theorem Represents.of_isDiffeomorphic (h : Represents Z T w) (hd : Z.IsDiffeomorphic Z') :
    Represents Z' T w := by
  obtain ⟨f, T₁, w₁, hf, hr⟩ := h
  obtain ⟨g, T₂, w₂, hg, hr'⟩ := (isDiffeomorphic_iff hr).1 hd
  exact ⟨f.trans g, T₂, w₂, isTripleDiffeomorphism_trans hf hg, hr'⟩

/-- Coloured triples which represent one official triple are diffeomorphic. -/
theorem Represents.isDiffeomorphic (h : Represents Z T w) (h' : Represents Z' T w) :
    Z.IsDiffeomorphic Z' := by
  obtain ⟨f, T₁, w₁, hf, hr⟩ := h
  obtain ⟨g, T₂, w₂, hg, hr'⟩ := h'
  exact (isDiffeomorphic_iff hr).2
    ⟨f.symm.trans g, T₂, w₂, isTripleDiffeomorphism_trans hf.symm hg, hr'⟩

end Represents

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [IsManifold (𝓡∂ (2 + 1)) ∞ X] {o : Manifold.Orientation (𝓡∂ (2 + 1)) X}

/-- **The modifications of the proofs are the official ones**, up to diffeomorphism. Let `X` be a
manifold with the model of half space that is diffeomorphic to the manifold of a compatible coloured
triple `Z`. Then `Z` is diffeomorphic to a coloured triple that has a local modification
diffeomorphic to `Z'` exactly when `Z` and `Z'` represent official triples of `X` of which the
second is an official local modification of the first. -/
theorem exists_isLocalModification_iff (hZ : Z.IsCompatible)
    {e : X ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ Z.manifold.carrier}
    (he : o.Preserves (Manifold.Orientation.ofOther Z.manifold.orientation) e) :
    (∃ (Y : Canon.ColouredTriple r) (G : EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
          (CouponColour (Canon.UnrolledWeightModule r)) (𝓡 3) Y.manifold.carrier)
        (hG : G.numEnds = 0)
        (ω' : Canon.singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
        Z.IsDiffeomorphic Y ∧ Y.IsLocalModification G ω' ∧
          Canon.ColouredTriple.IsDiffeomorphic ⟨Y.manifold, G, hG, ω'⟩ Z') ↔
      ∃ (T T' : RibbonGraphB.InManifold (WeightModuleB r) o)
        (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
        (w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
        Represents Z T w ∧ Represents Z' T' w' ∧ IsProjectiveModification T w T' w' := by
  constructor
  · rintro ⟨Y, G, hG, ω', hZY, hloc, hZ'⟩
    obtain ⟨_, H, T₁, T₁', U₁, w₁, w₁', u₁, hU, hH, hmod, hr⟩ := exists_isModelModification hloc
    obtain ⟨d, hd, -⟩ := id hZY
    have hd' : (Manifold.Orientation.ofOther Z.manifold.orientation).Preserves
        (Manifold.Orientation.ofOther Y.manifold.orientation) d := by
      rw [← Manifold.Orientation.preserves_toOther_iff]
      simpa [Manifold.Orientation.toOther_ofOther] using hd
    let g := (e.trans d).symm
    have hg : (Manifold.Orientation.ofOther Y.manifold.orientation).Preserves o g :=
      Manifold.Orientation.Preserves.diffeomorph_symm
        (Manifold.Orientation.Preserves.diffeomorph_trans he hd')
    obtain ⟨ℓ, -, hT⟩ := exists_isTripleDiffeomorphism_map g hg
      (RibbonGraphB.InManifold.carries_mapDiffeomorph T₁ g hg) (ContinuousMap.id _) w₁
    rw [singularCohomologyB.map_id, LinearMap.id_apply] at hT
    obtain ⟨T', w', hmod', hT'⟩ :=
      hT.symm.exists_isProjectiveModification_of_isModelModification hmod
    exact ⟨_, T', _, w', Represents.of_isDiffeomorphic
        ⟨g.symm.trans H, U₁, u₁, isTripleDiffeomorphism_trans hT.symm hH, hU⟩ hZY.symm,
      Represents.of_isDiffeomorphic (Z := ⟨Y.manifold, G, hG, ω'⟩) ⟨g.symm, T₁', w₁', hT', hr⟩ hZ',
      hmod'⟩
  · rintro ⟨T, T', w, w', ⟨f, T₁, w₁, hf, hr⟩, hZ', hmod⟩
    obtain ⟨T₁', w₁', hmod₁, hf'⟩ := hf.exists_isModelModification hmod
    obtain ⟨G₀, hG₀, θ₀, G₁, hG₁, θ₁, G, hG, ω', hr₀, -, hdiff, hloc, hr'⟩ :=
      exists_isLocalModification_reading (X₀ := Z.manifold) (hr.imp fun P ⟨_, hP, _⟩ => hP)
        (hr.isCompatible_of hZ) hmod₁
    refine ⟨⟨Z.manifold, G₁, hG₁, θ₁⟩, G, hG, ω',
      isDiffeomorphic_trans (hr.isDiffeomorphic hr₀) hdiff, hloc, ?_⟩
    exact Represents.isDiffeomorphic (Z := ⟨Z.manifold, G, hG, ω'⟩) ⟨f, T₁', w₁', hf', hr'⟩ hZ'

end Published2.Links.ColouredTriple

end
