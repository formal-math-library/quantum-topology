/-
The loops of steps of the Floer complexes off either part of a splitting.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChainSteps.Proofs.UniqueComposites
import Canon.Lemmas.FurtherProofs.FloerNaturality.ConjugateCounts.Proofs.ConjugateCounts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Conjugation.SingleMoves
import Canon.Lemmas.FurtherProofs.FloerNaturality.Conjugation.SmallPerturbation
import Canon.Lemmas.FurtherProofs.FloerNaturality.OtherSide.Proofs.ConjugateSteps

/-!
# Conjugation and the functor of steps

Conjugation carries the composites of chain maps of moves on one surface to such composites, and
placed stabilisations to placed stabilisations.  So the functor of steps of the Floer complexes read
on the other sides is that of the conjugate structure, and for uniqueness of naturality maps it is
enough to know the loops of steps off a parallel copy of a lower part, for every structure.

## Main results

* `FurtherProofs.FloerNaturality.IsSurfaceMap.conjugate`: composites on one surface.
* `FurtherProofs.FloerNaturality.HasSurfaceSystem.conjugate`: their uniqueness.
* `FurtherProofs.FloerNaturality.IsPlacedIso.conjugate`: stabilisations.
* `FurtherProofs.FloerNaturality.isSimpleOffParallels_complexSteps`: loops of steps.
-/

open CategoryTheory Metric Set FloerAnalysis HeegaardFloer HeegaardFloer.Conjugation
  FurtherTheory.FloerNaturality StatementNotions
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {f : Flavour} {s s' : X.SpinClass}
  {n m : FloerVertex X f s} {B : Set X.carrier}

section

variable (hs : SmoothEulerStructure.conj s = s')
include hs

/-- **Conjugation carries composites on one surface** to such composites. -/
theorem IsSurfaceMap.conjugate {φ : n.Chains →ₗ[ZMod 2] m.Chains} (h : IsSurfaceMap n m φ) :
    IsSurfaceMap (conjugateVertex hs n) (conjugateVertex hs m) (conjugateMap hs φ) := by
  induction h with
  | lower σ φ hφ => exact .upper _ _ (isUpperChainMap_conjugate hs σ hφ)
  | upper σ φ hφ => exact .lower _ _ (isLowerChainMap_conjugate hs σ hφ)
  | @record n m h hh φ hφ =>
    exact .record _ (hh.conjugate (isConjugate_conjugateVertex hs n)
      (isConjugate_conjugateVertex hs m)) _
      (conjugateMap_sameGenerators hs h ▸ areHomotopic_conjugateMap hs hφ)
  | continuation φ hφ => exact .continuation _ (isContinuationChainMap_conjugate hs hφ)
  | @perturbation n m hp h hh φ hφ =>
    exact .perturbation (areJoinedByRegularChoices_conjugate hs hp) _
      (hh.conjugate (isConjugate_conjugateVertex hs n).1 (isConjugate_conjugateVertex hs m).1) _
      (conjugateMap_sameGenerators hs h ▸ areHomotopic_conjugateMap hs hφ)
  | symm _ ψ hψ ih => exact .symm ih _ (isHomotopyInverse_conjugateMap hs hψ)
  | trans _ _ ih ih' => exact conjugateMap_comp hs _ _ ▸ ih.trans ih'

/-- Maps are homotopic when those of the conjugate complexes are. -/
theorem areHomotopic_of_conjugateMap {φ ψ : n.Chains →ₗ[ZMod 2] m.Chains}
    (h : (conjugateVertex hs n).AreHomotopic (conjugateVertex hs m) (conjugateMap hs φ)
      (conjugateMap hs ψ)) : n.AreHomotopic m φ ψ := by
  have key : ∀ χ : n.Chains →ₗ[ZMod 2] m.Chains, (conjugationEquiv hs m).symm.toLinearMap ∘ₗ
      conjugateMap hs χ ∘ₗ (conjugationEquiv hs n).toLinearMap = χ := fun χ => by
    rw [conjugateMap_comp_conjugationEquiv]
    exact LinearMap.ext fun v => (conjugationEquiv hs m).symm_apply_apply (χ v)
  have h' := (h.comp_right (isEquivariantChainMap_conjugationEquiv hs n)).comp_left
    (isEquivariantChainMap_conjugationEquiv_symm hs m)
  rwa [key, key] at h'

/-- **Uniqueness on one surface** passes to the conjugate structure. -/
theorem HasSurfaceSystem.conjugate (H : HasSurfaceSystem f s) : HasSurfaceSystem f s' where
  genus_pos n := H.genus_pos (conjugateVertex (conj_symm hs) n)
  homotopic h h' := areHomotopic_of_conjugateMap (conj_symm hs)
    (H.homotopic (h.conjugate (conj_symm hs)) (h'.conjugate (conj_symm hs)))

end

section Placed

variable {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}
  {K : StabilisationDatum D J}

/-- The ball of a placed stabilisation is one of the conjugate stabilisation. -/
theorem IsPlacementBall.conjugate {ε : Ioo (0 : ℝ) (1 / 4)} {h : K.ConnectedSum ε ≃ₜ D'.Surface}
    {c : OpenPartialHomeomorph X.carrier E3} (hc : IsPlacementBall (D' := D') K ε h c) :
    IsPlacementBall (D' := conjugateDiagram D') K.conjugate ε
      (conjugateSurfaceMap h (toConj (K.ConnectedSum ε)) (conjugateHomeomorph D')) c := by
  have hdisc : K.conjugate.chart.symm '' closedBall 0 1 =
      toConj D.Surface '' (K.chart.symm '' closedBall 0 1) :=
    antiChart_symm_image_closedBall (toConj D.Surface).symm K.chart 1
  refine ⟨hc.mem_maximalAtlas, hc.closedBall_subset, ?_, fun q hq => ?_, hc.upperBody_eq,
    hc.lowerBody_eq⟩
  · rw [hdisc, ← image_comp]
    refine Eq.trans ?_ hc.inter_eq
    exact congrArg (c.symm '' closedBall 0 1 ∩ ·)
      ((toConj D.Surface).symm.surjective.range_comp D.inclusion)
  · refine hc.mem_ball _ fun ⟨x, hx, hxq⟩ => hq ⟨toConj D.Surface x, ?_, ?_⟩
    · rw [hdisc]
      exact fun h' => hx ((toConj D.Surface).injective.mem_set_image.1 h')
    · exact (congrArg (toConj (K.ConnectedSum ε)) hxq).trans
        ((toConj (K.ConnectedSum ε)).apply_symm_apply q)

/-- The conjugate of a stabilisation placed in a set is placed in it. -/
theorem IsPlacedIn.conjugate {ε : ℝ} (h : IsPlacedIn B K ε D' J') :
    IsPlacedIn B K.conjugate ε (conjugateDiagram D')
      (conjPath (isAntiBiholomorphic_conjugateHomeomorph D') J') := by
  obtain ⟨hg, hε, h, hp, c, hc, hB⟩ := h
  exact ⟨hg, hε, _, hp.conjugate hg (isConjugateDiagram_conjugateDiagram D')
    (intertwinesPaths_conjPath (isAntiBiholomorphic_conjugateHomeomorph D') J'), c, hc.conjugate,
    hB⟩

end Placed

variable (hs : SmoothEulerStructure.conj s = s')
include hs

/-- An isomorphism of complexes read on the conjugates is the map of conjugate complexes. -/
theorem conjugated_hom {a : vertexComplex n ≅ vertexComplex m} {φ : n.Chains →ₗ[ZMod 2] m.Chains}
    {h : _} (ha : a.hom =
      VariableComplex.homMk (C := vertexComplex n) (C' := vertexComplex m) φ h) :
    ∃ h', (conjugated hs a).hom = VariableComplex.homMk (C := vertexComplex (conjugateVertex hs n))
      (C' := vertexComplex (conjugateVertex hs m)) (conjugateMap hs φ) h' := by
  refine ⟨(areHomotopic_conjugateMap hs h.homotopic).1, ?_⟩
  rw [conjugated, Iso.trans_hom, Iso.trans_hom, ha]
  rfl

/-- **Conjugation carries the isomorphisms of stabilisations** to those of the conjugate ones. -/
theorem IsPlacedIso.conjugate {a : vertexComplex n ≅ vertexComplex m} (ha : IsPlacedIso B n m a) :
    IsPlacedIso B (conjugateVertex hs n) (conjugateVertex hs m) (conjugated hs a) := by
  obtain ⟨K, ε, J', φ, h, hadm, hgen, hlong, hp, hφ, e⟩ := ha
  obtain ⟨h', e'⟩ := conjugated_hom hs e
  exact ⟨K.conjugate, ε, _, conjugateMap hs φ, h',
    hs ▸ isAdmissibleFor_conjugateDiagram n.diagram hadm, hgen.conjugate hs (conj_symm hs),
    hs ▸ hlong.conjugate n.mem_generic.1.1, hp.conjugate,
    isStabilisationChainMap_conjugate hs hp.1 hφ, e'⟩

/-- The identifications over a side are carried to those over the other side. -/
theorem system_iso_trans_conjugateIso (H : HasSurfaceSystem f s) (H' : HasSurfaceSystem f s')
    (h : n.side = m.side) (h' : (conjugateVertex hs n).side = (conjugateVertex hs m).side) :
    H.system.iso n m h ≪≫ conjugateIso hs m = conjugateIso hs n ≪≫ H'.system.iso _ _ h' := by
  obtain ⟨φ, ψ, hφ, hψ⟩ := areSurfaceLinked_of_lowerBody_eq (H.genus_pos n)
    (lowerBody_eq_of_side_eq h)
  let a : vertexComplex n ≅ vertexComplex m := VariableComplex.isoMk hψ
  have h1 : a = H.system.iso n m h :=
    H.isChainSurfaceClass.eq_iso_system H.eq_of_isSurfaceIso ⟨φ, _, hφ, rfl⟩ h
  obtain ⟨hc, e⟩ := conjugated_hom hs (a := a) (h := hψ.1) rfl
  have h2 : conjugated hs a = H'.system.iso _ _ h' :=
    H'.isChainSurfaceClass.eq_iso_system H'.eq_of_isSurfaceIso ⟨_, hc, hφ.conjugate hs, e⟩ h'
  rw [← h1, ← h2, conjugated, Iso.self_symm_id_assoc]

omit hs in
/-- **The loops of steps off either part of a splitting** are trivial when those off a parallel copy
of a lower part are, for every structure. -/
theorem isSimpleOffParallels_complexSteps
    (hlow : ∀ {s : X.SpinClass} (H : HasSurfaceSystem f s), IsSimpleOffLower (complexSteps H))
    (H : HasSurfaceSystem f s) : (complexSteps H).IsSimpleOffParallels :=
  isSimpleOffParallels_of_lower (hlow H) (isSimpleOffLower_otherSides rfl
    (fun _ _ => system_iso_trans_conjugateIso rfl H (H.conjugate rfl))
    (fun h => h.conjugate rfl) (hlow (H.conjugate rfl)))

end FurtherProofs.FloerNaturality

end
