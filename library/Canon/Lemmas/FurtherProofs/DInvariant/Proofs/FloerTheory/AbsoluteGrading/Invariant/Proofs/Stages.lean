import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Proofs.Labels
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Invariant.Proofs.Torsion
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Invariance.Proofs.PlusStageSteps

/-!
# Stages of a torsion structure

The graded sets of generators are carried by pointed diffeomorphisms.  As every stage at a side has
a diagram with analytic data over it, the generators of a torsion structure on a stage are a
graded set, so is the label of its tuples on the surface of a stage, and a stage that the flavour
`+` admits for the structure is admissible.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.IsGradedSet.of_isPointedDiffeomorphism`:
  graded sets are carried.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.isGradedLabel_spinTuples`: the label of a
  stage.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.isAdmissible_stage`: admissibility of a
  stage. -/

open scoped Manifold ContDiff

open Set Function HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer FloerAnalysis
  FloerAnalysis.FlavourLevels FloerAnalysis.MOV FurtherProofs.DInvariant.FloerAnalysis.MOV

open FloerAnalysis.Isotopy

open FloerAnalysis.AnalyticBridge (pointed)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

/-- **A pointed diffeomorphism carries graded sets** to graded sets. -/
theorem IsGradedSet.of_isPointedDiffeomorphism {D D' : PointedDiagram} {S : Set D.Generator}
    {S' : Set D'.Generator} (h : IsGradedSet D S)
    {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface} (he : D.IsPointedDiffeomorphism D' e)
    (himg : IsImageSet e S S') : IsGradedSet D' S' := by
  obtain ⟨hor, hl, hu, hw⟩ := he
  set E := D.pushforward e hor with hE
  have hw' : (Diffeomorph.refl 𝓘(ℂ) D'.Surface ∞) '' range E.w = range D'.w := by
    show id '' range (fun m => e (D.w m)) = range D'.w
    rw [image_id, ← hw, ← range_comp]
    rfl
  obtain ⟨g, hg⟩ := exists_equiv_of_isImageSet (S := (univ : Set E.Generator))
    (S' := (univ : Set D'.Generator))
    (isPointedDiffeomorphism_realMap (D := E) (σ := Diffeomorph.refl 𝓘(ℂ) D'.Surface ∞) hl hu hw')
    fun _ _ _ _ _ _ => iff_of_true trivial trivial
  let g' : E.Generator ≃ D'.Generator :=
    ((Equiv.Set.univ E.Generator).symm.trans g).trans (Equiv.Set.univ D'.Generator)
  let G : D.Generator ≃ D'.Generator := (D.pushGenerator e hor).trans g'
  have hg' : ∀ (h : D'.d = E.d) (z : E.Generator) (q : Fin E.d → D'.Surface),
      z.1 = SymmetricProductSpace.mk q →
        (g' z).1 = SymmetricProductSpace.mk fun i => q (Fin.cast h i) := by
    intro h z q hq
    obtain ⟨h', q', hq', hgz⟩ := hg ((Equiv.Set.univ E.Generator).symm z)
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff q' q).1 (hq'.symm.trans hq)
    refine hgz.trans ((SymmetricProductSpace.mk_eq_mk_iff _ _).2
      ⟨((finCongr h).trans σ).trans (finCongr h).symm, funext fun i => ?_⟩)
    show q (Fin.cast h i) = q' (Fin.cast h' ((((finCongr h).trans σ).trans (finCongr h).symm) i))
    simp [hσ]
  have hdeg : ∀ a b m, D'.HasDegreeDifference (G a) (G b) m ↔ D.HasDegreeDifference a b m :=
    fun a b m => (hasDegreeDifference_iff_of_biholomorphism (D := E) hl hu hw' g' hg' _ _ m).trans
      (D.hasDegreeDifference_pushforward_iff e hor a b m)
  have hmem : ∀ a : D.Generator, a ∈ S ↔ G a ∈ S' := by
    intro a
    obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective a.1
    obtain ⟨hd, -⟩ := hg ((Equiv.Set.univ E.Generator).symm (D.pushGenerator e hor a))
    refine himg hd a (G a) q hq.symm (hg' hd _ (fun i => e (q i)) ?_)
    exact (congrArg (SymFamily.symmetricMap e) hq.symm).trans (SymFamily.symmetricMap_mk e q)
  exact h.of_equiv (G.subtypeEquiv hmem) fun a b d => hdeg a.1 b.1 d

variable {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
  (hs : HasTorsionChernClass (_root_.Manifold.Orientation.ofOther M.orientation) s)

/-- A diagram over a stage has the image set of generators of a structure there. -/
theorem exists_diffeomorph_isImageSet_spinSet
    {X : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation)} {A : Stage M}
    (h : IsDiagramOverStage X A) (hd : 0 < X.genus + 1 - 1) :
    ∃ φ, (pointed X hd).IsPointedDiffeomorphism A.diagram φ ∧
      IsImageSet φ (X.spinGenerators s) (A.spinSet s) := by
  obtain ⟨φ, hφ, he⟩ := h.exists_pointedDiffeomorphism h.isSide hd
  exact ⟨φ, hφ, fun hdd x y q hx hy =>
    h.mem_spinGenerators_iff (x := x) (y := y) hx.symm hy.symm (finCongr hdd) fun k => he _⟩

include hs in
/-- **The generators of a torsion structure on a stage are graded.** -/
theorem isGradedSet_spinSet {A : Stage M} (hA : IsSide A.side) :
    IsGradedSet A.diagram (A.spinSet s) := by
  obtain ⟨X, hX⟩ := exists_isDiagramOverStage A hA
  have hd : 0 < X.genus + 1 - 1 := by have := hX.genus_pos; omega
  obtain ⟨φ, hφ, himg⟩ := exists_diffeomorph_isImageSet_spinSet hX hd
  exact (isGradedSet_spinGenerators hs X hd).of_isPointedDiffeomorphism hφ himg

include hs in
/-- **The tuples of a torsion structure are a graded label** on the surface of a stage. -/
theorem isGradedLabel_spinTuples {A : Stage M} (hA : IsSide A.side) :
    IsGradedLabel A.diagram (A.spinTuples s) := by
  intro a c ha hc hx x hxa y hya
  obtain ⟨hl, hu, hxm, hx'⟩ := (Stage.mem_spinTuples_iff ha hc hx).1 hxa
  obtain ⟨_, _, hym, hy'⟩ := (Stage.mem_spinTuples_iff ha hc hx).1 hya
  exact isGradedSet_spinSet hs (A := A.withFamilies ha hc hx hl hu) hA x hx' y hy'

omit [ConnectedSpace M.carrier] in
include hs in
/-- **A stage that `+` admits for a torsion structure is admissible.** -/
theorem isAdmissible_stage {A : Stage M}
    (hA : A.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) .plus s) :
    A.diagram.IsAdmissible := by
  obtain ⟨X, hX⟩ := exists_isDiagramOverStage A hA.1
  have hd : 0 < X.genus + 1 - 1 := by have := hX.genus_pos; omega
  obtain ⟨φ, hφ, -⟩ := hX.exists_pointedDiffeomorphism hA.1 hd
  obtain ⟨σ, -, hl, hu, hw⟩ := Beltrami.Deformation.exists_biholomorph_diagramAt_one φ hφ
    (show (Beltrami.Deformation.ofDiffeomorph φ hφ.1).weight 1 = 1 from Real.smoothTransition.one)
  exact Transport.isAdmissible_map hl hu hw
    ((Beltrami.Deformation.ofDiffeomorph φ hφ.1).isAdmissible_diagramAt
      (isAdmissible_pointed hs X hd ((hX.isAdmissibleFor_iff hA.1).2 hA)) 1)

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
