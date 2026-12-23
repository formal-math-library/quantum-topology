/-
The complexes of vertices have the absolute degrees of those of their pairs.
-/
import Canon.Lemmas.FloerTheory.InvolutiveCobordism.Proofs.VertexMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Degrees.Proofs.FamilyDegrees
import Canon.Lemmas.FurtherProofs.FloerNaturality.Degrees.Proofs.ModelShifts
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.TurnedReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ModelReading
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.ReadComplexes

/-!
# The absolute degrees of the complexes of vertices

The complex of a vertex of a rational homology sphere is read in that of its pair of handlebodies.
This reading keeps the absolute degrees.

## Main definitions

* `FurtherProofs.FloerNaturality.vertexDegrees`: the degrees of a family at a vertex.

## Main results

* `FurtherProofs.FloerNaturality.isGraded_vertexDegrees`: the minus complex is graded.
* `FurtherProofs.FloerNaturality.hasShift_homAll`: the reading keeps the degrees.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerTheory.AbsoluteGrading FloerTheory.InvolutiveCobordism
open FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
open FloerAnalysis.AnalyticBridge (pointed)
open FloerAnalysis.Isotopy (withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- The degrees of a family on the complex of a vertex. -/
def vertexDegrees (deg : DegreeFamily) (n : FloerVertex X f s) : Degrees (vertexComplex n) where
  Index := n.diagram.spinGenerators s × f.levels
  basis := .ofRepr (.refl _ _)
  degree p := deg n.diagram p.1.1 + 2 * ((p.2 : ℤ) : ℚ)

/-- The minus complex of a vertex of a rational homology sphere is graded. -/
theorem isGraded_vertexDegrees (hX : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier)
    {deg : DegreeFamily} {n : FloerVertex X .minus s}
    {gr : n.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c : ℚ}
    (g : n.IsMinusGrading deg gr c) : (vertexDegrees deg n).IsGraded := by
  have h₁ : n.HasDegree deg n (-2) n.chainU := by
    exact_mod_cast (hasDegree_iff_self g (k := -2) _).2 (isHomogeneous_chainU g)
  have h₂ : n.HasDegree deg n (-1) n.chainDifferential := by
    exact_mod_cast (hasDegree_iff_self g (k := -1) _).2 (isHomogeneous_chainDifferential hX g)
  exact ⟨fun p q hq => h₁ p q (Finsupp.mem_support_iff.2 hq),
    fun p q hq => h₂ p q (Finsupp.mem_support_iff.2 hq)⟩

variable {Ms : GradingModels} (h : IsGradingFamily Ms)
include h

/-- Markings of a diagram keep the degree of the models. -/
theorem modelDegree_eq_of_carries {Q : PointedDiagram} (hk : Q.k = 1)
    {D : AnalyticDiagram X.orientation} (hd : 0 < D.genus + 1 - 1)
    {ψ : Q.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface} (hψ : IsDiagramMarking Q D ψ)
    {y : Q.Generator} {x : D.Generator} (hy : IsTorsionAt Q y) (hx : Carries ψ y.1 x.1) :
    modelDegree Ms (pointed D hd) x = modelDegree Ms Q y := by
  obtain ⟨p, σ, hp, hq⟩ := hx
  refine (isMoveDegree_modelDegree h).diffeomorphism Q (pointed D hd) ψ hk ⟨hψ.orientation,
    hψ.lower, hψ.upper, ?_⟩ hψ.points_eq y x p hp.symm (hq.symm.trans ?_) hy
  · have := Fin.pos_iff_nonempty.1 (hk.symm ▸ one_pos : 0 < Q.k)
    exact Subset.antisymm (image_subset_iff.2 (range_subset_iff.2 fun m =>
      ⟨0, (hψ.basepoint m).symm⟩)) (range_subset_iff.2 fun _ =>
        ⟨_, mem_range_self (Classical.arbitrary _), hψ.basepoint _⟩)
  · exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨(finCongr hψ.points_eq).trans σ.symm,
      funext fun i => by simp⟩

variable {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg)
  (hX : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier) {F : BasedSurface} {E : PointedDiagram}
  {e : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k} {P : BodyPair F} {n : FloerVertex X f s}
  (hk : E.k = 1) (he : F.IsReadOn (E.w m) e)
include hdeg hX hk he

/-- Readings of a vertex keep the absolute degrees. -/
theorem IsReadVertex.hasShift_hom {w : PairVertex e m f P}
    {ψ : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n.diagram.Surface} (hw : IsReadVertex n ψ w)
    (hP : P.IsTorsion) : (vertexDegrees deg n).HasShift (w.degrees Ms) 0 (hw.hom hk) := by
  refine ⟨_, hw.isEquivariantChainMap hk, fun p q hq => ?_, rfl⟩
  have key : ∀ (p : n.diagram.spinGenerators s × f.levels) q, chainsOn (ZMod 2) f.levels hw.member
      (Finsupp.single p 1) q ≠ 0 → modelDegree Ms (withCircles w.isLower w.isUpper w.crosses) q.1 +
        2 * ((q.2 : ℤ) : ℚ) = deg n.diagram p.1.1 + 2 * ((p.2 : ℤ) : ℚ) + 0 := fun p q hq => by
    rw [chainsOn, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at hq
    rw [(Finsupp.single_apply_ne_zero.1 hq).1, add_zero,
      eq_modelDegree_of_isAbsoluteGrading h hdeg hX hw.marking.genus_pos p.1.2]
    exact congrArg (· + _) (modelDegree_eq_of_carries (Q := withCircles w.isLower w.isUpper
      w.crosses) h hk _ hw.marking (hP.isTorsionAt hk he w.isLower w.isUpper w.crosses
        w.related_lower w.related_upper _ (hw.member p.1).2) (hw.carries_iff.2 rfl)).symm
  exact key p q hq

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}

/-- **The complex of a vertex** in that of its pair has the absolute degrees. -/
theorem IsDiagramPair.hasShift_hom (hP : IsDiagramPair s n.diagram d P) (v : PairVertex e m f P) :
    (vertexDegrees deg n).HasShift (v.degrees Ms) 0 (hP.hom hk he v) := by
  by_cases hne : (n.diagram.spinGenerators s).Nonempty
  · have hP' := hP.isTorsion hX hne
    obtain ⟨w, hw⟩ := hP.exists_isReadVertex hk he hne
    rw [← hP.hom_eq hk he hw v]
    simpa using (hw.hasShift_hom h hdeg hX hk he hP').comp (hasShift_vertexIso h hk (fun v =>
      hP'.isTorsionAt hk he v.isLower v.isUpper v.crosses v.related_lower v.related_upper)
        (isSidedClass_isPairSetting hk he) (hasReferences_isPairSetting hk he) w v)
  · rw [(isZero_vertexComplex hne).eq_of_src (hP.hom hk he v) 0]
    exact Degrees.hasShift_zero

omit [Fact (1 ≤ (3 : ℝ≥0∞))] hk he

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem hasShift_hom_model {g : ℕ} {n : FloerVertex X f s}
    {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ modelSurface g} {P : BodyPair (modelSurface g)}
    (hP : IsDiagramPair s n.diagram d P) :
    (vertexDegrees deg n).HasShift (modelDegrees Ms f P) 0 ((pairReading f s).hom hP) :=
  match g with
  | 0 => (isEmpty_bodyPair.false P).elim
  | g + 1 => hP.hasShift_hom h hdeg hX (modelStage g).k_eq_one (modelStage g).isReadOn_chart _

/-- **The complex of a vertex** in that of its pair, on any surface. -/
theorem hasShift_homAll {F : BasedSurface} {n : FloerVertex X f s}
    {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P : BodyPair F}
    (hP : IsDiagramPair s n.diagram d P) :
    (vertexDegrees deg n).HasShift (P.degrees Ms f) 0 ((pairReading f s).homAll hP) :=
  hasShift_hom_model h hdeg hX (hP.map ((pairModel f).chart F))

end FurtherProofs.FloerNaturality
