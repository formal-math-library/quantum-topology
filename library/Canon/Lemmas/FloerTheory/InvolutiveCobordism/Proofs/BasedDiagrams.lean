/-
Diagrams at the basepoint, the one of a based three-sphere with one generator in degree zero.
-/
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.Lemmas.FloerTheory.CorrectionTerm.SingleGenerator
import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Proofs.SphereValue
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.HeegaardFloer.Proofs.DiagramExists
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.GeneratorClasses
import Canon.Lemmas.HeegaardFloer.TorsionChernClass
import Canon.Lemmas.FurtherProofs.LightFloer.HeegaardFloer.SphereRationalHomology

/-!
# Diagrams at the basepoint

A diffeomorphism moving one point to another and preserving the orientations carries a diagram to
one at any basepoint.  So a based rational homology sphere has a diagram at its basepoint, and a
based three-sphere one of genus one with one generator, which an absolute grading puts in degree
zero.

## Main results

* `FloerTheory.InvolutiveCobordism.exists_based_diagram`: a diagram at the basepoint.
* `FloerTheory.InvolutiveCobordism.exists_sphere_diagram`: that of the three-sphere.
-/

open scoped Manifold ContDiff
open Set Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.InvolutiveCobordism

/-- An orientation preserving diffeomorphism of a based manifold moves any point to the
basepoint. -/
theorem exists_move_to_basepoint (X : BasedThreeManifold) (p : X.carrier) :
    ∃ φ : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier, φ p = X.basepoint ∧
      X.orientation.Preserves X.orientation φ := by
  obtain ⟨φ, hφ, -, ho, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓡 3) isOpen_univ isPreconnected_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) (mem_univ p) (mem_univ X.basepoint)
  exact ⟨φ, hφ, ho _⟩

/-- A based rational homology sphere has a diagram at its basepoint. -/
theorem exists_based_diagram (X : BasedThreeManifold)
    (h : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier) :
    ∃ D : AnalyticDiagram X.orientation, D.inclusion D.basepoint = X.basepoint := by
  obtain ⟨D, -, -⟩ := RationalGrading.exists_diagram X.orientation h
  obtain ⟨φ, hφ, ho⟩ := exists_move_to_basepoint X (D.inclusion D.basepoint)
  exact ⟨pushforwardDiagram D φ ho, hφ⟩

/-- The three-sphere with the standard orientation is carried to every manifold diffeomorphic to
it, with either orientation. -/
theorem exists_preserving_sphere {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y) (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    (Manifold.sphereOrientation 3).Diffeomorphic o := by
  have hS := FloerAnalysis.isRationalHomologySphere_of_homeomorph_sphere'
    (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := hS.2.2.2.2.1
  have hc : ContMDiff (𝓡 3) (𝓡 3) 1 Φ.symm := Φ.symm.contMDiff.of_le (by exact_mod_cast le_top)
  have hb : ∀ x, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) Φ.symm x) := fun x =>
    (Φ.symm.mfderivToContinuousLinearEquiv (by simp) x).bijective
  have hp := Manifold.Orientation.preserves_comap o Φ.symm hc hb
  rcases Manifold.Orientation.eq_or_eq_neg (o.comap Φ.symm hc hb) (Manifold.sphereOrientation 3)
    with e | e
  · exact ⟨Φ.symm, e ▸ hp⟩
  · obtain ⟨R, hR⟩ := Manifold.Orientation.diffeomorphic_neg_sphere (n := 3) (by norm_num)
      (Manifold.sphereOrientation 3)
    exact ⟨R.trans Φ.symm, hR.diffeomorph_trans (e ▸ hp)⟩

/-- The degrees of the classes of `HF⁺` of one generator start at the degree of the generator. -/
theorem isLeast_plusDegree_of_unique {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg) (D : AnalyticDiagram o) (hg : 0 < D.genus)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) [Unique (D.spinGenerators s)] (J : D.StructurePath) :
    IsLeast {q | ∃ h, h ≠ 0 ∧ HasPlusDegree deg D s J q h}
      (deg D (default : D.spinGenerators s).1) := by
  obtain ⟨M, a, hM⟩ :=
    hdeg.lifts D s hg (hasTorsionChernClass_of_isRationalHomologySphere o hY s)
  have h0 := RationalGrading.gradingIndeterminacy_eq_zero hY D hg (D.spinGenerators s)
  have hx := (default : D.spinGenerators s).2
  rw [hM.2 _ hx]
  convert isLeast_degrees_of_unique (GradedTower.isGradedBy_levelCount J hM.1 h0) a using 1
  ext q
  constructor
  · rintro ⟨h, hne, hq⟩
    obtain ⟨k, hk, rfl⟩ := (hasPlusDegree_iff h0 hx hM q h).1 hq
    exact ⟨k, h, hk, hne, rfl⟩
  · rintro ⟨k, g, hk, hne, rfl⟩
    exact ⟨g, hne, (hasPlusDegree_iff h0 hx hM _ g).2 ⟨k, hk, rfl⟩⟩

/-- **A based three-sphere has at its basepoint a diagram of genus one with one generator, which
an absolute grading puts in degree zero.** -/
theorem exists_sphere_diagram (X : BasedThreeManifold)
    (Φ : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (t : X.SpinClass) :
    ∃ D : AnalyticDiagram X.orientation, D.inclusion D.basepoint = X.basepoint ∧ 0 < D.genus ∧
      Subsingleton D.Generator ∧ (D.spinGenerators t).Nonempty ∧
      ∀ deg : DegreeFamily, IsAbsoluteGrading deg → ∀ x ∈ D.spinGenerators t, deg D x = 0 := by
  have hS := FloerAnalysis.isRationalHomologySphere_of_homeomorph_sphere'
    (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := hS.2.2.2.2.1
  have hY := FloerAnalysis.isRationalHomologySphere_of_homeomorph_sphere' Φ.toHomeomorph
  obtain ⟨Ψ₀, hΨ₀⟩ := exists_preserving_sphere X.orientation Φ
  obtain ⟨D₁, hD₁, hsub⟩ := FurtherProofs.DInvariant.FloerAnalysis.exists_diagram_threeSphere
  obtain ⟨φ, hφ, ho⟩ := exists_move_to_basepoint X (Ψ₀ (D₁.inclusion D₁.basepoint))
  set Ψ := Ψ₀.trans φ
  have hΨ : (Manifold.sphereOrientation 3).Preserves X.orientation Ψ := hΨ₀.diffeomorph_trans ho
  obtain ⟨s, hs⟩ := exists_isCarriedBy Ψ.symm t
  have hs : IsCarriedBy Ψ s t := IsCarriedBy.symm Ψ.symm hs
  have hg : 0 < D₁.genus := by omega
  set D := pushforwardDiagram D₁ Ψ hΨ with hD
  have hg' : 0 < D.genus := hg
  have hsub' : Subsingleton D.Generator := hsub
  obtain ⟨x₁, hx₁⟩ := SpinClass.spinGenerators_nonempty D₁ hS hg s
  have hgen : D.spinGenerators t = D₁.spinGenerators s :=
    spinGenerators_pushforwardDiagram D₁ Ψ hΨ hs
  refine ⟨D, hφ, hg', hsub', ⟨x₁, by rw [hgen]; exact hx₁⟩, fun deg hdeg x hx => ?_⟩
  let : Unique (D₁.spinGenerators s) :=
    { default := ⟨x₁, hx₁⟩, uniq := fun u => Subtype.ext (Subsingleton.elim _ _) }
  let : Unique (D.spinGenerators t) :=
    { default := ⟨x, hx⟩, uniq := fun u => Subtype.ext (Subsingleton.elim _ _) }
  obtain ⟨J₁, hJ₁⟩ := FlavourLevels.exists_path D₁
    (hdeg.invariant Ψ s t D₁ D hΨ hs
      (hasTorsionChernClass_of_isRationalHomologySphere _ hS s) hg hg'
      (RationalGrading.isAdmissibleFor hS D₁ .plus s)
      (RationalGrading.isAdmissibleFor hY D .plus t))
  obtain ⟨J, e, he⟩ := FlavourLevels.exists_path D hJ₁
  have h₁ := isLeast_plusDegree_of_unique hS hdeg D₁ hg s J₁
  obtain ⟨J₂, hJ₂⟩ := FlavourLevels.exists_path D₁
    (hdeg.sphere D₁ s hg (RationalGrading.isAdmissibleFor hS D₁ .plus s))
  rw [(isLeast_plusDegree_of_unique hS hdeg D₁ hg s J₂).unique hJ₂] at h₁
  have h₂ : IsLeast {q | ∃ h, h ≠ 0 ∧ HasPlusDegree deg D t J q h} 0 := by
    convert h₁ using 1
    ext q
    exact ⟨fun ⟨h, hne, hq⟩ => ⟨e.symm h, by simpa using hne,
        (he q _).2 (by rwa [e.apply_symm_apply])⟩,
      fun ⟨h, hne, hq⟩ => ⟨e h, by simpa using hne, (he q h).1 hq⟩⟩
  exact (isLeast_plusDegree_of_unique hY hdeg D hg' t J).unique h₂

end FloerTheory.InvolutiveCobordism
