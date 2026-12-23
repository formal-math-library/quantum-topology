/-
The skein theory of SU(N) and flat sections, with all mapping classes of the surface.
-/
import Canon.DefectTQFT.RT.Theory.QuantumRepresentation
import Canon.Lemmas.QuantumRep.EquivariantProjectiveIso
import Canon.Lemmas.FurtherProofs.LaszloTransport.Proofs.ProjectiveIso
import Canon.Lyubashenko.Proofs.MappingClass.ReversedOrientation
import Canon.DGGPR.Proofs.StateSpace.Cylinder.Isotopy

/-!
# The skein theory of `SU(N)` and flat sections, for the closed mapping class group

The mapping classes of the closed surface act on its space in the skein theory, up to scalars,
through mapping cylinders.  The isomorphism of `LaszloTransport.exists_isEquivariantProjectiveIso`
carries this action to that on the flat sections, since every class contains a diffeomorphism that
fixes the puncture.

## Main results

* `LaszloTransport.exists_cylinderRepresentation`: the representation through mapping cylinders.
* `LaszloTransport.exists_isEquivariantProjectiveIso_closed`: the isomorphism respects it.
-/

noncomputable section

open SharedLemmasB.ForgottenPoint BordismB DefectTQFT DGGPR FarTopology.ConformalBlocks
  FurtherTheory.Faithful FlatConnection LaszloRoute FurtherNotions.ClosedSurface QuantisationTheory
  QuantisationTheory.SkeinFunctor QuantumGroup QuantumRep.SUn
open scoped ContDiff LinearAlgebra.Projectivization Manifold MatrixGroups

namespace LaszloTransport

variable {g N : ℕ} {k : ℕ+} {hN : 2 ≤ N} {Q : QuantumModuli g N 0}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}

/-- A theory represents the mapping classes for the reversed orientation, which are those of the
surface, through mapping cylinders: every diffeomorphism has one, and the map of each is an
automorphism in the class of the diffeomorphism. -/
theorem exists_cylinderRepresentation {D : ℂ} (Z : RTTheory ℂ (levelTwist N k) D)
    {X : DecoratedSurface (LevelCategory N k)} (hX0 : X.marks = ∅) :
    ∃ a : Surface.Mod (-X.surface.orientation) (∅ : Set X.surface.carrier) →*
        LinearEquiv.ProjGenLinGroup ℂ (Z.obj X),
      ∀ (f : X.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ X.surface.carrier)
        (hf : f.toHomeomorph ∈
          Surface.diffeoGroup (-X.surface.orientation) (∅ : Set X.surface.carrier)),
        (∃ M : DecoratedCobordism X X, M.IsMappingCylinder f) ∧
        ∀ M : DecoratedCobordism X X, M.IsMappingCylinder f →
          ∃ A : Z.obj X ≃ₗ[ℂ] Z.obj X, A.toLinearMap = (Z.map M).hom ∧
            a (QuotientGroup.mk ⟨f.toHomeomorph, hf⟩) = QuotientGroup.mk A := by
  refine ⟨(quantumRepresentation Z.isGraphTQFT.1 X hX0).comp
    (Lyubashenko.MappingClass.negModEquiv X.surface.orientation).symm.toMonoidHom, fun f hf => ?_⟩
  let f₀ : Surface.diffeoGroup X.surface.orientation (∅ : Set X.surface.carrier) :=
    ⟨f.toHomeomorph, Lyubashenko.MappingClass.diffeoGroup_neg_eq X.surface.orientation ▸ hf⟩
  have hM₀ := QuantumRepresentation.isMappingCylinder_mappingCylinder hX0 f₀
  rw [show QuantumRepresentation.diffeomorphism f₀ = f from Diffeomorph.ext fun _ => rfl] at hM₀
  exact ⟨⟨_, hM₀⟩, fun M hM => ⟨QuantumRepresentation.cylinderAutomorphism Z.isGraphTQFT.1 hX0 f₀,
    congrArg ModuleCat.Hom.hom (FurtherTheory.RTMappingClasses.map_eq Z.isGraphTQFT.1 hM₀ hM), rfl⟩⟩

/-- **The projective space of a surface in the skein theory of `SU(N)` is the space of flat sections
of the projectivised Verlinde bundle**, with the action of the mapping class group of the closed
surface. -/
theorem exists_isEquivariantProjectiveIso_closed (hg : 2 ≤ g) {D : ℂ}
    (hD : D ^ 2 = TensorCat.premodularDim ℂ (levelTwist N k)) (Z : RTTheory ℂ (levelTwist N k) D)
    {X : DecoratedSurface (LevelCategory N k)} (hX : Surface.IsOfType X.surface.carrier g 0 0)
    (hX0 : X.marks = ∅) {p : X.surface.carrier} {q : ({p}ᶜ : Set X.surface.carrier)}
    {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g}
    (hμ : MarkingPreservesOrientation (-X.surface.orientation) μ)
    (hQ : HasFlatVerlindeBundles Q) (hu : Q.IsProjectiveHitchinConnection k u)
    {θ : ∀ h hh, Q.verlindeFibre k h hh ≃ₗ[ℂ] QuantumRep.SUn.vacua hN k (mirrorMarking h)}
    (hid : ∀ h hh, Q.IsThetaIdentification hN k h hh (θ h hh))
    (huniq : ∀ h hh e, Q.IsThetaIdentification hN k h hh e →
      ∃ a : ℂ, a ≠ 0 ∧ ∀ s, e s = a • θ h hh s)
    (hθ : CarriesHitchinToWZW Q hN k u hu θ)
    {hn : 1 ≤ N} {ρ}
    (hρ : Q.IsQuantumRepresentation k u ⟨-X.surface.orientation, hX⟩ μ hg hn hμ hu ρ
      (Set.empty_subset _)) :
    FiniteDimensional ℂ (Z.obj X) ∧
      ∃ a : Surface.Mod (-X.surface.orientation) (∅ : Set X.surface.carrier) →*
          LinearEquiv.ProjGenLinGroup ℂ (Z.obj X),
        (∀ (f : X.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ X.surface.carrier)
          (hf : f.toHomeomorph ∈
            Surface.diffeoGroup (-X.surface.orientation) (∅ : Set X.surface.carrier)),
          (∃ M : DecoratedCobordism X X, M.IsMappingCylinder f) ∧
          ∀ M : DecoratedCobordism X X, M.IsMappingCylinder f →
            ∃ A : Z.obj X ≃ₗ[ℂ] Z.obj X, A.toLinearMap = (Z.map M).hom ∧
              a (QuotientGroup.mk ⟨f.toHomeomorph, hf⟩) = QuotientGroup.mk A) ∧
        ∃ e : ℙ ℂ (Z.obj X) ≃ Q.FlatProjectiveSection k u hu, ∀ h hh,
          IsEquivariantProjectiveIso
            (fun y (w : Q.verlindeFibre k h hh) => Q.IsValueAt k u hu h y w) a ρ e := by
  obtain ⟨hfd, e, he, hact⟩ := exists_isEquivariantProjectiveIso hg hD Z hX hX0 hμ hQ hu hid huniq
    hθ (isQuantumRepresentation_empty_iff.1 hρ)
  obtain ⟨a, ha⟩ := exists_cylinderRepresentation Z hX0
  refine ⟨hfd, a, ha, e, fun h hh => isEquivariantProjectiveIso_iff.2 ⟨he h hh, fun φ => ?_⟩⟩
  obtain ⟨φ₁, hφ⟩ := exists_forgetsTo ⟨-X.surface.orientation, hX⟩ p φ
  have hφ' := (forgetsTo_iff φ₁ φ).1 hφ
  obtain ⟨f, ⟨f₀, hf₀⟩, hf, rfl, rfl⟩ := hφ
  obtain ⟨f', hf', -⟩ := exists_diffeomorph f
  obtain rfl : f'.toHomeomorph = f₀ := Homeomorph.ext fun y =>
    (hf' y).trans (congrArg (fun F : X.surface.carrier ≃ₜ X.surface.carrier => F y) hf.symm)
  obtain ⟨⟨M, hM⟩, h⟩ := ha f' hf₀
  obtain ⟨A, hA, haA⟩ := h M hM
  exact ⟨A, haA, fun x => (hact f f' M hf' hM A hA x).trans (congrArg (fun σ => ρ σ (e x)) hφ')⟩

end LaszloTransport

end
