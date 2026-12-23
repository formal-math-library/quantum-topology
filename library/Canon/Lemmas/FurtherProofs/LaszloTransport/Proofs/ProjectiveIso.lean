/-
The space of a surface in the skein theory of SU(N) and the flat sections of the Verlinde bundle.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Existence
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.Proofs.Clauses
import Canon.Lemmas.FurtherProofs.LaszloTransport.ProjectiveSections
import Canon.Lemmas.FurtherProofs.LaszloTransport.Proofs.BaseCurve
import Canon.Lemmas.FurtherProofs.LaszloTransport.Proofs.Equivariance
import Canon.Lemmas.FurtherProofs.LaszloTransport.Proofs.ParallelValues
import Canon.Lemmas.FurtherProofs.LaszloTransport.Proofs.SkeinSections

/-!
# The skein theory of `SU(N)` and flat sections of the Verlinde bundle

The space of a surface in a skein theory of `SU(N)` is that of the flat sections of the vacua, whose
values at one pointed curve are the vacua of a point of Teichmüller space.  Where an identification
of theta functions with vacua carries Hitchin's connection to that of the vacua, the projective
space of the surface is the space of flat sections of the projectivised Verlinde bundle, with the
action of the mapping classes.

## Main results

* `LaszloTransport.exists_isEquivariantProjectiveIso`.
-/

noncomputable section

open BordismB CFT DefectTQFT DGGPR FarTopology.ConformalBlocks FurtherTheory.Faithful FlatConnection
  LaszloRoute FurtherNotions.ClosedSurface QuantisationTheory QuantisationTheory.SkeinFunctor QuantumGroup
  QuantumRep.SUn UpperHalfPlane
open scoped ContDiff LinearAlgebra.Projectivization Manifold MatrixGroups

namespace LaszloTransport

variable {g N : ℕ} {k : ℕ+} {hN : 2 ≤ N} {Q : QuantumModuli g N 0}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}

/-- The flat sections of the vacua at a uniformised curve are the vacua of its marking. -/
theorem exists_vacuaEquiv {M : MarkedSurface} [IsEmpty M.points]
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    {P : ℂ → M.surface.carrier}
    (hP : IsSmoothUniformisation M.surface (mirrorMarking h).range P) {C : PointedCurve M 1}
    (hC : IsUniformisedBy C P) (l : M.points → Weight N k) :
    ∃ L : flatSections hN l ≃ₗ[ℂ] QuantumRep.SUn.vacua hN k (mirrorMarking h),
      ∀ Φ, vacuaForm hN k _ (L Φ) = formValue hN l C Φ := by
  have hr := hC.range_formValue hN l hP (by
    rw [mirrorMarking, MonoidHom.comp_apply, hh.1, map_one])
  exact ⟨(LinearEquiv.ofInjective _ (injective_formValue hN l C)).trans (LinearEquiv.ofEq _ _ hr),
    fun _ => rfl⟩

/-- An orientation-preserving diffeomorphism of a punctured surface as a diffeomorphism. -/
theorem exists_diffeomorph {S : BordismB.ClosedOrientedManifold 2} {A : Set S.carrier}
    (f : Surface.diffeoGroup (-S.orientation) A) :
    ∃ f' : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier, (∀ y, f' y = f.1 y) ∧
      S.orientation.Preserves S.orientation f' :=
  ⟨⟨f.1.toEquiv, f.2.1.1.1, f.2.1.1.2.1⟩, fun _ => rfl,
    Manifold.Orientation.preserves_neg_neg_iff.1 f.2.1.1.2.2⟩

/-- **The projective space of a surface in the skein theory of `SU(N)` is the space of flat sections
of the projectivised Verlinde bundle.**  The values at every point of Teichmüller space are given by
a linear isomorphism, and the diffeomorphisms that fix the puncture act on the flat sections as the
maps of their mapping cylinders do on the lines of the space of the surface. -/
theorem exists_isEquivariantProjectiveIso (hg : 2 ≤ g) {D : ℂ}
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
    (hρ : Q.IsQuantumRepresentation k u ⟨-X.surface.orientation, hX⟩ μ hg hn hμ hu ρ) :
    FiniteDimensional ℂ (Z.obj X) ∧ ∃ e : ℙ ℂ (Z.obj X) ≃ Q.FlatProjectiveSection k u hu,
      (∀ h hh, ∃ L : Z.obj X ≃ₗ[ℂ] Q.verlindeFibre k h hh,
        ∀ (v : Z.obj X) (hv : v ≠ 0) (w : Q.verlindeFibre k h hh),
          Q.IsValueAt k u hu h (e (Projectivization.mk ℂ v hv)) w ↔
            ∃ c : ℂ, c ≠ 0 ∧ w = c • L v) ∧
      ∀ (f : Surface.diffeoGroup (-X.surface.orientation) ({p} : Set X.surface.carrier))
        (f' : X.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ X.surface.carrier) (M : DecoratedCobordism X X),
        (∀ y, f' y = f.1 y) → M.IsMappingCylinder f' →
          ∀ A : Z.obj X ≃ₗ[ℂ] Z.obj X, A.toLinearMap = (Z.map M).hom →
            ∀ x, e (A • x) = ρ (QuotientGroup.mk f) (e x) := by
  have := hX.connectedSpace
  obtain ⟨L, hL⟩ := CurveGlueing.exists_isCupLagrangian X.surface
  obtain ⟨Φ, hΦ⟩ := exists_sectionEquiv hN k.pos hD Z hX0 hL fun p => isEmptyElim p
  obtain ⟨h₀, P₀, hh₀, hP₀, H⟩ := exists_markedUniformisation hg X.surface hX μ hμ
  obtain ⟨C₀, hC₀⟩ := exists_pointedCurve (M := unmarked X.surface hL) hP₀
  obtain ⟨V, hV⟩ := exists_vacuaEquiv hh₀ hP₀ hC₀ fun p => isEmptyElim p
  obtain ⟨n, ⟨C⟩⟩ := exists_teichmullerCoordinates hg
  obtain ⟨e, he, he'⟩ := exists_equiv_flatProjectiveSection hu hρ.1 hh₀ (fun h hh =>
    exists_transport hu.toIsConnectionForm hQ.differentiableAt
      (fun _ _ e => complexStructure_congr Q e) (hQ.hasSmoothFrames k) C hh₀ hh)
    ((Φ.trans V).trans (θ h₀ hh₀).symm)
  have hpar : ∀ S S', Q.IsCovariantConstant k u hu.toIsHitchinOperator S →
      Q.IsCovariantConstant k u hu.toIsHitchinOperator S' → (∃ a : ℂ, S' h₀ = a • S h₀) →
        ∀ h, IsTeichmullerPoint h → ∃ a : ℂ, S' h = a • S h := fun S S' hS hS' ⟨a, ha⟩ h hh => by
    obtain ⟨v, hv⟩ := ((Φ.trans V).trans (θ h₀ hh₀).symm).surjective ⟨S h₀, (hS.1 h₀ hh₀).1⟩
    have hv0 : v ≠ 0 := fun h0 => (hS.1 h₀ hh₀).2 (by
      rw [h0, map_zero] at hv
      exact (congrArg Subtype.val hv).symm)
    exact Quotient.exact ((he' v hv0 S hS ⟨1, by rw [hv, one_smul]⟩).symm.trans
      (he' v hv0 S' hS' ⟨a, by rw [hv, ha]⟩)) h hh
  have := hQ.finiteDimensional k h₀ hh₀
  refine ⟨.equiv ((Φ.trans V).trans (θ h₀ hh₀).symm).symm, e, he,
    fun f f'' M' hf'' hM' A hA x => ?_⟩
  obtain ⟨f', hf', hfo⟩ := exists_diffeomorph f
  obtain rfl : f'' = f' := Diffeomorph.ext fun y => (hf'' y).trans (hf' y).symm
  have hA' : ∀ v, A v = (Z.map M').hom v := fun v => LinearMap.congr_fun hA v
  induction x using Projectivization.ind with | h v hv => ?_
  have hw : (Z.map M').hom v ≠ 0 := hA' v ▸ A.map_ne_zero_iff.2 hv
  refine (congrArg e ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ hw).2
    ⟨1, (one_smul _ _).trans (hA' v).symm⟩)).trans (Eq.symm ?_)
  have hΦv : Φ v ≠ 0 := Φ.map_ne_zero_iff.2 hv
  have hv' : ((θ h₀ hh₀).symm (V (Φ v))).1 ≠ 0 := fun h0 =>
    hΦv (V.map_eq_zero_iff.1 ((θ h₀ hh₀).symm.map_eq_zero_iff.1 (Subtype.ext h0)))
  obtain ⟨S, hS, hS0⟩ := hρ.1 h₀ hh₀ _ ((θ h₀ hh₀).symm (V (Φ v))).2 hv'
  rw [he' v hv S hS ⟨1, hS0.trans (one_smul _ _).symm⟩]
  obtain ⟨α, hα, ⟨Ψ⟩⟩ := hρ.2.1 (QuotientGroup.mk f)
  obtain ⟨hΨ, e1⟩ := (isQuantumRepresentation_singleton_iff.1 hρ).2.2.1 _ α hα Ψ ⟨S, hS⟩
  refine e1.trans (he' _ hw _ hΨ ?_).symm
  obtain ⟨F, hF, hPF, hFα⟩ := H f⁻¹ α⁻¹ (by
    rw [Surface.Mod.InducesExtensionAut, QuotientGroup.mk_inv, map_inv, hα]
    rfl)
  let φ : MarkedSurface.Morphism.MarkedDiffeo (unmarked X.surface hL) (unmarked X.surface hL) :=
    ⟨f'', hfo, (Set.image_eq_empty.2 Finset.coe_empty).trans Finset.coe_empty.symm,
      fun p => isEmptyElim p⟩
  have hSΦ : formValue hN (fun p => isEmptyElim p) C₀ (Φ v) =
      (1 : ℂ) • vacuaForm hN k _ (θ h₀ hh₀ ⟨S h₀, (hS.1 _ hh₀).1⟩) := by
    rw [show (⟨S h₀, (hS.1 _ hh₀).1⟩ : Q.verlindeFibre k h₀ hh₀) = (θ h₀ hh₀).symm (V (Φ v)) from
      Subtype.ext hS0, LinearEquiv.apply_symm_apply, hV, one_smul]
  obtain ⟨b, hb⟩ := exists_translate_eq_smul hg (M := unmarked X.surface hL) hX hu hθ hid huniq hh₀
    hpar hP₀ hC₀ Ψ φ hF (fun z => (hPF z).trans (f''.injective ((hf'' _).trans
      ((f.1.apply_symm_apply _).trans (f''.apply_symm_apply _).symm))))
    (fun y z => (hFα _ z).trans (congrArg (fun x => mirrorMarking h₀ x • F z)
      (α.1.symm_apply_apply y))) hΦv
    (fun c c' hc => (hΦ φ M' hM' c c' hc).imp fun a ha => ⟨ha.1, ha.2 v⟩) hS hΨ hSΦ
  refine ⟨b, congrArg Subtype.val (a₁ := (⟨_, (hΨ.1 _ hh₀).1⟩ : Q.verlindeFibre k h₀ hh₀))
    (a₂ := b • ((Φ.trans V).trans (θ h₀ hh₀).symm) ((Z.map M').hom v)) ((θ h₀ hh₀).injective
      (injective_vacuaForm hN k _ (hb.trans ?_)))⟩
  rw [map_smul, map_smul, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.trans_apply, hV]

end LaszloTransport

end
