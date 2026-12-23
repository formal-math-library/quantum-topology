/-
Naturality maps are unique up to homotopy when the loops of steps are trivial.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChainSteps.Proofs.ChainPresentation
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChainSteps.Proofs.StabilisationSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChainSteps.Proofs.SurfaceComposites
import Canon.Lemmas.FurtherProofs.FloerNaturality.SimpleLoops.Proofs.SimpleLoops

/-!
# Uniqueness of naturality maps

When all vertices have positive genus and composites on one surface are unique up to homotopy, the
Floer complexes over each side of a based manifold form a functor of steps.  In it every naturality
map is a composite of steps.  So if the loops of steps off a parallel copy of a side are trivial,
then any two naturality maps between two vertices are homotopic.

## Main definitions

* `FurtherProofs.FloerNaturality.complexSteps`: the functor of steps.

## Main results

* `FurtherProofs.FloerNaturality.isStepComposite_of_isNaturalityMap`: naturality maps as
  composites of steps.
* `FurtherProofs.FloerNaturality.homotopic_of_isNaturalityMap`: uniqueness.
-/

open CategoryTheory Set FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality StatementNotions
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {n n' n'' : FloerVertex X f s}
  (H : HasSurfaceSystem f s)

/-- The system of the composites on one surface. -/
def HasSurfaceSystem.system : ComplexSystem X f s :=
  H.isChainSurfaceClass.system H.eq_of_isSurfaceIso

/-- **The functor of steps of the Floer complexes.** -/
def complexSteps : SideFunctor X (VariableComplex.{0, 0} (ZMod 2)) :=
  H.system.steps isChainBendClass

/-- The complex at a vertex is that of its side. -/
def HasSurfaceSystem.vertexIso (n : FloerVertex X f s) :
    vertexComplex n ≅ (complexSteps H).obj n.side :=
  H.system.vertexIso isChainBendClass n

/-- The map of complexes is, up to homotopy, a composite of steps between the sides. -/
def IsStepComposite (n n' : FloerVertex X f s) (φ : n.Chains →ₗ[ZMod 2] n'.Chains) : Prop :=
  ∃ (h : IsEquivariantChainMap n.chainU n.chainDifferential n'.chainU n'.chainDifferential φ)
    (c : (complexSteps H).obj n.side ≅ (complexSteps H).obj n'.side),
    (complexSteps H).IsCompositeOff (fun _ => True) ∅ c ∧
      VariableComplex.homMk (C := vertexComplex n) (C' := vertexComplex n') φ h =
        (H.vertexIso n ≪≫ c ≪≫ (H.vertexIso n').symm).hom

namespace IsStepComposite

variable {H} {φ ψ : n.Chains →ₗ[ZMod 2] n'.Chains} {φ' : n'.Chains →ₗ[ZMod 2] n''.Chains}

/-- Homotopic maps are composites of steps together. -/
theorem of_homotopic (h : IsStepComposite H n n' φ) (hψ : n.AreHomotopic n' ψ φ) :
    IsStepComposite H n n' ψ :=
  let ⟨hφ, c, hc, e⟩ := h
  ⟨hψ.1, c, hc, ((VariableComplex.homMk_eq_iff hψ.1 hφ).2 hψ).trans e⟩

/-- Homotopy inverses are composites of steps. -/
theorem symm (h : IsStepComposite H n n' φ) {χ : n'.Chains →ₗ[ZMod 2] n.Chains}
    (hχ : n.IsHomotopyInverse n' φ χ) : IsStepComposite H n' n χ := by
  obtain ⟨_, c, hc, e⟩ := h
  refine ⟨hχ.2.1, c.symm, hc.symm, ?_⟩
  have e' : VariableComplex.isoMk (C := vertexComplex n) (C' := vertexComplex n') hχ =
      H.vertexIso n ≪≫ c ≪≫ (H.vertexIso n').symm := Iso.ext e
  exact (congrArg Iso.inv e').trans (by simp)

/-- Composites of composites of steps. -/
theorem trans (h : IsStepComposite H n n' φ) (h' : IsStepComposite H n' n'' φ') :
    IsStepComposite H n n'' (φ' ∘ₗ φ) := by
  obtain ⟨hφ, c, hc, e⟩ := h
  obtain ⟨hφ', c', hc', e'⟩ := h'
  refine ⟨hφ'.comp hφ, c ≪≫ c', hc.trans hc', ?_⟩
  refine (VariableComplex.homMk_comp (C := vertexComplex n) (C' := vertexComplex n')
    (C'' := vertexComplex n'') hφ hφ').symm.trans ?_
  rw [e, e']
  simp

end IsStepComposite

/-- Composites on one surface are composites of no step. -/
theorem isStepComposite_of_isSurfaceMap {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (hφ : IsSurfaceMap n n' φ) : IsStepComposite H n n' φ := by
  have h := hφ.bodies_eq.1.symm
  have hside : n.side = n'.side := BasedSide.ext (congrArg interior h)
  obtain ⟨φ₀, ψ, hφ₀, hψ⟩ := areSurfaceLinked_of_lowerBody_eq (H.genus_pos n) h
  obtain ⟨c, hc, e⟩ := H.system.exists_isCompositeOff_iso isChainBendClass hside
  have h1 := H.isChainSurfaceClass.eq_iso_system H.eq_of_isSurfaceIso
    (m := VariableComplex.isoMk hψ) ⟨φ₀, _, hφ₀, rfl⟩ hside
  exact IsStepComposite.of_homotopic ⟨hψ.1, c, hc, congrArg Iso.hom (h1.trans e)⟩
    (H.homotopic hφ hφ₀)

/-- The side of an image of a vertex. -/
theorem image_side_of_isImage {d : BasedDiffeomorphism X X} (h : n.IsImage d n') :
    n.side.image d = n'.side := by
  obtain ⟨k, hk⟩ := h
  refine BasedSide.ext ?_
  show d.toDiffeomorph '' interior n.diagram.lowerBody = interior n'.diagram.lowerBody
  rw [← hk.1.2.1]
  exact d.toDiffeomorph.toHomeomorph.image_interior _

/-- **Naturality maps are composites of steps.** -/
theorem isStepComposite_of_isNaturalityMap {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (hφ : IsNaturalityMap n n' φ) : IsStepComposite H n n' φ := by
  induction hφ with
  | refl n =>
    exact ⟨.id, Iso.refl _, .refl _ trivial, by rw [Iso.refl_trans, Iso.self_symm_id]; rfl⟩
  | lower σ φ hφ => exact isStepComposite_of_isSurfaceMap H (.lower σ φ hφ)
  | upper σ φ hφ => exact isStepComposite_of_isSurfaceMap H (.upper σ φ hφ)
  | continuation φ hφ => exact isStepComposite_of_isSurfaceMap H (.continuation φ hφ)
  | perturbation hs h hh φ hφ =>
    exact isStepComposite_of_isSurfaceMap H (.perturbation hs h hh φ hφ)
  | @diffeomorphism n n' d hd k hk φ hφ =>
    have hs := pushesForward_of_isIsotopicToId hd s
    obtain ⟨c, hc, e⟩ := H.system.exists_isCompositeOff_carry isChainBendClass hd hs
      (image_side_of_isImage ⟨k, hk⟩)
    rw [← H.system.tautologicalIso_eq_carry hs ⟨k, hk⟩] at e
    exact IsStepComposite.of_homotopic ⟨_, c, hc, (tautologicalIso_hom hs hk).symm.trans
      (congrArg Iso.hom e)⟩ hφ
  | @stabilisation n n' K hs hK ε J' hst hlong φ hφ =>
    obtain ⟨ψ, hψ⟩ := exists_isHomotopyInverse_of_isStabilisationChainMap hlong hφ
    obtain ⟨χ, V, d, hχ, hw, hV, hp, hd, hr⟩ := exists_isBendIn_of_isStretchedStabilisation hst
    obtain ⟨c, hc, e⟩ := H.system.exists_isCompositeOff_bend isChainBendClass
      (m := VariableComplex.isoMk (C := vertexComplex n) (C' := vertexComplex n') hψ) hχ hw
      ⟨K, ε, J', φ, hψ.1, hs, hK, hlong, hp, hφ, rfl⟩ hd hr hV
    exact ⟨hψ.1, c, hc, congrArg Iso.hom e⟩
  | symm _ ψ hψ ih => exact ih.symm hψ
  | trans _ _ ih ih' => exact ih.trans ih'

/-- **Naturality maps are unique up to homotopy** when the loops of steps off a parallel copy of a
side are trivial. -/
theorem homotopic_of_isNaturalityMap (hpar : (complexSteps H).IsSimpleOffParallels)
    {φ φ' : n.Chains →ₗ[ZMod 2] n'.Chains} (hφ : IsNaturalityMap n n' φ)
    (hφ' : IsNaturalityMap n n' φ') : n.AreHomotopic n' φ φ' := by
  obtain ⟨h, c, hc, e⟩ := isStepComposite_of_isNaturalityMap H hφ
  obtain ⟨h', c', hc', e'⟩ := isStepComposite_of_isNaturalityMap H hφ'
  obtain rfl := (isSimpleOff_of_parallels hpar (H.system.isLocal_steps isChainBendClass)
    (H.system.isNatural_steps isChainBendClass) _ _ n.side).unique hc hc'
  exact (VariableComplex.homMk_eq_iff (C := vertexComplex n) (C' := vertexComplex n') h h').1
    (e.trans e'.symm)

end FurtherProofs.FloerNaturality

end
