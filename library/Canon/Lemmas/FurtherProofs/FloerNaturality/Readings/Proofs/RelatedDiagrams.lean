/-
Diagrams on one embedded surface with related circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CanonicalSystem.SurfaceMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.ChosenCircles

/-!
# Diagrams with related circles

The moves that keep an embedded Heegaard surface lead to diagrams whose circles, read on one copy of
the surface, are related by isotopies and handle slides.

## Main definition

* `FurtherProofs.FloerNaturality.IsOver`: the diagrams on the embedded surface of a diagram whose
  circles are related to its own.

## Main results

* `FurtherProofs.FloerNaturality.IsSurfaceMap.isOver_iff`: moves on one surface keep the relation.
* `FurtherProofs.FloerNaturality.IsOver.isSetting`: the circles are a setting when the diagram is
  admissible.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
  {B : AnalyticDiagram X.orientation} {hd : 0 < B.genus + 1 - 1}

variable (hd) in
/-- The diagram `D` lies on the embedded surface of `B`, and its circles are related to those
of `B`. -/
structure IsOver (D : AnalyticDiagram X.orientation) : Prop where
  /-- The lower handlebody is the same. -/
  lowerBody : D.lowerBody = B.lowerBody
  /-- The upper handlebody is the same. -/
  upperBody : D.upperBody = B.upperBody
  /-- The basepoint is the same. -/
  basepoint : D.inclusion D.basepoint = B.inclusion B.basepoint
  /-- The lower circles are related. -/
  lower_rel : AreEquivalentFamilies B.basepoint B.lower (lowerOf hd D)
  /-- The upper circles are related. -/
  upper_rel : AreEquivalentFamilies B.basepoint B.upper (upperOf hd D)

/-- The chosen circles are related to those of `B`. -/
theorem IsOver.isRelatedPair {D : AnalyticDiagram X.orientation} (h : IsOver hd D) :
    IsRelatedPair hd (lowerOf hd D) (upperOf hd D) :=
  ⟨(isPair_of hd h.lowerBody h.upperBody h.basepoint).1, h.lower_rel, h.upper_rel⟩

section Steps

variable {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}

/-- Families that are related in one direction are related in the other one. -/
theorem areEquivalentFamilies_comm {a b : CircleFamily (AnalyticBridge.pointed B hd)}
    (ha : IsDiagramFamily (AnalyticBridge.pointed B hd) a)
    (h : AreEquivalentFamilies B.basepoint a b) : AreEquivalentFamilies B.basepoint b a :=
  areEquivalentFamilies_symm (((show range (AnalyticBridge.pointed B hd).w = {B.basepoint} from
    range_const) ▸ (isDiagramFamily_iff_isSystem rfl).1 ha : MOV.IsSystem {B.basepoint}
      a).isSmoothCircleIsotopy rfl) h

/-- **A change of the upper circles** leads to a diagram with related circles. -/
theorem isOver_upper (σ : UpperTriangleStep f s D J D' J') : IsOver hd D ↔ IsOver hd D' := by
  have hbase : D'.inclusion D'.basepoint = D.inclusion D.basepoint := by
    rw [← σ.inclusion_eq.2]
    exact congrFun σ.inclusion_eq.1 _
  have hlower : (range fun i => range (D.inclusion ∘ D.lower i)) =
      range fun i => range (D'.inclusion ∘ D'.lower i) := by
    simpa using FloerTheory.TriangleEdges.image_family_eq σ.inclusion_eq.1 σ.lower_eq
  have hthird : (range fun i => range (D.inclusion ∘ σ.third i)) =
      range fun i => range (D'.inclusion ∘ D'.upper i) := by
    simpa using FloerTheory.TriangleEdges.image_family_eq σ.inclusion_eq.1 σ.upper_eq
  have hl : lowerOf hd D = lowerOf hd D' := congrArg (familyOf hd) hlower
  have key : ∀ (_ : D.lowerBody = B.lowerBody) (_ : D.upperBody = B.upperBody)
      (_ : D.inclusion D.basepoint = B.inclusion B.basepoint),
      AreEquivalentFamilies B.basepoint (upperOf hd D) (upperOf hd D') ∧
        AreEquivalentFamilies B.basepoint (upperOf hd D') (upperOf hd D) := fun h₁ h₂ hz => by
    obtain ⟨hp, -, hb⟩ := isPair_of hd h₁ h₂ hz
    obtain ⟨hp', -, hb'⟩ := isPair_of hd (σ.bodies_eq.1.trans h₁) (σ.bodies_eq.2.trans h₂)
      (hbase.trans hz)
    have h := areEquivalentFamilies_of_inclusion hd h₁ h₂ hz hp.upper hp'.upper hb
      (hb'.trans hthird.symm) σ.isEquivalent
    exact ⟨h, areEquivalentFamilies_comm hp.upper h⟩
  constructor
  · intro h
    exact ⟨σ.bodies_eq.1.trans h.lowerBody, σ.bodies_eq.2.trans h.upperBody,
      hbase.trans h.basepoint, hl ▸ h.lower_rel,
      h.upper_rel.trans (key h.lowerBody h.upperBody h.basepoint).1⟩
  · intro h
    have h₁ := σ.bodies_eq.1.symm.trans h.lowerBody
    have h₂ := σ.bodies_eq.2.symm.trans h.upperBody
    have hz := hbase.symm.trans h.basepoint
    exact ⟨h₁, h₂, hz, hl ▸ h.lower_rel, h.upper_rel.trans (key h₁ h₂ hz).2⟩

/-- **A change of the lower circles** leads to a diagram with related circles. -/
theorem isOver_lower (σ : LowerTriangleStep f s D J D' J') : IsOver hd D ↔ IsOver hd D' := by
  have hbase : D'.inclusion D'.basepoint = D.inclusion D.basepoint := by
    rw [← σ.inclusion_eq.2]
    exact congrFun σ.inclusion_eq.1 _
  have hupper : (range fun i => range (D.inclusion ∘ D.upper i)) =
      range fun i => range (D'.inclusion ∘ D'.upper i) := by
    simpa using FloerTheory.TriangleEdges.image_family_eq σ.inclusion_eq.1 σ.upper_eq
  have hthird : (range fun i => range (D.inclusion ∘ σ.third i)) =
      range fun i => range (D'.inclusion ∘ D'.lower i) := by
    simpa using FloerTheory.TriangleEdges.image_family_eq σ.inclusion_eq.1 σ.lower_eq
  have hu : upperOf hd D = upperOf hd D' := congrArg (familyOf hd) hupper
  have key : ∀ (_ : D.lowerBody = B.lowerBody) (_ : D.upperBody = B.upperBody)
      (_ : D.inclusion D.basepoint = B.inclusion B.basepoint),
      AreEquivalentFamilies B.basepoint (lowerOf hd D) (lowerOf hd D') ∧
        AreEquivalentFamilies B.basepoint (lowerOf hd D') (lowerOf hd D) := fun h₁ h₂ hz => by
    obtain ⟨hp, ha, -⟩ := isPair_of hd h₁ h₂ hz
    obtain ⟨hp', ha', -⟩ := isPair_of hd (σ.bodies_eq.1.trans h₁) (σ.bodies_eq.2.trans h₂)
      (hbase.trans hz)
    have h := areEquivalentFamilies_of_inclusion hd h₁ h₂ hz hp.lower hp'.lower ha
      (ha'.trans hthird.symm) σ.isEquivalent
    exact ⟨h, areEquivalentFamilies_comm hp.lower h⟩
  constructor
  · intro h
    exact ⟨σ.bodies_eq.1.trans h.lowerBody, σ.bodies_eq.2.trans h.upperBody,
      hbase.trans h.basepoint, h.lower_rel.trans (key h.lowerBody h.upperBody h.basepoint).1,
      hu ▸ h.upper_rel⟩
  · intro h
    have h₁ := σ.bodies_eq.1.symm.trans h.lowerBody
    have h₂ := σ.bodies_eq.2.symm.trans h.upperBody
    have hz := hbase.symm.trans h.basepoint
    exact ⟨h₁, h₂, hz, h.lower_rel.trans (key h₁ h₂ hz).2, hu ▸ h.upper_rel⟩

/-- Two records of one diagram have the same circles. -/
theorem isOver_image {κ : D.Surface ≃ₜ D'.Surface}
    (hκ : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D D' κ) :
    (IsOver hd D ↔ IsOver hd D') ∧ lowerOf hd D = lowerOf hd D' ∧ upperOf hd D = upperOf hd D' := by
  obtain ⟨-, hl, hu, hι, ha, hb, hz⟩ := hκ
  simp only [Diffeomorph.coe_refl, image_id] at hl hu ha hb
  have hbase : D'.inclusion D'.basepoint = D.inclusion D.basepoint := hz ▸ congrFun hι _
  have h₁ : lowerOf hd D = lowerOf hd D' := congrArg (familyOf hd) ha
  have h₂ : upperOf hd D = upperOf hd D' := congrArg (familyOf hd) hb
  refine ⟨⟨fun h => ⟨hl ▸ h.lowerBody, hu ▸ h.upperBody, hbase.trans h.basepoint, h₁ ▸ h.lower_rel,
    h₂ ▸ h.upper_rel⟩, fun h => ⟨hl.trans h.lowerBody, hu.trans h.upperBody,
      hbase.symm.trans h.basepoint, h₁ ▸ h.lower_rel, h₂ ▸ h.upper_rel⟩⟩, h₁, h₂⟩

variable (hd) in
/-- The diagram `B` itself. -/
theorem isOver_self : IsOver hd B := by
  obtain ⟨hp, ha, hb⟩ := isPair_of hd (D := B) rfl rfl rfl
  have h : ∀ {γ : CircleFamily (AnalyticBridge.pointed B hd)}, MOV.IsSystem {B.basepoint} γ →
      IsDiagramFamily (AnalyticBridge.pointed B hd) γ := fun h =>
    (isDiagramFamily_iff_isSystem rfl).2 ((show range (AnalyticBridge.pointed B hd).w =
      {B.basepoint} from range_const) ▸ h)
  exact ⟨rfl, rfl, rfl, areEquivalentFamilies_of_inclusion hd rfl rfl rfl
    (h (isSystem_diagram hd).1) hp.lower rfl ha .refl, areEquivalentFamilies_of_inclusion hd rfl rfl
      rfl (h (isSystem_diagram hd).2) hp.upper rfl hb .refl⟩

end Steps

/-- Naturality maps on one surface keep the surface and the relation of the circles. -/
theorem IsSurfaceMap.isOver_iff {n n' : FloerVertex X f s} {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (h : IsSurfaceMap n n' φ) : IsOver hd n.diagram ↔ IsOver hd n'.diagram := by
  induction h with
  | lower σ => exact isOver_lower σ
  | upper σ => exact isOver_upper σ
  | record _ hh => exact (isOver_image hh.1).1
  | continuation => exact Iff.rfl
  | perturbation _ _ hh => exact (isOver_image hh).1
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

/-- **The circles are a setting** when the diagram is admissible. -/
theorem IsOver.isSetting {χ : C(B.Surface, AddCircle (1 : ℝ)) →+ ℝ}
    {D : AnalyticDiagram X.orientation} (h : IsOver hd D)
    (hχ : IsChernFunction B.inclusion X.orientation s χ) (ha : D.IsAdmissibleFor f s) :
    IsGuardedSetting (E := AnalyticBridge.pointed B hd) χ (0 : Fin 1) B.lower B.upper f
      ![lowerOf hd D, upperOf hd D] {0} {1} :=
  have hp := (isPair_of hd h.lowerBody h.upperBody h.basepoint).2
  isGuardedSetting_of_isAdmissibleFor hχ h.isRelatedPair ha h.lowerBody h.upperBody h.basepoint hp.1
    hp.2

end FurtherProofs.FloerNaturality
