/-
The diagrams of marked surfaces.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.ContinuedPaths
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.DomainOrder
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.Gradient
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Pushed
import Canon.Lemmas.FloerAnalysis.CONT.Family.PulledComplex
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.ClassCounts

/-!
# One diagram with the complex structures of marked surfaces

A marked surface of the surface of a pointed diagram gives the same diagram another complex
structure.  Analytic data, generators, the order of domains and the counts of discs are carried
along, and the diagrams of two marked surfaces are images of each other.

## Main definitions

* `FurtherProofs.FloerNaturality.markedDiagram`, `markedGenerator`, `markedData`: the diagram with
  the complex structure of a marked surface, its generators and its analytic data.

## Main results

* `FurtherProofs.FloerNaturality.hasDomainOrder_marked`: the order of domains.
* `FurtherProofs.FloerNaturality.isLowRegular_pushforward_iff` and
  `classCount_pushforward_markedDiagram`: regularity and counts, read from another marked surface.
-/

open scoped Manifold ContDiff ENNReal
open Set Function HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport
  FloerAnalysis FloerAnalysis.SymFamily FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

variable (D : PointedDiagram) (X : MarkedSurface D.Surface)

/-- The diagram `D` with the complex structure of the marked surface `X`. -/
abbrev markedDiagram : PointedDiagram :=
  D.pushforward X.map X.isOrientationPreservingOn

/-- The generators of `D`, read with the complex structure of `X`. -/
abbrev markedGenerator : D.Generator ≃ (markedDiagram D X).Generator :=
  D.pushGenerator X.map X.isOrientationPreservingOn

variable {D}

/-- The data `A` for the complex structure of the marked surface `X`: the same marked points, open
set and area form. -/
def markedData (A : AnalyticData D) : AnalyticData (markedDiagram D X) :=
  (D.exists_pushforward_data X.map X.isOrientationPreservingOn A).choose

variable (A : AnalyticData D)

/-- The open set of the carried data is the image of that of the data. -/
theorem nearDiagonal_markedData :
    (markedData X A).nearDiagonal = symmetricHomeomorph X.map '' A.nearDiagonal :=
  (D.exists_pushforward_data X.map X.isOrientationPreservingOn A).choose_spec.2.1

/-- The area form of the carried data is the image of that of the data. -/
theorem metric_markedData (x : D.Surface) (v w : ℂ) :
    (markedData X A).metric.inner (X.map x)
        (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map x v))
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map x w) = A.metric.inner x (Complex.I * v) w :=
  (D.exists_pushforward_data X.map X.isOrientationPreservingOn A).choose_spec.2.2 x v w

variable {S : Set D.Generator}

/-- The image of a set of generators that is closed under classes is closed under them. -/
theorem isClassClosed_marked
    (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Degeneration.Cls D.lower D.upper x y) → y ∈ S) :
    ∀ x ∈ markedGenerator D X '' S, ∀ y : (markedDiagram D X).Generator,
      Nonempty (Degeneration.Cls (markedDiagram D X).lower (markedDiagram D X).upper x y) →
        y ∈ markedGenerator D X '' S := by
  rintro _ ⟨x, hx, rfl⟩ y ⟨φ⟩
  obtain ⟨y, rfl⟩ := (markedGenerator D X).surjective y
  exact ⟨y, hS x hx y ⟨(D.pushClass X.map X.isOrientationPreservingOn x.1 y.1).symm φ⟩, rfl⟩

/-- The points off the circles of the marked diagram are the images of those off the circles. -/
theorem offCurves_marked : offCurves (range ∘ (markedDiagram D X).lower)
    (range ∘ (markedDiagram D X).upper) =
      X.map '' offCurves (range ∘ D.lower) (range ∘ D.upper) := by
  have h : ∀ c : Fin D.d → Circle → D.Surface, (range ∘ fun i => X.map ∘ c i) =
      fun i => X.map.toHomeomorph '' (range ∘ c) i := fun c => funext fun i => range_comp _ _
  exact (congrArg₂ offCurves (h D.lower) (h D.upper)).trans (offCurves_image X.map.toHomeomorph _ _)

/-- The domain of a class on the marked diagram is that of the class on the diagram. -/
theorem isDomain_marked {x y : D.Generator}
    {φ : Degeneration.Cls D.lower D.upper x y} {f : X.Carrier → ℤ}
    (hf : IsDomain (range ∘ (markedDiagram D X).lower) (range ∘ (markedDiagram D X).upper)
      (D.pushClass X.map X.isOrientationPreservingOn x.1 y.1 φ) f) :
    IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (f ∘ X.map) := fun p hp n =>
  (D.isClassMultiplicity_pushClass_iff X.map X.isOrientationPreservingOn x.1 y.1 φ p n).symm.trans
    (hf (X.map p) (offCurves_marked X ▸ mem_image_of_mem _ hp) n)

/-- The order of domains is kept. -/
theorem hasDomainOrder_marked (hord : HasDomainOrder D S) :
    HasDomainOrder (markedDiagram D X) (markedGenerator D X '' S) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ φ φ' f f' μ μ' hμ hμ' hf hf' hle hff q hq
  obtain ⟨φ, rfl⟩ := (D.pushClass X.map X.isOrientationPreservingOn x.1 y.1).surjective φ
  obtain ⟨φ', rfl⟩ := (D.pushClass X.map X.isOrientationPreservingOn x.1 y.1).surjective φ'
  rw [offCurves_marked] at hq hff
  obtain ⟨q, hq, rfl⟩ := hq
  exact hord x hx y hy φ φ' (f ∘ X.map) (f' ∘ X.map) μ μ'
    ((D.isMaslovIndex_pushClass_iff X.map X.isOrientationPreservingOn x y φ μ).1 hμ)
    ((D.isMaslovIndex_pushClass_iff X.map X.isOrientationPreservingOn x y φ' μ').1 hμ')
    (isDomain_marked X hf) (isDomain_marked X hf') hle
    (fun p hp => hff _ (mem_image_of_mem _ hp)) q hq

variable (Y : MarkedSurface D.Surface)

omit A in
/-- Marked diagrams are images of each other. -/
theorem pushforward_markedDiagram
    (hh : IsOrientationPreservingOn (X.map.symm.trans Y.map) univ) :
    (markedDiagram D X).pushforward (X.map.symm.trans Y.map) hh = markedDiagram D Y := by
  have hc : ∀ c : Circle → D.Surface, ⇑(X.map.symm.trans Y.map) ∘ (⇑X.map ∘ c) = ⇑Y.map ∘ c :=
    fun c => funext fun t => congrArg Y.map (X.map.symm_apply_apply (c t))
  have hw : ⇑(X.map.symm.trans Y.map) ∘ (⇑X.map ∘ D.w) = ⇑Y.map ∘ D.w :=
    funext fun t => congrArg Y.map (X.map.symm_apply_apply (D.w t))
  simp only [markedDiagram, PointedDiagram.pushforward, hc, hw]

omit A in
/-- Regularity in low index, for equal diagrams. -/
theorem isLowRegular_of_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {D₁ D₂ : PointedDiagram} (e : D₁ = D₂)
    {T₁ : Set (SymmetricProductSpace D₁.Surface D₁.d)}
    {T₂ : Set (SymmetricProductSpace D₂.Surface D₂.d)} (hT : HEq T₁ T₂)
    {J₁ : EndomorphismPath 𝓘(ℝ, Fin D₁.d → ℂ) (SymmetricProductSpace D₁.Surface D₁.d)}
    {J₂ : EndomorphismPath 𝓘(ℝ, Fin D₂.d → ℂ) (SymmetricProductSpace D₂.Surface D₂.d)}
    (hJ : HEq J₁ J₂) (h : IsLowRegular p {x : D₁.Generator | x.1 ∈ T₁} J₁) :
    IsLowRegular p {x : D₂.Generator | x.1 ∈ T₂} J₂ := by
  subst e
  obtain rfl := eq_of_heq hT
  obtain rfl := eq_of_heq hJ
  exact h

omit A in
/-- A generator is carried on by the identity between two marked surfaces. -/
theorem pushGenerator_markedGenerator
    (hh : IsOrientationPreservingOn (X.map.symm.trans Y.map) univ) (x : D.Generator) :
    ((markedDiagram D X).pushGenerator (X.map.symm.trans Y.map) hh (markedGenerator D X x)).1 =
      (markedGenerator D Y x).1 := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  show symmetricHomeomorph (X.map.symm.trans Y.map) (symmetricHomeomorph X.map _) =
    symmetricHomeomorph Y.map _
  refine (congrArg (symmetricHomeomorph _) (symmetricMap_mk X.map p)).trans ?_
  refine (symmetricMap_mk _ _).trans (Eq.trans ?_ (symmetricMap_mk Y.map p).symm)
  exact congrArg SymmetricProductSpace.mk
    (funext fun k => congrArg Y.map (X.map.symm_apply_apply (p k)))

omit A in
/-- Regularity in low index on a marked diagram, read as the image of another one. -/
theorem isLowRegular_pushforward_iff {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hh : IsOrientationPreservingOn (X.map.symm.trans Y.map) univ)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Y.Carrier D.d)} :
    IsLowRegular (D := (markedDiagram D X).pushforward (X.map.symm.trans Y.map) hh) p
        ((markedDiagram D X).pushGenerator (X.map.symm.trans Y.map) hh ''
          (markedGenerator D X '' S)) J ↔
      IsLowRegular (D := markedDiagram D Y) p (markedGenerator D Y '' S) J := by
  have h1 : ∀ {T : Type _} {P : T → Prop} (U : Set {x // P x}),
      U = {x : {x // P x} | x.1 ∈ Subtype.val '' U} := fun U =>
    (Subtype.val_injective.preimage_image U).symm
  have h2 : (Subtype.val '' ((markedDiagram D X).pushGenerator (X.map.symm.trans Y.map) hh ''
      (markedGenerator D X '' S)) : Set (SymmetricProductSpace Y.Carrier D.d)) =
      Subtype.val '' (markedGenerator D Y '' S) := by
    rw [image_image, image_image, image_image]
    exact image_congr fun x _ => pushGenerator_markedGenerator X Y hh x
  have heq := pushforward_markedDiagram X Y hh
  constructor <;> intro h
  · rw [h1 (markedGenerator D Y '' S)]
    rw [h1 (_ '' (markedGenerator D X '' S))] at h
    exact isLowRegular_of_eq heq (heq_of_eq h2) HEq.rfl h
  · rw [h1 (_ '' (markedGenerator D X '' S))]
    rw [h1 (markedGenerator D Y '' S)] at h
    exact isLowRegular_of_eq heq.symm (heq_of_eq h2.symm) HEq.rfl h

omit A in
/-- The counts on a marked diagram, read as the image of another one. -/
theorem classCount_pushforward_markedDiagram
    (hh : IsOrientationPreservingOn (X.map.symm.trans Y.map) univ)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Y.Carrier D.d))
    (x y : D.Generator) (Q : (ℤ → Prop) → (D.Surface → ℤ → Prop) → Prop) :
    classCount (X.map.symm.trans Y.map ∘ X.map)
        (range ∘ ((markedDiagram D X).pushforward (X.map.symm.trans Y.map) hh).lower)
        (range ∘ ((markedDiagram D X).pushforward (X.map.symm.trans Y.map) hh).upper) J
        ((markedDiagram D X).pushGenerator (X.map.symm.trans Y.map) hh (markedGenerator D X x)).1
        ((markedDiagram D X).pushGenerator (X.map.symm.trans Y.map) hh (markedGenerator D X y)).1
        Q =
      classCount Y.map (range ∘ (markedDiagram D Y).lower) (range ∘ (markedDiagram D Y).upper) J
        (markedGenerator D Y x).1 (markedGenerator D Y y).1 Q := by
  have hc : ∀ c : Fin D.d → Circle → D.Surface,
      (range ∘ fun i => ⇑(X.map.symm.trans Y.map) ∘ (⇑X.map ∘ c i)) =
        range ∘ fun i => ⇑Y.map ∘ c i := fun c => funext fun i => congrArg range
    (funext fun t => congrArg Y.map (X.map.symm_apply_apply (c i t)))
  have hz : ⇑(X.map.symm.trans Y.map) ∘ ⇑X.map = Y.map :=
    funext fun z => congrArg Y.map (X.map.symm_apply_apply z)
  rw [pushGenerator_markedGenerator, pushGenerator_markedGenerator, hz]
  exact congrArg₂ (fun a b => classCount Y.map a b J (markedGenerator D Y x).1
    (markedGenerator D Y y).1 Q) (hc D.lower) (hc D.upper)

end FurtherProofs.FloerNaturality
