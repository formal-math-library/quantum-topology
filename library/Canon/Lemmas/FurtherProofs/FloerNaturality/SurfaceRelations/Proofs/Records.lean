/-
Relations between vertices that hold along the moves on one Heegaard surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Joined.Proofs.Transition
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceRelations.Proofs.OneStage

/-!
# Relations along the moves on one surface

A transitive relation between vertices may hold for the ends of every move that keeps the Heegaard
surface and certain classes of lower and of upper circles.  Then it holds for any two vertices on
one strongly admissible embedded diagram with such circles: these have one surface with two complex
structures, and a chain of smooth families of complex structures joins them, whose nearby members
are joined by regular choices.

## Main definitions

* `FurtherProofs.FloerNaturality.HasCirclesIn H p q D`: diagrams with circles in given classes.
* `FurtherProofs.FloerNaturality.IsSurfaceRelation H p q R`: the relation holds along the moves.

## Main results

* `FurtherProofs.FloerNaturality.IsSurfaceRelation.of_isOver`: one strongly admissible diagram.
-/

open Set Filter Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- The lower circles of the diagram `D`, as a set of curves in the manifold, are in the class `p`,
the upper ones in the class `q`, and the lower handlebody is `H`. -/
structure HasCirclesIn (H : Set X.carrier) (p q : Set (Set (Set X.carrier)))
    (D : AnalyticDiagram X.orientation) : Prop where
  lowerBody_eq : D.lowerBody = H
  lower_mem : (range fun i => range (D.inclusion ∘ D.lower i)) ∈ p
  upper_mem : (range fun i => range (D.inclusion ∘ D.upper i)) ∈ q

/-- The transitive relation `R` holds for the ends of all moves that keep the lower handlebody `H`
and the classes `p` and `q` of the circles. -/
structure IsSurfaceRelation (H : Set X.carrier) (p q : Set (Set (Set X.carrier)))
    (R : FloerVertex X f s → FloerVertex X f s → Prop) : Prop where
  trans : ∀ {n n' n''}, R n n' → R n' n'' → R n n''
  of_isImage : ∀ {n n'}, n.IsImage (BasedDiffeomorphism.id X) n' → R n n'
  of_joined : ∀ {n n'},
    AreJoinedByRegularChoices s n.diagram n.path n'.diagram n'.path → R n n'
  of_diagram_eq : ∀ {n n'}, 0 < n.diagram.genus → HasCirclesIn H p q n.diagram →
    n.diagram = n'.diagram → R n n'
  of_upper : ∀ {n n'}, HasCirclesIn H p q n.diagram → HasCirclesIn H p q n'.diagram →
    UpperTriangleStep f s n.diagram n.path n'.diagram n'.path → R n n'
  of_lower : ∀ {n n'}, HasCirclesIn H p q n.diagram → HasCirclesIn H p q n'.diagram →
    LowerTriangleStep f s n.diagram n.path n'.diagram n'.path → R n n'

variable {H : Set X.carrier} {p q : Set (Set (Set X.carrier))}
  {R : FloerVertex X f s → FloerVertex X f s → Prop} {n n' : FloerVertex X f s}

/-- The record over a marked surface has the circles of the diagram. -/
theorem HasCirclesIn.record {D : AnalyticDiagram X.orientation} (h : HasCirclesIn H p q D)
    (hd : 0 < D.genus + 1 - 1) {Y : MarkedSurface D.Surface}
    (hY : Y.IsSphereFree (crossingTuples D)) : HasCirclesIn H p q (record D hd Y hY) where
  lowerBody_eq := h.lowerBody_eq
  lower_mem := by
    convert h.lower_mem using 3 with i
    exact congrArg range (inclusion_comp_record D hd hY (D.lower i))
  upper_mem := by
    convert h.upper_mem using 3 with i
    exact congrArg range (inclusion_comp_record D hd hY (D.upper i))

namespace IsSurfaceRelation

variable (hR : IsSurfaceRelation H p q R)
include hR

/-- Vertices on records of one embedded diagram with one complex structure are related. -/
theorem of_isImageDiagram (hg : 0 < n.diagram.genus) (hn : HasCirclesIn H p q n.diagram)
    (hn' : HasCirclesIn H p q n'.diagram) {h : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (hI : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n'.diagram h)
    (h1 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (h2 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm) : R n n' := by
  obtain ⟨J, hJ, J', hJ', hJJ⟩ := exists_intertwinesPaths hI h1 h2
  let m : FloerVertex X f s := { n with path := J, mem_generic := hJ }
  let m' : FloerVertex X f s := { n' with path := J', mem_generic := hJ' }
  have e1 : R n m := hR.of_diagram_eq hg hn rfl
  have e2 : R m' n' := hR.of_diagram_eq (hI.1 ▸ hg) hn' rfl
  exact hR.trans e1 (hR.trans (hR.of_isImage (n := m) (n' := m') ⟨h, hI, h1, h2, hJJ⟩) e2)

/-- Records that are joined by regular choices relate all vertices on them. -/
theorem of_arePerturbations (hn : HasCirclesIn H p q n.diagram) {hd : 0 < n.diagram.genus + 1 - 1}
    {Y Z : MarkedSurface n.diagram.Surface} {hY : Y.IsSphereFree (crossingTuples n.diagram)}
    {hZ : Z.IsSphereFree (crossingTuples n.diagram)}
    (h : ArePerturbations s (record n.diagram hd Y hY) (record n.diagram hd Z hZ)) :
    R (recordVertex n hd Y hY) (recordVertex n hd Z hZ) ∧
      R (recordVertex n hd Z hZ) (recordVertex n hd Y hY) := by
  have hg : 0 < n.diagram.genus := by omega
  obtain ⟨J, hJ, J', hJ', h, h'⟩ := h
  let a : FloerVertex X f s := { recordVertex n hd Y hY with path := J, mem_generic := hJ }
  let b : FloerVertex X f s := { recordVertex n hd Z hZ with path := J', mem_generic := hJ' }
  have hY' : ∀ {m m' : FloerVertex X f s}, m.diagram = record n.diagram hd Y hY →
      m.diagram = m'.diagram → R m m' := fun {m m'} hm h =>
    hR.of_diagram_eq (hm ▸ hg) (hm ▸ hn.record hd hY) h
  have hZ' : ∀ {m m' : FloerVertex X f s}, m.diagram = record n.diagram hd Z hZ →
      m.diagram = m'.diagram → R m m' := fun {m m'} hm h =>
    hR.of_diagram_eq (hm ▸ hg) (hm ▸ hn.record hd hZ) h
  have h1 : R a b := hR.of_joined h
  have h2 : R b a := hR.of_joined h'
  exact ⟨hR.trans (hY' (m' := a) rfl rfl) (hR.trans h1 (hZ' (m := b) rfl rfl)),
    hR.trans (hZ' (m' := b) rfl rfl) (hR.trans h2 (hY' (m := a) rfl rfl))⟩

/-- **The relation holds for the vertices on one strongly admissible embedded diagram**, by changes
of the complex structure through regular choices and changes of the path. -/
theorem of_isOver {A : MOV.Stage X.toClosed} (hn : A.IsOver n.diagram) (hn' : A.IsOver n'.diagram)
    (hH : HasCirclesIn H p q n.diagram) (hadm : n.diagram.IsAdmissibleFor Flavour.minus s) :
    R n n' := by
  refine rel_of_isOver (R := R) hR.trans (fun _ _ h => hR.of_isImage h) (fun {m _} hm h => ?_)
    hn hn' fun hd _ hs hZ => (eventually_arePerturbations hd hadm hZ hs).mono fun _ h =>
      hR.of_arePerturbations hH h
  exact hR.of_diagram_eq (IsDiagramOverStage.genus_pos hm.isDiagramOverStage)
    ⟨(hm.lowerBody_eq.trans hn.lowerBody_eq.symm).trans hH.lowerBody_eq,
      hm.lower_eq.trans hn.lower_eq.symm ▸ hH.lower_mem,
      hm.upper_eq.trans hn.upper_eq.symm ▸ hH.upper_mem⟩ h

end IsSurfaceRelation

end FurtherProofs.FloerNaturality

end
