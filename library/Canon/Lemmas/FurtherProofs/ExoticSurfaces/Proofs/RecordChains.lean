/-
The chains of a drawn record as chains of labelled states.
-/
import Canon.Bridge.Proofs.BarNatan.FrameColour
import Canon.Knot.BallSurface.Proofs.Khovanov.ChainTransfer
import Canon.Lasagna.KhovanovTheory.Proofs.DrawnRecord
import Canon.Lemmas.BarNatan.StateBasis

/-!
# The chains of a drawn record as labelled states

The integral chains of a drawn record, on the basis of its enhanced states, are the chains of
labelled states of the code that the record reads.  The maps of movies become formal values of the
cobordisms that the movies present, up to one sign and boundaries.

## Main definitions and results

* `FurtherProofs.ExoticSurfaces.recordChains`: the labelled states of a chain.
* `FurtherProofs.ExoticSurfaces.exists_sign_recordChains_map`: the values of movies.
* `FurtherProofs.ExoticSurfaces.recordChains_apply`: the labelled states are the coefficients on
  the enhanced states, up to signs.
-/

noncomputable section

open CategoryTheory BarNatan Lasagna TensorProduct
open BarNatan.OrientedTangleDiagram (layerStateEquiv stateBasis)
open Canon.BarNatan (dottedHomMap localToDotted toKobUpToSign)
open Canon.LinkCobordism (drawnBracket)
open Canon.LinkHomology (KhovanovLabel formalChains khovanovDifferential heightChains)
open Canon.UnorientedVirtualTangleDiagram (closedCircleEquiv)
open TopologicalFour.BallSurfaces

attribute [local instance] Mat_.linear

namespace FurtherProofs.ExoticSurfaces

/-- Without crossings the differential is zero. -/
theorem khovanovDifferential_eq_zero (D : Canon.LinkDiagram) [hD : IsEmpty (Fin D.numCrossings)] :
    khovanovDifferential ℤ D = 0 := by
  refine LinearMap.ext fun v => funext fun g' => ?_
  show ∑ g, Canon.LinkHomology.KhovanovGenerator.differentialCoeff (0 : ℤ) 0 g g' * v g = 0
  exact Finset.sum_eq_zero fun g _ =>
    mul_eq_zero_of_left (Finset.sum_eq_zero fun a _ => hD.elim a) _

section coefficients

variable {Ω Ω' : Kom (Mat_ (Cob3l 0))}

variable (Ω) in
/-- The integral chains of a formal complex are those over the ring of integers. -/
def integralEquiv (r : ℤ) : (tqftComplex Ω).X r ≃ₗ[ℤ] (tqftComplexOver ℤ Ω).X r :=
  (TensorProduct.lid ℤ _).symm ≪≫ₗ tqftChainsBaseChange ℤ Ω r

/-- The two readings of the chains have the same maps. -/
theorem integralEquiv_map (φ : Ω ⟶ Ω') (r : ℤ) (x : (tqftComplex Ω).X r) :
    integralEquiv Ω' r (((chainSum.mapHomologicalComplex (ComplexShape.up ℤ)).map φ.hom).f r x) =
      (((Mat_.lift (khovanovTQFTOver ℤ ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map φ.hom).f r (integralEquiv Ω r x) :=
  formalSumBaseChange_map ℤ (φ.hom.f r) (1 ⊗ₜ x)

/-- The two readings of the chains have the same differential. -/
theorem integralEquiv_d (r r' : ℤ) (x : (tqftComplex Ω).X r) :
    integralEquiv Ω r' ((tqftComplex Ω).d r r' x) =
      (tqftComplexOver ℤ Ω).d r r' (integralEquiv Ω r x) :=
  tqftChainsBaseChange_d ℤ Ω r r' (1 ⊗ₜ x)

end coefficients

variable (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
  (X : DrawnRecord)

/-- The bracket of a drawn record is that of its code. -/
def recordIso : komToUndotted.obj ((toKob 0).obj (khovanovBracket X.diagram Fin.instLinearOrder
      (so X.diagram))) ≅ drawnBracket X.frame.drawnDiagram :=
  X.diagram.bracketIso X.frame.toDrawing.isPlanar_ofLinkDiagram (so X.diagram)

/-- It needs no twist. -/
theorem twistedIso_eq : BarNatan.twistedIso so X.diagram X.frame =
    (toKobUpToSign ℤ).mapIso (recordIso so X) := by
  refine Iso.ext ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))
  have h : ∀ {e} (he : Canon.LinkDiagram.IsLeftColouring _ e), X.diagram.leftColour = e →
      Canon.LinkHomology.colourTwist X.frame.toDrawing.isPlanar_ofLinkDiagram
        X.diagram.isLeftColouring_leftColour he = 𝟙 _ := by
    rintro _ he rfl
    simp only [Canon.LinkHomology.colourTwist, Bool.xor_self, Canon.LinkHomology.twistHom_false,
      CategoryTheory.Functor.map_id]
  exact h X.frame.isLeftColouring_leftColour X.shows'.leftColour_eq

/-- The labelled states of an integral chain of a drawn record. -/
def recordChains (r : ℤ) : (X.diagram.chainsOver ℤ (so X.diagram)).X r →+
    (Canon.LinkHomology.KhovanovGenerator
      (X.diagram.toCode.1.toLinkDiagram X.diagram.toCode.2).toUnorientedDiagram → ℤ) :=
  (codeChains (recordIso so X) r).comp
    (integralEquiv _ r).symm.toLinearMap.toAddMonoidHom

variable {so X}

theorem recordChains_integralEquiv (r : ℤ) (a) : recordChains so X r (integralEquiv _ r a) =
    codeChains (recordIso so X) r a := by
  show codeChains _ r ((integralEquiv _ r).symm (integralEquiv _ r a)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem recordChains_injective (r : ℤ) : Function.Injective (recordChains so X r) := by
  intro a b h
  obtain ⟨a, rfl⟩ := (integralEquiv _ r).surjective a
  obtain ⟨b, rfl⟩ := (integralEquiv _ r).surjective b
  rw [recordChains_integralEquiv, recordChains_integralEquiv] at h
  rw [codeChains_injective r h]

/-- Every integral chain of labelled states in one degree comes from the record. -/
theorem exists_recordChains_eq {r : ℤ} {z : Canon.LinkHomology.KhovanovGenerator
      (X.diagram.toCode.1.toLinkDiagram X.diagram.toCode.2).toUnorientedDiagram → ℤ}
    (hz : z ∈ heightChains ℤ (X.diagram.toCode.1.toLinkDiagram X.diagram.toCode.2) r) :
    ∃ a, recordChains so X r a = z := by
  obtain ⟨a, rfl⟩ := exists_codeChains_eq (e := recordIso so X) hz
  exact ⟨integralEquiv _ r a, recordChains_integralEquiv r a⟩

theorem recordChains_mem (r : ℤ) (a : (X.diagram.chainsOver ℤ (so X.diagram)).X r) :
    recordChains so X r a ∈
      heightChains ℤ (X.diagram.toCode.1.toLinkDiagram X.diagram.toCode.2) r :=
  fun _ hg => layerChains_eq_zero _ hg

theorem khovanovDifferential_recordChains (r : ℤ)
    (a : (X.diagram.chainsOver ℤ (so X.diagram)).X r) :
    khovanovDifferential ℤ _ (recordChains so X r a) =
      recordChains so X (r + 1) ((X.diagram.chainsOver ℤ (so X.diagram)).d r (r + 1) a) := by
  obtain ⟨b, rfl⟩ := (integralEquiv _ r).surjective a
  rw [recordChains_integralEquiv, khovanovDifferential_codeChains, ← recordChains_integralEquiv,
    integralEquiv_d]

/-- **The map of a movie on labelled states is a formal value**, up to one sign and boundaries. -/
theorem exists_sign_recordChains_map {Y : DrawnRecord} {m : Movie X.diagram Y.diagram}
    {J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)}
    {E : Knot.LinkCobordism X.link Y.link} (hm : m.toKnot.Represents X.frame J Y.frame E)
    {ψ : drawnBracket X.frame.drawnDiagram ⟶ drawnBracket Y.frame.drawnDiagram}
    (hψ : E.toSlab.IsFormalValue X.frame.toDrawing Y.frame.toDrawing ((toKobUpToSign ℤ).map ψ)) :
    ∃ ε : ℤˣ, ∀ (r : ℤ) (a : (X.diagram.chainsOver ℤ (so X.diagram)).X r),
      (X.diagram.chainsOver ℤ (so X.diagram)).d r (r + 1) a = 0 →
        recordChains so Y r ((OrientedTangleDiagram.mapOver ℤ (so X.diagram) (so Y.diagram)
            (m.map so)).f r a) - (ε : ℤ) • formalChains ℤ ψ (recordChains so X r a) ∈
          LinearMap.range (khovanovDifferential ℤ
            (Y.diagram.toCode.1.toLinkDiagram Y.diagram.toCode.2)) := by
  obtain ⟨ε, h⟩ := exists_sign_codeChains_map (so := so) hm hψ (e := recordIso so X)
    (e' := recordIso so Y) (by rw [twistedIso_eq]; rfl) (by rw [twistedIso_eq]; rfl)
  refine ⟨ε, fun r a ha => ?_⟩
  obtain ⟨b, rfl⟩ := (integralEquiv _ r).surjective a
  rw [← integralEquiv_d, LinearEquiv.map_eq_zero_iff] at ha
  rw [recordChains_integralEquiv]
  exact ((congrArg (recordChains so Y r) (integralEquiv_map (m.map so) r b).symm).trans
    (recordChains_integralEquiv r _)).symm ▸ h r b ha

/-! ### Labelled states and enhanced states -/

/-- The components of an integral chain are its coefficients on the enhanced states. -/
theorem labels_eq_repr (r : ℤ) (a : (tqftComplex ((toKob 0).obj
      (khovanovBracket X.diagram Fin.instLinearOrder (so X.diagram)))).X r)
    (i : Fin (cubeLayer X.diagram.Crossing X.diagram.numNegative r).card)
    (x : _ → KhovanovLabel) :
    labels _ a i x = (stateBasis ℤ (so X.diagram) r).repr (integralEquiv _ r a)
      ⟨layerStateEquiv (so X.diagram) r i, (stateLabelling _).symm x⟩ := by
  refine Eq.trans ?_ (OrientedTangleDiagram.stateBasis_repr_layerStateEquiv ℤ (so X.diagram) r _ i
    _).symm
  refine Eq.trans ?_ (formalSumBaseChange_tmul ℤ _ 1 a i _).symm
  rw [one_mul, Int.cast_id]
  exact (congrFun (formalSumCoords_apply _ a i) _).symm

/-- The isomorphism from the bracket of a record to that of its code renames the circles. -/
theorem labelMap_recordIso (r : ℤ) (w : LabelFamily _)
    (i : Fin (cubeLayer X.diagram.Crossing X.diagram.numNegative r).card)
    (y : _ → KhovanovLabel) :
    labelMap ((recordIso so X).hom.f r) w (X.diagram.columnEquiv (so X.diagram) r i) y =
      w i (y ∘ X.diagram.loopCircleEquiv X.frame.toDrawing.isPlanar_ofLinkDiagram
        (cubeVertex (so X.diagram) X.diagram.numNegative r i)) := by
  refine (congrFun (labelMap_apply _ w _) y).trans ((Finset.sum_apply y _ _).trans ?_)
  refine (Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ _) h).trans ?_
  · refine (congrArg (fun e => dottedHomMap ℤ _ _ (localToDotted _ _ (Subtype.val e)) (w j) y)
      (X.diagram.bracketIso_hom_f_ne _ _ r j _ fun h => hj
        ((X.diagram.columnEquiv _ r).injective h).symm)).trans ?_
    show dottedHomMap ℤ _ _ (localToDotted _ _ 0) _ _ = 0
    simp
  · refine (congrArg (fun e => dottedHomMap ℤ _ _ (localToDotted _ _ (Subtype.val e)) (w i) y)
      (X.diagram.bracketIso_hom_f _ _ r i)).trans ?_
    refine (congrFun (LinearMap.congr_fun ((congrArg (dottedHomMap ℤ _ _)
      (Canon.BarNatan.localToDotted_localClass _)).trans
        (Canon.BarNatan.dottedHomMap_localClass ℤ _)) (w i)) y).trans ?_
    exact Canon.LinkHomology.cobordismMap_relabel _ _ (w i) y

variable (X) in
/-- The loops of a smoothing of a record are the circles of that state of its code. -/
def codeCircle (s : X.diagram.State) : (X.diagram.smoothing s).Loop ≃
    X.frame.drawnDiagram.diagram.Circle (X.diagram.stateSet s) :=
  (X.diagram.loopCircleEquiv X.frame.toDrawing.isPlanar_ofLinkDiagram s).trans
    (closedCircleEquiv X.frame.toDrawing.isPlanar_ofLinkDiagram (X.diagram.stateSet s)).symm

/-- The labelled states of an integral chain are its coefficients on the enhanced states, up to
the sign of the state. -/
theorem recordChains_apply (r : ℤ) (a : (X.diagram.chainsOver ℤ (so X.diagram)).X r)
    (s : X.diagram.LayerState r)
    (x : X.frame.drawnDiagram.diagram.Circle (X.diagram.stateSet s.1) → KhovanovLabel) :
    recordChains so X r a ⟨X.diagram.stateSet s.1, x⟩ =
      (-1) ^ (X.diagram.stateSet s.1).card.choose 2 *
        (stateBasis ℤ (so X.diagram) r).repr a
          ⟨s, (stateLabelling _).symm (x ∘ codeCircle X s.1)⟩ := by
  obtain ⟨a, rfl⟩ := (integralEquiv _ r).surjective a
  obtain ⟨i, rfl⟩ := (layerStateEquiv (so X.diagram) r).surjective s
  rw [recordChains_integralEquiv]
  refine (layerChains_apply _ (X.diagram.columnEquiv (so X.diagram) r i) x).trans
    (congrArg (_ * ·) ?_)
  exact (labelMap_recordIso r _ i _).trans (labels_eq_repr r a i _)

end FurtherProofs.ExoticSurfaces

end
