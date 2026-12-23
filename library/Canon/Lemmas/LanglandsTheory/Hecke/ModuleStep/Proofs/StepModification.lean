import Canon.Lemmas.LanglandsTheory.Hecke.CurveRootTarget
import Canon.Lemmas.LanglandsTheory.Hecke.NodeExtension
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.BottomModification
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.FiniteSlice

/-!
# The modification of a chain over a part

Let a map to a part have a node of the part without modification over the start of the whole, and
let a chain over the part be given. A chain over the whole with a morphism from that chain to its
transport gives the modification of the bundle at the start of the part by its own bundle at the
start, off the graphs of the punctured points of the node, naturally in the chain.

## Main definitions

* `LanglandsTheory.Hecke.stepPoints`, `LanglandsTheory.Hecke.stepBundle`: the points and the bundle.
* `LanglandsTheory.Hecke.stepModification`, `LanglandsTheory.Hecke.stepClass`: the modification and
  its class.

## Main results

* `LanglandsTheory.Hecke.map_stepClass`: classes are natural.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

variable {ρ ρ' : ModuleOperation.{u + 1}}

/-- The start of an operation is the cut without modification. -/
theorem start_le_lift_node (o : ρ ⟶ ρ') {N : GlobalNode ρ'} (hN : N.inputs = ∅) :
    ((GlobalCut.start ρ').lift o).1 ≤ N.lift o :=
  GlobalNode.lift_monotone o (start_le_of_inputs_eq_empty hN)

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- A node in a chain over an operation. -/
def nodeAt (a : (curveFibre X G ρ).obj) (N : GlobalNode ρ) : GlobalNode a.1.operation :=
  N.lift (eqToHom (operation_eq a))

/-- Morphisms over an operation keep nodes. -/
theorem nodeAt_lift {a b : (curveFibre X G ρ).obj} (φ : a ⟶ b) (N : GlobalNode ρ) :
    nodeAt a N = (nodeAt b N).lift (GlobalChain.Hom.operation φ.1) := by
  rw [nodeAt, nodeAt, ← GlobalNode.lift_comp, hom_operation φ, eqToHom_trans]

variable (o : ρ ⟶ ρ')

/-- The transport of a chain keeps nodes of the part at their lifts. -/
theorem nodeAt_transportHom (a : (curveFibre X G ρ).obj) (N : GlobalNode ρ') :
    nodeAt a (N.lift o) = (nodeAt ((curveTransport X G o).obj a) N).lift
      (GlobalChain.Hom.operation
        (transportHom (curveBase X G) curveBase_exists_lift o a)) := by
  have h : GlobalChain.Hom.operation (transportHom (curveBase X G) curveBase_exists_lift o a) =
      eqToHom (operation_eq a) ≫ o ≫
        eqToHom (operation_eq ((curveTransport X G o).obj a)).symm :=
    congrArg Prod.fst (map_transportHom (curveBase X G) curveBase_exists_lift o a)
  refine ((GlobalNode.lift_comp _ o N).symm.trans (Eq.trans ?_ (GlobalNode.lift_comp _ _ N)))
  refine congrArg (fun g => GlobalNode.lift g N) (Eq.trans ?_ (congrArg (· ≫ eqToHom _) h).symm)
  exact (eqToHom_conj_comp_eqToHom o _ _ _ _).symm

variable (N : GlobalNode ρ') (v : (curveFibre X G ρ').obj)

/-- The labels of the punctured points of the node in the chain over the part. -/
abbrev StepLabel : Type u := ULift.{u} {i // i ∈ (nodeAt v N).punctured}

instance : Fintype (StepLabel N v) := Fintype.ofFinite _

/-- The punctured points of the node in the chain over the part. -/
abbrev stepPoints : StepLabel N v → (testScheme v.1.algebra ⟶ X) := fun i => v.1.points i.down.1

/-- The bundle of the chain over the part at its start. -/
abbrev stepBundle : BunPoint X G :=
  v.1.cutBundle (cutAt v (GlobalCut.start ρ')).1 (cutAt v (GlobalCut.start ρ')).2

variable {o N v}

/-- The chain over the whole of a point. -/
abbrev stepChain (y : (sliceTotal (curveTransport X G o) v).obj) : (curveFibre X G ρ).obj :=
  y.1

/-- The map to its transport. -/
abbrev stepSource (y : (sliceTotal (curveTransport X G o) v).obj) :
    GlobalChain.Hom (stepChain y).1 ((curveTransport X G o).obj (stepChain y)).1 :=
  transportHom (curveBase X G) curveBase_exists_lift o (stepChain y)

/-- The map from the chain over the part. -/
abbrev stepTarget (y : (sliceTotal (curveTransport X G o) v).obj) :
    v ⟶ (curveTransport X G o).obj (stepChain y) :=
  y.2

/-- The map to the transport is over an isomorphism of algebras. -/
theorem map_stepSource (y : (sliceTotal (curveTransport X G o) v).obj) :
    (stepSource y).map =
      eqToHom (transportObj_snd (curveBase X G) curveBase_exists_lift o (stepChain y)) :=
  congrArg Prod.snd (map_transportHom (curveBase X G) curveBase_exists_lift o (stepChain y))

instance isIso_stepSource_map (y : (sliceTotal (curveTransport X G o) v).obj) :
    IsIso (stepSource y).map :=
  isIso_of_eqToHom_map (map_stepSource y)

/-- The map of algebras of a point. -/
abbrev stepParam (y : (sliceTotal (curveTransport X G o) v).obj) :
    v.1.algebra ⟶ (stepChain y).1.algebra :=
  GlobalChain.Hom.map (stepTarget y).1 ≫ inv (stepSource y).map

/-- It is over the map from the chain over the part. -/
theorem stepParam_comp (y : (sliceTotal (curveTransport X G o) v).obj) :
    stepParam y ≫ (stepSource y).map = GlobalChain.Hom.map (stepTarget y).1 := by
  simp

/-- The start of the part lies under the node in the transport. -/
theorem stepStart_le (hN : N.inputs = ∅) (y : (sliceTotal (curveTransport X G o) v).obj) :
    (cutAt v (GlobalCut.start ρ')).1 ≤
      (nodeAt ((curveTransport X G o).obj (stepChain y)) N).lift
        (GlobalChain.Hom.operation (stepTarget y).1) := by
  exact le_of_le_of_eq (start_le_lift_node _ hN) (nodeAt_lift (stepTarget y) N)

/-- The start of the whole lies under the node in the transport. -/
theorem wholeStart_le (hN : (GlobalCut.start ρ).1 ≤ N.lift o)
    (y : (sliceTotal (curveTransport X G o) v).obj) :
    (cutAt (stepChain y) (GlobalCut.start ρ)).1 ≤
      (nodeAt ((curveTransport X G o).obj (stepChain y)) N).lift (stepSource y).operation := by
  exact le_of_le_of_eq (GlobalNode.lift_monotone _ hN) (nodeAt_transportHom o (stepChain y) N)

/-- The punctured points of the node are among the given ones. -/
theorem stepPoints_mem (y : (sliceTotal (curveTransport X G o) v).obj)
    (i : Fin ((curveTransport X G o).obj (stepChain y)).1.operation.tgt.size)
    (hi : i ∈ (nodeAt ((curveTransport X G o).obj (stepChain y)) N).punctured) :
    ∃ j : StepLabel N v, testHom (inv (stepSource y).map) ≫
      ((curveTransport X G o).obj (stepChain y)).1.points i =
        paramTuple (stepPoints N v) (stepParam y).hom j := by
  refine ⟨⟨⟨ModuleOperation.labelMap (GlobalChain.Hom.operation (stepTarget y).1) i, ?_⟩⟩, ?_⟩
  · rw [nodeAt_lift (stepTarget y) N]
    exact ⟨i, hi, rfl⟩
  · rw [(stepTarget y).1.points_eq i, ← Category.assoc, ← PuncturedDiscData.testHom_comp,
      paramTuple, algHomEquivSpec_eq_testHom]

variable (hN : N.inputs = ∅) (hN' : (GlobalCut.start ρ).1 ≤ N.lift o)

/-- **The modification of a point**: the bundle of the whole at its start, as a modification of
that of the part. -/
def stepModification (y : (sliceTotal (curveTransport X G o) v).obj) :
    Modification (stepChain y).1.algebra (stepPoints N v) (stepBundle v).torsor :=
  bottomModification (stepSource y) (stepTarget y).1 (cutAt (stepChain y) (GlobalCut.start ρ))
    (cutAt v (GlobalCut.start ρ')) (nodeAt ((curveTransport X G o).obj (stepChain y)) N)
    (stepStart_le hN y) (wholeStart_le hN' y) (stepParam y) (stepParam_comp y) (stepPoints N v)
    (stepPoints_mem y)

/-- The class of the modification of a point. -/
def stepClass (y : (sliceTotal (curveTransport X G o) v).obj) :
    (modificationClasses (stepPoints N v) (stepBundle v).torsor).obj (stepChain y).1.algebra :=
  Quotient.mk _ (stepModification hN hN' y)

/-- The class lies over the map of algebras of the point. -/
theorem proj_stepClass (y : (sliceTotal (curveTransport X G o) v).obj) :
    ((modificationClassesProj (stepPoints N v) (stepBundle v).torsor).app _
      (stepClass hN hN' y)).down = algHomEquivSpec (stepParam y).hom :=
  rfl

/-- The square of the maps to the transports of a morphism of points. -/
theorem stepSource_naturality {y y' : (sliceTotal (curveTransport X G o) v).obj} (φ : y ⟶ y') :
    GlobalChain.Hom.comp φ.1.1 (stepSource y') =
      GlobalChain.Hom.comp (stepSource y) ((curveTransport X G o).map φ.1).1 :=
  (existsUnique_transportMap (curveBase X G) curveBase_exists_lift curveBase_existsUnique_factor
    o φ.1).choose_spec.1.2.symm

/-- Morphisms of points respect the maps from the chain over the part. -/
theorem stepTarget_naturality {y y' : (sliceTotal (curveTransport X G o) v).obj} (φ : y ⟶ y') :
    GlobalChain.Hom.comp (stepTarget y).1 ((curveTransport X G o).map φ.1).1 =
      (stepTarget y').1 :=
  congrArg Subtype.val φ.2

/-- Morphisms of points respect the maps of algebras. -/
theorem stepParam_naturality {y y' : (sliceTotal (curveTransport X G o) v).obj} (φ : y ⟶ y') :
    stepParam y ≫ GlobalChain.Hom.map φ.1.1 = stepParam y' := by
  have h₁ : GlobalChain.Hom.map φ.1.1 ≫ (stepSource y').map =
      (stepSource y).map ≫ GlobalChain.Hom.map ((curveTransport X G o).map φ.1).1 :=
    congrArg GlobalChain.Hom.map (stepSource_naturality φ)
  have h₂ : GlobalChain.Hom.map (stepTarget y).1 ≫
      GlobalChain.Hom.map ((curveTransport X G o).map φ.1).1 =
        GlobalChain.Hom.map (stepTarget y').1 :=
    congrArg GlobalChain.Hom.map (stepTarget_naturality φ)
  rw [stepParam, stepParam, IsIso.eq_comp_inv, Category.assoc, Category.assoc, h₁,
    IsIso.inv_hom_id_assoc, h₂]

/-- **A morphism of points gives an inverse image of their modifications.** -/
theorem isPush_stepModification {y y' : (sliceTotal (curveTransport X G o) v).obj} (φ : y ⟶ y') :
    Modification.IsPush (GlobalChain.Hom.map φ.1.1).hom (stepModification hN hN' y)
      (stepModification hN hN' y') :=
  isPush_bottomModification φ.1.1 ((curveTransport X G o).map φ.1).1 (stepSource y')
    (congrArg Subtype.val (cutAt_lift φ.1 (GlobalCut.start ρ))).le
    (nodeAt_lift ((curveTransport X G o).map φ.1) N).le (stepSource_naturality φ)
    (stepTarget_naturality φ) (congrArg CommAlgCat.Hom.hom (stepParam_naturality φ))

/-- **Classes are natural.** -/
theorem map_stepClass {y y' : (sliceTotal (curveTransport X G o) v).obj} (φ : y ⟶ y') :
    (modificationClasses (stepPoints N v) (stepBundle v).torsor).map
        (GlobalChain.Hom.map φ.1.1) (stepClass hN hN' y) = stepClass hN hN' y' :=
  modificationClasses_map_mk_eq_iff.2 (isPush_stepModification hN hN' φ)

end LanglandsTheory.Hecke

end
