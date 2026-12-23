import Canon.Lemmas.LanglandsStatement.MobiusLine
import Canon.Lemmas.LanglandsStatement.StepRoots

/-!
# The Möbius line as root of a step

Over the functions on a circle the relative determinant of a step of a group with no Lie algebra
has two roots, the functions and the Möbius line.  The second maps to the first along the double
cover of the circle, but not back, and half a turn of the cover changes this map by a sign.
-/

noncomputable section

universe w

open CategoryTheory AlgebraicGeometry ClassicalLanglands
open scoped TensorProduct

namespace LanglandsStatement.MobiusRoots

open StepRoots MobiusLine

variable {H : Type} [CommRing H] [HopfAlgebra ℝ H] [Algebra.FiniteType ℝ H]
  [Subsingleton (HopfAlgebra.PointDerivation ℝ H)] [Flat (hopfGroup ℝ H).hom]
  [LocallyOfFinitePresentation (hopfGroup ℝ H).hom] {X : Over (Spec (CommRingCat.of ℝ))}
  [IsProper X.hom] (x : testScheme (CommAlgCat.of ℝ ℝ) ⟶ X)

variable (H) in
/-- A step at a rational point, over the functions on a circle. -/
abbrev circleDiscs : ColourChain.{0, w} X (hopfGroup ℝ H) :=
  discs H x (CommAlgCat.of ℝ periodic)

variable (H) in
/-- The functions as root of the step. -/
def unitRoots : RootedColourChain.{0, w} ℝ H X :=
  roots (isStep_discs.{0, w} (H := H) x (CommAlgCat.of ℝ periodic)) (ModuleCat.of periodic periodic)
    (inferInstanceAs (Module.Invertible periodic periodic)) (TensorProduct.lid periodic periodic)

variable (H) in
/-- The Möbius line as root of the step. -/
def mobiusRoots : RootedColourChain.{0, w} ℝ H X :=
  roots (isStep_discs.{0, w} (H := H) x (CommAlgCat.of ℝ periodic)) (ModuleCat.of periodic mobius)
    (inferInstanceAs (Module.Invertible periodic mobius)) square

variable (H) in
/-- Along the double cover of the circle the Möbius line goes to the functions. -/
def doubleCover : mobiusRoots.{w} H x ⟶ unitRoots H x :=
  rootsMap (discsMap H x (CommAlgCat.ofHom doubling)) unwind span_range_unwind unwind_mul

variable (H) in
/-- Half a turn of the circle. -/
def turn : unitRoots.{w} H x ⟶ unitRoots H x :=
  rootsMap (discsMap H x (CommAlgCat.ofHom halfTurn))
    (show periodic →ₛₗ[halfTurn.toRingHom] periodic from
      { toFun := halfTurn, map_add' := map_add _, map_smul' := map_mul _ })
    (show Submodule.span periodic (Set.range halfTurn) = ⊤ from
      top_unique fun f _ => Submodule.subset_span ⟨halfTurn f, halfTurn_halfTurn f⟩)
    fun a b => (map_mul halfTurn a b).symm

variable (H) in
/-- The sign, over the identity of the discs. -/
def sign : unitRoots.{w} H x ⟶ unitRoots H x :=
  rootsMap (𝟙 (circleDiscs H x))
    (show periodic →ₛₗ[RingHom.id periodic] periodic from
      { toFun := Neg.neg, map_add' := neg_add, map_smul' := fun a b => (mul_neg a b).symm })
    (show Submodule.span periodic (Set.range (Neg.neg : periodic → periodic)) = ⊤ from
      top_unique fun f _ => Submodule.subset_span ⟨-f, neg_neg f⟩)
    fun a b => neg_mul_neg (show periodic from a) b

/-- Half a turn of the double cover changes the map by the sign. -/
theorem doubleCover_turn :
    doubleCover.{w} H x ≫ turn H x = doubleCover H x ≫ sign H x := by
  have hφ : CommAlgCat.ofHom doubling ≫ CommAlgCat.ofHom halfTurn = CommAlgCat.ofHom doubling :=
    CommAlgCat.hom_ext (AlgHom.ext halfTurn_doubling)
  have hc : discsMap.{0, w} H x (CommAlgCat.ofHom doubling) ≫
      discsMap H x (CommAlgCat.ofHom halfTurn) =
        discsMap H x (CommAlgCat.ofHom doubling) ≫ 𝟙 _ := by
    rw [discsMap_comp, hφ, Category.comp_id]
  refine RootedColourChain.Hom.ext' (congrArg ColourChain.Hom.operation hc)
    (RootedChainPoint.Hom.ext' (congrArg ColourChain.Hom.chain hc) fun {_ _} _ _ m => ?_)
  exact halfTurn_unwind m

/-- The map of the double cover followed by the sign is another one. -/
theorem doubleCover_sign_ne : doubleCover.{w} H x ≫ sign H x ≠ doubleCover H x := fun e => by
  have key : ∀ {f g : mobiusRoots.{w} H x ⟶ unitRoots H x}, f = g →
      ∀ h' : RootSet.IsComap (RootedColourChain.Hom.point g).chain.operation
        HeckePointCrossing.run HeckePointCrossing.run,
      ∃ h : RootSet.IsComap (RootedColourChain.Hom.point f).chain.operation
        HeckePointCrossing.run HeckePointCrossing.run,
      RootedChainPoint.Hom.root (RootedColourChain.Hom.point f) h cosine =
        RootedChainPoint.Hom.root (RootedColourChain.Hom.point g) h' cosine := by
    rintro f _ rfl h
    exact ⟨h, rfl⟩
  obtain ⟨_, h⟩ := key e (RootSet.isComap_id_iff.2 rfl)
  exact neg_unwind_cosine_ne h

/-- The functions do not go to the Möbius line: it has no generator. -/
theorem isEmpty_hom : IsEmpty (unitRoots.{w} H x ⟶ mobiusRoots H x) := by
  refine ⟨fun g => ?_⟩
  have h := RootSet.isComap_comap (RootedColourChain.Hom.point g).chain.operation
    HeckePointCrossing.run
  let r : periodic → mobius := RootedChainPoint.Hom.root (RootedColourChain.Hom.point g) h
  have hr : ∀ f, ∃ c : periodic, c • r 1 = r f := fun f =>
    ⟨_, ((congrArg r (mul_one f).symm).trans
      ((RootedChainPoint.Hom.root (RootedColourChain.Hom.point g) h).map_smulₛₗ f
        (1 : periodic))).symm⟩
  refine span_singleton_ne_top (r 1) (top_unique
    ((RootedChainPoint.Hom.span_root (RootedColourChain.Hom.point g) h).ge.trans
      (Submodule.span_le.2 ?_)))
  rintro _ ⟨f, rfl⟩
  exact show r f ∈ Submodule.span periodic {r 1} from Submodule.mem_span_singleton.2 (hr f)

end LanglandsStatement.MobiusRoots

end
