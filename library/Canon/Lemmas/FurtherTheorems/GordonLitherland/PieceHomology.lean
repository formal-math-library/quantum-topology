/-
The first homology of a space in two pieces, and winding numbers on it.
-/
import Canon.Lemmas.GordonLitherland.BasedForm
import Canon.Lemmas.GordonLitherland.HomologyWinding
import Canon.Lemmas.SingularHomology.DoubleMayerVietoris
import Canon.Lemmas.SingularHomology.FirstHomologyUnion

/-!
# The first homology of a space in two pieces

If a space is the disjoint union of two open pieces, its first homology is the direct sum of
those of the pieces.  A map of a subset of `ℝ³` to the circle has a winding number on every class
of the first homology, which for the class of a closed curve is the increase of a lift.

## Main results

* `FurtherTheorems.GordonLitherland.bijective_coprod_map`: the direct sum.
* `FurtherTheorems.GordonLitherland.map_curveClass`: classes of closed curves are natural.
* `FurtherTheorems.GordonLitherland.exists_windingHom`: the winding numbers.
-/

open CategoryTheory AlgebraicTopology Set Topology SingularHomology
open Knot.IsGordonLitherlandForm (curveClass)

noncomputable section

namespace FurtherTheorems.GordonLitherland

/-- **The first homology of two pieces.**  The first homology of a space covered by two open
pieces without common points is the direct sum of those of the pieces. -/
theorem bijective_coprod_map {A B X : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] {f : C(A, X)} {g : C(B, X)} (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) (hfg : ∀ a b, f a ≠ g b) (hcov : range f ∪ range g = univ) :
    Function.Bijective ((integralH1.map f).coprod (integralH1.map g)) := by
  let a : C(PEmpty.{1}, A) := ⟨PEmpty.elim, continuous_of_discreteTopology⟩
  let b : C(PEmpty.{1}, B) := ⟨PEmpty.elim, continuous_of_discreteTopology⟩
  have h : IsMayerVietorisSquare (TopCat.ofHom a) (TopCat.ofHom b) (TopCat.ofHom f)
      (TopCat.ofHom g) :=
    { w := by ext x; exact x.elim
      isEmbedding_fst := ⟨⟨Subsingleton.elim _ _⟩, fun x => x.elim⟩
      isEmbedding_left := hf.isEmbedding
      isEmbedding_right := hg.isEmbedding
      exists_of_eq := fun x y e => absurd e (hfg x y)
      cover := by
        rw [TopCat.hom_ofHom, TopCat.hom_ofHom, hf.isOpen_range.interior_eq,
          hg.isOpen_range.interior_eq, hcov] }
  have h0 : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of PEmpty.{1})) :=
    (singularHomologyZeroLinearEquivOfTotallyDisconnected _ PEmpty).toEquiv.subsingleton
  have h1 : Subsingleton (integralH1 PEmpty.{1}) :=
    subsingleton_singularHomology_of_totallyDisconnectedSpace _ one_ne_zero _
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨u, v⟩ huv
    rw [LinearMap.coprod_apply] at huv
    obtain ⟨z, hz, hz'⟩ := (h.map_eq_map_iff (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 u (-v)).1
      ((eq_neg_of_add_eq_zero_left huv).trans (map_neg _ _).symm)
    rw [Subsingleton.elim z 0, map_zero] at hz hz'
    exact Prod.ext hz.symm (neg_eq_zero.1 hz'.symm)
  · intro x
    obtain ⟨u, v, huv⟩ := (h.δ_apply_eq_zero_iff (ModuleCat.of ℤ (ULift.{0} ℤ)) 0 x).1
      (Subsingleton.elim _ _)
    refine ⟨(u, -v), ?_⟩
    rw [LinearMap.coprod_apply, map_neg, ← sub_eq_add_neg]
    exact huv

/-- The elements of the fundamental group that represent a closed curve have one homology class. -/
theorem loopClass_eq_of_representsLoop {X : Type} [TopologicalSpace X] {x : X}
    {g : FundamentalGroup X x} {a : C(Circle, X)} (h : FundamentalGroup.RepresentsLoop g a) :
    Hurewicz.loopClass (coeffEquiv.{0} ℤ) x (Additive.ofMul g) =
      Hurewicz.loopClass (coeffEquiv.{0} ℤ) (a 1)
        (Additive.ofMul (FundamentalGroup.circleClass a)) := by
  obtain ⟨q, hq⟩ := h
  rw [← Hurewicz.loopClass_fundamentalGroupMulEquivOfPath (coeffEquiv.{0} ℤ) q (Additive.ofMul g)]
  exact congrArg (fun k => Hurewicz.loopClass (coeffEquiv.{0} ℤ) (a 1) (Additive.ofMul k)) hq

variable {E F : Set (EuclideanSpace ℝ (Fin 3))}

/-- The class of a closed curve is that of its loop at the start. -/
theorem curveClass_eq_loopClass (a : C(Circle, F)) :
    curveClass a = Hurewicz.loopClass (coeffEquiv.{0} ℤ) (a 1)
      (Additive.ofMul (FundamentalGroup.circleClass a)) :=
  Knot.GordonLitherland.curveClass_eq_of_representsLoop
    (FundamentalGroup.representsLoop_circleClass a)

/-- A continuous map carries the class of a closed curve to that of its image. -/
theorem map_curveClass (f : C(E, F)) (a : C(Circle, E)) :
    integralH1.map f (curveClass a) = curveClass (f.comp a) := by
  rw [curveClass_eq_loopClass, Knot.GordonLitherland.curveClass_eq_of_representsLoop
    ((FundamentalGroup.representsLoop_circleClass a).map f)]
  exact Hurewicz.loopClass_map (coeffEquiv.{0} ℤ) f (a 1) _

/-- **Winding numbers on the first homology.**  For a map to the circle `ℝ / p` there is a
homomorphism of the first homology to `ℤ` whose value on the class of a closed curve is the
increase of a lift round the curve, in multiples of `p`. -/
theorem exists_windingHom {p : ℝ} [Fact (0 < p)] (u : C(F, AddCircle p)) :
    ∃ W : integralH1 F →ₗ[ℤ] ℤ, ∀ a : C(Circle, F),
      AddCircle.liftIncrease (fun t => u (a (Circle.exp t))) 0 (2 * Real.pi) =
        W (curveClass a) * p := by
  let e := Hurewicz.hurewiczAddEquiv (coeffEquiv.{0} ℤ) (0 : AddCircle p)
  let w : integralH1 F →+ ℤ := (FundamentalGroup.addCircleWindingHom 0 (ContinuousMap.id _)).comp
    (e.symm.toAddMonoidHom.comp (integralH1.map u).toAddMonoidHom)
  refine ⟨⟨⟨w, w.map_add⟩, fun m x => by simpa using map_intCast_smul w ℤ ℤ m x⟩, fun a => ?_⟩
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop (0 : AddCircle p) (u.comp a)
  have h := FundamentalGroup.liftIncrease_eq_mul_addCircleWindingHom (ContinuousMap.id _) hg
  have key : e.symm (integralH1.map u (curveClass a)) =
      Additive.ofMul (Abelianization.of g) := by
    rw [AddEquiv.symm_apply_eq, Hurewicz.hurewiczAddEquiv_apply, loopClass_eq_of_representsLoop hg,
      ← loopClass_eq_of_representsLoop ((FundamentalGroup.representsLoop_circleClass a).map u),
      curveClass_eq_loopClass]
    exact Hurewicz.loopClass_map (coeffEquiv.{0} ℤ) u (a 1) _
  refine h.trans (congrArg (fun y => (FundamentalGroup.addCircleWindingHom 0
    (ContinuousMap.id (AddCircle p)) y : ℝ) * p) key.symm)

end FurtherTheorems.GordonLitherland
