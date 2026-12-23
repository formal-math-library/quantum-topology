import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteAlgebras
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.LeftSection
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.LanglandsTheory.RepresentationSheaf.GroundFrame

/-!
# Frames over every algebra

Every algebra is the algebra of a frame that identifies it with the components of the algebra of
the point: the frame at the resolution of the algebra.  So the map of a frame to the components
need not factor through a rational point.

## Main results

* `LanglandsTheory.Frames.exists_frame_isIso`: each algebra has such a frame.
* `LanglandsTheory.Frames.exists_frame_not_factors`: some frame factors through no rational point,
  for an algebra other than the ground field.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry LanglandsStatement

noncomputable section

namespace LanglandsTheory.Frames

variable {k : Type u} [Field k] [Algebra ℚ k] {H : Type u} [CommRing H] [HopfAlgebra k H] {n : ℕ}
  {Y : Prestack k} (η : powerClassifying k H n ⟶ Y.obj)

/-- **Each algebra is the algebra of a frame that identifies it with the components**: the frame
at the resolution of the algebra. -/
theorem exists_frame_isIso (R : CommAlgCat.{u} k) :
    ∃ (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) (e : TorsorFrame η y),
      e.torsor = ⟨R, PUnit.unit⟩ ∧ IsIso e.toComponents := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨j, hj⟩ := (areNaturallyEquivalent_resolvedPoints_toAnimated k).exists_edge
    (ComposableArrows.mk₀ R)
  obtain ⟨i, hi, -⟩ := exists_inverse_edge hj
  let o : PowerTorsor k H n := ⟨R, PUnit.unit⟩
  have hw : Y.proj.app (op ⦋0⦌) (η.left.app _ (ComposableArrows.mk₀ o)) =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans ?_
    exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  obtain ⟨d, hd₁, hd⟩ := InfinityCat.exists_edge_from Y.property _ i.edge (i.src_eq.trans hw.symm)
  let a : (DGAlgebra k) _⦋0⦌ := (resolvedPoints k).app (op ⦋0⦌) (ComposableArrows.mk₀ R)
  have hp : Y.proj.app (op ⦋0⦌) (Y.points.δ 0 d) = (toAnimated k).app _ a :=
    (SSet.δ_naturality_apply Y.proj 0 d).trans ((congrArg _ hd).trans i.tgt_eq)
  let y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌ := ⟨(Y.points.δ 0 d, a), hp⟩
  let e : TorsorFrame η y := ⟨o, SSet.Edge.mk d hd₁ rfl⟩
  exact ⟨y, e, rfl, isIso_toComponents e (isInvertibleEdge_of_edge_eq hd.symm hi)⟩

omit [Algebra ℚ k] in
/-- An isomorphism of algebras sends no element that is no scalar to a scalar. -/
theorem ne_ofId_comp_of_isIso {A B : CommAlgCat.{u} k} (c : A ⟶ B) [IsIso c] {r : A}
    (hr : r ∉ Set.range (algebraMap k A)) (χ : A →ₐ[k] k) :
    c.hom ≠ (Algebra.ofId k _).comp χ := fun hχ => hr ⟨χ r, by
  refine ((inv c).hom.commutes (χ r)).symm.trans (Eq.trans ?_
    (congrArg (fun f => f.hom r) (IsIso.hom_inv_id c)))
  exact congrArg (inv c).hom (AlgHom.congr_fun hχ r).symm⟩

/-- **The map of a frame is no value at a rational point**: an algebra with an element that is no
scalar has a frame whose map to the components factors through no map to the ground field. -/
theorem exists_frame_not_factors (R : CommAlgCat.{u} k) (r : R)
    (hr : r ∉ Set.range (algebraMap k R)) :
    ∃ (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) (e : TorsorFrame η y),
      e.torsor = ⟨R, PUnit.unit⟩ ∧
        ∀ χ : e.torsor.base →ₐ[k] k, e.toComponents.hom ≠ (Algebra.ofId k _).comp χ := by
  obtain ⟨y, ⟨o, d⟩, rfl, hiso⟩ := exists_frame_isIso η R
  exact ⟨y, ⟨_, d⟩, rfl, fun χ => ne_ofId_comp_of_isIso _ hr χ⟩

end LanglandsTheory.Frames

end
