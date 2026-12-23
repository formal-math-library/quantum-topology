import Canon.Lemmas.LanglandsSpectral.LS.EvaluationChange
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.AnnihilatedImages

/-!
# Points over one field under one point with one value

The constant simplicial algebra of `K` is discrete, so two points over it that receive a dg point
with one evaluation differ by a map over the identity of `K`, and such a map keeps evaluations.

## Main results

* `LanglandsSpectral.exists_comp_eq_over_identity`: the map between the two points.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.Prestack
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {K : CommAlgCat.{u} k}
  {x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1 →ₐ[k] K}

omit [CharZero k] in
/-- The degenerate edge of a constant algebra is that of the identity of the algebra. -/
theorem constantEdge_id (K : CommAlgCat.{u} k) :
    (animatedAlgebras k).σ 0 (constantVertex K) =
      (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((Functor.const SimplexCategoryᵒᵖ).map (𝟙 K))) := by
  refine (σ_naturality_apply (animatedAlgebras.ofSimplicialAlgebraFunctor k) 0 _).symm.trans
    (congrArg ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋1⦌)) ?_)
  exact (nerve.σ₀_mk₀_eq _).trans
    (congrArg ComposableArrows.mk₁ ((Functor.const SimplexCategoryᵒᵖ).map_id K).symm)

/-- The values on `π₀` of the image of an edge along which evaluation is `θ`. -/
theorem edgeMap_apply_heq_of_isEvaluationAlong {τ : Y.points _⦋0⦌}
    {P : (animatedAlgebras k) _⦋0⦌} (hP : Y.proj.app _ τ = P) (g : Edge x.1.1 τ)
    (hh : dgPoints.IsEvaluationAlong (edgeClass g) θ)
    (hτ : Y.proj.app _ τ = constantVertex K)
    (z : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1) :
    HEq ((edgeMap (animatedAlgebras.piZero k) ((g.map Y.proj).ofEq rfl hP)).hom
      (dgPoints.pointRingEquiv x z)) (constantEquiv hτ (θ z)) := by
  subst hP
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  rw [show (g.map Y.proj).ofEq rfl rfl = g.map Y.proj from Edge.ext rfl, ← map_edgeClass_eq g]
  exact heq_of_eq ((isEvaluationAlong_iff hτ).1 hh z)

/-- **Two points over `K` under a dg point with one evaluation** differ by a map over the identity,
along which evaluations are kept. -/
theorem exists_comp_eq_over_identity {τ τ' : Y.points _⦋0⦌} {h : hoObj x.1.1 ⟶ hoObj τ}
    {h' : hoObj x.1.1 ⟶ hoObj τ'} (hh : dgPoints.IsEvaluationAlong h θ)
    (hh' : dgPoints.IsEvaluationAlong h' θ) :
    ∃ m : hoObj τ ⟶ hoObj τ', h ≫ m = h' ∧
      ∀ (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (a : hoObj v.1.1 ⟶ hoObj τ)
        (θ₀ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ v)).1 →ₐ[k] K),
        dgPoints.IsEvaluationAlong a θ₀ → dgPoints.IsEvaluationAlong (a ≫ m) θ₀ := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  obtain ⟨(hτ : Y.proj.app _ τ = constantVertex K), -⟩ := id hh
  obtain ⟨(hτ' : Y.proj.app _ τ' = constantVertex K), -⟩ := id hh'
  obtain ⟨g, rfl⟩ := TwoCells.exists_homMk_eq h
  obtain ⟨g', rfl⟩ := TwoCells.exists_homMk_eq h'
  have hb : edgeClass ((g.map Y.proj).ofEq rfl hτ) = edgeClass ((g'.map Y.proj).ofEq rfl hτ') := by
    refine edgeClass_eq_of_piZero rfl _ _ (CommAlgCat.hom_ext (AlgHom.ext fun z => ?_))
    obtain ⟨z, rfl⟩ := (dgPoints.pointRingEquiv x).surjective z
    exact eq_of_heq ((edgeMap_apply_heq_of_isEvaluationAlong hτ g hh hτ z).trans
      ((constantEquiv_heq hτ hτ' (θ z)).trans
        (edgeMap_apply_heq_of_isEvaluationAlong hτ' g' hh' hτ' z).symm))
  obtain ⟨ε, hε, he⟩ := exists_edge_over_identity Y.property g g' ((g.map Y.proj).ofEq rfl hτ)
    ((g'.map Y.proj).ofEq rfl hτ') rfl rfl hb
  exact ⟨edgeClass ε, he, fun v a θ₀ ha =>
    isEvaluationAlong_comp_constantEdge hτ' ε (𝟙 K) (hε.trans (constantEdge_id K)) ha⟩

end LanglandsSpectral

end
