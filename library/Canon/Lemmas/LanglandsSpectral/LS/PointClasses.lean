import Canon.Lemmas.DerivedGeometry.PointEvaluationEquiv
import Canon.Lemmas.LanglandsSpectral.LS.ConstantVertex
import Canon.Lemmas.LanglandsSpectral.LS.DiscreteTargets

/-!
# Maps of points to points over fields, read on `π₀`

The constant simplicial algebra of an algebra `K` is a discrete animated algebra, so maps of
points to a point over it after a fixed map are determined by their maps on `π₀`.
Evaluations compose along maps of dg points.

## Main results

* `LanglandsSpectral.eq_of_comp_eq_of_piZero_constant`: classes of points;
* `LanglandsSpectral.isEvaluationAlong_iff`, `LanglandsSpectral.isEvaluationAlong_comp_edge`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open SSet.Truncated.HomotopyCategory (homMk)
open SSet (hoObj edgeClass)
open CommDGAlgCat (zeroHomology)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

variable {Y : Prestack k}

/-- **Classes of maps to a point over `K`** with one composite after a map and one map on `π₀`. -/
theorem eq_of_comp_eq_of_piZero_constant [Quasicategory Y.points] {x y σ : Y.points _⦋0⦌}
    (hσ : Y.proj.app _ σ = constantVertex K) (g : hoObj x ⟶ hoObj y)
    (r r' : hoObj y ⟶ hoObj σ) (h : g ≫ r = g ≫ r')
    (hπ : (pointRingFunctor (animatedAlgebras.piZero k) Y.proj).map r =
      (pointRingFunctor (animatedAlgebras.piZero k) Y.proj).map r') : r = r' := by
  obtain ⟨j, hj⟩ := exists_iso_discreteVertex _ hσ
  exact eq_of_comp_eq_of_piZero Y.property j hj g r r' h hπ

variable [Algebra ℚ k] {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {σ : Y.points _⦋0⦌}

/-- Evaluation along a class, read on the rings of points. -/
theorem isEvaluationAlong_iff {a : hoObj w.1.1 ⟶ hoObj σ}
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K}
    (hσ : Y.proj.app _ σ = constantVertex K) :
    dgPoints.IsEvaluationAlong a θ ↔ ∀ z,
      ((pointRingFunctor (animatedAlgebras.piZero k) Y.proj).map a).hom
        (dgPoints.pointRingEquiv w z) = constantEquiv hσ (θ z) := by
  refine ⟨fun ⟨_, h⟩ z => ?_, fun h => ⟨hσ, fun x => ?_⟩⟩
  · obtain ⟨x, rfl⟩ : ∃ x, CommDGAlgCat.toZeroHomology _ x = z := Ideal.Quotient.mk_surjective z
    rw [dgPoints.pointRingEquiv_toZeroHomology, constantEquiv_apply]
    exact h x
  · rw [← constantEquiv_apply, ← dgPoints.pointRingEquiv_toZeroHomology]
    exact h _

/-- Two classes with one evaluation have one map on `π₀`. -/
theorem map_eq_of_isEvaluationAlong {a a' : hoObj w.1.1 ⟶ hoObj σ}
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K}
    (h : dgPoints.IsEvaluationAlong a θ) (h' : dgPoints.IsEvaluationAlong a' θ) :
    (pointRingFunctor (animatedAlgebras.piZero k) Y.proj).map a =
      (pointRingFunctor (animatedAlgebras.piZero k) Y.proj).map a' := by
  obtain ⟨hσ, -⟩ := id h
  refine CommAlgCat.hom_ext (AlgHom.ext fun z => ?_)
  obtain ⟨z, rfl⟩ := (dgPoints.pointRingEquiv w).surjective z
  exact ((isEvaluationAlong_iff hσ).1 h z).trans ((isEvaluationAlong_iff hσ).1 h' z).symm

/-- Evaluation along a composite with a map of dg points. -/
theorem isEvaluationAlong_comp_edge {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {a : hoObj w.1.1 ⟶ hoObj σ}
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K}
    (h : dgPoints.IsEvaluationAlong a θ)
    {f : (algebraOf ((dgPoints.algebra Y).app _ v)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ w)).1}
    (E : SSet.Edge (X := (dgPoints Y : SSet.{u + 1})) v w)
    (hE : (dgPoints.algebra Y).app _ E.edge = (algebraEdge f).edge) :
    dgPoints.IsEvaluationAlong (homMk (E.map (dgPoints.point Y)).toTruncated ≫ a)
      (θ.comp (CommDGAlgCat.zeroHomologyMap f)) := by
  obtain ⟨hσ, -⟩ := id h
  refine (isEvaluationAlong_iff hσ).2 fun z => ?_
  have hc := (pointRingFunctor (animatedAlgebras.piZero k) Y.proj).map_comp
    (homMk (E.map (dgPoints.point Y)).toTruncated) a
  refine (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hc) _).trans ?_
  have hz : ((pointRingFunctor (animatedAlgebras.piZero k) Y.proj).map
      (homMk (E.map (dgPoints.point Y)).toTruncated)).hom (dgPoints.pointRingEquiv v z) =
        dgPoints.pointRingEquiv w (CommDGAlgCat.zeroHomologyMap f z) := by
    rw [pointRingFunctor_map_homMk]
    exact dgPoints.pointMap_pointRingEquiv E hE z
  refine (congrArg ((pointRingFunctor (animatedAlgebras.piZero k) Y.proj).map a).hom hz).trans ?_
  rw [AlgHom.comp_apply]
  exact (isEvaluationAlong_iff hσ).1 h _

end LanglandsSpectral

end
