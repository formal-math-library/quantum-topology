import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Dictionary.Difference
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Geometry.LowerMap
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Geometry.Proofs.EveryStructure
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinCFour.RestrictionUnique

/-!
# Structures over one class of the incoming end

Every structure of a trace is glued, and two glued structures with one class on the incoming end
can be glued with one map there.  So their numbers differ by an even integer, and they are equal
when their numbers are.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.exists_sub_eq_two_mul_of_restrictsTo`.
  -/

open Module Set Metric AlgebraicTopology FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  SingularSimplex

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel

open _root_.FloerTheory.NegativeDefinite _root_.FloerTheory.NegativeDefinite.SpinC

open FurtherProofs.DInvariant

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}
  {D : TraceModel W.carrier M.carrier N.carrier} {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {K : Knot.Link (𝓡 3) Y 1} {oY : Manifold.Orientation (𝓡 3) Y} {T : Knot.Tube K}
  {p q r s : ℤ} {oN : Manifold.Orientation (𝓡 3) N.carrier}
  {Fi : Surgery.Filling oY T p q r s N.carrier oN}

/-- **The structures over one class of the incoming end.**  Their numbers differ by an even
integer, and they are equal when their numbers are. -/
theorem exists_sub_eq_two_mul_of_restrictsTo (hD : D.IsRegular)
    (hlow : D.lower.IsPositive W.orientation) (hup : D.upper.IsPositive W.orientation)
    (hfootM : ∀ y, W.inEnd y ∈ D.lower.domain ∧ D.lower.base (W.inEnd y) = y ∧
      D.lower.time (W.inEnd y) = 0)
    (hfootN : ∀ y, W.outEnd y ∈ D.upper.domain ∧ D.upper.base (W.outEnd y) = y ∧
      D.upper.time (W.outEnd y) = 0)
    {e : ∀ y : M.carrier, EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y}
    {A : ∀ y : M.carrier, LoopSurgery.TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (W.inCollar (0, y))}
    (hA : IsEndFrame W.orientation M.orientation (fun y => W.inCollar (0, y)) e A)
    {κ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ}
    (hread : ∀ y u, D.lower.read (W.inCollar (0, y))
      (mfderiv (𝓡 3) (𝓡∂ 4) (fun y => W.inCollar (0, y)) y (e y (κ.symm u))) = u)
    (hT : ∀ y, ((A y).inverse (D.T (W.inCollar (0, y)))).2 < 0)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hcore : interior D.core = ∅) (hrange : D.across '' D.coreᶜ = Fi.coreCircleᶜ) {a : ℝ}
    (hlines : ∀ E : Finset M.carrier, (∀ y ∈ E, y ∉ D.core) → ∃ C : Set W.carrier,
      IsEmbeddedOneManifold C ∧ D.centre ∈ C ∧
      (∀ x ∈ D.lower.domain, D.lower.base x ∈ E → x ∈ C) ∧
      ∀ x ∈ D.upper.domain, D.upper.base x = Fi.h (a + π, 0) → x ∈ C)
    {C : singularChain (unitInterval × Circle) 2}
    (hC : singularChainBoundary _ 2 C = Finsupp.single (ofPath (loopPath (annulusRim 1))) 1 -
      Finsupp.single (ofPath (loopPath (annulusRim 0))) 1)
    {t : Manifold.VectorFieldClass (𝓡 3) M.carrier} {σ σ' : SpinCStructure W.orientation}
    (hσ : RestrictsTo M.orientation (fun y => W.inCollar (0, y)) σ t)
    (hσ' : RestrictsTo M.orientation (fun y => W.inCollar (0, y)) σ' t) {Λ Λ' : ℚ}
    (h : HasTraceValue (circleLoop (meridianCircle Fi a 1))
      (circleLoop (meridianBack hrange a one_pos))
      (singularChainPush 2 (D.band _ (meridianBack_notMem hrange a one_pos)) C) σ Λ)
    (h' : HasTraceValue (circleLoop (meridianCircle Fi a 1))
      (circleLoop (meridianBack hrange a one_pos))
      (singularChainPush 2 (D.band _ (meridianBack_notMem hrange a one_pos)) C) σ' Λ') :
    ∃ d : ℤ, Λ' - Λ = 2 * d ∧ (d = 0 → σ' = σ) := by
  classical
  obtain ⟨g⟩ : Nonempty (Metric4 W.carrier) :=
    FloerAnalysis.exists_riemannianMetric_of_modelWithCorners
  have hconn := hM.2.2.2.2.1
  obtain ⟨P₀, F₀, hP₀, rfl⟩ := exists_joinData_spinC_eq g hD σ
  obtain ⟨P₁, F₁, hP₁, rfl⟩ := exists_joinData_spinC_eq g hD σ'
  have hzero : ∀ y, W.inCollar (0, y) = W.inEnd y := fun y =>
    congrArg (fun x => W.inCollar (x, y))
      (Subtype.ext (show (0 : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 (max 0 0) by
        simp only [max_self]
        exact ((PiLp.single_eq_zero_iff 2 _).2 rfl).symm))
  have hdom : ∀ y, W.inCollar (0, y) ∈ D.lower.domain ∧
      D.lower.base (W.inCollar (0, y)) = ContinuousMap.id M.carrier y ∧
      D.lower.time (W.inCollar (0, y)) = 0 := fun y => by rw [hzero]; exact hfootM y
  have e₀ := (restrictsTo_gluedFields_lower F₀ hP₀ hA hσ.1 κ hdom hread hT).eq_of_restrictsTo hσ
  have e₁ := (restrictsTo_gluedFields_lower F₁ hP₁ hA hσ.1 κ hdom hread hT).eq_of_restrictsTo hσ'
  obtain ⟨x⟩ := hconn.toNonempty
  obtain ⟨f, hf, hf0, hf01⟩ := D.lower.exists_homotopy_of_mk_eq hA hσ.1 κ (fun y => (hdom y).1)
    hread (F₁.continuous_lowerMap.comp (ContinuousMap.id _).continuous)
    (fun y => F₁.lowerMap_ne_zero _)
    (F₀.continuous_lowerMap.comp (ContinuousMap.id _).continuous)
    (fun y => F₀.lowerMap_ne_zero _) (e₁.trans e₀.symm) x
  obtain ⟨P, F, hP, hFlow, -, heq⟩ := exists_joinData_lowerMap_eq (oX := W.orientation) (g := g)
    hD hcore F₀ hP₀ F₁.continuous_lowerMap F₁.lowerMap_ne_zero hf hf0 hf01
  rw [heq] at h ⊢
  exact exists_sub_eq_two_mul hD hlow hup hfootM hfootN hM hN
    hFlow hrange hlines hC h h'

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel

end
