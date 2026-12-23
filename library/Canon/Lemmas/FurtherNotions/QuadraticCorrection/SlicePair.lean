/-
Pairs of vectors of a slice of a four-manifold.
-/
import Canon.Lemmas.NegativeDefiniteFilling.Domain.TubeReading
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Disc

/-!
# Pairs of vectors of a slice

A positive frame of a four-manifold reads the vectors of `ℝ³ × ℝ`.  Two independent vectors of `ℝ³`
of which the first is moved upwards by an almost complex structure are independent over it.  On a
disc with a section by independent pairs a Chern cocycle has the value of its primitive by pairs on
the rim.

## Main definitions

* `FurtherNotions.QuadraticCorrection.upwards`: the upright part of the image of a vector of `ℝ³`.
* `FurtherNotions.QuadraticCorrection.slicePair`: the pairs of two fields of `ℝ³`.

## Main results

* `FurtherNotions.QuadraticCorrection.slicePair_mem`: they are independent.
* `FurtherNotions.QuadraticCorrection.discValue_eq_loopValue`: the value on a disc.
* `FurtherNotions.QuadraticCorrection.discValue_sub_loopValue_eq`: families of discs.
-/

open Module Set Function AlgebraicTopology FloerAnalysis FloerAnalysis.LoopSurgery
  FloerTheory.NegativeDefinite
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherNotions.QuadraticCorrection

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A vector and one off its complex line are independent over a complex structure. -/
theorem linearIndependent_quadruple {V : Type*} [AddCommGroup V] [Module ℝ V] {J : V →ₗ[ℝ] V}
    (hJ : ∀ v, J (J v) = -v) {v w : V} (hv : v ≠ 0) (hw : ∀ a b : ℝ, a • v + b • J v ≠ w) :
    LinearIndependent ℝ ![v, J v, w, J w] := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  simp only [Fin.sum_univ_four, Matrix.cons_val] at hg
  have hg' := congrArg J hg
  simp only [map_add, map_smul, hJ, map_zero] at hg'
  have hcd : g 2 * g 2 + g 3 * g 3 = 0 := by
    by_contra hne
    refine hw ((g 2 * g 2 + g 3 * g 3)⁻¹ * (-(g 2 * g 0 + g 3 * g 1)))
      ((g 2 * g 2 + g 3 * g 3)⁻¹ * (-(g 2 * g 1 - g 3 * g 0))) ?_
    rw [mul_smul, mul_smul, ← smul_add, inv_smul_eq_iff₀ hne]
    linear_combination (norm := module) -g 2 • hg + g 3 • hg'
  obtain ⟨h2, h3⟩ : g 2 = 0 ∧ g 3 = 0 := mul_self_add_mul_self_eq_zero.1 hcd
  have hab : (g 0 * g 0 + g 1 * g 1) • v = 0 := by
    rw [h2, h3] at hg hg'
    linear_combination (norm := module) g 0 • hg - g 1 • hg'
  obtain ⟨h0, h1⟩ := mul_self_add_mul_self_eq_zero.1 ((smul_eq_zero.1 hab).resolve_right hv)
  intro i
  fin_cases i <;> assumption

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {S : AlmostComplexPair oX}

/-- The upright part of the image of a vector of `ℝ³` under a structure read in a frame. -/
def upwards {x : X} (A : TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) x)
    (J : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x) (v : E3) : ℝ := (tubeRead A J (v, 0)).2

variable {Z : Type} [TopologicalSpace Z] {b : Z → X}
  {A : ∀ z, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (b z)}

/-- The pairs of two fields of `ℝ³`, read in a frame. -/
def slicePair (S : AlmostComplexPair oX) (hA : IsTubeReading oX b A)
    (hb : ∀ z, b z ∉ S.punctures) (x y : C(Z, E3)) : C(Z, S.Pairs) :=
  pairSection S (u := fun z => A z (x z, 0)) (w := fun z => A z (y z, 0))
    (hA.continuous.comp (f := fun z => (z, ((x z, (0 : ℝ)) : TubeVector))) (by fun_prop))
    (hA.continuous.comp (f := fun z => (z, ((y z, (0 : ℝ)) : TubeVector))) (by fun_prop)) hb

/-- The structure read in a frame squares to minus one. -/
theorem tubeRead_pair_sq (hA : IsTubeReading oX b A) {z : Z} (hb : b z ∉ S.punctures)
    (v : TubeVector) : tubeRead (A z) (S.J (b z)) (tubeRead (A z) (S.J (b z)) v) = -v :=
  hA.tubeRead_sq z (S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) _ hb).1 v

/-- The structure read in a frame is positive. -/
theorem isPositiveTubeMap_tubeRead (hA : IsTubeReading oX b A) {z : Z} (hb : b z ∉ S.punctures) :
    IsPositiveTubeMap (tubeRead (A z) (S.J (b z))) :=
  have h := S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) _ hb
  (hA.isPositiveTubeMap_iff z h.1).2 h.2

/-- The structure read in a frame is continuous off the punctures. -/
theorem continuous_tubeRead (hA : IsTubeReading oX b A) (hb : ∀ z, b z ∉ S.punctures) :
    Continuous fun z => tubeRead (A z) (S.J (b z)) :=
  continuousOn_univ.1 (hA.continuousOn_tubeRead fun v => continuousOn_univ.2
    (S.isAlmostComplex.1.comp_continuous
      (f := fun z => ((0 : ℝ), (⟨b z, A z v⟩ : TangentBundle (𝓡∂ 4) X)))
      (continuous_const.prodMk (hA.continuous.comp (f := fun z => (z, v)) (by fun_prop)))
      fun z => ⟨left_mem_Icc.2 zero_le_one, hb z⟩))

/-- **The pairs are independent** if the first vector is moved upwards. -/
theorem slicePair_mem (hA : IsTubeReading oX b A) (hb : ∀ z, b z ∉ S.punctures) {x y : C(Z, E3)}
    {z : Z} (hx : upwards (A z) (S.J (b z)) (x z) ≠ 0) (hxy : LinearIndependent ℝ ![x z, y z]) :
    slicePair S hA hb x y z ∈ S.independentPairs := by
  have hJ := (S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) _ (hb z)).1
  refine linearIndependent_quadruple
    (J := (S.J (b z) : TangentSpace (𝓡∂ 4) (b z) →ₗ[ℝ] TangentSpace (𝓡∂ 4) (b z))) hJ
    (fun h => ?_) fun c d h => ?_
  · have h0 : ((x z, (0 : ℝ)) : TubeVector) = 0 := (hA.bijective z).1 (h.trans (map_zero _).symm)
    exact hxy.ne_zero 0 (congrArg Prod.fst h0)
  · have h1 : c • ((x z, (0 : ℝ)) : TubeVector) + d • tubeRead (A z) (S.J (b z)) (x z, 0) =
        (y z, 0) := (hA.bijective z).1 (by
      rw [map_add, map_smul, map_smul, hA.apply_tubeRead]
      exact h)
    have h2 : d = 0 := by
      have := congrArg Prod.snd h1
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add] at this
      exact (mul_eq_zero.1 this).resolve_right hx
    have h3 := congrArg Prod.fst h1
    simp only [h2, zero_smul, add_zero, Prod.smul_fst] at h3
    exact absurd (LinearIndependent.pair_iff.1 hxy c (-1) (by
      rw [h3, neg_one_smul, add_neg_cancel])).2 (by norm_num)

variable {ψ : singularCochain X ℚ 2} {η : singularCochain S.Pairs ℚ 1}

/-- **The value on a disc with a section** by independent pairs. -/
theorem discValue_eq_loopValue (h : IsPairPrimitive S ψ η)
    {s : C(Metric.closedBall (0 : ℂ) 1, S.Pairs)} (hs : ∀ a, s a ∈ S.independentPairs) :
    discValue ψ ((pairPoint S).comp s) = loopValue η (s.comp discRim) := by
  have h1 := discValue_coboundary ℚ (singularCochainMap ℚ ℚ 1 s η) (ContinuousMap.id _)
  rw [h.coboundary s hs, discValue_map, loopValue_map] at h1
  exact h1

/-- **Families of discs with independent pairs on the rims.** -/
theorem discValue_sub_loopValue_eq (hψ : singularCoboundary ℚ X ℚ 2 ψ = 0)
    (h : IsPairPrimitive S ψ η) (H : C(unitInterval × Metric.closedBall (0 : ℂ) 1, X))
    (l : C(unitInterval × Circle, S.Pairs)) (hl : ∀ p, l p ∈ S.independentPairs)
    (hH : ∀ r z, H (r, discRim z) = (l (r, z)).1.proj) :
    discValue ψ (H.comp ⟨fun a => (0, a), by fun_prop⟩) -
        loopValue η (l.comp (SpinC.annulusRim 0)) =
      discValue ψ (H.comp ⟨fun a => (1, a), by fun_prop⟩) -
        loopValue η (l.comp (SpinC.annulusRim 1)) := by
  let i : C(↥S.independentPairs, S.Pairs) := ⟨Subtype.val, continuous_subtype_val⟩
  have h1 := discValue_sub_eq_of_homotopy ℚ hψ (h.coboundary i fun a => a.2) H
    ⟨fun p => ⟨l p, hl p⟩, l.continuous.subtype_mk _⟩ hH
  rw [loopValue_map, loopValue_map] at h1
  exact h1

end FurtherNotions.QuadraticCorrection

end
