/-
The Euler characteristic theories are semisimple.
-/
import Canon.Bordism.EulerTheory
import Canon.Bordism.SemisimpleFusionAlgebra
import Canon.Lemmas.Bordism.EulerCharGluing
import Canon.Lemmas.Bordism.GluingAssoc
import Canon.Lemmas.Bordism.SumEulerCharacteristic
import Canon.Lemmas.HandleCalculus.SemisimpleFusion

/-!
# The invertible Euler theories are semisimple

Two balls glued into the holes of the ball less two balls give the ball, so the Euler
characteristics of the ball and of the ball less two balls are `1` and `-1`: in the Euler theory
with any parameters the weights of unit and product are inverse, and both algebras are lines.

## Main results

* `HandleCalculus.hasSemisimpleLocalOperators_eulerTQFT`.
* `HandleCalculus.isSemisimple_eulerTQFT`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal AlgebraicTopology Set Metric
open BordismB (ClosedOrientedManifold TQFT IsStandardBall IsStandardBallMinusTwoBalls eulerTQFT)
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace HandleCalculus

variable {W : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.sphere 3)}
  {ι : W.carrier → EuclideanSpace ℝ (Fin (3 + 1))}
  {P : BordismB ((ClosedOrientedManifold.sphere 3).sum (ClosedOrientedManifold.sphere 3))
    (ClosedOrientedManifold.sphere 3)}
  {ι' : P.carrier → EuclideanSpace ℝ (Fin (3 + 1))}

/-- A space mapped bijectively onto the closed unit ball has Euler characteristic one. -/
private theorem eulerCharacteristic_eq_one_of_range {X : Type} [TopologicalSpace X]
    [CompactSpace X] {g : X → EuclideanSpace ℝ (Fin (3 + 1))} (hc : Continuous g)
    (hi : Function.Injective g) (hr : range g = closedBall 0 1) :
    eulerCharacteristic X = 1 := by
  have : ContractibleSpace ↥(closedBall (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :=
    (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  rw [eulerCharacteristic_eq_of_homotopyEquiv (((hc.isClosedEmbedding hi).isEmbedding.toHomeomorph
    ).trans (Homeomorph.setCongr hr)).toHomotopyEquiv,
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace]

/-- The ball has Euler characteristic one. -/
theorem eulerCharacteristic_standardBall (hW : IsStandardBall W ι) :
    eulerCharacteristic W.carrier = 1 :=
  eulerCharacteristic_eq_one_of_range hW.1.2.1.continuous hW.1.1 hW.2.1

/-- The three-sphere has Euler characteristic zero. -/
theorem eulerCharacteristic_sphere_three :
    eulerCharacteristic (ClosedOrientedManifold.sphere 3).carrier = 0 :=
  (eulerCharacteristic_unitSphere 3).trans (by norm_num)

/-- The ball less two balls has Euler characteristic minus one: filled with two balls it is the
ball. -/
theorem eulerCharacteristic_standardBallMinusTwoBalls (hW : IsStandardBall W ι)
    (hP : IsStandardBallMinusTwoBalls P ι') : eulerCharacteristic P.carrier = -1 := by
  have hχW := eulerCharacteristic_standardBall hW
  obtain ⟨⟨hwi, hwc, -, -⟩, hwr, hwo⟩ := hW
  obtain ⟨⟨hpi, hpc, -, -⟩, hpr, hpl, hpright, -⟩ := hP
  set a : EuclideanSpace ℝ (Fin (3 + 1)) := EuclideanSpace.single 0 (-(1 / 2)) with ha
  set b : EuclideanSpace ℝ (Fin (3 + 1)) := EuclideanSpace.single 0 (1 / 2) with hb
  have hna : ‖a‖ = 1 / 2 := by
    rw [ha, PiLp.norm_single 2 (fun _ : Fin (3 + 1) => ℝ)]
    norm_num
  have hnb : ‖b‖ = 1 / 2 := by
    rw [hb, PiLp.norm_single 2 (fun _ : Fin (3 + 1) => ℝ)]
    norm_num
  have hab : dist a b = 1 := by
    rw [ha, hb, dist_eq_norm, ← PiLp.single_sub, PiLp.norm_single 2 (fun _ : Fin (3 + 1) => ℝ)]
    norm_num
  obtain ⟨X, j₁, j₂, h⟩ := BordismB.exists_isGluing (W.sum W) P
  let fill : EuclideanSpace ℝ (Fin (3 + 1)) → W.carrier → EuclideanSpace ℝ (Fin (3 + 1)) :=
    fun c w => c + (1 / 4 : ℝ) • ι w
  let f₁ : (W.sum W).carrier → EuclideanSpace ℝ (Fin (3 + 1)) := Sum.elim (fill a) (fill b)
  have hball : ∀ w, ‖ι w‖ ≤ 1 := fun w =>
    mem_closedBall_zero_iff.1 (hwr ▸ mem_range_self w)
  have hdist : ∀ c w, dist (fill c w) c = 1 / 4 * ‖ι w‖ := fun c w => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
    norm_num
  have hfill : ∀ c, Function.Injective (fill c) := fun c w w' hww' =>
    hwi (smul_right_injective _ (by norm_num : (1 / 4 : ℝ) ≠ 0) (add_left_cancel hww'))
  have hf₁ : Function.Injective f₁ := by
    have hne : ∀ w w', fill a w ≠ fill b w' := fun w w' he => by
      have := dist_triangle_left a b (fill a w)
      rw [hdist, hab] at this
      rw [he, hdist] at this
      linarith [hball w, hball w']
    rintro (w | w) (w' | w') hww'
    · exact congrArg Sum.inl (hfill a hww')
    · exact absurd hww' (hne w w')
    · exact absurd hww'.symm (hne w' w)
    · exact congrArg Sum.inr (hfill b hww')
  have hseam : ∀ y, f₁ ((W.sum W).outCollar (Manifold.halfLineMk 0, y)) =
      ι' (P.inCollar (Manifold.halfLineMk 0, y)) := by
    rintro (z | z)
    · show fill a (W.outCollar (Manifold.halfLineMk 0, z)) = _
      rw [hpl z]
      simp only [fill, hwo z]
    · show fill b (W.outCollar (Manifold.halfLineMk 0, z)) = _
      rw [hpright z]
      simp only [fill, hwo z]
  let g := h.desc f₁ ι'
  have hgl : ∀ w, g (j₁ w) = f₁ w := h.desc_left f₁ ι'
  have hgr : ∀ v, g (j₂ v) = ι' v := h.desc_right hseam
  have hcov : ∀ x, x ∈ range j₁ ∨ x ∈ range j₂ := fun x =>
    (eq_univ_iff_forall.1 h.range_union x)
  have hmix : ∀ w v, f₁ w = ι' v → j₁ w = j₂ v := by
    intro w v hv
    have hmem := hpr ▸ mem_range_self (f := ι') v
    rw [← hv] at hmem
    have key : ∀ c u, f₁ w = fill c u → f₁ w ∉ ball c (1 / 4) →
        ∃ z, W.outCollar (Manifold.halfLineMk 0, z) = u := fun c u hu hc => by
      have h1 : ‖ι u‖ = 1 := by
        have h0 := not_lt.1 (fun h' => hc (mem_ball.2 h'))
        rw [hu, hdist] at h0
        linarith [hball u]
      exact ⟨⟨ι u, mem_sphere_zero_iff_norm.2 h1⟩, hwi (hwo _)⟩
    rcases w with u | u
    · obtain ⟨z, hz⟩ := key a u rfl fun hh => hmem.2 (Or.inl hh)
      have hs := h.seam (Sum.inl z)
      have hv' : ι' (P.inCollar (Manifold.halfLineMk 0, Sum.inl z)) = ι' v := by
        rw [← hv, ← hseam (Sum.inl z)]
        exact congrArg (fill a) hz
      rw [← hpi hv']
      exact (congrArg (fun q => j₁ (Sum.inl q)) hz.symm).trans hs
    · obtain ⟨z, hz⟩ := key b u rfl fun hh => hmem.2 (Or.inr hh)
      have hs := h.seam (Sum.inr z)
      have hv' : ι' (P.inCollar (Manifold.halfLineMk 0, Sum.inr z)) = ι' v := by
        rw [← hv, ← hseam (Sum.inr z)]
        exact congrArg (fill b) hz
      rw [← hpi hv']
      exact (congrArg (fun q => j₁ (Sum.inr q)) hz.symm).trans hs
  have hgi : Function.Injective g := by
    intro x y hxy
    rcases hcov x with ⟨w, rfl⟩ | ⟨v, rfl⟩ <;> rcases hcov y with ⟨w', rfl⟩ | ⟨v', rfl⟩
    · rw [hgl, hgl] at hxy
      rw [hf₁ hxy]
    · rw [hgl, hgr] at hxy
      exact hmix w v' hxy
    · rw [hgr, hgl] at hxy
      exact (hmix w' v hxy.symm).symm
    · rw [hgr, hgr] at hxy
      rw [hpi hxy]
  have hfc : ∀ c, Continuous (fill c) := fun c => by
    have := hwc.continuous
    fun_prop
  have hgc : Continuous g := h.continuous_desc hseam
    (Continuous.sumElim (hfc a) (hfc b)) hpc.continuous
  have hgr' : range g = closedBall 0 1 := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, rfl⟩
      rcases hcov x with ⟨w, rfl⟩ | ⟨v, rfl⟩
      · rw [hgl, mem_closedBall_zero_iff]
        rcases w with u | u
        · refine (norm_add_le _ _).trans ?_
          rw [hna, norm_smul]
          norm_num
          linarith [hball u]
        · refine (norm_add_le _ _).trans ?_
          rw [hnb, norm_smul]
          norm_num
          linarith [hball u]
      · rw [hgr]
        exact ((Set.ext_iff.1 hpr (ι' v)).1 (mem_range_self v)).1
    · have hin : ∀ c, x ∈ ball c (1 / 4) → ∃ u, fill c u = x := fun c hc => by
        have : (4 : ℝ) • (x - c) ∈ range ι := by
          rw [hwr, mem_closedBall_zero_iff, norm_smul, ← dist_eq_norm]
          norm_num
          linarith [mem_ball.1 hc]
        obtain ⟨u, hu⟩ := this
        exact ⟨u, by simp [fill, hu, smul_smul]⟩
      by_cases h' : x ∈ ball a (1 / 4) ∪ ball b (1 / 4)
      · rcases h' with h' | h'
        · obtain ⟨u, hu⟩ := hin a h'
          exact ⟨j₁ (Sum.inl u), (hgl _).trans hu⟩
        · obtain ⟨u, hu⟩ := hin b h'
          exact ⟨j₁ (Sum.inr u), (hgl _).trans hu⟩
      · obtain ⟨v, hv⟩ : x ∈ range ι' := (Set.ext_iff.1 hpr x).2 ⟨hx, h'⟩
        exact ⟨j₂ v, (hgr v).trans hv⟩
  have hadd := h.eulerCharacteristic_add
  rw [eulerCharacteristic_eq_one_of_range hgc hgi hgr', BordismB.eulerCharacteristic_sum,
    ClosedOrientedManifold.eulerCharacteristic_sum, eulerCharacteristic_sphere_three, hχW] at hadd
  linarith

/-- **The invertible theories.**  Every Euler characteristic theory of dimension four has
semisimple algebra of local operators, the line. -/
theorem hasSemisimpleLocalOperators_eulerTQFT (c ℓ : ℂ) :
    (eulerTQFT 3 c ℓ).HasSemisimpleLocalOperators := by
  intro W ι P ι' hW hP
  have hw : BordismB.eulerWeight c ℓ W = Complex.exp c := by
    simp [BordismB.eulerWeight, eulerCharacteristic_standardBall hW,
      eulerCharacteristic_sphere_three, ClosedOrientedManifold.eulerCharacteristic_empty]
  have hp : BordismB.eulerWeight c ℓ P = Complex.exp (-c) := by
    simp [BordismB.eulerWeight, eulerCharacteristic_standardBallMinusTwoBalls hW hP,
      eulerCharacteristic_sphere_three, ClosedOrientedManifold.eulerCharacteristic_sum]
  refine ⟨ℂ, inferInstance, Algebra.id ℂ, LinearEquiv.smulOfNeZero ℂ ℂ (Complex.exp (-c))
    (Complex.exp_ne_zero _), ?_, fun x y => ?_, inferInstance⟩
  · show Complex.exp (-c) * (BordismB.eulerWeight c ℓ W * 1) = (1 : ℂ)
    rw [hw, mul_one, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  · show Complex.exp (-c) * (BordismB.eulerWeight c ℓ P * ((show ℂ from x) * (show ℂ from y))) =
      Complex.exp (-c) * (show ℂ from x) * (Complex.exp (-c) * (show ℂ from y))
    rw [hp]
    ring

/-- **The invertible theories.**  Every Euler characteristic theory of dimension four is
semisimple. -/
theorem isSemisimple_eulerTQFT (c ℓ : ℂ) : (eulerTQFT 3 c ℓ).IsSemisimple :=
  ⟨hasSemisimpleLocalOperators_eulerTQFT c ℓ,
    FusionAlgebra.hasSemisimpleFusionAlgebra_eulerTQFT c ℓ⟩

end HandleCalculus
