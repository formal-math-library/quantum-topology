/-
Unique continuation of obstructions from the ends of a four-dimensional orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Good.EndsObstructions
import Canon.Lemmas.FurtherProofs.Orbifold.Good.GaugeObstruction
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Invariance

/-!
# Unique continuation of obstructions

On the ends of a four-orbifold let the terms of the equation of anti-self-duality only depend on the
slices, and be the perturbations of the slices at late times.  At a solution with limits the
obstructions of the linearised equation have no part in the direction of the gauge group, and they
are zero if they vanish for some time on an end of each component.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.apply_zero_eq_zero`
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsSymmetricAfter.eq_zero_of_forall_exists`
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace NNReal
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (imaginaryPart toForm toForm_imaginaryPart)
open FurtherProofs.InstantonKnot.QuaternionBundle (conjForm)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  [∀ k, ConnectedSpace (N k).Slice] {ε : κ → ℝ} {W : F.Ends N ε} {A ψ : M → FormSpace}
  {P : Perturbation F} {δ : ℝ} {x : ∀ k, (N k).CriticalClass} (hN : ∀ k, (N k).term.IsRegular)
  (hx : A ∈ W.withLimits x) (hA : F.IsSolution P.toFun A)
  (hP' : ∀ k, ∃ R, (W.toEnd k).IsSliceTermAfter P.toFun R) (hψ : P.IsObstruction A ψ)
include hN hx hA hP'

/-- Solutions with limits are bounded in some gauge. -/
private theorem exists_norm_gaugeTransform_le :
    ∃ g ∈ F.gaugeGroup, ∃ K, ∀ y, ‖F.gaugeTransform g A y‖ ≤ K := by
  obtain ⟨g, hg, hK⟩ := exists_orderSize_le hN hA.isConnection hx
    fun k => (hP' k).imp fun _ h => h.isSolutionAfter hA
  obtain ⟨K, hK⟩ := hK 0
  exact ⟨g, hg, K, fun y => enorm_le_coe.1 (hK y)⟩

include hψ

/-- **Obstructions have no part in the direction of the gauge group.** -/
theorem apply_zero_eq_zero (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (y : M) : ψ y 0 = 0 := by
  obtain ⟨g, hg, hb⟩ := exists_norm_gaugeTransform_le hN hx hA hP'
  obtain ⟨R, hR⟩ := W.isEndSystem.exists_isCurvatureBound fun k =>
    (W.toEnd k).isSliceBundle_imaginaryValues
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have h : (g y)⁻¹ * ψ y 0 * g y = 0 := (hψ.conjForm hA.isConnection hg).apply_zero_eq_zero
    (Perturbation.isSolution_gaugeTransform hA hg) hb (F.imaginaryForms.isEmbedded hC)
      W.isEndSystem.isExhaustion hR (fun U hU hne => W.isEndSystem.volume_eq_top hU (hM U hU hne)) y
  simpa [ne_zero_of_mem_gaugeGroup hg y] using h

/-- **Unique continuation** of obstructions which vanish for some time on an end of each
component. -/
theorem IsSymmetricAfter.eq_zero_of_forall_exists (hP : W.IsSymmetricAfter P δ) (hδ : 0 < δ)
    (h0 : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ k a b, a < b ∧ ∀ t ∈ Ioo a b, 0 < ε k * t ∧
      ∀ y, (W.endAt k).map (t, y) ∈ U ∧ ψ ((W.endAt k).map (t, y)) = 0) : ψ = 0 := by
  obtain ⟨g, hg, hb⟩ := exists_norm_gaugeTransform_le hN hx hA hP'
  obtain ⟨R, hR⟩ := W.isEndSystem.exists_isCurvatureBound fun k =>
    (W.toEnd k).isSliceBundle_imaginaryValues
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hC := F.imaginaryForms.isEmbedded hC
  refine QuaternionBundle.eq_zero_of_conjForm hg ?_
  have hψ' := hψ.conjForm hA.isConnection hg
  have h1 (x : M) : toForm (imaginaryPart (conjForm g ψ x)) = conjForm g ψ x :=
    toForm_imaginaryPart (hψ'.re_eq_zero x)
  have hq : MemLp (fun x => imaginaryPart (conjForm g ψ x)) 2 T.volume :=
    imaginaryPart.comp_memLp' hψ'.memLp
  have (k : κ) : PreconnectedSpace (W.toEnd k).toEnd.Slice :=
    inferInstanceAs (PreconnectedSpace (N k).Slice)
  have hS := W.isEndSystem.isProductSystem (Φ := fun k => (W.toEnd k).toEnd) hδ
  have hA' := (Perturbation.isSolution_gaugeTransform hA hg).isConnection
  obtain ⟨f, hf⟩ := (hP.isSliced.dependsOn hS).exists_isSolutionAlong hA' hC
    W.isEndSystem.isExhaustion hR hb (hψ'.inner_sliceDeriv_eq_zero hA' hb hC
      (hq.coeFn_toLp.mono fun x hx => (congrArg toForm hx).trans (h1 x)))
  have h2 := F.hasContinuation_sliceThrough hS (U := {x | ψ x = 0}) (fun V hV hne => ?_) _ _ hf ?_
  · have h3 : (fun x => ‖conjForm g ψ x‖) =ᵐ[T.volume] fun _ => 0 := by
      filter_upwards [h2, hq.coeFn_toLp] with x h2 h3
      rw [← h1 x, ← h3, h2, map_zero, norm_zero]
    exact funext fun x => norm_eq_zero.1
      (congrFun ((hψ'.isSmooth.continuous_norm.ae_eq_iff_eq _ continuous_const).1 h3) x)
  · obtain ⟨k, a, b, hab, h3⟩ := h0 V hV hne
    obtain ⟨m, hm⟩ := nonempty_Ioo.2 hab
    obtain ⟨y⟩ : Nonempty (N k).Slice := inferInstance
    have h4 : ε k * (ε k * (δ / 2)) = δ / 2 := by rw [← mul_assoc, W.sign_mul_self, one_mul]
    have h5 : 0 < ε k * (ε k * (δ / 2)) := h4.symm ▸ half_pos hδ
    have h6 : (fun s => (W.endAt k).map (s, y)) '' {s | 0 < ε k * s} ⊆ V := by
      refine IsPreconnected.subset_isClopen (((convex_Ioi (0 : ℝ)).linear_preimage
        (LinearMap.mul ℝ ℝ (ε k))).isPreconnected.image _ ((W.endAt k).map.continuousOn.comp
          (by fun_prop) fun s hs => ((W.endAt k).mem_source_map _).2 hs)) hV
        ⟨_, mem_image_of_mem _ (h3 m hm).1, ((h3 m hm).2 y).1⟩
    refine ⟨k, ⟨(W.endAt k).map (ε k * (δ / 2), y), h6 (mem_image_of_mem _ h5), ?_,
      (W.endAt k).map.map_source (((W.endAt k).mem_source_map _).2 h5)⟩, Ioo a b, isOpen_Ioo,
        ⟨m, (h3 m hm).1, hm⟩, ?_⟩
    · show W.time _ < δ
      rw [W.time_map k h5, h4]
      exact half_lt_self hδ
    · rintro x ⟨hx, hx'⟩
      obtain ⟨⟨t, z⟩, hp, rfl⟩ := (W.endAt k).map.image_source_eq_target.superset hx
      have h7 : ((W.toEnd k).toEnd.map.symm ((W.endAt k).map (t, z))).1 = t :=
        congrArg Prod.fst ((W.endAt k).map.left_inv hp)
      rw [mem_preimage, h7] at hx'
      exact ((h3 t hx').2 z).2
  · filter_upwards [hq.coeFn_toLp] with x h3 (hx : ψ x = 0)
    rw [h3]
    refine toForm.injective ((h1 _).trans ((PiLp.ext fun i => ?_).trans (map_zero toForm).symm))
    show (g _)⁻¹ * ψ _ i * g _ = 0
    rw [hx]
    simp

end FurtherProofs.Orbifold.QuaternionBundle.Ends
