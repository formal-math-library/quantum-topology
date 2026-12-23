/-
Slice terms and products for another metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SlicedFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SymmetricTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Ends

/-!
# Slice terms for another metric

If the metric of a four-manifold changes on a compact set, the ends begin later, and there the
perturbations are the same slice terms as before.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.IsSymmetricOn.stretch`: symmetric terms.
* `FurtherProofs.InstantonKnot.QuaternionBundle.DependsOn.stretch`: the sets which a term sees.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.isWeightedTerm_stretch`: weighted slice
  terms.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.target_stretch`: the ends.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {G : T.Stretch}

/-- **Terms for another metric** see the same sets. -/
theorem QuaternionBundle.DependsOn.stretch {Z : M → Set M}
    {Q : (M → FormSpace) → M → FormSpace} (h : F.DependsOn Z Q) :
    (F.stretch G).DependsOn Z fun A => Q (G.inv.components A) := by
  have h1 {A : M → FormSpace} (hA : (F.stretch G).IsConnection A) :
      F.IsConnection (G.inv.components A) := by
    rwa [← F.isConnection_components G, G.components_components_inv]
  intro A B x hA hB hAB
  refine h (h1 hA) (h1 hB) fun y hy => ?_
  rw [← G.inv.componentMap_apply, ← G.inv.componentMap_apply, hAB y hy]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

/-- **Symmetric terms** for another metric, which is the given one there. -/
theorem Perturbation.IsSymmetricOn.stretch {P : Perturbation F} {U : Set M}
    (h : P.IsSymmetricOn U) {K : Set M} (hK : IsCompact K) (h1 : ∀ x ∉ K, G.toFun x = 1)
    (hU : ∀ x ∈ U, G.toFun x = 1) : (P.stretch hK h1).IsSymmetricOn U := by
  -- forms with support in the set
  have key {a : M → FormSpace} (ha : (F.stretch G).IsConnection a) (haU : tsupport a ⊆ U) :
      F.IsConnection a ∧ G.components a = a := by
    have h2 : G.components a = a := by
      funext x
      by_cases hx : x ∈ tsupport a
      · exact G.components_of_eq_one a (hU x (haU hx))
      · rw [← G.componentMap_apply, image_eq_zero_of_notMem_tsupport hx, map_zero]
    refine ⟨?_, h2⟩
    rwa [← F.isConnection_components G, h2]
  have hint {f : M → ℝ} (hf : ∀ x ∉ U, f x = 0) :
      ∫ x, f x ∂(T.stretch G).volume = ∫ x, f x ∂T.volume := by
    have hm : Measurable fun x => (G.toFun x).det⁻¹ := G.continuous_det.measurable.inv
    rw [G.volume_stretch, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ U
    · simp [hU x hx]
    · simp [hf x hx]
  intro A a b hA ha hb hac haU hbc hbU
  obtain ⟨ha', ha1⟩ := key ha haU
  obtain ⟨hb', hb1⟩ := key hb hbU
  have hA' : F.IsConnection (G.inv.components A) := by
    rwa [← F.isConnection_components G, G.components_components_inv]
  have h2 {a : M → FormSpace} (ha1 : G.components a = a) :
      (P.stretch hK h1).deriv A a = P.deriv (G.inv.components A) a := by
    have h3 := P.stretch_deriv hK h1 (G.inv.components A) a
    rwa [G.components_components_inv, ha1] at h3
  have h0 {a : M → FormSpace} (haU : tsupport a ⊆ U) (x : M) (hx : x ∉ U) : a x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (haU h)
  rw [h2 ha1, h2 hb1, hint fun x hx => by rw [h0 hbU x hx, inner_zero_right],
    hint fun x hx => by rw [h0 haU x hx, inner_zero_left]]
  exact h hA' ha' hb' hac haU hbc hbU

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

namespace QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)
  {R : ℝ}

/-- **Weighted slice terms** for another metric. -/
theorem isWeightedTerm_stretch (hR : 0 ≤ R) (h : ∀ x, R < W.time x → G.toFun x = 1) {k : κ}
    {S : SliceTerm (N k).bundle} {φ : ℝ → ℝ} {Q : (M → FormSpace) → M → FormSpace}
    (hQ : (W.toEnd k).IsWeightedTerm S φ {t | 0 < ε k * t} Q) :
    ((W.stretch hR h).toEnd k).IsWeightedTerm S (fun t => φ (t + ε k * R)) {t | 0 < ε k * t}
      fun A => Q (G.inv.components A) := fun A hA t ht y => by
  have hA' : F.IsConnection (G.inv.components A) := by
    rwa [← F.isConnection_components G, G.components_components_inv]
  have ht' : 0 < ε k * (t + ε k * R) := by
    rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
    exact add_pos_of_pos_of_nonneg ht hR
  have h1 := W.slice_stretch hR h (G.inv.components A) ht
  rw [G.components_components_inv] at h1
  refine (hQ _ hA' _ ht' y).trans ?_
  rw [h1]

omit [FiniteDimensional ℝ E] in
/-- The points of the ends for another metric. -/
theorem symm_stretch (hR : 0 ≤ R) (h : ∀ x, R < W.time x → G.toFun x = 1) {k : κ} {x : M}
    (hx : x ∈ ((W.stretch hR h).endAt k).map.target) : x ∈ (W.endAt k).map.target ∧
      R < W.time x ∧ (W.endAt k).map.symm x = ((((W.stretch hR h).endAt k).map.symm x).1 + ε k * R,
        (((W.stretch hR h).endAt k).map.symm x).2) := by
  set W' := W.stretch hR h
  obtain ⟨p, hp, rfl⟩ := (W'.endAt k).map.image_source_eq_target.superset hx
  have hp0 : 0 < ε k * p.1 := ((W'.endAt k).mem_source_map p).1 hp
  have hp1 : ε k * (p.1 + ε k * R) = ε k * p.1 + R := by
    rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
  have hp2 : 0 < ε k * (p.1 + ε k * R) := hp1 ▸ add_pos_of_pos_of_nonneg hp0 hR
  have hp3 := ((W.endAt k).mem_source_map (p.1 + ε k * R, p.2)).2 hp2
  rw [(W'.endAt k).map.left_inv hp]
  refine ⟨(W.endAt k).map.map_source hp3, ?_, (W.endAt k).map.left_inv hp3⟩
  refine lt_of_lt_of_eq ?_ (W.time_map k (p := (p.1 + ε k * R, p.2)) hp2).symm
  rw [hp1]
  exact lt_add_of_pos_left R hp0

omit [FiniteDimensional ℝ E] in
/-- **The ends for another metric** are the parts of the given ones at later times. -/
theorem target_stretch (hR : 0 ≤ R) (h : ∀ x, R < W.time x → G.toFun x = 1) (k : κ) :
    ((W.stretch hR h).endAt k).map.target = {x | x ∈ (W.endAt k).map.target ∧ R < W.time x} := by
  refine Subset.antisymm (fun x hx => ⟨(W.symm_stretch hR h hx).1, (W.symm_stretch hR h hx).2.1⟩) ?_
  rintro x ⟨hx, hxR⟩
  obtain ⟨q, hq, rfl⟩ := (W.endAt k).map.image_source_eq_target.superset hx
  have h1 : ((W.stretch hR h).endAt k).map (q.1 - ε k * R, q.2) = (W.endAt k).map q := by
    refine (W.stretch_map hR _ k _).trans ?_
    rw [sub_add_cancel]
  rw [← h1]
  refine ((W.stretch hR h).endAt k).map.map_source
    ((((W.stretch hR h).endAt k).mem_source_map _).2 ?_)
  rw [mul_sub, ← mul_assoc, W.sign_mul_self, one_mul]
  exact sub_pos.2 (hxR.trans_eq (W.time_map k (((W.endAt k).mem_source_map q).1 hq)))

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
