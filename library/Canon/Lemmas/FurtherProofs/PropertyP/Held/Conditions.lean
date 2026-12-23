/-
The conditions of insertions near a solution which is regular with a weight.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Operators

/-!
# The conditions of insertions and weights

At a solution with insertions the linearised problem may be far from invertible, while its conjugate
with a weight is close to an operator `T` with a small inverse.  Then the linearised conditions
approximate the conditions at the solutions near it: these differ by forms which have the weight, up
to a small error the solutions of the linearised problem `T`.

## Main result

* `FurtherProofs.PropertyP.isConditionChart_of_weight`: the linearised conditions.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold Module
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {P : Perturbation (I := I) e q} [BoundarylessManifold I M]
  {ι κ Φ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  {C : Insertions e G ι κ Φ} [SigmaCompactSpace M] [T2Space M] [Fintype G] [FiniteDimensional ℂ Φ]
  {A : Fin 4 → M → ℍ[ℝ]} {ψ : (ι → ℍ[ℝ]) → ι → M} {τ : M → ℝ} {K₀ δ η : ℝ≥0}
  {l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}
  {m : (ι → ℍ[ℝ]) →L[ℝ] ι → ℍ[ℝ] × Φ}
  {D₁ : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
  {T : (TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ])) ≃L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) × (ι → ℍ[ℝ] × Φ)} {c θ : ℝ}
  {v : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedJets (twistForm q) imaginaryForms he}
  {u : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
  {R : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}

/-- **The linear conditions approximate the conditions** near a solution which is regular with a
weight. -/
theorem isConditionChart_of_weight (hC : C.IsAdmissible P) (ht : IsTwist e q)
    (hA : IsConnection I q A) (hm' : MemLp (deformationPotential he A) ∞ (frameVolume e))
    (hK₀ : IsEmbedded he q K₀) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    (hA0 : ∀ x ∈ ⋃ i, C.region i, ∀ i, selfDualCurvature he A i x = 0)
    (hdom : ∀ v : ι → ℍ[ℝ], ‖v‖ ≤ δ → ∀ i, ψ v i ∈ C.domain i)
    (hw : ∀ J, sliceDeriv P ht hA hm' hK₀ hd J ∈
      weightedOperators (sliceDeriv P ht hA hm' hK₀ hd 0) v u R)
    (hw' : ∀ {J : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace}
      (hJ : IsSmoothJet J w) (hm : MemLp (deformationPotential he (A + components w)) ∞
        (frameVolume e)), sliceDeriv P ht (hA.add hJ.isConnection) hm hK₀ hd 0 ∈
          weightedOperators (sliceDeriv P ht hA hm' hK₀ hd 0) v u R)
    (hv : Function.Injective v) (hu : DenseRange u)
    (hF : IsFredholm (sliceDeriv P ht hA hm' hK₀ hd 0))
    (hi : (sliceDeriv P ht hA hm' hK₀ hd 0).toLinearMap.index =
      (finrank ℝ (ι → ℍ[ℝ] × Φ) : ℤ) - finrank ℝ (ι → ℍ[ℝ]))
    (hT : border D₁ (l ∘L v) (C.derivPoints q A (ψ 0)) = T) (hc : 0 < c)
    (hTc : ∀ y, ‖T.symm y‖ ≤ c * ‖y‖) (hθ : ‖sliceDeriv P ht hA hm' hK₀ hd 0 + R - D₁‖ ≤ θ)
    (hmod : IsConditionModel he A C ψ (v.prodMap (.id ℝ _) ∘L T.symm.toContinuousLinearMap ∘L
        .inr ℝ (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) _) (1 / 4) δ)
    (hη : η ≤ δ) (hηc : 2 * (c * (θ + sliceBound P K₀ * η)) ≤ 1)
    (hηδ : 2 * (c ^ 2 * (θ + sliceBound P K₀ * η)) * (‖v‖ + 1) ≤ δ) :
    IsConditionChart he P C A ψ l (C.derivPoints q A (ψ 0)) η := by
  have := FiniteDimensional.complexToReal Φ
  have hO : IsOpen (⋃ i, C.region i) := isOpen_iUnion hC.isOpen_region
  have hP : Disjoint (⋃ i, C.region i) P.support := disjoint_iUnion_left.2 hC.disjoint_support
  have hloc : ∀ {J : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace},
      IsSmoothJet J w → sliceEquation he P A w = 0 → IsLocalSolution he A (⋃ i, C.region i) w :=
    fun hw h0 => isLocalSolution_of_sliceEquation hA hw.contMDiff
      (fun x _ j => hw.isCarried.mem x j) (fun x _ => congrFun h0 x) hP hA0
  have hη' : (η : ℝ) ≤ δ := by exact_mod_cast hη
  set β : ℝ := ((sliceBound P K₀ : ℝ≥0) : ℝ)
  have hβ : 0 ≤ β := NNReal.coe_nonneg _
  set S := sliceDeriv P ht hA hm' hK₀ hd 0
  have hnear : ∀ {D}, ‖D - S‖ ≤ β * η → ‖D + R - D₁‖ ≤ θ + β * η := fun {D} hD => by
    rw [show D + R - D₁ = S + R - D₁ + (D - S) by abel]
    exact norm_add_le_of_le hθ hD
  -- elements of the kernels of operators near `A`
  have key : ∀ {D} {x : TwistedJets (twistForm q) imaginaryForms he} {w : ι → ℍ[ℝ]} {t : ℝ},
      D ∈ weightedOperators S v u R → ‖D - S‖ ≤ β * η → D x = 0 → 0 < t →
        ‖(x, w) - v.prodMap (.id ℝ _) (T.symm (0, l x + C.derivPoints q A (ψ 0) w))‖ ≤
          δ * (‖l x + C.derivPoints q A (ψ 0) w‖ + t) := fun {D x w t} hD hDS hx ht0 => by
    obtain ⟨y, rfl, -, hy⟩ := (isInvertible_border_of_mem_weightedOperators hv hu hF hi hT hc hTc hD
      (hnear hDS) hηc).2 x w hx
    set z := T.symm (0, l (v y) + C.derivPoints q A (ψ 0) w)
    have h1 : (v y, w) - v.prodMap (.id ℝ _) z = (v ((y, w) - z).1, ((y, w) - z).2) := by
      rw [Prod.fst_sub, Prod.snd_sub, map_sub]
      rfl
    rw [h1]
    refine (norm_map_fst_le v ((y, w) - z)).trans ?_
    set n := ‖l (v y) + C.derivPoints q A (ψ 0) w‖
    calc (‖v‖ + 1) * ‖(y, w) - z‖ ≤ (‖v‖ + 1) * (2 * (c ^ 2 * (θ + β * η)) * n) := by gcongr
      _ = 2 * (c ^ 2 * (θ + β * η)) * (‖v‖ + 1) * n := by ring
      _ ≤ δ * (n + t) := by gcongr; linarith
  have hsub : ∀ x : TwistedJets (twistForm q) imaginaryForms he,
      x - x ∈ vanishingJets he (⋃ i, C.region i) := fun x => by
    rw [sub_self]
    exact zero_mem _
  refine ⟨fun hv => hdom _ (hv.trans hη'), fun {J J' w w' b b'} hJw hJw' h0 h0' hJ hJ' hb hb' =>
    le_of_forall_pos_le_add fun t ht0 => ?_, fun {J w b} hJw h0 hm hJ hb D' hD' K k hK hk ξ =>
    le_of_forall_pos_le_add fun t ht0 => ?_⟩
  · obtain ⟨D, hD, hDS, hDJ⟩ := exists_mem_weightedOperators
      (hasFDerivAt_sliceMap (P := P) ht hA hm' hK₀ hd) hβ
      (norm_sliceDeriv_sub_le ht hA hm' hK₀ hd) hw hJ hJ'
    have h1 : sliceMap P ht hA hm' hK₀ hd J = sliceMap P ht hA hm' hK₀ hd J' := by
      refine Subtype.ext (Lp.ext ?_)
      filter_upwards [coeFn_sliceMap (P := P) ht hA hm' hK₀ hd hJw,
        coeFn_sliceMap (P := P) ht hA hm' hK₀ hd hJw'] with x h1 h2
      rw [h1, h2, h0, h0']
    rw [h1, sub_self] at hDJ
    have h6 := key (w := b - b') hD hDS hDJ ht0
    set y := l (J - J') + C.derivPoints q A (ψ 0) (b - b')
    set z := v.prodMap (.id ℝ _) (T.symm (0, y)) with hz
    have h7 := hmod.norm_value_sub_le (F := J - J' - z.1) (y := y) (r := ‖y‖ + t) hJw hJw'
      (hloc hJw h0) (hloc hJw' h0') (hJ.trans hη') (hJ'.trans hη') (hb.trans hη') (hb'.trans hη')
      (by positivity) (by linarith) ((norm_fst_le ((J - J', b - b') - z)).trans h6) (hsub _)
      ((norm_snd_le ((J - J', b - b') - z)).trans h6)
    linarith [norm_nonneg y]
  · have hB := hA.add hJw.isConnection
    have hDS' := (isLinearization_sliceDeriv ht hB hm hK₀ hd).eq hd hD'
    have h1 : ‖D' - S‖ ≤ β * η := by
      rw [← hDS']
      exact (norm_sliceDeriv_add_sub_le ht hA hm' hK₀ hd hJw hm).trans
        (mul_le_mul_of_nonneg_left hJ hβ)
    have h6 := key (w := ξ) (hDS' ▸ hw' hJw hm) h1 hK ht0
    set y := l K + C.derivPoints q A (ψ 0) ξ
    set z := v.prodMap (.id ℝ _) (T.symm (0, y))
    obtain ⟨k', hk'⟩ := exists_isKernelValue_of_isLinearization ht hB hm hK₀ hd hD' hO hP hK
    have h7 := hmod.norm_deriv_sub_le (F := K - z.1) (y := y) (r := ‖y‖ + t) hJw (hloc hJw h0) hk'
      (hJ.trans hη') (hb.trans hη') (by positivity) (by linarith) ((norm_fst_le
        ((K, ξ) - z)).trans h6) (hsub _) ((norm_snd_le ((K, ξ) - z)).trans h6)
    have := finiteDimensional_ker_of_border (isInvertible_border_of_mem_weightedOperators hv hu hF
      hi hT hc hTc (hDS' ▸ hw' hJw hm) (hnear h1) hηc).1
    obtain ⟨l', hl'⟩ := exists_isInsertionLinearization ht hB hm hK₀ hd hC
      (fun i => hC.domain_subset i (hdom _ (hb.trans hη') i)) hD'
    have hk'' : ∀ i, HasValueOn K (C.region i) k' := fun i =>
      ⟨hk'.contMDiffOn.continuousOn.mono (subset_iUnion C.region i),
        (ae_restrict_iff' (hC.isOpen_region i).measurableSet).2 (hk'.ae_eq.mono fun x hx hxi =>
          congrArg Prod.fst (hx (mem_iUnion_of_mem i hxi)))⟩
    rw [← hl'.eq_derivForm hK hk, hl'.eq_derivForm hK hk'']
    linarith [norm_nonneg y]

end FurtherProofs.PropertyP
