/-
The number of solutions with insertions from approximate solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.Constrained
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.NearSolution
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.KernelExtension

/-!
# The number of solutions with insertions from approximate solutions

Let finitely many connections and points solve the perturbed equation of anti-self-duality and the
conditions of insertions up to small errors, and let linear conditions, which are close to the
derivative of the conditions at the solutions nearby, make the linearised equations invertible.  If
every solution with insertions is close to one of them modulo gauge transformations, and if they are
not close to each other, then the number of solutions with insertions is the sum of the signs of the
linearised equations with the linear conditions.

## Main definition

* `FurtherProofs.PropertyP.IsConditionChart he P C A ψ l m η`: the linear conditions `l` and `m`
  approximate the conditions of the insertions `C` near the connection `A` and the points `ψ 0`.

## Main result

* `FurtherProofs.PropertyP.insertionCount_eq_sum_complexSign`: the number.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The kernel of an operator which is invertible with finitely many conditions. -/
theorem finiteDimensional_ker_of_border {E F V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ V] {D : E →L[ℝ] F}
    {l : E →L[ℝ] V} {m : W →L[ℝ] V} (h : (border D l m).IsInvertible) :
    FiniteDimensional ℝ D.ker := by
  refine Module.Finite.of_injective (l.toLinearMap ∘ₗ D.ker.subtype)
    ((injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_)
  have h1 : D x = 0 := x.2
  have h2 : l x = 0 := hx
  exact congrArg Prod.fst (h.injective (a₁ := (x.1, 0)) (a₂ := 0) (by simp [h1, h2]))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {P : Perturbation (I := I) e q} {A₀ : Fin 4 → M → ℍ[ℝ]} [BoundarylessManifold I M]
  {ι κ Φ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  {C : Insertions e G ι κ Φ}

variable (he P C) in
/-- Near the connection `A` and the points `ψ 0`, the values of the conditions at solutions in the
slice and at the points `ψ v` change almost as the linear conditions `l` and `m` do, and these are
close to the derivative of the conditions on the kernels of the linearised equations. -/
structure IsConditionChart (A : Fin 4 → M → ℍ[ℝ]) (ψ : (ι → ℍ[ℝ]) → ι → M)
    (l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ)
    (m : (ι → ℍ[ℝ]) →L[ℝ] ι → ℍ[ℝ] × Φ) (η : ℝ≥0) : Prop where
  mem_domain {v : ι → ℍ[ℝ]} : ‖v‖ ≤ η → ∀ i, ψ v i ∈ C.domain i
  norm_value_sub_le {J J' : TwistedJets (twistForm q) imaginaryForms he} {w w' : M → FormSpace}
    {v v' : ι → ℍ[ℝ]} : IsSmoothJet J w → IsSmoothJet J' w' → sliceEquation he P A w = 0 →
    sliceEquation he P A w' = 0 → ‖J‖ ≤ η → ‖J'‖ ≤ η → ‖v‖ ≤ η → ‖v'‖ ≤ η →
    ‖C.value q (A + components w) (ψ v) - C.value q (A + components w') (ψ v') -
      (l (J - J') + m (v - v'))‖ ≤ 1 / 2 * ‖l (J - J') + m (v - v')‖
  norm_deriv_sub_le {J : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace}
    {v : ι → ℍ[ℝ]} : IsSmoothJet J w → sliceEquation he P A w = 0 →
    MemLp (deformationPotential he (A + components w)) ∞ (frameVolume e) → ‖J‖ ≤ η → ‖v‖ ≤ η →
    ∀ {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)},
    IsLinearization he P (A + components w) D →
    ∀ {K : TwistedJets (twistForm q) imaginaryForms he} {u : M → FormSpace}, D K = 0 →
    (∀ i, HasValueOn K (C.region i) u) → ∀ ξ,
    ‖C.derivForm q (A + components w) (components u) (ψ v) +
      C.derivPoints q (A + components w) (ψ v) ξ - (l K + m ξ)‖ ≤ 1 / 2 * ‖l K + m ξ‖

variable [SigmaCompactSpace M] [T2Space M] [Fintype G] [FiniteDimensional ℂ Φ]

section Sign

variable {A : Fin 4 → M → ℍ[ℝ]} (ht : IsTwist e q) (hA : IsConnection I q A)
  (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) {K₀ : ℝ≥0} (hK₀ : IsEmbedded he q K₀)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
  {l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}
  {m : (ι → ℍ[ℝ]) →L[ℝ] ι → ℍ[ℝ] × Φ}

/-- **The sign of a solution with insertions** near an approximate one. -/
theorem IsConditionChart.insertionSign_eq {ψ : (ι → ℍ[ℝ]) → ι → M} {η : ℝ≥0}
    (hψ : IsConditionChart he P C A ψ l m η) (hC : C.IsAdmissible P) {τ : M → ℝ}
    (hτ : IsExhaustion e τ) {s : M → ℍ[ℝ]} (hs : IsComplexField he G s) (hP : P.HasCompactDomain)
    {L : (TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ])) ≃L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) × (ι → ℍ[ℝ] × Φ)}
    (hL : border (sliceDeriv P ht hA hm hK₀ hd 0) l m = L) {c : ℝ} (hc : 0 < c)
    (hLc : ∀ y, ‖L.symm y‖ ≤ c * ‖y‖) {J : TwistedJets (twistForm q) imaginaryForms he}
    {w : M → FormSpace} (hw : IsSmoothJet J w) (h : sliceEquation he P A w = 0) (hJ : ‖J‖ ≤ η)
    (hJc : c * (sliceBound P K₀ * ‖J‖) < 1)
    (hm' : MemLp (deformationPotential he (A + components w)) ∞ (frameVolume e)) {v : ι → ℍ[ℝ]}
    (hv : ‖v‖ ≤ η) : insertionSign P C (A + components w) (ψ v) ht hs =
      complexSign ((leftJets ht hs).prodMap (pointLeft ι)) ((leftLp q hs).prodMap (valueLeft ι Φ))
        (border (sliceDeriv P ht hA hm hK₀ hd 0) l m) := by
  have := FiniteDimensional.complexToReal Φ
  have hB := hA.add hw.isConnection
  set D := sliceDeriv P ht hA hm hK₀ hd 0
  set D' := sliceDeriv P ht hB hm' hK₀ hd 0
  have hD' : IsLinearization he P (A + components w) D' :=
    isLinearization_sliceDeriv ht hB hm' hK₀ hd
  have h1 : ∀ z, c⁻¹ * ‖z‖ ≤ ‖border D l m z‖ := fun z => by
    rw [inv_mul_le_iff₀ hc, hL]
    simpa using hLc (L z)
  have h2 : ‖D' - D‖ < c⁻¹ := by
    rw [← one_div]
    exact (norm_sliceDeriv_add_sub_le ht hA hm hK₀ hd hw hm').trans_lt ((lt_div_iff₀' hc).2 hJc)
  have h3 : (border D l m).IsInvertible := ⟨L, hL.symm⟩
  have hc1 := isAlmostComplex_sliceDeriv hA ht hK₀ hd hP hτ hs hm 0
  have hc2 := isAlmostComplex_sliceDeriv hB ht hK₀ hd hP hτ hs hm' 0
  have hJ2 := leftJets_comp_self (he := he) ht hs
  have hK := pointLeft_comp_self ι
  have hK' := valueLeft_comp_self ι Φ
  have h4 := (complexSign_border_eq_of_near hJ2 (leftLp_comp_self q hs) hK hK' h3 h1 hc1 hc2 h2
    (l' := l) (m' := m) fun x w _ => by rw [sub_self, norm_zero]; positivity).1
  have := finiteDimensional_ker_of_border h4
  obtain ⟨l', hl'⟩ := exists_isInsertionLinearization ht hB hm' hK₀ hd hC
    (fun i => hC.domain_subset i (hψ.mem_domain hv i)) hD'
  obtain ⟨h5, h6⟩ := complexSign_border_eq_of_near hJ2 (leftLp_comp_self q hs) hK hK' h3 h1 hc1
    hc2 h2 (l' := l') (m' := C.derivPoints q (A + components w) (ψ v)) fun K ξ hK0 => by
      obtain ⟨u, hu⟩ := exists_hasValueOn ht hB hm' hK₀ hd hC hD' hK0
      rw [hl'.eq_derivForm hK0 hu]
      exact hψ.norm_deriv_sub_le hw h hm' hJ hv hD' hK0 hu ξ
  exact (FurtherProofs.PropertyP.insertionSign_eq ht hB hm' hK₀ hd hC hs hl' h5 hc2).trans h6

end Sign

variable {α : Type*} [Fintype α] {A : α → Fin 4 → M → ℍ[ℝ]} {K₀ : ℝ≥0}
  {l : α → TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}
  {m : α → (ι → ℍ[ℝ]) →L[ℝ] ι → ℍ[ℝ] × Φ} {ψ : α → (ι → ℍ[ℝ]) → ι → M}

/-- **The number of solutions with insertions from approximate solutions.** -/
theorem insertionCount_eq_sum_complexSign (ht : IsTwist e q) {s : M → ℍ[ℝ]}
    (hs : IsComplexField he G s) (hK₀ : IsEmbedded he q K₀)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (hP : P.HasCompactDomain) {N : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) {τ : M → ℝ} (hτ : IsExhaustion e τ)
    {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K)
    (hA : ∀ k, IsConnection I q (A k)) (hAb : ∀ k, ∃ K, ∀ i x, ‖A k i x‖ ≤ K)
    (hcls : ∀ k, InClass e q A₀ (A k))
    (hE : ∀ k, Integrable (energyDensity he (A k)) (frameVolume e))
    (hm : ∀ k, MemLp (deformationPotential he (A k)) ∞ (frameVolume e)) {T η ε : ℝ≥0}
    (hT : ∀ k, IsSliceBound he P (A k) T) (hCT : K₀ ≤ T) (hη : 0 < η) (hC : C.IsAdmissible P)
    (hψ : ∀ k, IsConditionChart he P C (A k) (ψ k) (l k) (m k) η)
    {L : α → (TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ])) ≃L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) × (ι → ℍ[ℝ] × Φ)}
    (hL : ∀ k, border (sliceDeriv P ht (hA k) (hm k) hK₀ hd 0) (l k) (m k) = L k) {c : ℝ≥0}
    (hc : 0 < c) (hLc : ∀ k y, ‖(L k).symm y‖ ≤ c * ‖y‖) (hη' : 4 * (c * sliceBound P K₀ * η) ≤ 1)
    (hε : ∀ k, eLpNorm (selfDualForm (selfDualCurvature he (A k) + P.toFun (A k))) 2
      (frameVolume e) ≤ ε) (hεr : ε ≤ sliceRadius T η) (hεη : 2 * (c * ε) ≤ η)
    (h0 : ∀ k (J : TwistedJets (twistForm q) imaginaryForms he) w v, IsSmoothJet J w →
      sliceEquation he P (A k) w = 0 → ‖J‖ ≤ 2 * (c * ε) → ‖v‖ ≤ 2 * (c * ε) →
      4 * (c * ‖C.value q (A k + components w) (ψ k v)‖) ≤ η)
    (hreg : ∀ k J, ‖J‖ ≤ η → (sliceMap P ht (hA k) (hm k) hK₀ hd J).1 =ᵐ[frameVolume e]
      (fun x => -selfDualForm (selfDualCurvature he (A k) + P.toFun (A k)) x) →
        ∃ w, IsSmoothJet J w ∧ ∃ K, ∀ x, ‖w x‖ ≤ K)
    (hclose : ∀ z ∈ insertionsNear he P C A₀, ∃ k B v, IsGaugeEquivalent e q z.1 B ∧ ‖v‖ ≤ η ∧
      z.2 = ψ k v ∧ eLpNorm (toForm (B - A k)) 2 (frameVolume e) ≤ sliceRadius T η ∧
      eLpNorm (toForm (B - A k)) 4 (frameVolume e) ≤ sliceRadius T η)
    (hsep : ∀ k j, k ≠ j → (∀ u ∈ gaugeGroup I q,
      (2 * η : ℝ≥0) < eLpNorm (toForm (gaugeTransform e u (A k) - A j)) 2 (frameVolume e)) ∨
        ∀ v v', ‖v‖ ≤ η → ‖v'‖ ≤ η → ψ k v ≠ ψ j v') :
    insertionCount P C A₀ ht hs = ∑ k,
      complexSign ((leftJets ht hs).prodMap (pointLeft ι)) ((leftLp q hs).prodMap (valueLeft ι Φ))
        (border (sliceDeriv P ht (hA k) (hm k) hK₀ hd 0) (l k) (m k)) := by
  have := FiniteDimensional.complexToReal Φ
  have := FiniteDimensional.complete ℝ Φ
  have hF : ∀ k, MemLp (selfDualForm (selfDualCurvature he (A k) + P.toFun (A k))) 2
      (frameVolume e) := fun k => (hA k).memLp_selfDualForm (hε k)
  have hFε : ∀ k, 2 * (c * ‖errorForm ht (hA k) (hF k)‖) ≤ 2 * (c * ε) := fun k => by
    gcongr
    exact norm_errorForm_le ht (hA k) (hF k) (hε k)
  -- the equation in the slice
  have hae : ∀ k J, sliceMap P ht (hA k) (hm k) hK₀ hd J = -errorForm ht (hA k) (hF k) ↔
      (sliceMap P ht (hA k) (hm k) hK₀ hd J).1 =ᵐ[frameVolume e]
        fun x => -selfDualForm (selfDualCurvature he (A k) + P.toFun (A k)) x := fun k J => by
    have h1 : (-errorForm ht (hA k) (hF k)).1 =ᵐ[frameVolume e]
        fun x => -selfDualForm (selfDualCurvature he (A k) + P.toFun (A k)) x := by
      filter_upwards [Lp.coeFn_neg (hF k).toLp, (hF k).coeFn_toLp] with x h2 h3
      exact h2.trans (congrArg Neg.neg h3)
    exact ⟨fun h => h ▸ h1, fun h => Subtype.ext (Lp.ext (h.trans h1.symm))⟩
  choose! w hw hwb using hreg
  have hsol : ∀ k J, ‖J‖ ≤ η → sliceMap P ht (hA k) (hm k) hK₀ hd J =
      -errorForm ht (hA k) (hF k) → IsSmoothJet J (w k J) ∧ sliceEquation he P (A k) (w k J) = 0 :=
    fun k J hJ h => ⟨hw k J hJ ((hae k J).1 h),
      (hw k J hJ ((hae k J).1 h)).sliceEquation_eq_zero ht (hA k) (hm k) hK₀ hd (hF k) h⟩
  -- the solutions near the approximate ones
  have key : ∀ k, ∃ z : TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ]), ‖z‖ ≤ η ∧
      sliceMap P ht (hA k) (hm k) hK₀ hd z.1 = -errorForm ht (hA k) (hF k) ∧
      C.value q (A k + components (w k z.1)) (ψ k z.2) = 0 ∧
      ∀ z' : TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ]), ‖z'‖ ≤ η →
        sliceMap P ht (hA k) (hm k) hK₀ hd z'.1 = -errorForm ht (hA k) (hF k) →
        C.value q (A k + components (w k z'.1)) (ψ k z'.2) = 0 → z' = z := fun k => by
    refine exists_constrained_solution (hasFDerivAt_sliceMap (P := P) ht (hA k) (hm k) hK₀ hd)
      (NNReal.coe_nonneg (sliceBound P K₀)) (norm_sliceDeriv_sub_le ht (hA k) (hm k) hK₀ hd)
      (by simp [sliceMap, perturbationMap_zero]) (hL k) (NNReal.coe_pos.2 hc) (hLc k)
      (by exact_mod_cast hη') (by
        rw [norm_neg]
        exact (hFε k).trans (by exact_mod_cast hεη)) (fun z z' hz hz' h h' => ?_) fun z hz h => ?_
    · obtain ⟨h1, h2⟩ := hsol k z.1 ((norm_fst_le z).trans hz) h
      obtain ⟨h3, h4⟩ := hsol k z'.1 ((norm_fst_le z').trans hz') h'
      exact (hψ k).norm_value_sub_le h1 h3 h2 h4 ((norm_fst_le z).trans hz)
        ((norm_fst_le z').trans hz') ((norm_snd_le z).trans hz) ((norm_snd_le z').trans hz')
    · rw [norm_neg] at hz
      have hz' := hz.trans (hFε k)
      have hz1 := (norm_fst_le z).trans hz'
      obtain ⟨h1, h2⟩ := hsol k z.1 (hz1.trans (by exact_mod_cast hεη)) h
      exact h0 k z.1 _ z.2 h1 h2 hz1 ((norm_snd_le z).trans hz')
  choose z hz hzS hz0 hzu using key
  have hz1 := fun k => (norm_fst_le (z k)).trans (hz k)
  have hz2 := fun k => (norm_snd_le (z k)).trans (hz k)
  have hzw := fun k => hsol k (z k).1 (hz1 k) (hzS k)
  set B : α → Fin 4 → M → ℍ[ℝ] := fun k => A k + components (w k (z k).1)
  have hw2 : ∀ k, eLpNorm (w k (z k).1) 2 (frameVolume e) ≤ η := fun k =>
    (hzw k).1.eLpNorm_two_le.trans (by
      rw [enorm_eq_nnnorm]
      exact_mod_cast (hz1 k : (‖(z k).1‖₊ : ℝ) ≤ η))
  have hBA : ∀ k, toForm (B k - A k) = w k (z k).1 := fun k => by
    simp only [B, add_sub_cancel_left]
    rfl
  have hBnear : ∀ k, IsNear e (B k) (A k) := fun k => by
    refine ⟨?_, ?_⟩
    · rw [hBA]
      exact ⟨(hzw k).1.contMDiff.continuous.aestronglyMeasurable,
        (hw2 k).trans_lt ENNReal.coe_lt_top⟩
    · rw [hBA]
      exact hwb k _ (hz1 k) ((hae k _).1 (hzS k))
  have hbdd := fun k => (hBnear k).exists_norm_le_of_bounded (hAb k)
  have hBsol : ∀ k, IsSolution he P (B k) := fun k => by
    obtain ⟨K, hK⟩ := hAb k
    exact (hzw k).1.isSolution_add (hA k) hK₀ (hE k) hN hK (hzw k).2
  have hsign : ∀ k, insertionSign P C (B k) (ψ k (z k).2) ht hs =
      complexSign ((leftJets ht hs).prodMap (pointLeft ι)) ((leftLp q hs).prodMap (valueLeft ι Φ))
        (border (sliceDeriv P ht (hA k) (hm k) hK₀ hd 0) (l k) (m k)) := fun k => by
    obtain ⟨K, hK⟩ := hbdd k
    refine (hψ k).insertionSign_eq ht (hA k) (hm k) hK₀ hd hC hτ hs hP (hL k) (NNReal.coe_pos.2 hc)
      (hLc k) (hzw k).1 (hzw k).2 (hz1 k) ?_ (memLp_top_deformationPotential
        (fun i => (hBsol k).isConnection i |>.1.continuous) hN hK) (hz2 k)
    have h1 : (4 * (c * sliceBound P K₀ * η) : ℝ) ≤ 1 := by exact_mod_cast hη'
    have h2 : (c : ℝ) * (sliceBound P K₀ * ‖(z k).1‖) ≤ c * (sliceBound P K₀ * η) := by
      gcongr
      exact hz1 k
    linarith
  have hinjB : ∀ k j, IsGaugeEquivalent e q (B k) (B j) → ψ k (z k).2 = ψ j (z j).2 → k = j := by
    rintro k j ⟨u, hu, huB⟩ hx
    by_contra hkj
    refine (hsep k j hkj).elim (fun h => ?_) fun h => h _ _ (hz2 k) (hz2 j) hx
    refine (h u hu).not_ge ?_
    have h1 : toForm (gaugeTransform e u (A k) - A j) =
        toForm (gaugeTransform e u (A k) - gaugeTransform e u (B k)) + toForm (B j - A j) := by
      rw [huB]
      funext x
      ext i : 1
      exact (sub_add_sub_cancel _ _ _).symm
    have h2 : eLpNorm (toForm (gaugeTransform e u (A k) - gaugeTransform e u (B k))) 2
        (frameVolume e) = eLpNorm (w k (z k).1) 2 (frameVolume e) := by
      rw [← hBA k]
      refine eLpNorm_congr_norm_ae (ae_of_all _ fun x => ?_)
      rw [norm_toForm_gaugeTransform_sub hu.2.1, toForm_sub, toForm_sub, Pi.sub_apply, Pi.sub_apply,
        norm_sub_rev]
    have hc' : ∀ {A B : Fin 4 → M → ℍ[ℝ]}, IsConnection I q A → IsConnection I q B →
        AEStronglyMeasurable (toForm (A - B)) (frameVolume e) := fun hA hB =>
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
        ((hA.sub hB) i).1.continuous)).aestronglyMeasurable
    rw [h1]
    refine (eLpNorm_add_le (hc' ((hA k).gaugeTransform ht he hu)
      ((hBsol k).isConnection.gaugeTransform ht he hu)) (hc' (hBsol j).isConnection (hA j))
      one_le_two).trans ?_
    rw [h2, hBA, two_mul, ENNReal.coe_add]
    exact add_le_add (hw2 k) (hw2 j)
  choose g hg hgA using hcls
  have hgB := fun k => ((hBnear k).gaugeTransform (hg k)).trans (hgA k)
  rw [insertionCount_eq_sum ht hK₀ hd hC hs hP hτ hN hA₀ (R := Finset.univ)
    (f := fun k => (gaugeTransform e (g k) (B k), ψ k (z k).2))
    (fun k _ => ⟨⟨(hBsol k).gaugeTransform (hg k) ht, hgB k⟩, (hψ k).mem_domain (hz2 k), by
      rw [hC.value_gaugeTransform ht he (hBsol k).isConnection (hg k), hz0, map_zero]⟩)
    fun y hy => ?_]
  · exact Finset.sum_congr rfl fun k _ => (insertionSign_eq_of_isGaugeEquivalent ht hK₀ hd hC hs hP
      hτ hN (hBsol k).isConnection (hbdd k) ((hgB k).exists_norm_le_of_bounded hA₀)
      ⟨g k, hg k, rfl⟩ (hz0 k)).symm.trans (hsign k)
  · obtain ⟨k, _, v, ⟨u, hu, rfl⟩, hv, hyv, h2, h4⟩ := hclose y hy
    have hB' := hy.1.1.gaugeTransform hu ht
    obtain ⟨J, b, u', hJ, hJb, hbu, -, hJS⟩ := (hT k).exists_sliceMap_eq ht hχ hτ (hA k) (hm k) hK₀
      hCT hd hη ((hε k).trans (by exact_mod_cast hεr)) hB'.isLimitSolution
      (isWeakTransform_toForm he hB'.isConnection (hA k) (h2.trans_lt ENNReal.coe_lt_top)) h2 h4
    have h5 : IsGaugeEquivalent e q y.1 (A k + components (w k J)) := by
      refine .trans ⟨u, hu, rfl⟩ (hbu.isGaugeEquivalent ht hB'.isConnection (hA k)
        (hw k J hJ hJS).contMDiff (hJb.symm.trans ?_))
      filter_upwards [(hw k J hJ hJS).ae_eq] with x hx
      rw [hx]
    have h6 : (J, v) = z k := hzu k (J, v) (norm_prod_le_iff.2 ⟨hJ, hv⟩) ((hae k J).2 hJS) (by
      obtain ⟨g, hg, hgA⟩ := h5
      rw [← hgA, ← hyv, hC.value_gaugeTransform ht he hy.1.1.isConnection hg, hy.2.2, map_zero])
    have h7 : J = (z k).1 := congrArg Prod.fst h6
    have h8 : v = (z k).2 := congrArg Prod.snd h6
    rw [h7] at h5
    rw [h8] at hyv
    exact ⟨k, ⟨Finset.mem_univ k, h5.trans ⟨g k, hg k, rfl⟩, hyv⟩, fun j hj =>
      hinjB _ _ (.trans ⟨g j, hg j, rfl⟩ (hj.2.1.symm.trans h5)) (hj.2.2.symm.trans hyv)⟩

end FurtherProofs.PropertyP
