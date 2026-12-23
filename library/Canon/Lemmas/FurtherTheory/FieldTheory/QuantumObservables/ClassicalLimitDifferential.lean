/-
The classical limit of the differential of quantum observables.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Assembly.ClassicalAlgebra
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.InteractionDerivative
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.ProductLimit
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Derivation
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Shrinking
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Vanishing
import Canon.Lemmas.FurtherTheory.BV.InteractionDifferential
import Canon.Lemmas.FurtherTheory.FieldTheory.QuantumObservables.Algebra

/-!
# The classical limit of the differential

At order zero in `ħ` the differential at a scale is `Q` and the cross terms with the interaction
through the regularised kernel.  These are coderivations of insertions whose values converge to
the inverse pairing applied to the first derivative of the classical interaction.  So along
parametrices that tend to zero they converge to the bracket with the classical interaction, and
the limit of the differential is the differential of the limit.

## Main definitions and results

* `FurtherTheory.QuantumObservables.coevaluationArray`: the arrays that the bracket puts into the
  second factor.
* `FurtherTheory.QuantumObservables.bracketArray_interaction_eq`: these arrays for the classical
  interaction.
* `FurtherTheory.QuantumObservables.tendsto_jetCross`: the limit of the bracket.
* `FurtherTheory.QuantumObservables.isObservableDifferential_limitOf`: the limit of the
  differential.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open TopologicalSpace (Opens)

noncomputable section

universe u

open BVTheory BVTheory.QuantisationOf

namespace FurtherTheory.QuantumObservables

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {T : ClassicalTheory n M} {k l : ℕ}

/-- The array that the inverse pairing makes of a derivative applied to the first places of an
array. -/
def coevaluationArray (δ : M → Fin T.bundle.size → Functional T.bundle k)
    (w : Kernel T.bundle (k + l)) : Kernel T.bundle (1 + l) :=
  fun y γ => ∑ b, T.coevaluation (y (Fin.castAdd l 0)) (γ (Fin.castAdd l 0)) b *
    δ (y (Fin.castAdd l 0)) b (firstSlice (y ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1) w)

variable [IsManifold (𝓡 n) ∞ M] [T2Space M]

omit [MeasurableSpace M] [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- Permuting the places keeps test arrays. -/
theorem isTestKernel_reindex_perm {E : FieldBundle n M} {m : ℕ} {w : Kernel E m}
    (hw : IsTestKernel w) (π : Equiv.Perm (Fin m)) : IsTestKernel (BVTheory.reindex π w) :=
  ⟨hw.1.reindex π, (hw.2.image (f := fun y : Fin m → M => y ∘ (π⁻¹ : Equiv.Perm (Fin m)))
    (continuous_pi fun i => continuous_apply _)).of_isClosed_subset (isClosed_tsupport _)
      fun x hx => ⟨x ∘ π, tsupport_reindex_subset π w hx, funext fun i => by simp⟩⟩

omit [MeasurableSpace M] [IsManifold (𝓡 n) ∞ M] in
/-- A slice of a test array in its first places is a test array. -/
theorem isTestKernel_firstSlice {E : FieldBundle n M} {w : Kernel E (k + l)} (hw : IsTestKernel w)
    (z : Fin l → M) (ρ : Fin l → Fin E.size) : IsTestKernel (BVTheory.firstSlice z ρ w) := by
  have hc : IsCompact ((fun y : Fin (k + l) → M => y ∘ Fin.castAdd l) '' tsupport w) :=
    hw.2.image (continuous_pi fun i => continuous_apply _)
  refine ⟨hw.1.firstSlice z ρ, hc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
    (fun x hx => ⟨Fin.append x z, subset_tsupport _ fun h0 => hx (funext fun α => ?_),
      funext fun i => Fin.append_left x z i⟩) hc.isClosed)⟩
  simp [BVTheory.firstSlice, h0]

omit [MeasurableSpace M] [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- The parity twist keeps test arrays. -/
theorem isTestKernel_degreeTwist {E : FieldBundle n M} {m : ℕ} {w : Kernel E m}
    (hw : IsTestKernel w) (e : ℤ) : IsTestKernel (BVTheory.degreeTwist e w) :=
  ⟨hw.1.degreeTwist e, hw.2.mono fun x hx h0 => hx (funext fun α => by
    simp [BVTheory.degreeTwist, h0])⟩

variable [BorelSpace M] {S₀ : Jet T.bundle} (hS : T.IsClassicalInteraction S₀)
include hS

/-- Where a cut-off is one, the chosen derivative of the interaction is that of the cut-off. -/
theorem firstDerivative_interaction_apply {ψ : M → ℝ} (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ)
    (hψc : HasCompactSupport ψ) {δ : M → Fin T.bundle.size → Functional T.bundle k}
    (hδ : IsFirstDerivative T.density (cutJet ψ S₀ (1 + k)) δ) {x : M}
    (hx : ψ =ᶠ[𝓝 x] 1) (c : Fin T.bundle.size) {v : Kernel T.bundle k} (hv : IsTestKernel v) :
    firstDerivative T.density (S₀ (1 + k)) x c v = δ x c v :=
  (congrFun (congrFun (hS.firstDerivative_cutJet hψ hψc hx k) c) v).symm.trans
    (IsFirstDerivative.apply_eq_apply T.isSmoothPositiveDensity
      (Classical.epsilon_spec ⟨δ, hδ⟩) hδ x c hv)

/-- **The arrays of the bracket with the classical interaction** are those that the inverse
pairing makes of its derivative. -/
theorem bracketArray_interaction_eq (π : Equiv.Perm (Fin (k + l))) {w : Kernel T.bundle (k + l)}
    (hw : IsTestKernel w) :
    bracketArray T.density T.coevaluation (S₀ (1 + k)) π w =
      coevaluationArray (firstDerivative T.density (S₀ (1 + k)))
        (reindex π (degreeTwist 1 w)) := by
  funext y γ
  simp only [bracketArray, coevaluationArray]
  set z := y (Fin.castAdd l 0)
  set c' := γ (Fin.castAdd l 0)
  set r := γ ∘ Fin.natAdd 1
  obtain ⟨ψ, hψ, hψc, hψ1⟩ := exists_cutoff (n := n) (isCompact_singleton (x := z))
  obtain ⟨δ, hδ⟩ := hS.hasSmoothFirstDerivative_cutJet hψ hψc k
  have hobs := hS.isClassicalObservable_cutJet hψ hψc (subset_univ _)
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [T.coevaluation_swap z c' b]
  by_cases hb : T.bundle.degree c' + T.bundle.degree b = 1
  swap
  · simp [T.coevaluation_eq_zero z hb]
  refine congrArg (_ * ·) ?_
  have ht : IsTestKernel (firstSlice (y ∘ Fin.natAdd 1) r (reindex π (degreeTwist 1 w))) :=
    isTestKernel_firstSlice (isTestKernel_reindex_perm (isTestKernel_degreeTwist hw 1) π) _ _
  have hu : IsTestKernel (firstSlice (y ∘ Fin.natAdd 1) r (reindex π w)) :=
    isTestKernel_firstSlice (isTestKernel_reindex_perm hw π) _ _
  have hs : IsTestKernel (fun x α => (-1 : ℝ) ^ (1 + T.bundle.degree c' + T.bundle.degree c' *
      T.bundle.wordDegree r + T.bundle.wordDegree α * T.bundle.wordDegree r) *
      reindex π w (Fin.append x (y ∘ Fin.natAdd 1)) (Fin.append α r) : Kernel T.bundle k) :=
    ⟨contMDiff_pi_space.2 fun α => contMDiff_const.mul (contMDiff_pi_space.1 hu.1 α),
      hu.2.mono fun x hx h0 => hx (funext fun α => by
        simp [show reindex π w (Fin.append x (y ∘ Fin.natAdd 1)) (Fin.append α r) = 0 from
          congrFun h0 α])⟩
  rw [firstDerivative_interaction_apply hS hψ hψc hδ (hψ1 z rfl) b hs,
    firstDerivative_interaction_apply hS hψ hψc hδ (hψ1 z rfl) b ht]
  obtain ⟨hd, hdC, -, hdd⟩ :=
    hδ.mem_observableTerms T.isSmoothPositiveDensity (hobs.coeff (1 + k)) z b
  refine hdd.apply_congr hd hdC.isCompact_distSupport hs.1 ht.1 fun x α hα => ?_
  simp only [firstSlice, reindex, degreeTwist, wordDegree_comp_perm, wordDegree_append]
  rw [one_mul]
  suffices hsign : (-1 : ℝ) ^ (1 + T.bundle.degree c' + T.bundle.degree c' * T.bundle.wordDegree r +
      T.bundle.wordDegree α * T.bundle.wordDegree r) =
        (-1 : ℝ) ^ (T.bundle.wordDegree α + T.bundle.wordDegree r) by
    rw [hsign]
    ring
  refine neg_one_zpow_congr ?_
  rw [show T.bundle.degree c' = 1 - T.bundle.degree b by omega,
    show T.bundle.wordDegree α = -T.bundle.degree b by omega]
  push_cast
  generalize (T.bundle.degree b : ZMod 2) = a
  generalize (T.bundle.wordDegree r : ZMod 2) = e
  revert a e
  decide

variable [SecondCountableTopology M] {G : GaugeFixing T}

section

variable {Φ : ℕ → Parametrix G} {J : ℕ → Series T.bundle} {K : ℕ → Kernel T.bundle 2}

/-- **The cross terms with the interaction converge to the bracket** with the classical
interaction. -/
theorem tendsto_jetCross (h : TendsToZero Φ) (hp : PropagatorsTendToZero Φ)
    (hJ : IsInteractionSequence S₀ Φ J) (hK : ∀ j, IsRegularisedKernel (Φ j) (K j)) {p : ℤ}
    {O : ℕ → Jet T.bundle} {o : Jet T.bundle} (hO : ∀ j, IsClassicalObservable univ p (O j))
    (ho : ∀ l, IsDistribution (o l)) {m : ℕ} {D : Set M} (hD : IsCompact D)
    (hOD : ∀ l ≤ m + 1, ∀ j, distSupport (O j l) ⊆ univ.pi fun _ => D)
    (hoD : ∀ l ≤ m + 1, distSupport (o l) ⊆ univ.pi fun _ => D)
    (hlim : ∀ l ≤ m + 1, ∀ s, IsSmoothKernel s → Tendsto (fun j => O j l s) atTop (𝓝 (o l s)))
    {w : Kernel T.bundle m} (hw : IsTestKernel w) :
    Tendsto (fun j => -jetCross (K j) (J j 0) (O j) m (parity w)) atTop
      (𝓝 (bracketId T.density T.coevaluation S₀ o m w)) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨S, -, hSp, hdiag, -, hSj⟩ := h.exists_proper_support (Φ 0)
  obtain ⟨L, hL, hKL⟩ := exists_isConfinedOver hSp hD
  obtain ⟨_, _, γ, hfam, -, hγ⟩ := h.exists_convergentFlowFamily hp hJ.isRGFlow
  obtain ⟨L', hL', hconf⟩ := hfam.exists_confined (m + 1) hL
  obtain ⟨ψ, hψ, hψc, hψ1⟩ := exists_cutoff (n := n) (hL'.union hD)
  let X : ℕ → Jet T.bundle := fun j => cutJet ψ (J j 0)
  have hX : ∀ j, IsClassicalObservable univ 0 (X j) := fun j =>
    isClassicalObservable_cutJet ((hJ.isInteraction _).isDistribution 0)
      ((hJ.isInteraction _).isSymmetric 0) ((hJ.isInteraction _).isOfDegree 0) hψ hψc
      (subset_univ _)
  -- the cross terms as a coderivation
  have hcoder : ∀ j, jetCross (K j) (J j 0) (O j) m (parity w) =
      coderivation 1 (kernelField (K j) 0 (X j)) (O j) m w := by
    intro j
    have hKd := fun x α => (hK j).apply_of_wordDegree_ne x (α := α)
    have hcut : jetCross (K j) (J j 0) (O j) m (parity w) =
        jetCross (K j) (X j) (O j) m (parity w) := by
      simp only [jetCross, Finset.sum_apply, castFunctional]
      refine Finset.sum_congr rfl fun q _ => ?_
      obtain ⟨⟨a, b⟩, hq⟩ := q
      obtain rfl : a + b = m := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      show crossContract (K j) (J j 0 (1 + a)) (O j (1 + b)) _ =
        crossContract (K j) (X j (1 + a)) (O j (1 + b)) _
      exact (crossContract_mulFunctional_left_of_confined (hK j).1
        (hK j).isProper
        (fun x hx => hKL x ((hK j).tsupport_subset.trans (union_subset hdiag (hSj j)) hx))
        ((hJ.isInteraction _).isDistribution 0 _) ((hJ.isInteraction _).hasProperSupport 0 _)
        (hγ j ▸ hconf (1 + a) (by omega) j 1) ((hO j).isDistribution _)
        ((hO j).hasCompactSupportIn _).isCompact_distSupport (hOD (1 + b) (by omega) j)
        (contMDiff_powerCutoff hψ _)
        (fun x hx => powerCutoff_eventuallyEq_one fun i => hψ1 _ (.inl (hx i trivial)))
        hw.1.parity).symm
    have hV : ∀ a, IsInsertion 1 (kernelField (K j) 0 (X j) a) := fun a => by
      simpa using isInsertion_kernelField (hK j).1 hKd (hK j).projectKernel_eq (hK j).reindex_eq
        (hX j) a
    have hC := coderivation_mem hV (exists_compact_kernelField (hX j)) (hO j)
    rw [hcut, ← onSmooth_apply (jetCross (K j) (X j) (O j) m) hw.1.parity]
    show observableCross (K j) (X j) (O j) m (parity w) = _
    rw [observableCross_comm (hK j).1 (hO j) (hX j),
      observableCross_eq_coderivation (hK j).1 hKd (hK j).projectKernel_eq (hK j).reindex_eq
        (hO j) (hX j)]
    simp only [mul_zero, add_zero, one_mul, zpow_zero, Pi.smul_apply, smul_eq_mul]
    rw [(hC.isOfDegree m).apply_parity (hC.isDistribution m)
      (hC.hasCompactSupportIn m).isCompact_distSupport hw.1, ← mul_assoc, neg_one_zpow_mul_self,
      one_mul]
  simp only [hcoder, coderivation_apply _ _ hw.1, bracketId, Pi.neg_apply, Finset.sum_apply]
  refine (tendsto_finsetSum _ fun q _ => ?_).neg
  obtain ⟨⟨a, b⟩, hq⟩ := q
  obtain rfl : a + b = m := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
  simp only [castFunctional, castKernel_rfl]
  rw [crossId_eq_sum_bracketArray]
  refine tendsto_finsetSum _ fun π _ => ?_
  obtain ⟨δ, hδ, hδl⟩ := h.exists_limitDerivative hp hJ hS.isDistribution hK hψ hψc a
  set u := reindex π (degreeTwist 1 w)
  have hu : IsTestKernel u := isTestKernel_reindex_perm (isTestKernel_degreeTwist hw 1) π
  have heval : ∀ j z c', evalFunctional (kernelField (K j) 0 (X j) a) z c' =
      fieldDerivative (kernelRow (K j) z c') (X j) a := fun j z c' => by
    simp [evalFunctional_kernelField]
  obtain ⟨W, hW⟩ := exists_tendstoSmoothly_applyFirst
    (B := fun j => kernelField (K j) 0 (X j) a) (fun c' => by
      simpa only [heval] using (hδl c').1) hu.1
  have hWe : W = coevaluationArray δ u := by
    funext y γ
    refine tendsto_nhds_unique (hW.tendsto_clm_apply
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 + b) → Fin T.bundle.size => ℝ) γ)
        y) ?_
    refine ((hδl _).2 _ _ (hu.1.firstSlice (y ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1))).congr fun j => ?_
    rw [← heval, evalFunctional, onSmooth_apply _ (hu.1.firstSlice _ _)]
    rfl
  have hoc : IsCompact (distSupport (o (1 + b))) :=
    (isCompact_univ_pi fun _ => hD).of_isClosed_subset (isClosed_distSupport _)
      (hoD (1 + b) (by omega))
  -- the array of the interaction is smooth and is the limit near the support
  set A := coevaluationArray (firstDerivative T.density (S₀ (1 + a))) u with hA
  have hnear : ∀ y : Fin (1 + b) → M, ψ =ᶠ[𝓝 (y (Fin.castAdd b 0))] 1 →
      A =ᶠ[𝓝 y] coevaluationArray δ u := fun y hy => by
    filter_upwards [((continuous_apply (Fin.castAdd b 0)).tendsto y).eventually hy.eventually_nhds]
      with x hx
    funext γ
    refine Finset.sum_congr rfl fun c _ => congrArg (_ * ·) ?_
    exact firstDerivative_interaction_apply hS hψ hψc hδ hx c (isTestKernel_firstSlice hu _ _)
  have hAs : IsSmoothKernel A := by
    rw [hA, ← bracketArray_interaction_eq hS π hw]
    exact hS.isSmoothKernel_bracketArray π hw.1
  have hAW : o (1 + b) A = o (1 + b) W :=
    (ho _).apply_congr hoc hAs hW.2.1 fun y hy => hWe ▸ hnear y
      (hψ1 _ (.inr (hoD (1 + b) (by omega) hy _ trivial)))
  rw [bracketArray_interaction_eq hS π hw, ← hA, hAW]
  simp only [coderivationArray, castKernel_rfl]
  exact tendsto_apply_of_tendstoSmoothly (fun j => (hO j).isDistribution _) (ho _)
    (isCompact_univ_pi fun _ => hD) (hOD (1 + b) (by omega)) (hoD (1 + b) (by omega))
    (hlim (1 + b) (by omega)) hW

end

variable (I : QuantisationOf G S₀)

/-- **The classical limit of the differential is the differential of the classical limit.** -/
theorem isObservableDifferential_limitOf
    (hwithin : ∀ W : Set (Fin 2 → M), IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
    (hdiff : ∀ (U : Opens M) p (O : QuantumSeries G), I.IsObservable U p O.family →
      ∃ R : QuantumSeries G, I.IsObservable U (p + 1) R.family ∧
      I.IsObservableDifferential O.family R.family)
    {U : Opens M} {p : ℤ} {O : QuantumSeries G} (hO : I.IsObservable U p O.family) :
    T.IsDifferentialFor S₀ (I.limitOf O) (I.limitOf (I.differentialOf O)) := by
  classical
  have hlim : ∀ (U : Opens M) p (O : QuantumSeries G), I.IsObservable U p O.family →
      ∃ o, IsClassicalObservable (U : Set M) p o ∧ I.IsClassicalLimit O.family o :=
    fun U p O hO => I.exists_isClassicalLimit hwithin U.isOpen hO
  obtain ⟨hR, hspec⟩ := differentialOf_spec I exists_isRegularisedKernel hdiff hO
  obtain ⟨ho, hl⟩ := I.limitOf_spec hlim hO
  obtain ⟨-, hl'⟩ := I.limitOf_spec hlim hR
  have hP : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P ∧
      tsupport P ⊆ distSupport Φ.1 ∪ distSupport Ψ.1 := fun Φ Ψ =>
    let ⟨P, hP⟩ := exists_isPropagatorDifference Φ Ψ
    ⟨P, hP, hP.tsupport_subset⟩
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  intro m w hw
  obtain ⟨Φ, hΦ, hΦp⟩ := exists_tendsToZero_parametrices G
  choose C _ hC W C' hW hC' hs using fun l : Fin (m + 2) =>
    I.hasSupportsOverCompacts_singleton hP hwithin U.isOpen hO (0, (l : ℕ))
  choose C₀ _ hC₀ hs₀ using fun l : Fin (m + 2) => ho.hasCompactSupportIn l
  set D := (⋃ l, C l) ∪ ⋃ l, C₀ l
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (eventually_all.2 fun l : Fin (m + 2) => hΦ (W l) (C' l) (hW l) (hC' l))
  have hΨ := hΦ.comp (tendsto_add_atTop_nat N)
  have hΨp := hΦp.comp (tendsto_add_atTop_nat N)
  set Ψ : ℕ → Parametrix G := fun j => Φ (j + N)
  choose K hK using fun j => exists_isRegularisedKernel (Ψ j)
  have hsm := fun k => (hl.tendsto_of_isSmoothKernel hP hwithin U.isOpen hO ho hΨ hΨp k).2
  have hterm : ∀ j, IsClassicalObservable univ p (O.family (Ψ j) 0) := fun j =>
    ⟨hO.isDistribution _ 0, hO.isSymmetric _ 0, hO.isOfDegree _ 0, hO.hasCompactSupportIn _ 0⟩
  have hcross := tendsto_jetCross hS hΨ hΨp (I.isInteractionSequence hΨ hΨp) hK hterm
    ho.isDistribution
    ((isCompact_iUnion hC).union (isCompact_iUnion hC₀))
    (fun l hl j => (hs ⟨l, by omega⟩ O rfl _ (hN (j + N) (Nat.le_add_left N j) _)).trans
      (pi_mono fun _ _ => (subset_iUnion C _).trans subset_union_left))
    (fun l hl => (hs₀ ⟨l, by omega⟩).trans
      (pi_mono fun _ _ => (subset_iUnion C₀ _).trans subset_union_right))
    (fun l _ => hsm l) hw
  have hop : Tendsto (fun j => opDerivation T.differential (O.family (Ψ j) 0 m) w) atTop
      (𝓝 (opDerivation T.differential (I.limitOf O m) w)) :=
    tendsto_finsetSum _ fun i _ => hsm m _
      (T.isEllipticComplex.isFieldOperator.isSmoothKernel_applyAt 1 i hw.1.parity)
  refine tendsto_nhds_unique (hl' Ψ hΨ hΨp m w hw) ((hop.add hcross).congr fun j => ?_)
  rw [hspec (Ψ j) (K j) (hK j) 0 m w hw]
  simp [regularisedBracket, seriesCross, hbarShift]

end FurtherTheory.QuantumObservables
