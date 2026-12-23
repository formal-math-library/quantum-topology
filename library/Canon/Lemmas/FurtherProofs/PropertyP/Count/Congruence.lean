/-
Insertions with the same solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.GeneralPosition
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.KernelExtension

/-!
# Comparison of insertions

Let the conditions of two families of insertions hold for the same solutions and points, and let
their derivatives there differ by operators which preserve the orientation.  Then the two numbers of
solutions agree.

## Main definitions

* `FurtherProofs.PropertyP.Insertions.IsTurn he A x C C' q L`: the derivatives of the conditions
  at the connection `A` and the points `x` differ by `L`.
* `FurtherProofs.PropertyP.Insertions.IsSimilar he C C' q`: they differ in this way at all
  solutions of the conditions.

## Main results

* `FurtherProofs.PropertyP.insertionCount_congr`: the numbers agree.
* `FurtherProofs.PropertyP.Insertions.IsSimilar.isInGeneralPosition`: general position.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ} {P : Perturbation (I := I) e q}
  {A A₀ : Fin 4 → M → ℍ[ℝ]} {K₀ : ℝ≥0}
  {ι κ κ' Φ : Type*} [Fintype κ] [Fintype κ'] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  {x : ι → M}

variable (he A x) in
/-- The isomorphism `L`, which preserves the orientation, carries the derivatives of the conditions
`C` to those of the conditions `C'`. -/
structure Insertions.IsTurn (C : Insertions e G ι κ Φ) (C' : Insertions e G ι κ' Φ) (q : G → ℍ[ℝ])
    (L : (ι → ℍ[ℝ] × Φ) ≃L[ℝ] ι → ℍ[ℝ] × Φ) : Prop where
  det_pos : 0 < LinearMap.det (L : (ι → ℍ[ℝ] × Φ) →L[ℝ] ι → ℍ[ℝ] × Φ).toLinearMap
  derivPoints_eq (ξ : ι → ℍ[ℝ]) : C'.derivPoints q A x ξ = L (C.derivPoints q A x ξ)
  derivForm_eq {J : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace} :
    (∀ i, HasValueOn J (C.region i) w) → (∀ i, HasValueOn J (C'.region i) w) →
      C'.derivForm q A (components w) x = L (C.derivForm q A (components w) x)

variable (he) in
/-- The conditions `C` and `C'` hold for the same connections and points, and there their
derivatives differ by isomorphisms which preserve the orientation. -/
structure Insertions.IsSimilar (C : Insertions e G ι κ Φ) (C' : Insertions e G ι κ' Φ)
    (q : G → ℍ[ℝ]) : Prop where
  mem_and_eq_zero_iff {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A) (x : ι → M) (i : ι) :
    x i ∈ C'.domain i ∧ C'.value q A x i = 0 ↔ x i ∈ C.domain i ∧ C.value q A x i = 0
  exists_isTurn {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A) {x : ι → M} :
    (∀ i, x i ∈ C.domain i) → C.value q A x = 0 → ∃ L, C.IsTurn he A x C' q L

variable {C : Insertions e G ι κ Φ} {C' : Insertions e G ι κ' Φ}
  {L : (ι → ℍ[ℝ] × Φ) ≃L[ℝ] ι → ℍ[ℝ] × Φ}

theorem Insertions.IsSimilar.value_eq_zero_iff (h : C.IsSimilar he C' q) (hA : IsConnection I q A)
    (x : ι → M) : (∀ i, x i ∈ C'.domain i) ∧ C'.value q A x = 0 ↔
      (∀ i, x i ∈ C.domain i) ∧ C.value q A x = 0 := by
  simp only [funext_iff, ← forall_and]
  exact forall_congr' fun i => h.mem_and_eq_zero_iff hA x i

theorem Insertions.IsSimilar.trans {κ'' : Type*} [Fintype κ''] {C'' : Insertions e G ι κ'' Φ}
    (h : C.IsSimilar he C' q) (h' : C'.IsSimilar he C'' q)
    (hr : ∀ i, C'.region i ⊆ C''.region i) : C.IsSimilar he C'' q where
  mem_and_eq_zero_iff hA x i :=
    (h'.mem_and_eq_zero_iff hA x i).trans (h.mem_and_eq_zero_iff hA x i)
  exists_isTurn {A} hA {x} hx hval := by
    obtain ⟨L, hL⟩ := h.exists_isTurn hA hx hval
    obtain ⟨hx', hval'⟩ := (h.value_eq_zero_iff hA x).2 ⟨hx, hval⟩
    obtain ⟨L', hL'⟩ := h'.exists_isTurn hA hx' hval'
    refine ⟨L.trans L', ?_, fun ξ => ?_, fun {J w} hw hw'' => ?_⟩
    · have h1 : ((L.trans L' : (ι → ℍ[ℝ] × Φ) ≃L[ℝ] ι → ℍ[ℝ] × Φ) :
          (ι → ℍ[ℝ] × Φ) →L[ℝ] ι → ℍ[ℝ] × Φ).toLinearMap =
            (L' : (ι → ℍ[ℝ] × Φ) →L[ℝ] ι → ℍ[ℝ] × Φ).toLinearMap ∘ₗ
              (L : (ι → ℍ[ℝ] × Φ) →L[ℝ] ι → ℍ[ℝ] × Φ).toLinearMap := rfl
      rw [h1, LinearMap.det_comp]
      exact mul_pos hL'.det_pos hL.det_pos
    · rw [hL'.derivPoints_eq, hL.derivPoints_eq]
      rfl
    · have h1 : ∀ i, HasValueOn J (C'.region i) w := fun i => ⟨(hw'' i).1.mono (hr i),
        ae_restrict_of_ae_restrict_of_subset (hr i) (hw'' i).2⟩
      rw [hL'.derivForm_eq h1 hw'', hL.derivForm_eq hw h1]
      rfl

theorem Insertions.IsTurn.symm (h : C.IsTurn he A x C' q L) : C'.IsTurn he A x C q L.symm where
  det_pos := by
    have h1 := L.toLinearEquiv.det_symm_mul_det
    exact pos_of_mul_pos_left (h1 ▸ one_pos) h.det_pos.le
  derivPoints_eq ξ := by rw [h.derivPoints_eq, L.symm_apply_apply]
  derivForm_eq hw hw' := by rw [h.derivForm_eq hw' hw, L.symm_apply_apply]

section Comparison

variable [SigmaCompactSpace M] [T2Space M] [Fintype G]
  {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
  {l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}
  (ht : IsTwist e q) (hA : IsConnection I q A)
  (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (hK₀ : IsEmbedded he q K₀)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
  (hC : C.IsAdmissible P) (hC' : C'.IsAdmissible P)

include ht hA hm hK₀ hd hC hC'

/-- The linearised conditions are carried along. -/
theorem IsInsertionLinearization.turn (h : IsInsertionLinearization P C A x D l)
    (hL : C.IsTurn he A x C' q L) (hx : ∀ i, x i ∈ C'.domain i) :
    IsInsertionLinearization P C' A x D (L ∘L l) := by
  have := isOpenPosMeasure_frameVolume he
  refine ⟨h.isLinearization, fun {J w'} hJ hw' => ?_⟩
  obtain ⟨w, hw⟩ := exists_isKernelValue_of_isLinearization ht hA hm hK₀ hd h.isLinearization
    ((isOpen_iUnion hC.isOpen_region).union (isOpen_iUnion hC'.isOpen_region))
    (disjoint_union_left.2 ⟨disjoint_iUnion_left.2 hC.disjoint_support,
      disjoint_iUnion_left.2 hC'.disjoint_support⟩) hJ
  have key : ∀ {O : Set M}, IsOpen O → O ⊆ (⋃ i, C.region i) ∪ ⋃ i, C'.region i →
      HasValueOn J O w := fun hO h => by
    refine ⟨hw.contMDiffOn.continuousOn.mono h, (ae_restrict_iff' hO.measurableSet).2 ?_⟩
    filter_upwards [hw.ae_eq] with x hx hxi
    rw [hx (h hxi)]
  have h1 : ∀ i, HasValueOn J (C.region i) w := fun i =>
    key (hC.isOpen_region i) (subset_union_of_subset_left (subset_iUnion C.region i) _)
  have h2 : ∀ i, HasValueOn J (C'.region i) w := fun i =>
    key (hC'.isOpen_region i) (subset_union_of_subset_right (subset_iUnion C'.region i) _)
  have h3 : ∀ {w : M → FormSpace} {i}, HasValueOn J (C'.region i) w → ∀ j,
      ContinuousOn (components w j) (C'.region i) := fun h j =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) j).continuous.comp_continuousOn h.1
  have h4 := hC'.derivForm_add_smul hA (fun i => hC'.domain_subset i (hx i))
    (a := components w) (b := components w) (c := components w') (fun i => h3 (h2 i))
    (fun i => h3 (h2 i)) 0 fun i j y hy => by
      have h5 : EqOn w' w (C'.region i) := Measure.eqOn_open_of_ae_eq (μ := frameVolume e)
        ((hw' i).2.symm.trans (h2 i).2) (hC'.isOpen_region i) (hw' i).1 (h2 i).1
      rw [zero_smul, add_zero]
      exact congrArg (fun a : FormSpace => a j) (h5 hy)
  rw [h4, zero_smul, add_zero, ContinuousLinearMap.comp_apply, h.eq_derivForm hJ h1,
    hL.derivForm_eq h1 h2]
  rfl

variable [Fintype ι] [FiniteDimensional ℂ Φ] {s : M → ℍ[ℝ]} (hs : IsComplexField he G s)
  (hP : P.HasCompactDomain) {τ : M → ℝ} (hτ : IsExhaustion e τ)

include hP hτ

/-- The sign of a regular solution is the same for both conditions. -/
theorem IsRegularInsertion.turn (h : IsRegularInsertion he P C A x) (hL : C.IsTurn he A x C' q L)
    (hx : ∀ i, x i ∈ C'.domain i) : IsRegularInsertion he P C' A x ∧
      insertionSign P C' A x ht hs = insertionSign P C A x ht hs := by
  obtain ⟨⟨D, l⟩, hl, hinv⟩ := h
  dsimp only at hl hinv
  have hl' := hl.turn ht hA hm hK₀ hd hC hC' hL hx
  have hD : IsAlmostComplex (leftJets ht hs) (leftLp q hs) D := by
    rw [hl.isLinearization.eq hd (isLinearization_sliceDeriv ht hA hm hK₀ hd)]
    exact isAlmostComplex_sliceDeriv hA ht hK₀ hd hP hτ hs hm 0
  have hp : C'.derivPoints q A x = L ∘L C.derivPoints q A x :=
    ContinuousLinearMap.ext hL.derivPoints_eq
  have hb : border D (L ∘L l) (C'.derivPoints q A x) =
      ContinuousLinearMap.prodMap (.id ℝ _) L ∘L border D l (C.derivPoints q A x) := by
    rw [hp]
    exact ContinuousLinearMap.ext fun y => by simp
  have hinv' : (border D (L ∘L l) (C'.derivPoints q A x)).IsInvertible := by
    rw [hb]
    exact ((isComplexIso_id (leftLp q hs)).isInvertible.prodMap ⟨L, rfl⟩).comp hinv
  refine ⟨⟨(_, _), hl', hinv'⟩, ?_⟩
  rw [insertionSign_eq ht hA hm hK₀ hd hC' hs hl' hinv' hD,
    insertionSign_eq ht hA hm hK₀ hd hC hs hl hinv hD, hp,
    complexSign_border_comp (leftJets_comp_self ht hs) (leftLp_comp_self q hs)
      (pointLeft_comp_self ι) (valueLeft_comp_self ι Φ) hinv hD ⟨L, rfl⟩,
    sign_pos hL.det_pos, SignType.coe_one, mul_one]

/-- **The sign of a solution** is the same for both conditions. -/
theorem insertionSign_eq_of_isTurn (hL : C.IsTurn he A x C' q L) (hx : ∀ i, x i ∈ C.domain i)
    (hx' : ∀ i, x i ∈ C'.domain i) :
    insertionSign P C' A x ht hs = insertionSign P C A x ht hs := by
  by_cases h : IsRegularInsertion he P C A x
  · exact (h.turn ht hA hm hK₀ hd hC hC' hs hP hτ hL hx').2
  · have h' : ¬IsRegularInsertion he P C' A x := fun h' =>
      h (h'.turn ht hA hm hK₀ hd hC' hC hs hP hτ hL.symm hx).1
    rw [insertionSign, dif_neg h', insertionSign, dif_neg h]

variable {N : ℝ} (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)

include hN

omit hA hm in
/-- **The number of solutions** is the same for both conditions. -/
theorem insertionCount_congr (hA₀ : ∃ C, ∀ i x, ‖A₀ i x‖ ≤ C) (h : C.IsSimilar he C' q) :
    insertionCount P C' A₀ ht hs = insertionCount P C A₀ ht hs := by
  have hmem : ∀ {z}, z ∈ insertionsNear he P C' A₀ ↔ z ∈ insertionsNear he P C A₀ := fun {z} =>
    and_congr_right fun hz => h.value_eq_zero_iff hz.1.isConnection z.2
  let φ : Quotient (insertionSetoid he P C' A₀) → Quotient (insertionSetoid he P C A₀) := fun c =>
    ⟦⟨c.out.1, hmem.1 c.out.2⟩⟧
  have hφ : ∀ c, IsGaugeEquivalent e q c.out.1.1 (φ c).out.1.1 ∧ c.out.1.2 = (φ c).out.1.2 :=
    fun c => by
      have h1 := Quotient.mk_out (s := insertionSetoid he P C A₀) ⟨c.out.1, hmem.1 c.out.2⟩
      exact ⟨h1.1.symm, h1.2.symm⟩
  refine finsum_eq_of_bijective φ ⟨fun c d hcd => ?_, fun d => ?_⟩ fun c => ?_
  · have h1 := hφ c
    rw [hcd] at h1
    exact Quotient.out_equiv_out.1 ⟨h1.1.trans (hφ d).1.symm, h1.2.trans (hφ d).2.symm⟩
  · have h1 := Quotient.mk_out (s := insertionSetoid he P C' A₀) ⟨d.out.1, hmem.2 d.out.2⟩
    exact ⟨_, Quotient.out_equiv_out.1 ⟨(hφ _).1.symm.trans h1.1, (hφ _).2.symm.trans h1.2⟩⟩
  · have h1 := c.out.2
    have h2 := hmem.1 h1
    have h3 := h1.1.2.exists_norm_le_of_bounded hA₀
    have h4 := h1.1.1.isConnection
    obtain ⟨L, hL⟩ := h.exists_isTurn h4 h2.2.1 h2.2.2
    rw [insertionSign_eq_of_isTurn ht h4 (memLp_top_deformationPotential
      (fun i => (h4 i).1.continuous) hN h3.choose_spec) hK₀ hd hC hC' hs hP hτ hL h2.2.1 h1.2.1,
      ← (hφ c).2]
    exact insertionSign_eq_of_isGaugeEquivalent ht hK₀ hd hC hs hP hτ hN h4 h3
      ((φ c).out.2.1.2.exists_norm_le_of_bounded hA₀) (hφ c).1 h2.2.2

end Comparison

/-- **General position** only depends on the solutions of the conditions. -/
theorem Insertions.IsSimilar.isInGeneralPosition [SigmaCompactSpace M] [T2Space M] [Fintype G]
    [Fintype ι] {C : Insertions e G ι κ ℂ} {C' : Insertions e G ι κ' ℂ} (h : C.IsSimilar he C' q)
    (ht : IsTwist e q) (hK₀ : IsEmbedded he q K₀)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (hC : C.IsAdmissible P)
    (hC' : C'.IsAdmissible P) {s : M → ℍ[ℝ]} (hs : IsComplexField he G s) (hP : P.HasCompactDomain)
    {τ : M → ℝ} (hτ : IsExhaustion e τ) {N : ℝ} (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (hG : IsInGeneralPosition he P C) : IsInGeneralPosition he P C' where
  two_mul_card_le hA hb hD hJ := hG.two_mul_card_le hA hb hD fun i hi =>
    (h.mem_and_eq_zero_iff hA.isConnection _ i).1 (hJ i hi)
  isRegularInsertion {A x D} hA hb hD hx hval hind := by
    obtain ⟨h1, h2⟩ := (h.value_eq_zero_iff hA.isConnection x).1 ⟨hx, hval⟩
    obtain ⟨L, hL⟩ := h.exists_isTurn hA.isConnection h1 h2
    exact ((hG.isRegularInsertion hA hb hD h1 h2 hind).turn ht hA.isConnection
      (memLp_top_deformationPotential (fun i => (hA.isConnection i).1.continuous) hN hb.choose_spec)
        hK₀ hd hC hC' hs hP hτ hL hx).1

end FurtherProofs.PropertyP
