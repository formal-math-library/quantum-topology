/-
Insertions with other indices.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.GeneralPosition
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Number

/-!
# Permutations of insertions

The conditions of insertions have values in complex vector spaces, so the signs and the number of
solutions do not depend on their order.

## Main definition

* `FurtherProofs.PropertyP.Insertions.reindex C σ`: the insertions with other indices.

## Main results

* `FurtherProofs.PropertyP.Insertions.IsAdmissible.reindex`,
  `FurtherProofs.PropertyP.IsInGeneralPosition.reindex`: what is preserved.
* `FurtherProofs.PropertyP.insertionCount_reindex`: the number of solutions.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ} {P : Perturbation (I := I) e q}
  {A A₀ : Fin 4 → M → ℍ[ℝ]} {K₀ : ℝ≥0} {ι ι' κ Φ : Type*}

/-- The same insertions with other indices. -/
def Insertions.reindex (C : Insertions e G ι κ Φ) (σ : ι' ≃ ι) : Insertions e G ι' κ Φ where
  base i := C.base (σ i)
  path i := C.path (σ i)
  region i := C.region (σ i)
  domain i := C.domain (σ i)
  weight i := C.weight (σ i)
  place i := C.place (σ i)

variable [NormedAddCommGroup Φ] [NormedSpace ℂ Φ] {C : Insertions e G ι κ Φ} (σ : ι' ≃ ι)
  {x : ι → M}

theorem Insertions.IsAdmissible.reindex (h : C.IsAdmissible P) : (C.reindex σ).IsAdmissible P where
  isOpen_region _ := h.isOpen_region _
  isOpen_domain _ := h.isOpen_domain _
  domain_subset _ := h.domain_subset _
  disjoint_support _ := h.disjoint_support _
  isTransportWeight _ := h.isTransportWeight _
  point_mem _ := h.point_mem _
  contMDiff_place _ := h.contMDiff_place _

variable [Fintype κ]

omit [NormedSpace ℂ Φ] in
theorem mem_insertionsNear_reindex {z : (Fin 4 → M → ℍ[ℝ]) × (ι → M)} :
    (z.1, z.2 ∘ σ) ∈ insertionsNear he P (C.reindex σ) A₀ ↔ z ∈ insertionsNear he P C A₀ := by
  refine and_congr_right fun _ => and_congr ?_ ?_
  · exact (σ.surjective.forall (p := fun i => z.2 i ∈ C.domain i)).symm
  · exact σ.surjective.injective_comp_right.eq_iff (a := C.value q z.1 z.2) (b := 0)

section Regular

variable [BoundarylessManifold I M]

/-- Families with other indices. -/
private def permute [Finite ι] (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : (ι → V) ≃L[ℝ] (ι' → V) :=
  (LinearEquiv.funCongrLeft ℝ V σ).toContinuousLinearEquiv

variable {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
  {l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}

private theorem isInsertionLinearization_reindex [Finite ι] [FiniteDimensional ℝ Φ] :
    IsInsertionLinearization P (C.reindex σ) A (x ∘ σ) D
      ((permute σ (ℍ[ℝ] × Φ)).toContinuousLinearMap ∘L l) ↔ IsInsertionLinearization P C A x D l :=
  ⟨fun h => ⟨h.isLinearization, fun hJ hw => σ.surjective.injective_comp_right
      (h.eq_derivForm hJ fun i => hw (σ i))⟩,
    fun h => ⟨h.isLinearization, fun hJ hw => congrArg (· ∘ σ) (h.eq_derivForm hJ
      (σ.surjective.forall.2 hw))⟩⟩

variable [Fintype ι] [Fintype ι']

private theorem border_reindex [FiniteDimensional ℝ Φ] :
    border D ((permute σ (ℍ[ℝ] × Φ)).toContinuousLinearMap ∘L l)
      ((C.reindex σ).derivPoints q A (x ∘ σ)) =
        ((ContinuousLinearEquiv.refl ℝ _).prodCongr
          (permute σ (ℍ[ℝ] × Φ))).toContinuousLinearMap ∘L border D l (C.derivPoints q A x) ∘L
            ((ContinuousLinearEquiv.refl ℝ _).prodCongr
              (permute σ ℍ[ℝ]).symm).toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun y => Prod.ext rfl (funext fun i => ?_)
  have h3 : (permute σ ℍ[ℝ]).symm y.2 (σ i) = y.2 i :=
    congrFun ((permute σ ℍ[ℝ]).apply_symm_apply y.2) i
  have h4 : C.derivPoints q A x ((permute σ ℍ[ℝ]).symm y.2) (σ i) =
      (C.reindex σ).derivPoints q A (x ∘ σ) y.2 i := by
    simp only [Insertions.derivPoints, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, h3]
    rfl
  exact congrArg (l y.1 (σ i) + ·) h4.symm

theorem isRegularInsertion_reindex [FiniteDimensional ℂ Φ] :
    IsRegularInsertion he P (C.reindex σ) A (x ∘ σ) ↔ IsRegularInsertion he P C A x := by
  have := FiniteDimensional.complexToReal Φ
  constructor
  · rintro ⟨⟨D, l⟩, hl, hinv⟩
    have h1 : l = (permute σ (ℍ[ℝ] × Φ)).toContinuousLinearMap ∘L
        ((permute σ (ℍ[ℝ] × Φ)).symm.toContinuousLinearMap ∘L l) :=
      ContinuousLinearMap.ext fun J => ((permute σ (ℍ[ℝ] × Φ)).apply_symm_apply (l J)).symm
    dsimp only at hl hinv
    rw [h1, isInsertionLinearization_reindex] at hl
    rw [h1, border_reindex, ContinuousLinearMap.isInvertible_equiv_comp,
      ContinuousLinearMap.isInvertible_comp_equiv] at hinv
    exact ⟨(_, _), hl, hinv⟩
  · rintro ⟨⟨D, l⟩, hl, hinv⟩
    refine ⟨(D, (permute σ (ℍ[ℝ] × Φ)).toContinuousLinearMap ∘L l),
      (isInsertionLinearization_reindex σ).2 hl, ?_⟩
    dsimp only at hinv ⊢
    rwa [border_reindex, ContinuousLinearMap.isInvertible_equiv_comp,
      ContinuousLinearMap.isInvertible_comp_equiv]

section Sign

variable [SigmaCompactSpace M] [T2Space M] [Fintype G] [FiniteDimensional ℂ Φ] (ht : IsTwist e q)
  (hK₀ : IsEmbedded he q K₀) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
  (hC : C.IsAdmissible P) {s : M → ℍ[ℝ]} (hs : IsComplexField he G s) (hP : P.HasCompactDomain)
  {τ : M → ℝ} (hτ : IsExhaustion e τ)

include hK₀ hd hC hP hτ

/-- **The sign of a solution** does not depend on the order of the insertions. -/
theorem insertionSign_reindex (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) :
    insertionSign P (C.reindex σ) A (x ∘ σ) ht hs = insertionSign P C A x ht hs := by
  have := FiniteDimensional.complexToReal Φ
  by_cases h : IsRegularInsertion he P C A x
  · obtain ⟨⟨D, l⟩, hl, hinv⟩ := h
    dsimp only at hl hinv
    have hD : IsAlmostComplex (leftJets ht hs) (leftLp q hs) D := by
      rw [hl.isLinearization.eq hd (isLinearization_sliceDeriv ht hA hm hK₀ hd)]
      exact isAlmostComplex_sliceDeriv hA ht hK₀ hd hP hτ hs hm 0
    have hinv' : (border D ((permute σ (ℍ[ℝ] × Φ)).toContinuousLinearMap ∘L l)
        ((C.reindex σ).derivPoints q A (x ∘ σ))).IsInvertible := by
      rwa [border_reindex, ContinuousLinearMap.isInvertible_equiv_comp,
        ContinuousLinearMap.isInvertible_comp_equiv]
    rw [insertionSign_eq ht hA hm hK₀ hd (hC.reindex σ) hs
        ((isInsertionLinearization_reindex σ).2 hl) hinv' hD,
      insertionSign_eq ht hA hm hK₀ hd hC hs hl hinv hD, border_reindex]
    have h1 : IsComplexIso (valueLeft ι Φ) (valueLeft ι' Φ)
        (permute σ (ℍ[ℝ] × Φ)).toContinuousLinearMap := ⟨⟨_, rfl⟩, rfl⟩
    have h2 : IsComplexIso (pointLeft ι') (pointLeft ι)
        (permute σ ℍ[ℝ]).symm.toContinuousLinearMap := ⟨⟨_, rfl⟩, rfl⟩
    exact complexSign_comp (prodMap_comp_self (leftJets_comp_self ht hs) (pointLeft_comp_self ι))
      (prodMap_comp_self (leftLp_comp_self q hs) (valueLeft_comp_self ι Φ))
        ((isComplexIso_id (leftLp q hs)).prodMap h1)
          ((isComplexIso_id (leftJets (he := he) ht hs)).prodMap h2) hinv (hD.border _ _ _ _)
  · rw [insertionSign, dif_neg (mt (isRegularInsertion_reindex σ).1 h), insertionSign, dif_neg h]

variable {N : ℝ} (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
  (hA₀ : ∃ C, ∀ i x, ‖A₀ i x‖ ≤ C)

include hN hA₀

/-- **The number of solutions** does not depend on the order of the insertions. -/
theorem insertionCount_reindex :
    insertionCount P (C.reindex σ) A₀ ht hs = insertionCount P C A₀ ht hs := by
  let φ : Quotient (insertionSetoid he P C A₀) → Quotient (insertionSetoid he P (C.reindex σ) A₀) :=
    fun c => ⟦⟨(c.out.1.1, c.out.1.2 ∘ σ), (mem_insertionsNear_reindex σ).2 c.out.2⟩⟧
  have hφ : ∀ c, IsGaugeEquivalent e q (φ c).out.1.1 c.out.1.1 ∧ (φ c).out.1.2 = c.out.1.2 ∘ σ :=
    fun c => Quotient.mk_out (s := insertionSetoid he P (C.reindex σ) A₀)
      ⟨(c.out.1.1, c.out.1.2 ∘ σ), (mem_insertionsNear_reindex σ).2 c.out.2⟩
  refine (finsum_eq_of_bijective φ ⟨fun c d hcd => ?_, fun d => ?_⟩ fun c => ?_).symm
  · have h1 := hφ c
    rw [hcd] at h1
    exact Quotient.out_equiv_out.1 ⟨h1.1.symm.trans (hφ d).1,
      σ.surjective.injective_comp_right (h1.2.symm.trans (hφ d).2)⟩
  · have h0 : d.out.1.2 = (d.out.1.2 ∘ σ.symm) ∘ σ := by
      rw [Function.comp_assoc, σ.symm_comp_self, Function.comp_id]
    let z : insertionsNear he P C A₀ := ⟨(d.out.1.1, d.out.1.2 ∘ σ.symm),
      (mem_insertionsNear_reindex σ).1 (by rw [← h0]; exact d.out.2)⟩
    have h1 := Quotient.mk_out (s := insertionSetoid he P C A₀) z
    exact ⟨⟦z⟧, Quotient.out_equiv_out.1 ⟨(hφ _).1.trans h1.1, by
      rw [(hφ _).2, h1.2, ← h0]⟩⟩
  · have h1 := c.out.2
    have h2 := h1.1.1.isConnection
    have h3 := h1.1.2.exists_norm_le_of_bounded hA₀
    rw [← insertionSign_reindex σ ht hK₀ hd hC hs hP hτ h2 (memLp_top_deformationPotential
      (fun i => (h2 i).1.continuous) hN h3.choose_spec), ← (hφ c).2]
    refine (insertionSign_eq_of_isGaugeEquivalent ht hK₀ hd (hC.reindex σ) hs hP hτ hN
      (φ c).out.2.1.1.isConnection ((φ c).out.2.1.2.exists_norm_le_of_bounded hA₀) h3 (hφ c).1
        (φ c).out.2.2.2).symm

end Sign

end Regular

/-- **General position** does not depend on the order of the insertions. -/
theorem IsInGeneralPosition.reindex [BoundarylessManifold I M] [Fintype ι] [Fintype ι']
    {C : Insertions e G ι κ ℂ} (h : IsInGeneralPosition he P C) (σ : ι' ≃ ι) :
    IsInGeneralPosition he P (C.reindex σ) where
  two_mul_card_le {A x J D} hA hb hD hJ := by
    rw [← J.card_map σ.toEmbedding]
    refine h.two_mul_card_le (x := x ∘ σ.symm) hA hb hD fun i hi => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    simpa [Insertions.reindex, Insertions.value] using hJ j hj
  isRegularInsertion {A x D} hA hb hD hx hval hind := by
    have h0 : x = (x ∘ σ.symm) ∘ σ := by
      rw [Function.comp_assoc, σ.symm_comp_self, Function.comp_id]
    rw [h0] at hx hval ⊢
    refine (isRegularInsertion_reindex σ).2 (h.isRegularInsertion hA hb hD
      (σ.surjective.forall.2 hx) (σ.surjective.injective_comp_right hval) ?_)
    rw [hind, Fintype.card_congr σ]

end FurtherProofs.PropertyP
