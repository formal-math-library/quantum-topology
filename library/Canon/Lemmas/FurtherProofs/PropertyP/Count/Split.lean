/-
Insertions whose points lie in one of two parts of a domain.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Congruence

/-!
# Partition of a domain

If the points of one insertion lie in one of two disjoint parts of its domain, then the number of
solutions is the sum of the numbers for the two parts.

## Main results

* `FurtherProofs.PropertyP.Insertions.IsAdmissible.domain`,
  `FurtherProofs.PropertyP.IsInGeneralPosition.domain`: insertions with smaller domains.
* `FurtherProofs.PropertyP.insertionCount_eq_add`: the number of solutions.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ} {P : Perturbation (I := I) e q}
  {A₀ : Fin 4 → M → ℍ[ℝ]} {K₀ : ℝ≥0} {ι κ Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  {C : Insertions e G ι κ Φ} {D : ι → Set M}

theorem Insertions.IsAdmissible.domain (hC : C.IsAdmissible P) (hDo : ∀ i, IsOpen (D i))
    (hD : ∀ i, D i ⊆ C.domain i) : IsAdmissible { C with domain := D } P :=
  ⟨hC.isOpen_region, hDo, fun i => (hD i).trans (hC.domain_subset i), hC.disjoint_support,
    hC.isTransportWeight, hC.point_mem, hC.contMDiff_place⟩

variable [BoundarylessManifold I M] [Fintype ι] [Fintype κ]

theorem IsInGeneralPosition.domain {C : Insertions e G ι κ ℂ} (h : IsInGeneralPosition he P C)
    (hD : ∀ i, D i ⊆ C.domain i) : IsInGeneralPosition he P { C with domain := D } where
  two_mul_card_le hA hb hl hJ :=
    h.two_mul_card_le hA hb hl fun i hi => ⟨hD i (hJ i hi).1, (hJ i hi).2⟩
  isRegularInsertion hA hb hl hx hval hind := by
    obtain ⟨p, hp, hinv⟩ := h.isRegularInsertion hA hb hl (fun i => hD i (hx i)) hval hind
    exact ⟨p, ⟨hp.isLinearization, hp.eq_derivForm⟩, hinv⟩

variable [SigmaCompactSpace M] [T2Space M] [Fintype G] [FiniteDimensional ℂ Φ] (ht : IsTwist e q)
  (hK₀ : IsEmbedded he q K₀) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
  (hC : C.IsAdmissible P) {s : M → ℍ[ℝ]} (hs : IsComplexField he G s) (hP : P.HasCompactDomain)
  {τ : M → ℝ} (hτ : IsExhaustion e τ) {N : ℝ} (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
  (hA₀ : ∃ C, ∀ i x, ‖A₀ i x‖ ≤ C)

include hK₀ hd hC hP hτ hN hA₀

open scoped Classical in
/-- The number of solutions with points in a part of the domains. -/
private theorem insertionCount_domain [Fintype (Quotient (insertionSetoid he P C A₀))]
    (hDo : ∀ i, IsOpen (D i)) (hD : ∀ i, D i ⊆ C.domain i) :
    insertionCount P { C with domain := D } A₀ ht hs =
      ∑ c : Quotient (insertionSetoid he P C A₀) with ∀ i, c.out.1.2 i ∈ D i,
        insertionSign P C c.out.1.1 c.out.1.2 ht hs := by
  have hC' := hC.domain hDo hD
  refine (insertionCount_eq_sum ht hK₀ hd hC' hs hP hτ hN hA₀
    (R := {c : Quotient (insertionSetoid he P C A₀) | ∀ i, c.out.1.2 i ∈ D i})
    (f := fun c => c.out.1) (fun c hc => ⟨c.out.2.1, (Finset.mem_filter.1 hc).2, c.out.2.2.2⟩)
    fun z hz => ?_).trans (Finset.sum_congr rfl fun c hc => ?_)
  · let y : insertionsNear he P C A₀ := ⟨z, hz.1, fun i => hD i (hz.2.1 i), hz.2.2⟩
    have h1 := Quotient.mk_out (s := insertionSetoid he P C A₀) y
    refine ⟨⟦y⟧, ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => ?_⟩, h1.1.symm, h1.2.symm⟩,
      fun c hc => ?_⟩
    · rw [h1.2]
      exact hz.2.1 i
    · exact Quotient.out_equiv_out.1 ⟨hc.2.1.symm.trans h1.1.symm, hc.2.2.symm.trans h1.2.symm⟩
  · have h1 := c.out.2
    have h2 := h1.1.1.isConnection
    refine insertionSign_eq_of_isTurn ht h2 (memLp_top_deformationPotential
      (fun i => (h2 i).1.continuous) hN (h1.1.2.exists_norm_le_of_bounded hA₀).choose_spec) hK₀ hd
        hC hC' hs hP hτ (L := .refl ℝ _) ⟨?_, fun _ => rfl, fun _ _ => rfl⟩ h1.2.1
          (Finset.mem_filter.1 hc).2
    exact zero_lt_one.trans_eq (LinearMap.det_id (A := ℝ) (M := ι → ℍ[ℝ] × Φ)).symm

/-- **The number of solutions** is the sum of the numbers with points in two parts of a domain. -/
theorem insertionCount_eq_add [DecidableEq ι] [Finite (Quotient (insertionSetoid he P C A₀))]
    {i : ι} {V₁ V₂ : Set M} (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂) (hV : Disjoint V₁ V₂)
    (hVC : V₁ ∪ V₂ ⊆ C.domain i) (h0 : ∀ x ∈ C.domain i, C.place i x = 0 → x ∈ V₁ ∪ V₂) :
    insertionCount P C A₀ ht hs =
      insertionCount P { C with domain := update C.domain i V₁ } A₀ ht hs +
        insertionCount P { C with domain := update C.domain i V₂ } A₀ ht hs := by
  classical
  have := Fintype.ofFinite (Quotient (insertionSetoid he P C A₀))
  have key : ∀ {V}, IsOpen V → V ⊆ C.domain i →
      insertionCount P { C with domain := update C.domain i V } A₀ ht hs =
        ∑ c : Quotient (insertionSetoid he P C A₀) with c.out.1.2 i ∈ V,
          insertionSign P C c.out.1.1 c.out.1.2 ht hs := fun {V} hVo hVi => by
    rw [insertionCount_domain ht hK₀ hd hC hs hP hτ hN hA₀]
    · refine Finset.sum_congr (Finset.filter_congr fun c _ => ⟨fun h => by simpa using h i,
        fun h j => ?_⟩) fun _ _ => rfl
      rcases eq_or_ne j i with rfl | hj
      · simpa using h
      · simpa [hj] using c.out.2.2.1 j
    · intro j
      rcases eq_or_ne j i with rfl | hj
      · simpa using hVo
      · simpa [hj] using hC.isOpen_domain j
    · intro j
      rcases eq_or_ne j i with rfl | hj
      · simpa using hVi
      · simp [hj]
  rw [key hV₁ (subset_union_left.trans hVC), key hV₂ (subset_union_right.trans hVC),
    insertionCount, finsum_eq_sum_of_fintype, ← Finset.sum_filter_add_sum_filter_not _ fun c =>
      c.out.1.2 i ∈ V₁]
  refine congrArg _ (Finset.sum_congr (Finset.filter_congr fun c _ => ⟨fun h => ?_, fun h h' =>
    hV.notMem_of_mem_left h' h⟩) fun _ _ => rfl)
  exact (h0 _ (c.out.2.2.1 i) (congrArg Prod.snd (congrFun c.out.2.2.2 i))).resolve_left h

end FurtherProofs.PropertyP
