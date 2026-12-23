import Canon.Lemmas.Checks.Surface.EssentialCurve
import Canon.Lemmas.Checks.Surface.Proofs.FiniteMarking
import Canon.Lemmas.Checks.Surface.Proofs.KeptCurve
import Canon.Lemmas.Surface.ContractibleCurveDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PeriodicCurve

/-!
# Essential curves and discs with marked points

`Canon.SimpleClosedCurve.IsEssentialRel` asks that every disc bounded by a smooth curve contain at
least two marked points. `Surface.IsEssentialCurveSystem` asks that the curve be neither
contractible nor peripheral off the marked points. On a closed surface with finitely many marked
points the two agree.

## Main result

* `Published.Links.PseudoAnosov.isEssentialCurveSystem_range_iff`
-/

noncomputable section

open Set Function Topology Surface
open scoped Manifold ContDiff

namespace Published.Links.PseudoAnosov

section Embedding

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {S X : Type*} [TopologicalSpace S] [ChartedSpace H S] [TopologicalSpace X] [ChartedSpace H' X]
  {Q : Set S} {P : Set X}

/-- An embedding that identifies the interiors less the marked points identifies the essential
systems. -/
theorem isEssentialCurveSystem_image_iff {j : S → X} (hj : IsEmbedding j)
    (hr : j '' (I.interior S \ Q) = J.interior X \ P) {C : Set S} :
    IsEssentialCurveSystem J P (j '' C) ↔ IsEssentialCurveSystem I Q C := by
  let e : ↥(I.interior S \ Q) ≃ₜ ↥(J.interior X \ P) :=
    (hj.comp .subtypeVal).toHomeomorph.trans (Homeomorph.setCongr (by
      rw [range_comp, Subtype.range_coe, hr]))
  have hval : ∀ s, j '' (Subtype.val '' s) = Subtype.val '' (e '' s) := fun s => by
    simp only [image_image]
    rfl
  have hess : ∀ c, (IsSimpleClosedCurve (e '' c) ∧ ¬ IsContractibleCurve (e '' c) ∧
      ¬ IsPeripheralLoop (e '' c)) ↔
        IsSimpleClosedCurve c ∧ ¬ IsContractibleCurve c ∧ ¬ IsPeripheralLoop c := fun c => by
    rw [isSimpleClosedCurve_image_homeomorph, CurveSystem.isContractibleCurve_image_homeomorph_iff,
      EssentialCurve.isPeripheralLoop_image_homeomorph_iff]
  have hsymm : ∀ s, e '' (e.symm '' s) = s := e.toEquiv.image_symm_image
  constructor
  · rintro ⟨n, c, hc, hd, hC, hne⟩
    refine ⟨n, fun i => e.symm '' c i, fun i => ?_,
      fun i k hik => (disjoint_image_iff e.symm.injective).2 (hd hik),
      hj.injective.image_injective ?_, hne.of_image⟩
    · rw [← hess, hsymm]
      exact hc i
    · rw [hC, image_iUnion]
      refine iUnion_congr fun i => ?_
      rw [hval, hsymm]
  · rintro ⟨n, c, hc, hd, rfl, hne⟩
    refine ⟨n, fun i => e '' c i, fun i => (hess _).2 (hc i),
      fun i k hik => (disjoint_image_iff e.injective).2 (hd hik), ?_, hne.image j⟩
    rw [image_iUnion]
    exact iUnion_congr fun i => hval (c i)

end Embedding

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

/-- A smooth curve of a closed surface with finitely many marked points is an essential system by
itself exactly when every disc that it bounds contains at least two marked points. -/
theorem isEssentialCurveSystem_range_iff {P : Set M} (hP : P.Finite)
    (c : Canon.SimpleClosedCurve (𝓡 2) M) :
    IsEssentialCurveSystem (𝓡 2) P c.range ↔ c.IsEssentialRel P := by
  have hint : (𝓡 2).interior M \ P = Pᶜ := by
    rw [ModelWithCorners.interior_eq_univ, compl_eq_univ_sdiff]
  have hbd : (𝓡 2).boundary M = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  have hι : IsOpenEmbedding (Subtype.val : ↥((𝓡 2).interior M \ P) → M) :=
    IsOpen.isOpenEmbedding_subtypeVal (hint ▸ hP.isClosed.isOpen_compl)
  have hr : (range (Subtype.val : ↥((𝓡 2).interior M \ P) → M))ᶜ = P := by
    rw [Subtype.range_coe, hint, compl_compl]
  have him : c.range ⊆ Pᶜ → Subtype.val '' ((↑) ⁻¹' c.range : Set ↥((𝓡 2).interior M \ P)) =
      c.range := fun h => by
    rw [Subtype.image_preimage_coe, hint, inter_eq_right.2 h]
  constructor
  · intro h
    have hcP : c.range ⊆ Pᶜ := hint ▸ h.subset
    obtain ⟨γ, hγ, hγc, -⟩ := exists_circleParam_preimage c hcP
    have hsc : IsSimpleClosedCurve c.range := by
      have := IsSimpleClosedCurve.image ⟨γ, hγ, hγc⟩ IsEmbedding.subtypeVal
      rwa [Subtype.image_preimage_coe, inter_eq_right.2 hcP] at this
    obtain ⟨hnc, hnp⟩ := h.essential_of_isSimpleClosedCurve hsc
    refine ⟨?_, fun f hf hfc hs => ?_, fun f _ _ hf => ?_⟩
    · rw [hbd, union_empty]
      exact disjoint_left.2 hcP
    · obtain h0 | ⟨v, hv⟩ := hs.eq_empty_or_singleton
      · refine hnc (boundsDisk_of_isEmbedding hι.isEmbedding hf ?_
          (hfc.trans (him hcP).symm)).isContractibleCurve
        rw [Subtype.range_coe, hint]
        exact fun x hx hxP => (h0 ▸ ⟨hx, hxP⟩ : x ∈ (∅ : Set M))
      · refine hnp (IsPeripheralLoopAround.isPeripheralLoop (v := v) hι.isEmbedding ?_)
        rw [hr, him hcP]
        exact isPeripheralLoopAround_iff.2
          ⟨fun hvc => hcP hvc (hv.superset rfl).2, f, hf, hfc, hv⟩
    · rw [hbd] at hf
      exact (hf ⟨(1, 1), rfl, rfl⟩).elim
  · rintro ⟨hd, hdisc, -⟩
    have hcP : c.range ⊆ Pᶜ := disjoint_left.1 (hd.mono_right subset_union_left)
    have hsc : IsSimpleClosedCurve ((↑) ⁻¹' c.range : Set ↥((𝓡 2).interior M \ P)) := by
      rw [hint]
      obtain ⟨γ, hγ, hγc, -⟩ := exists_circleParam_preimage c hcP
      exact ⟨γ, hγ, hγc⟩
    refine isEssentialCurveSystem_of_essential (hint ▸ hcP) ⟨hsc, fun h => ?_, fun h => ?_⟩
    · obtain ⟨f, hf, hfc⟩ := IsContractibleCurve.boundsDisk_of_hasPlaneCharts
        (Checks.EssentialCurve.hasPlaneCharts_of_isOpenEmbedding hι) h
      refine hdisc (fun z => f z) (hι.isEmbedding.comp hf) ?_ ?_
      · rw [← him hcP, ← hfc, image_image]
      · have : range (fun z => (f z : M)) ∩ P = ∅ := by
          ext x
          simp only [mem_inter_iff, mem_range, mem_empty_iff_false, iff_false, not_and]
          rintro ⟨z, rfl⟩ hx
          exact (f z).2.2 hx
        rw [this]
        exact subsingleton_empty
    · obtain ⟨v, hv, hloop⟩ := h.exists_isPeripheralLoopAround hι (hr.symm ▸ hP)
      rw [hr, him hcP] at hloop
      obtain ⟨-, f, hf, hfc, hfv⟩ := isPeripheralLoopAround_iff.1 hloop
      exact hdisc f hf hfc (hfv ▸ subsingleton_singleton)

end Published.Links.PseudoAnosov
