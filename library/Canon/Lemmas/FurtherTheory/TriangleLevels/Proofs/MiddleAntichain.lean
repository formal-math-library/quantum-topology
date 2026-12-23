/-
The pair of equivalent families of an admissible triangle step has antichains of domains.
-/
import Canon.Lemmas.FloerTheory.TriangleEdges.Proofs.Admissible
import Canon.Lemmas.FloerTheory.TriangleEdges.Proofs.CarriedRecord
import Canon.Lemmas.FloerAnalysis.Naturality.StepPairings
import Canon.Lemmas.HeegaardFloer.ChernPairingPushforward

/-!
# Antichains of the middle pair

A periodic domain of the two equivalent families of an admissible step is a sum of periodic
domains of the three pairs whose pairings vanish, so it has multiplicities of both signs unless
it is zero (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Definition 8.8).  Hence two classes of discs of the middle pair with one
multiplicity at the basepoint and comparable domains have one domain, as soon as the structure
has a generator on both outer pairs.

## Main results

* `FurtherTheory.TriangleEdges.hasDomainAntichain_middle_upper`,
  `FurtherTheory.TriangleEdges.hasDomainAntichain_middle_lower`: the antichains.
-/

open scoped Manifold ContDiff
open Set Function Filter Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.HS

noncomputable section

namespace FurtherTheory.TriangleEdges

open FloerTheory FloerTheory.TriangleEdges
variable {X : BasedThreeManifold} {fl : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {D' : AnalyticDiagram X.orientation} {J' : D'.StructurePath}

/-- The domain of the constant class vanishes off its circles and pairs to zero. -/
theorem exists_zero_pairing (E : AnalyticDiagram X.orientation) (hd : 0 < E.genus + 1 - 1)
    (x : E.spinGenerators s) :
    ∃ g : E.Surface → ℤ,
      IsPeriodicDomain univ (circleSet E.lower) (circleSet E.upper) {E.basepoint}
          (fun p => g p - g E.basepoint) ∧
        HasChernPairing X.orientation E.lowerBody E.upperBody (fun i => E.inclusion ∘ E.lower i)
          (fun i => E.inclusion ∘ E.upper i)
          (extend E.inclusion (fun p => g p - g E.basepoint) 0) s 0 ∧
        ∀ w, (∀ k, w ∉ range (E.lower k)) → (∀ k, w ∉ range (E.upper k)) → g w = 0 := by
  have := SmoothEmbedding.isManifold_real E.Surface
  have hC := E.isDiagram.complexStructure
  let P := AnalyticBridge.pointed E hd
  have hsmooth : ∀ {c : Circle → E.Surface}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ) := fun hc =>
    (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
      (ι := (id : E.Surface → E.Surface)) Topology.IsEmbedding.id contMDiff_id
      (fun p => by rw [mfderiv_id]; exact Function.injective_id) (fun _ => rfl) hc).1
  obtain ⟨φ, hφ, hφm⟩ := exists_trivial_loop P.isCurveFamily_lower P.isCurveFamily_upper P.crosses
    x.1.2
  obtain ⟨g, hg⟩ := exists_isDomain φ
  have h0 : ∀ w, (∀ k, w ∉ range (E.lower k)) → (∀ k, w ∉ range (E.upper k)) → g w = 0 :=
    fun w h₁ h₂ => ((hg w (mem_offCurves h₁ h₂) _).1 (hφm w h₁ h₂)).symm
  obtain ⟨hP, hk⟩ := hasChernPairing_loop E.isDiagram.isPointed X.orientation hC.contMDiff
    hC.isEmbedding hC.injective_mfderiv hC.range_eq P.isCurveFamily_lower P.isCurveFamily_upper
    P.crosses (fun i => hsmooth (P.lower_isSmoothEmbedding i))
    (fun i => hsmooth (P.upper_isSmoothEmbedding i)) x.1.2 x.2 hφ hg
  obtain ⟨hl, hu⟩ := notMem_of_diagram E.isDiagram.isPointed
  simp only [circleSet, mem_iUnion, not_exists] at hl hu
  refine ⟨g, hP, ?_, h0⟩
  simpa [h0 E.basepoint hl hu] using hk

variable {hd : 0 < D.genus + 1 - 1}

/-- **The middle pair of a change of the upper circles has antichains.** -/
theorem hasDomainAntichain_middle_upper (σ : UpperTriangleStep fl s D J D' J')
    (x : D.spinGenerators s) (v : (upperOutput hd σ).spinGenerators s)
    (G : Set ((triple σ.toTripleData hd).Generator 1 2)) :
    FlavourLevels.HasDomainAntichain ((triple σ.toTripleData hd).pair 1 2 (by decide)) G := by
  intro y _ y' _ φ φ' f f' μ _ _ hf hf' hw hle
  let T := triple σ.toTripleData hd
  obtain ⟨g₁, hP₁, hk₁, hg₁⟩ := exists_zero_pairing D hd x
  obtain ⟨g₃, hP₃, hk₃, hg₃⟩ := exists_zero_pairing (upperOutput hd σ) hd v
  have hP₂ : IsPeriodicDomain univ (circleSet D.upper) (circleSet σ.third) {D.basepoint}
      (f - f') :=
    IsDomain.isPeriodicDomain_sub (fun k => (T.isCurveFamily_curve 1).isClosed_range k)
      (fun k => (T.isCurveFamily_curve 2).isClosed_range k) hf' hf
      (by rintro p rfl; exact (hw 0).symm)
  have hz : D.basepoint ∉ circleSet D.lower ∪ circleSet D.upper ∪ circleSet σ.third := by
    have := T.w_notMem_familySet 0
    simp [familySet, circleSet, Fin.forall_fin_succ] at this ⊢
    tauto
  obtain ⟨hza, hzb, hzc⟩ := notMem_range_of_notMem hz
  have hfz : f D.basepoint = f' D.basepoint := hw 0
  have hC := D.isDiagram.complexStructure
  have heq := eq_of_le_of_isAdmissibleForPairings (k₂ := 0) hC.isEmbedding hC.range_eq
    σ.isAdmissibleForPairings hz hP₁ hP₂ hP₃ hk₁ rfl hk₃ (f := f) (f₀ := f') (by omega)
    (fun w hwn => by
      obtain ⟨h₁, h₂, h₃⟩ := notMem_range_of_notMem hwn
      have := hg₁ w h₁ h₂
      have := hg₁ D.basepoint hza hzb
      have := hg₃ w h₁ h₃
      have := hg₃ D.basepoint hza hzc
      simp only [Pi.sub_apply]
      omega)
    (fun w hwn => hle w (mem_offCurves (notMem_range_of_notMem hwn).2.1
      (notMem_range_of_notMem hwn).2.2))
    (Or.inl hfz) fun _ => hfz
  intro q hq
  obtain ⟨w, hw₀, hwe⟩ := (dense_compl_iUnion_range (T.isCurveFamily_curve 0)).inter_nhds_nonempty
    (inter_mem (inter_mem (hf.eventually_eq (T.isCurveFamily_curve 1) (T.isCurveFamily_curve 2) hq)
      (hf'.eventually_eq (T.isCurveFamily_curve 1) (T.isCurveFamily_curve 2) hq))
      ((isOpen_offCurves (T.isCurveFamily_curve 1).isClosed_range
        (T.isCurveFamily_curve 2).isClosed_range).mem_nhds hq))
  simp only [mem_inter_iff, mem_ofPred_eq] at hwe
  simp only [mem_compl_iff, mem_iUnion, not_exists] at hw₀
  have hoff := hwe.2
  simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or,
    not_exists] at hoff
  rw [← hwe.1.1, ← hwe.1.2]
  refine heq w ?_
  rintro ((h | h) | h) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
  exacts [hw₀ k hk, hoff.1 k hk, hoff.2 k hk]

/-- **The middle pair of a change of the lower circles has antichains.** -/
theorem hasDomainAntichain_middle_lower (σ : LowerTriangleStep fl s D J D' J')
    (x : D.spinGenerators s) (v : (lowerOutput hd σ).spinGenerators s)
    (G : Set ((triple σ.toTripleData hd).Generator 2 0)) :
    FlavourLevels.HasDomainAntichain ((triple σ.toTripleData hd).pair 2 0 (by decide)) G := by
  intro y _ y' _ φ φ' f f' μ _ _ hf hf' hw hle
  let T := triple σ.toTripleData hd
  obtain ⟨g₂, hP₂, hk₂, hg₂⟩ := exists_zero_pairing D hd x
  obtain ⟨g₃, hP₃, hk₃, hg₃⟩ := exists_zero_pairing (lowerOutput hd σ) hd v
  have hP₁ : IsPeriodicDomain univ (circleSet σ.third) (circleSet D.lower) {D.basepoint}
      (f - f') :=
    IsDomain.isPeriodicDomain_sub (fun k => (T.isCurveFamily_curve 2).isClosed_range k)
      (fun k => (T.isCurveFamily_curve 0).isClosed_range k) hf' hf
      (by rintro p rfl; exact (hw 0).symm)
  have hz : D.basepoint ∉ circleSet σ.third ∪ circleSet D.lower ∪ circleSet D.upper := by
    have := T.w_notMem_familySet 0
    simp [familySet, circleSet, Fin.forall_fin_succ] at this ⊢
    tauto
  obtain ⟨hza, hzb, hzc⟩ := notMem_range_of_notMem hz
  have hfz : f D.basepoint = f' D.basepoint := hw 0
  have hC := D.isDiagram.complexStructure
  have heq := eq_of_le_of_isAdmissibleForPairings (k₁ := 0) hC.isEmbedding hC.range_eq
    σ.isAdmissibleForPairings hz hP₁ hP₂ hP₃ rfl hk₂ hk₃ (f := f) (f₀ := f') (by omega)
    (fun w hwn => by
      obtain ⟨h₁, h₂, h₃⟩ := notMem_range_of_notMem hwn
      have := hg₂ w h₂ h₃
      have := hg₂ D.basepoint hzb hzc
      have := hg₃ w h₁ h₃
      have := hg₃ D.basepoint hza hzc
      simp only [Pi.sub_apply]
      omega)
    (fun w hwn => hle w (mem_offCurves (notMem_range_of_notMem hwn).1
      (notMem_range_of_notMem hwn).2.1))
    (Or.inl hfz) fun _ => hfz
  intro q hq
  obtain ⟨w, hw₁, hwe⟩ := (dense_compl_iUnion_range (T.isCurveFamily_curve 1)).inter_nhds_nonempty
    (inter_mem (inter_mem (hf.eventually_eq (T.isCurveFamily_curve 2) (T.isCurveFamily_curve 0) hq)
      (hf'.eventually_eq (T.isCurveFamily_curve 2) (T.isCurveFamily_curve 0) hq))
      ((isOpen_offCurves (T.isCurveFamily_curve 2).isClosed_range
        (T.isCurveFamily_curve 0).isClosed_range).mem_nhds hq))
  simp only [mem_inter_iff, mem_ofPred_eq] at hwe
  simp only [mem_compl_iff, mem_iUnion, not_exists] at hw₁
  have hoff := hwe.2
  simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or,
    not_exists] at hoff
  rw [← hwe.1.1, ← hwe.1.2]
  refine heq w ?_
  rintro ((h | h) | h) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
  exacts [hoff.1 k hk, hoff.2 k hk, hw₁ k hk]

end FurtherTheory.TriangleEdges
end
