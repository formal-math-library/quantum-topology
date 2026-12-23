/-
The contraction of a closed twisted form near the diagonal.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Family.DiagonalValue

/-!
# The contraction of twisted forms

A closed twisted two-form on pairs of distinct points with value `σ` on the diagonal differs on
the transport domain from the form `σ` of the first point, transported along the segments, by the
derivative of a twisted one-form; cut off to the transport domain this has value zero on the
diagonal.

## Main results

* `Gauge.AxelrodSinger.HasDiagonalValue.isDiagonalForm`: the value is smooth and closed.
* `Gauge.AxelrodSinger.Collar.exists_transportedForm`: the transported form.
* `Gauge.AxelrodSinger.Collar.exists_twistedContraction`: the one-form.
-/

open MulOpposite Set Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {q : ℕ}
  {σ σ' : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (q + 1)]→L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] in
/-- The integral along the lines is linear. -/
theorem timeIntegral_smul_add {U : Set M}
    (h : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) σ)
    (h' : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) σ') (c : ℝ) {x : M} (hx : x ∈ U)
    (a b : ℝ) :
    timeIntegral (c • σ + σ') a b x = c • timeIntegral σ a b x + timeIntegral σ' a b x := by
  have hc : ∀ {τ : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (q + 1)]→L[ℝ] ℝ},
      IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) τ → ∀ v : Fin q → E,
      IntervalIntegrable (fun t => τ (x, t) (Fin.cons (0, 1) fun i => ((v i, 0) : E × ℝ)))
        MeasureTheory.volume a b := fun hτ v =>
    (((ContinuousAlternatingMap.apply ℝ E ℝ v).continuous.comp
      (continuous_timeInsertion hτ hx)).congr fun t => timeInsertion_apply _ v).intervalIntegrable
        a b
  ext v
  revert v
  show ∀ v : Fin q → E, _
  intro v
  show timeIntegral (c • σ + σ') a b x v = c * timeIntegral σ a b x v + timeIntegral σ' a b x v
  rw [timeIntegral_apply ((h.smul c).add h') hx, timeIntegral_apply h hx,
    timeIntegral_apply h' hx, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hc h v).const_mul c) (hc h' v)]
  rfl

end Manifold

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {D : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {σ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}

omit [T2Space M] in
/-- The components of a closed twisted form along one section are smooth and closed at the pairs
of distinct points of its domain. -/
theorem pairComponent_smooth_closed
    (hD : IsTwistedOn Θ (distinctPairs M) D) (hd : IsTwistedDerivOn Θ (distinctPairs M) D 0)
    {U : Set M} {s : M → P.E} (hs : IsParallelSection Θ U s) (ξ ζ : E) :
    Manifold.IsSmoothFormOn I₂ (distinctPairsIn M U) (pairComponent D s s ξ ζ) ∧
      ∀ z ∈ distinctPairsIn M U, Manifold.extDeriv I₂ (pairComponent D s s ξ ζ) z = 0 :=
  ⟨(hD.smooth U U s s hs hs ξ ζ).mono fun _ hz => ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩,
    fun z hz => hd U U s s hs hs ξ ζ z ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩⟩

/-- **The value on the diagonal of a closed form is smooth and closed.** -/
theorem HasDiagonalValue.isDiagonalForm (h : HasDiagonalValue Θ D σ)
    (hD : IsTwistedOn Θ (distinctPairs M) D) (hd : IsTwistedDerivOn Θ (distinctPairs M) D 0)
    (hσ : ∀ (a : G) (p : P.E) (v : Fin 2 → EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
      σ (op a • p) v ξ ζ = σ p v (adjointMap I a ξ) (adjointMap I a ζ)) :
    IsDiagonalForm Θ σ ∧ IsDiagonalDeriv Θ σ 0 := by
  have key : ∀ (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ ξ ζ : E,
      Manifold.IsSmoothFormOn (𝓡 3) U (diagComponent σ s ξ ζ) ∧
        ∀ y ∈ U, Manifold.extDeriv (𝓡 3) (diagComponent σ s ξ ζ) y = 0 := fun U s hs ξ ζ =>
    isSmoothFormOn_faceValue hs.1 (pairComponent_smooth_closed hD hd hs ξ ζ).1
      (pairComponent_smooth_closed hD hd hs ξ ζ).2 fun x₀ => h x₀ U s hs ξ ζ
  exact ⟨⟨hσ, fun U s hs ξ ζ => (key U s hs ξ ζ).1⟩, fun U s hs ξ ζ y hy =>
    ((key U s hs ξ ζ).2 y hy).trans rfl⟩

namespace Collar

variable (C : Collar τ) [FiniteDimensional ℝ E]

omit [T2Space M] in
/-- **The transported form.**  A form on `M` gives on the transport domain a twisted form with
component along a section on its segments that of the form at the first point. -/
theorem exists_transportedForm (hσ : IsDiagonalForm Θ σ) :
    ∃ S : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
        (E →L[ℝ] E →L[ℝ] ℝ),
      IsTwistedOn Θ (C.transportDomain Θ) S ∧
      (∀ (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ z ∈ C.segmentSet U, ∀ ξ ζ,
        pairComponent S s s ξ ζ z = Manifold.pullback ((𝓡 3).prod (𝓡 3)) (𝓡 3) Prod.fst
          (diagComponent σ s ξ ζ) z) ∧
      (IsDiagonalDeriv Θ σ 0 → IsTwistedDerivOn Θ (C.transportDomain Θ) S 0) := by
  obtain ⟨S, hS, hSc⟩ := exists_twisted_of_components (Θ := Θ)
    (isOpen_transportDomain (C := C) (Θ := Θ))
    (fun i : {i : Set M × (M → P.E) // IsParallelSection Θ i.1 i.2} => C.segmentSet i.1.1)
    (fun i => isOpen_segmentSet i.2.1) subset_rfl
    (fun i => i.2) (fun i => i.2) (fun _ => segmentSet_subset_prod)
    (fun i ξ ζ => Manifold.pullback ((𝓡 3).prod (𝓡 3)) (𝓡 3) Prod.fst
      (diagComponent σ i.1.2 ξ ζ))
    (fun i z _ _ c ξ ξ' ζ => by
      constructor <;> refine ContinuousAlternatingMap.ext fun v => ?_
      · show σ _ _ (c • ξ + ξ') ζ = c * σ _ _ ξ ζ + σ _ _ ξ' ζ
        simp
      · show σ _ _ ζ (c • ξ + ξ') = c * σ _ _ ζ ξ + σ _ _ ζ ξ'
        simp)
    (fun i j z _ hi hj a b ha hb ξ ζ => by
      obtain ⟨g, hg1, hg2⟩ := exists_smul_eq_segment i.2 j.2 hi hj
      obtain rfl : a = g := P.smul_left_injective _ (ha.symm.trans hg1)
      obtain rfl : b = a := P.smul_left_injective _ (hb.symm.trans hg2)
      refine pullback_apply_congr (ContinuousAlternatingMap.ext fun v => ?_)
      show σ (j.1.2 z.1) v ξ ζ = σ (i.1.2 z.1) v _ _
      rw [ha]
      exact hσ.equivariant _ _ v ξ ζ)
    (fun i ξ ζ => ((hσ.smooth _ _ i.2 ξ ζ).pullback (isOpen_segmentSet i.2.1)
      (fun z _ => contMDiffAt_fst) fun z hz => fst_mem_of_mem_segmentSet hz).mono
        inter_subset_left)
  have hval : ∀ (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ z ∈ C.segmentSet U,
      ∀ ξ ζ, pairComponent S s s ξ ζ z = Manifold.pullback ((𝓡 3).prod (𝓡 3)) (𝓡 3) Prod.fst
        (diagComponent σ s ξ ζ) z := fun U s hs z hz ξ ζ =>
    hSc ⟨(U, s), hs⟩ z (segmentSet_subset_transportDomain hs hz) hz ξ ζ
  refine ⟨S, hS, hval, fun hd => ?_⟩
  refine hS.equivariant.derivOn_of_local isEquivariantPair_zero fun z hz => ?_
  obtain ⟨⟨⟨U, s⟩, hs⟩, hzU⟩ := mem_iUnion.1 hz
  refine ⟨U, U, s, s, hs, hs, fst_mem_of_mem_segmentSet hzU, snd_mem_of_mem_segmentSet hzU,
    fun ξ ζ => ?_⟩
  rw [extDeriv_congr_of_eqOn (isOpen_segmentSet hs.1) (fun w hw => hval U s hs w hw ξ ζ) hzU,
    (hσ.smooth U s hs ξ ζ).extDeriv_pullback (isOpen_segmentSet hs.1)
      (fun w _ => contMDiffAt_fst) (fun w hw => fst_mem_of_mem_segmentSet hw) hzU,
    pullback_apply_congr (η' := 0) ((hd U s hs ξ ζ z.1 (fst_mem_of_mem_segmentSet hzU)).trans rfl),
    Manifold.pullback_zero]
  rfl

/-- **The contraction.**  A closed twisted form with value `σ` on the diagonal differs near it
from the transported form by the derivative of a form whose cut-off has value zero. -/
theorem exists_twistedContraction (hD : IsTwistedOn Θ (distinctPairs M) D)
    (hd : IsTwistedDerivOn Θ (distinctPairs M) D 0) (hσ : IsDiagonalForm Θ σ)
    (hv : HasDiagonalValue Θ D σ)
    {S : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)}
    (hS : IsTwistedOn Θ (C.transportDomain Θ) S)
    (hSv : ∀ (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ z ∈ C.segmentSet U, ∀ ξ ζ,
      pairComponent S s s ξ ζ z = Manifold.pullback ((𝓡 3).prod (𝓡 3)) (𝓡 3) Prod.fst
        (diagComponent σ s ξ ζ) z) :
    ∃ K : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 1]→L[ℝ]
        (E →L[ℝ] E →L[ℝ] ℝ),
      IsTwistedOn Θ (distinctPairs M ∩ C.transportDomain Θ) K ∧
      IsTwistedDerivOn Θ (distinctPairs M ∩ C.transportDomain Θ) K (D - S) ∧
      ∀ χ : M × M → ℝ, ContMDiff ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ χ →
        tsupport χ ⊆ C.transportDomain Θ → HasDiagonalValue Θ (scaledPair χ K) 0 := by
  have hface : ∀ (i : {i : Set M × (M → P.E) // IsParallelSection Θ i.1 i.2}) (ξ ζ : E) (x₀ : M),
      HasFaceValue I₂ (chartPair x₀) (chartPairDomain x₀ i.1.1) polarDepth polarFace
        (pairComponent D i.1.2 i.1.2 ξ ζ) (pointValue x₀ (diagComponent σ i.1.2 ξ ζ)) :=
    fun i ξ ζ x₀ => hv x₀ _ _ i.2 ξ ζ
  have hsc := fun (i : {i : Set M × (M → P.E) // IsParallelSection Θ i.1 i.2}) (ξ ζ : E) =>
    pairComponent_smooth_closed hD hd i.2 ξ ζ
  have hseg := fun (i : {i : Set M × (M → P.E) // IsParallelSection Θ i.1 i.2}) (ξ ζ : E) =>
    isSmoothFormOn_segmentForm (C := C) i.2.1 (hsc i ξ ζ).1 (hsc i ξ ζ).2 (hface i ξ ζ)
  set g : {i : Set M × (M → P.E) // IsParallelSection Θ i.1 i.2} → E → E →
      (z : M × M) → TangentSpace I₂ z [⋀^Fin 1]→L[ℝ] ℝ := fun i ξ ζ =>
    timeIntegral (C.segmentForm (pairComponent D i.1.2 i.1.2 ξ ζ)
      (diagComponent σ i.1.2 ξ ζ)) 0 1 with hg
  obtain ⟨K, hK, hKc⟩ := exists_twisted_of_components (Θ := Θ)
    (isOpen_distinctPairs.inter (isOpen_transportDomain (C := C) (Θ := Θ)))
    (fun i : {i : Set M × (M → P.E) // IsParallelSection Θ i.1 i.2} => C.segmentSet i.1.1)
    (fun i => isOpen_segmentSet i.2.1) inter_subset_right
    (fun i => i.2) (fun i => i.2) (fun _ => segmentSet_subset_prod) g
    (fun i z hz hi c ξ ξ' ζ => by
      constructor
      · refine Eq.trans ?_ (timeIntegral_smul_add (hseg i ξ ζ).1 (hseg i ξ' ζ).1 c
          (show z ∈ C.segmentSet i.1.1 ∩ {z | z.1 ≠ z.2} from ⟨hi, hz.1⟩) 0 1)
        refine timeIntegral_congr fun t _ => ContinuousAlternatingMap.ext fun v => ?_
        simp only [segmentForm, Pi.add_apply, Pi.smul_apply]
        by_cases ht : t ≤ 0
        · simp only [if_pos ht]
          show σ _ _ (c • ξ + ξ') ζ = c * σ _ _ ξ ζ + σ _ _ ξ' ζ
          simp
        · simp only [if_neg ht]
          show D _ _ _ (c • ξ + ξ') ζ = c * D _ _ _ ξ ζ + D _ _ _ ξ' ζ
          simp
      · refine Eq.trans ?_ (timeIntegral_smul_add (hseg i ζ ξ).1 (hseg i ζ ξ').1 c
          (show z ∈ C.segmentSet i.1.1 ∩ {z | z.1 ≠ z.2} from ⟨hi, hz.1⟩) 0 1)
        refine timeIntegral_congr fun t _ => ContinuousAlternatingMap.ext fun v => ?_
        simp only [segmentForm, Pi.add_apply, Pi.smul_apply]
        by_cases ht : t ≤ 0
        · simp only [if_pos ht]
          show σ _ _ ζ (c • ξ + ξ') = c * σ _ _ ζ ξ + σ _ _ ζ ξ'
          simp
        · simp only [if_neg ht]
          show D _ _ _ ζ (c • ξ + ξ') = c * D _ _ _ ζ ξ + D _ _ _ ζ ξ'
          simp)
    (fun i j z _ hi hj a b ha hb ξ ζ => by
      obtain ⟨e, he1, he2⟩ := exists_smul_eq_segment i.2 j.2 hi hj
      obtain rfl : a = e := P.smul_left_injective _ (ha.symm.trans he1)
      obtain rfl : b = a := P.smul_left_injective _ (hb.symm.trans he2)
      refine timeIntegral_congr fun t _ => ?_
      simp only [segmentForm]
      by_cases ht : t ≤ 0
      · simp only [if_pos ht]
        refine pullback_apply_congr (ContinuousAlternatingMap.ext fun v => ?_)
        show σ (j.1.2 z.1) v ξ ζ = σ (i.1.2 z.1) v _ _
        rw [ha]
        exact hσ.equivariant _ _ v ξ ζ
      · simp only [if_neg ht]
        obtain ⟨e, he1, he2⟩ := exists_smul_eq_segment i.2 j.2
          (segmentPoint_mem_segmentSet hi t) (segmentPoint_mem_segmentSet hj t)
        obtain rfl : b = e := P.smul_left_injective _ (ha.symm.trans he1)
        refine pullback_apply_congr (ContinuousAlternatingMap.ext fun v => ?_)
        show D (j.1.2 (C.segmentPoint (z, t)).1) (j.1.2 (C.segmentPoint (z, t)).2) v ξ ζ = _
        rw [he1, he2]
        exact hD.equivariant _ _ _ _ v ξ ζ)
    (fun i ξ ζ => ((hseg i ξ ζ).1.timeIntegral ((isOpen_segmentSet i.2.1).inter
      isOpen_distinctPairs) 0 1).mono fun z hz => ⟨hz.1, hz.2.1⟩)
  refine ⟨K, hK, ?_, fun χ hχ hχs => ?_⟩
  · refine hK.equivariant.derivOn_of_local
      (fun a b p q v ξ ζ => congrArg₂ (· - ·) (hD.equivariant a b p q v ξ ζ)
        (hS.equivariant a b p q v ξ ζ)) fun z hz => ?_
    obtain ⟨⟨⟨U, s⟩, hs⟩, hzU⟩ := mem_iUnion.1 hz.2
    refine ⟨U, U, s, s, hs, hs, fst_mem_of_mem_segmentSet hzU, snd_mem_of_mem_segmentSet hzU,
      fun ξ ζ => ?_⟩
    have hV : IsOpen (C.segmentSet U ∩ distinctPairs M) :=
      (isOpen_segmentSet hs.1).inter isOpen_distinctPairs
    rw [extDeriv_congr_of_eqOn hV (fun w hw => hKc ⟨(U, s), hs⟩ w
        ⟨hw.2, segmentSet_subset_transportDomain hs hw.1⟩ hw.1 ξ ζ) ⟨hzU, hz.1⟩,
      extDeriv_timeIntegral_segmentForm hs.1 (hsc ⟨(U, s), hs⟩ ξ ζ).1 (hsc ⟨(U, s), hs⟩ ξ ζ).2
        (hface ⟨(U, s), hs⟩ ξ ζ) hzU hz.1, ← hSv U s hs z hzU ξ ζ]
    rfl
  · intro x₀ U s hs ξ ζ
    have hK' := hK.scaled isOpen_distinctPairs hχ hχs
    refine hasFaceValue_of_local (isOpen_chartPairDomain x₀ hs.1) (e := (0, 1, 0))
      (by simp) (fun q hq h => ⟨contMDiffAt_chartPair hq.1 hq.2.1,
        show chartPair x₀ q ∈ (U ×ˢ U) ∩ distinctPairs M from
          ⟨⟨hq.2.2.1, hq.2.2.2.1⟩, chartPair_ne hq h.ne'⟩⟩)
      (hK'.smooth U U s s hs hs ξ ζ) fun q hq h0 => ?_
    obtain ⟨W, hW, hqW, hWs, hval⟩ := hasFaceValue_timeIntegral_segmentForm (C := C) hs.1
      (hsc ⟨(U, s), hs⟩ ξ ζ).1 (hsc ⟨(U, s), hs⟩ ξ ζ).2 (hface ⟨(U, s), hs⟩ ξ ζ) x₀ hq h0
    refine ⟨W, hW, hqW, ((hval.of_eq_fun_smul (f := fun q => χ (chartPair x₀ q))
      (fun y hy => (contMDiffAt_iff_contDiffAt.1 ((hχ _).comp y
        (contMDiffAt_chartPair hy.1.1 hy.1.2.1))).contDiffWithinAt)
      fun _ _ _ => rfl).congr fun y hy hpos => ?_).congr_value fun y _ _ => ?_⟩
    · rw [pairComponent_scaledPair χ (hs.2.2 _ hy.1.2.2.1).1 (hs.2.2 _ hy.1.2.2.2.1).1,
        hKc ⟨(U, s), hs⟩ _ ⟨chartPair_ne hy.1 hpos.ne',
          segmentSet_subset_transportDomain hs (hWs y hy.2)⟩ (hWs y hy.2) ξ ζ]
    · ext v
      show χ (chartPair x₀ y) * 0 = pointValue x₀ (diagComponent 0 s ξ ζ) y fun i => polarFace (v i)
      rw [mul_zero]
      rfl

end Collar

end Gauge.AxelrodSinger

end
