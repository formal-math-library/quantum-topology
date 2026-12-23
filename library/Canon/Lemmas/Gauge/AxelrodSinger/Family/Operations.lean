/-
Operations on twisted forms on pairs of points.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Family.Twisted
import Canon.Lemmas.Gauge.AxelrodSinger.Interface
import Canon.Lemmas.Manifold.DifferentialForm.CompLinear
import Canon.Lemmas.Manifold.Propagator.FormsOn

/-!
# Operations on twisted forms

Twisted forms are closed under linear combinations, multiples by functions of the pair and the
exchange of the points with their indices; twisted derivatives are linear and commute with the
exchange.  A polar kernel is a twisted form off the diagonal, with derivative zero.

## Main definitions and results

* `Gauge.AxelrodSinger.scaledPair`, `Gauge.AxelrodSinger.swappedPair`: the operations.
* `Gauge.AxelrodSinger.IsPolarKernel.isTwistedOn`, `.isTwistedDerivOn`: the kernel as a form.

This file contains lemmas and auxiliary definitions only.
-/

open MulOpposite Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {k : ℕ} {O O' : Set (M × M)}
  {L L' : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin k]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {D D' : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin (k + 1)]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}

/-- Restriction to a smaller set. -/
theorem IsTwistedOn.mono (h : IsTwistedOn Θ O L) (hO : O' ⊆ O) : IsTwistedOn Θ O' L :=
  ⟨h.equivariant, fun U W s t hs ht ξ ζ =>
    (h.smooth U W s t hs ht ξ ζ).mono (inter_subset_inter_right _ hO)⟩

/-- Restriction to a smaller set. -/
theorem IsTwistedDerivOn.mono (h : IsTwistedDerivOn Θ O L D) (hO : O' ⊆ O) :
    IsTwistedDerivOn Θ O' L D :=
  fun U W s t hs ht ξ ζ z hz => h U W s t hs ht ξ ζ z ⟨hz.1, hO hz.2⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The zero family is equivariant. -/
theorem isEquivariantPair_zero : IsEquivariantPair (P := P) (k := k) I 0 :=
  fun _ _ _ _ _ _ _ => rfl

/-- Sums. -/
theorem IsTwistedOn.add (h : IsTwistedOn Θ O L) (h' : IsTwistedOn Θ O L') :
    IsTwistedOn Θ O (L + L') :=
  ⟨fun a b p q v ξ ζ => congrArg₂ (· + ·) (h.equivariant a b p q v ξ ζ)
      (h'.equivariant a b p q v ξ ζ),
    fun U W s t hs ht ξ ζ => (h.smooth U W s t hs ht ξ ζ).add (h'.smooth U W s t hs ht ξ ζ)⟩

/-- Multiples. -/
theorem IsTwistedOn.smul (c : ℝ) (h : IsTwistedOn Θ O L) : IsTwistedOn Θ O (c • L) :=
  ⟨fun a b p q v ξ ζ => congrArg (c * ·) (h.equivariant a b p q v ξ ζ),
    fun U W s t hs ht ξ ζ => (h.smooth U W s t hs ht ξ ζ).smul c⟩

/-- Differences. -/
theorem IsTwistedOn.sub (h : IsTwistedOn Θ O L) (h' : IsTwistedOn Θ O L') :
    IsTwistedOn Θ O (L - L') :=
  ⟨fun a b p q v ξ ζ => congrArg₂ (· - ·) (h.equivariant a b p q v ξ ζ)
      (h'.equivariant a b p q v ξ ζ),
    fun U W s t hs ht ξ ζ => (h.smooth U W s t hs ht ξ ζ).sub (h'.smooth U W s t hs ht ξ ζ)⟩

/-- The derivative of a sum. -/
theorem IsTwistedDerivOn.add (hL : IsTwistedOn Θ O L) (hL' : IsTwistedOn Θ O L')
    (h : IsTwistedDerivOn Θ O L D) (h' : IsTwistedDerivOn Θ O L' D') :
    IsTwistedDerivOn Θ O (L + L') (D + D') := fun U W s t hs ht ξ ζ z hz => by
  refine ((hL.smooth U W s t hs ht ξ ζ).extDeriv_add (hL'.smooth U W s t hs ht ξ ζ) hz).trans ?_
  rw [h U W s t hs ht ξ ζ z hz, h' U W s t hs ht ξ ζ z hz]
  rfl

/-- The derivative of a difference. -/
theorem IsTwistedDerivOn.sub (hL : IsTwistedOn Θ O L) (hL' : IsTwistedOn Θ O L')
    (h : IsTwistedDerivOn Θ O L D) (h' : IsTwistedDerivOn Θ O L' D') :
    IsTwistedDerivOn Θ O (L - L') (D - D') := fun U W s t hs ht ξ ζ z hz => by
  refine ((hL.smooth U W s t hs ht ξ ζ).extDeriv_sub (hL'.smooth U W s t hs ht ξ ζ) hz).trans ?_
  rw [h U W s t hs ht ξ ζ z hz, h' U W s t hs ht ξ ζ z hz]
  rfl

/-- The derivative of a multiple. -/
theorem IsTwistedDerivOn.smul (c : ℝ) (h : IsTwistedDerivOn Θ O L D) :
    IsTwistedDerivOn Θ O (c • L) (c • D) := fun U W s t hs ht ξ ζ z hz => by
  refine ((congrFun (Manifold.extDeriv_smul (I := (𝓡 3).prod (𝓡 3)) c
    (pairComponent L s t ξ ζ)) z).trans ?_)
  rw [Pi.smul_apply, h U W s t hs ht ξ ζ z hz]
  rfl

/-- A family multiplied by a function of the pair. -/
def scaledPair (χ : M × M → ℝ)
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin k]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)) (p q : P.E) : (E₃ × E₃) [⋀^Fin k]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  χ (P.proj p, P.proj q) • L p q

omit [IsManifold (𝓡 3) ∞ M] in
theorem pairComponent_scaledPair (χ : M × M → ℝ) {s t : M → P.E} {z : M × M}
    (hs : P.proj (s z.1) = z.1) (ht : P.proj (t z.2) = z.2) (ξ ζ : E) :
    pairComponent (scaledPair χ L) s t ξ ζ z = χ z • pairComponent L s t ξ ζ z := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  show χ (P.proj (s z.1), P.proj (t z.2)) • L (s z.1) (t z.2) v ξ ζ = _
  rw [hs, ht]
  rfl

/-- **Cut-off.**  A multiple by a function supported in `O` is a twisted form wherever `L` is
one on the part in `O`. -/
theorem IsTwistedOn.scaled [T2Space M] (h : IsTwistedOn Θ (O' ∩ O) L) (hO' : IsOpen O')
    {χ : M × M → ℝ} (hχ : ContMDiff ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ χ) (hs : tsupport χ ⊆ O) :
    IsTwistedOn Θ O' (scaledPair χ L) := by
  refine ⟨fun a b p q v ξ ζ => ?_, fun U W s t hsU htW ξ ζ => ?_⟩
  · show χ (P.proj (op a • p), P.proj (op b • q)) • L (op a • p) (op b • q) v ξ ζ = _
    rw [P.proj_smul, P.proj_smul, h.equivariant a b p q v ξ ζ]
    rfl
  · have hU : IsOpen ((U ×ˢ W) ∩ O') := (hsU.1.prod htW.1).inter hO'
    refine ((((h.smooth U W s t hsU htW ξ ζ).mono ?_).fun_smul
      (W := (U ×ˢ W) ∩ O') hχ hs)).congr hU fun z hz =>
        pairComponent_scaledPair χ (hsU.2.2 _ hz.1.1).1 (htW.2.2 _ hz.1.2).1 ξ ζ
    exact fun z hz => ⟨hz.1.1, hz.1.2, hz.2⟩

/-- The exchange of the two arguments of a bilinear form. -/
def exchangeArguments : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem exchangeArguments_apply (A : E →L[ℝ] E →L[ℝ] ℝ) (ξ ζ : E) :
    exchangeArguments A ξ ζ = A ζ ξ := rfl

/-- The exchange of the two points. -/
def swapVectors : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →L[ℝ]
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.snd ℝ E₃ E₃).prod (ContinuousLinearMap.fst ℝ E₃ E₃)

/-- The family with the points exchanged together with their indices. -/
def swappedPair
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin k]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)) (p q : P.E) : (E₃ × E₃) [⋀^Fin k]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  exchangeArguments.compContinuousAlternatingMap ((L q p).compContinuousLinearMap swapVectors)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The components of the exchanged family. -/
theorem pairComponent_swappedPair (s t : M → P.E) (ξ ζ : E) :
    pairComponent (swappedPair L) s t ξ ζ =
      Manifold.pullback ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) Prod.swap
        (pairComponent L t s ζ ξ) := by
  funext z
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hd : HasMFDerivAt ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) (Prod.swap : M × M → M × M) z
      ((ContinuousLinearMap.snd ℝ (TangentSpace (𝓡 3) z.1) (TangentSpace (𝓡 3) z.2)).prod
        (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 3) z.1) (TangentSpace (𝓡 3) z.2))) :=
    (hasMFDerivAt_snd z).prodMk (hasMFDerivAt_fst z)
  show L (t z.2) (s z.1) (fun i => (v i).swap) ζ ξ = _
  rw [Manifold.pullback_apply, hd.mfderiv]
  rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The exchange keeps equivariance. -/
theorem IsEquivariantPair.swapped (h : IsEquivariantPair I L) :
    IsEquivariantPair I (swappedPair L) :=
  fun a b p q v ξ ζ => h b a q p (fun i => (v i).swap) ζ ξ

/-- The exchange of twisted forms. -/
theorem IsTwistedOn.swapped (h : IsTwistedOn Θ O L) (hO : IsOpen O) :
    IsTwistedOn Θ (Prod.swap ⁻¹' O) (swappedPair L) := by
  refine ⟨h.equivariant.swapped, fun U W s t hs ht ξ ζ => ?_⟩
  rw [pairComponent_swappedPair]
  exact (h.smooth W U t s ht hs ζ ξ).pullback
    ((hs.1.prod ht.1).inter (hO.preimage continuous_swap))
    (fun z _ => (contMDiff_snd.prodMk contMDiff_fst) z)
    (fun z hz => ⟨⟨hz.1.2, hz.1.1⟩, hz.2⟩)

/-- The exchange of derivatives. -/
theorem IsTwistedDerivOn.swapped (hL : IsTwistedOn Θ O L) (hO : IsOpen O)
    (h : IsTwistedDerivOn Θ O L D) :
    IsTwistedDerivOn Θ (Prod.swap ⁻¹' O) (swappedPair L) (swappedPair D) := by
  intro U W s t hs ht ξ ζ z hz
  rw [pairComponent_swappedPair, pairComponent_swappedPair]
  refine ((hL.smooth W U t s ht hs ζ ξ).extDeriv_pullback
      ((hs.1.prod ht.1).inter (hO.preimage continuous_swap)) (f := Prod.swap)
      (fun z _ => (contMDiff_snd.prodMk contMDiff_fst) z)
      (fun w hw => ⟨⟨hw.1.2, hw.1.1⟩, hw.2⟩) hz).trans ?_
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Manifold.pullback_apply, Manifold.pullback_apply,
    h W U t s ht hs ζ ξ z.swap ⟨⟨hz.1.2, hz.1.1⟩, hz.2⟩]

variable {B : LinearMap.BilinForm ℝ E}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i p => τ p (EuclideanSpace.single i 1)) univ}
  {K : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}

variable (M) in
/-- The pairs of distinct points. -/
def distinctPairs : Set (M × M) :=
  {z | z.1 ≠ z.2}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
theorem isOpen_distinctPairs [T2Space M] : IsOpen (distinctPairs M) :=
  isOpen_ne_fun continuous_fst continuous_snd

omit [IsManifold (𝓡 3) ∞ M] in
theorem pairComponent_eq_compValues (s t : M → P.E) (ξ ζ : E) :
    pairComponent K s t ξ ζ = fun z => (componentAt ξ ζ).compContinuousAlternatingMap
      (kernelSectionForm K s t z) := rfl

/-- The section form of a polar kernel is smooth at pairs of distinct points. -/
theorem IsPolarKernel.contDiffWithinAt (h : IsPolarKernel Θ B τ hτ K ρ) [T2Space M]
    {U W : Set M} {s t : M → P.E} (hs : IsParallelSection Θ U s) (ht : IsParallelSection Θ W t)
    {z : M × M} (hz : z ∈ (U ×ˢ W) ∩ distinctPairs M) :
    ContDiffWithinAt ℝ ∞
      (Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2) ((𝓡 3).prod (𝓡 3)) z
        (kernelSectionForm K s t))
      (range ((𝓡 3).prod (𝓡 3))) (extChartAt ((𝓡 3).prod (𝓡 3)) z z) := by
  have hopen : IsOpen {w : M × M | w.1 ∈ U ∧ w.2 ∈ W ∧ w.1 ≠ w.2} :=
    (hs.1.preimage continuous_fst).inter
      ((ht.1.preimage continuous_snd).inter isOpen_distinctPairs)
  have hz' : (extChartAt ((𝓡 3).prod (𝓡 3)) z).symm (extChartAt ((𝓡 3).prod (𝓡 3)) z z) ∈
      {w : M × M | w.1 ∈ U ∧ w.2 ∈ W ∧ w.1 ≠ w.2} := by
    rw [extChartAt_to_inv]
    exact ⟨hz.1.1, hz.1.2, hz.2⟩
  exact ((h.smooth U W s t hs ht z).contDiffAt
    (((continuousOn_extChartAt_symm z).isOpen_inter_preimage (isOpen_extChartAt_target z)
      hopen).mem_nhds ⟨mem_extChartAt_target z, hz'⟩)).contDiffWithinAt

/-- **A polar kernel is a twisted form** off the diagonal. -/
theorem IsPolarKernel.isTwistedOn (h : IsPolarKernel Θ B τ hτ K ρ) [T2Space M] :
    IsTwistedOn Θ (distinctPairs M) K := by
  refine ⟨h.equivariant, fun U W s t hs ht ξ ζ z hz => ?_⟩
  rw [pairComponent_eq_compValues, Manifold.formInChartB_comp_continuousLinearMap]
  exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (E₃ × E₃) (E →L[ℝ] E →L[ℝ] ℝ) ℝ
    (Fin 2) (componentAt ξ ζ)).contDiff.comp_contDiffWithinAt (h.contDiffWithinAt hs ht hz)

/-- **A polar kernel is closed** off the diagonal. -/
theorem IsPolarKernel.isTwistedDerivOn (h : IsPolarKernel Θ B τ hτ K ρ) [T2Space M] :
    IsTwistedDerivOn Θ (distinctPairs M) K 0 := by
  intro U W s t hs ht ξ ζ z hz
  rw [pairComponent_eq_compValues,
    Manifold.extDeriv_comp_apply (componentAt ξ ζ)
      ((h.contDiffWithinAt hs ht hz).differentiableWithinAt (by simp)),
    h.closed U W s t hs ht z hz.1.1 hz.1.2 hz.2]
  rfl

end Gauge.AxelrodSinger

end
