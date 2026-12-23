/-
Twisted forms that are smooth across the diagonal.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Family.TwistedContraction

/-!
# Twisted forms across the diagonal

A twisted form smooth on all pairs restricts to a form on `M` with values in `ad P ⊗ ad P`, which
is its value on the diagonal and which has as derivative the restriction of its derivative.  There
are cut-off functions supported near the diagonal and one near it.

## Main definitions and results

* `Gauge.AxelrodSinger.diagonalRestriction`: the restriction.
* `Gauge.AxelrodSinger.IsTwistedOn.hasDiagonalValue`: it is the value.
* `Gauge.AxelrodSinger.exists_diagonalCutoff`: the functions.

This file contains lemmas and auxiliary definitions only.
-/

open MulOpposite Set Filter Manifold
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

variable (M) in
/-- **Cut-off functions at the diagonal.** -/
theorem exists_diagonalCutoff [T2Space M] [CompactSpace M] {N : Set (M × M)} (hN : IsOpen N)
    (hdiag : ∀ y, (y, y) ∈ N) :
    ∃ χ : M × M → ℝ, ContMDiff ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ χ ∧ tsupport χ ⊆ N ∧
      ∀ y, ∀ᶠ z in 𝓝 (y, y), χ z = 1 := by
  have hc : IsClosed (diagonal M) := isClosed_diagonal
  obtain ⟨N', hN'o, hsub, hcl⟩ := normal_exists_closure_subset hc hN fun z hz => by
    rw [show z = (z.1, z.1) from Prod.ext rfl hz.symm]
    exact hdiag z.1
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I₂ hc
    (n := (⊤ : ℕ∞)) (t := N') (by rwa [hN'o.interior_eq])
  refine ⟨f, f.contMDiff, ?_, fun y => ?_⟩
  · refine (closure_mono fun z hz => ?_).trans hcl
    exact Classical.byContradiction fun h => hz (hf0 z h)
  · exact hf1.filter_mono (nhds_le_nhdsSet (show (y, y) ∈ diagonal M from rfl))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {k : ℕ} {O : Set (M × M)}
  {L L' : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin k]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Equivariant families with the same components along one pair of sections agree over the
pair of points. -/
theorem IsEquivariantPair.eq_of_pairComponent (hL : IsEquivariantPair I L)
    (hL' : IsEquivariantPair I L') {s t : M → P.E} {z : M × M} (hs : P.proj (s z.1) = z.1)
    (ht : P.proj (t z.2) = z.2)
    (h : ∀ ξ ζ, pairComponent L s t ξ ζ z = pairComponent L' s t ξ ζ z) {p q : P.E}
    (hp : P.proj p = z.1) (hq : P.proj q = z.2) : L p q = L' p q := by
  obtain ⟨a, rfl⟩ := P.exists_smul_eq (hs.trans hp.symm)
  obtain ⟨b, rfl⟩ := P.exists_smul_eq (ht.trans hq.symm)
  refine ContinuousAlternatingMap.ext fun v => ContinuousLinearMap.ext fun ξ =>
    ContinuousLinearMap.ext fun ζ => ?_
  rw [hL a b, hL' a b]
  exact congrArg (fun A : (E₃ × E₃) [⋀^Fin k]→L[ℝ] ℝ => A v) (h _ _)

/-- A twisted derivative is closed. -/
theorem IsTwistedDerivOn.deriv_zero (hO : IsOpen O) (hL : IsTwistedOn Θ O L)
    {D : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin (k + 1)]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)}
    (h : IsTwistedDerivOn Θ O L D) : IsTwistedDerivOn Θ O D 0 := by
  intro U W s t hs ht ξ ζ z hz
  have hV : IsOpen ((U ×ˢ W) ∩ O) := (hs.1.prod ht.1).inter hO
  rw [extDeriv_congr_of_eqOn hV (η' := Manifold.extDeriv I₂ (pairComponent L s t ξ ζ))
      (fun w hw => (h U W s t hs ht ξ ζ w hw).symm) hz,
    extDeriv_extDeriv_apply hV (hL.smooth U W s t hs ht ξ ζ) hz]
  rfl

/-- The vector at both points. -/
def diagonalVectors : EuclideanSpace ℝ (Fin 3) →L[ℝ]
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.id ℝ E₃).prod (ContinuousLinearMap.id ℝ E₃)

/-- The restriction of a family on pairs to the diagonal. -/
def diagonalRestriction
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin k]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)) (p : P.E) : E₃ [⋀^Fin k]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  (L p p).compContinuousLinearMap diagonalVectors

omit [IsManifold (𝓡 3) ∞ M] in
/-- The components of the restriction. -/
theorem diagComponent_diagonalRestriction (s : M → P.E) (ξ ζ : E) :
    diagComponent (diagonalRestriction L) s ξ ζ =
      Manifold.pullback (𝓡 3) ((𝓡 3).prod (𝓡 3)) (fun y => (y, y))
        (pairComponent L s s ξ ζ) := by
  funext y
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hd : HasMFDerivAt (𝓡 3) ((𝓡 3).prod (𝓡 3)) (fun y : M => (y, y)) y
      ((ContinuousLinearMap.id ℝ (TangentSpace (𝓡 3) y)).prod
        (ContinuousLinearMap.id ℝ (TangentSpace (𝓡 3) y))) :=
    (hasMFDerivAt_id y).prodMk (hasMFDerivAt_id y)
  rw [Manifold.pullback_apply, hd.mfderiv]
  rfl

/-- The restriction of a twisted form on all pairs is a form on `M`. -/
theorem IsTwistedOn.isDiagonalForm (h : IsTwistedOn Θ univ L) :
    IsDiagonalForm Θ (diagonalRestriction L) := by
  refine ⟨fun a p v ξ ζ => h.equivariant a a p p (fun i => diagonalVectors (v i)) ξ ζ,
    fun U s hs ξ ζ => ?_⟩
  rw [diagComponent_diagonalRestriction]
  exact (h.smooth U U s s hs hs ξ ζ).pullback hs.1
    (fun y _ => contMDiffAt_id.prodMk contMDiffAt_id) fun y hy => ⟨⟨hy, hy⟩, mem_univ _⟩

/-- **The derivative of the restriction** is the restriction of the derivative. -/
theorem IsTwistedDerivOn.isDiagonalDeriv (hL : IsTwistedOn Θ univ L)
    {D : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin (k + 1)]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)}
    (h : IsTwistedDerivOn Θ univ L D) :
    IsDiagonalDeriv Θ (diagonalRestriction L) (diagonalRestriction D) := by
  intro U s hs ξ ζ y hy
  rw [diagComponent_diagonalRestriction, diagComponent_diagonalRestriction,
    (hL.smooth U U s s hs hs ξ ζ).extDeriv_pullback (f := fun y : M => (y, y)) hs.1
      (fun y _ => contMDiffAt_id.prodMk contMDiffAt_id) (fun y hy => ⟨⟨hy, hy⟩, mem_univ _⟩) hy]
  exact pullback_apply_congr (h U U s s hs hs ξ ζ (y, y) ⟨⟨hy, hy⟩, mem_univ _⟩)

/-- **A form smooth across the diagonal has its restriction as value there.** -/
theorem IsTwistedOn.hasDiagonalValue (h : IsTwistedOn Θ univ L) :
    HasDiagonalValue Θ L (diagonalRestriction L) := by
  intro x₀ U s hs ξ ζ
  have hQ : ∀ q ∈ chartPairDomain x₀ U,
      ContMDiffAt 𝓘(ℝ, PolarSpace) I₂ ∞ (chartPair x₀) q :=
    fun q hq => contMDiffAt_chartPair hq.1 hq.2.1
  refine (hasFaceValue_of_smooth (ℓ := polarDepth) (π := polarFace)
    (isOpen_chartPairDomain x₀ hs.1) hQ (h.smooth U U s s hs hs ξ ζ)
    fun q hq => ⟨⟨hq.2.2.1, hq.2.2.2.1⟩, mem_univ _⟩).congr_value fun q hq h0 => ?_
  rw [diagComponent_diagonalRestriction]
  set η := pairComponent L s s ξ ζ
  set ψ : PolarSpace → M := fun q => (extChartAt (𝓡 3) x₀).symm q.1
  have hπq := polarFace_of_depth_eq_zero h0
  have hψ : MDifferentiableAt 𝓘(ℝ, PolarSpace) (𝓡 3) ψ q :=
    ((((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hq.1)).comp q (f := fun q : PolarSpace => q.1)
        contDiffAt_fst.contMDiffAt)).mdifferentiableAt (by simp)
  have hπd : MDifferentiableAt 𝓘(ℝ, PolarSpace) 𝓘(ℝ, PolarSpace) polarFace q :=
    polarFace.differentiableAt.mdifferentiableAt
  have hδ : MDifferentiableAt (𝓡 3) I₂ (fun y : M => (y, y)) (ψ q) :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_id
  refine ContinuousAlternatingMap.ext fun w => ?_
  show Manifold.pullback 𝓘(ℝ, PolarSpace) I₂ (chartPair x₀) η q (fun i => polarFace (w i)) =
    Manifold.pullback 𝓘(ℝ, PolarSpace) (𝓡 3) ψ
      (Manifold.pullback (𝓡 3) I₂ (fun y => (y, y)) η) q fun i => polarFace (w i)
  rw [pullback_pullback_at hδ hψ η]
  have hcomp : ∀ Φ : PolarSpace → M × M, MDifferentiableAt 𝓘(ℝ, PolarSpace) I₂ Φ q →
      Manifold.pullback 𝓘(ℝ, PolarSpace) I₂ Φ η q (fun i => polarFace (w i)) =
        Manifold.pullback 𝓘(ℝ, PolarSpace) I₂ (fun y => Φ (polarFace y)) η q w := by
    intro Φ hΦ
    rw [← pullback_pullback_at (g := fun y => polarFace y) (by rwa [hπq]) hπd η]
    show _ = Manifold.pullback 𝓘(ℝ, PolarSpace) I₂ Φ η (polarFace q) fun i =>
      (mfderiv 𝓘(ℝ, PolarSpace) 𝓘(ℝ, PolarSpace) polarFace q : PolarSpace →L[ℝ] PolarSpace) (w i)
    rw [mfderiv_eq_fderiv, polarFace.fderiv, hπq]
    rfl
  rw [hcomp _ ((hQ q hq).mdifferentiableAt (by simp)), hcomp (fun y => (ψ y, ψ y)) (hδ.comp q hψ)]
  refine congrArg (fun A : PolarSpace [⋀^Fin k]→L[ℝ] ℝ => A w) (pullback_eq_of_eventuallyEq η
    (Eventually.of_forall fun y => ?_))
  exact Prod.ext rfl ((chartPair_of_depth_zero x₀ rfl).trans rfl)

end Gauge.AxelrodSinger

end
