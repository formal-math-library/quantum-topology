/-
The odd part of a family under the exchange of the points.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Family.FamilyKernel
import Canon.Lemmas.Gauge.AxelrodSinger.Family.Exchange
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.SelfLoop

/-!
# The odd part of a family of kernels

Half the difference of a closed form on the parameter and the pairs of points and of its exchange
is odd.  If the form has on the face a diagonal part with zero contraction less the inner product
times the angular form, its odd part is a polar family: the angular form is odd and the bracket
sees only the odd part of the diagonal part.

## Main definitions and results

* `Gauge.AxelrodSinger.familyAntisymm`, `Gauge.AxelrodSinger.diagonalAntisymm`: the odd parts.
* `Gauge.AxelrodSinger.isPolarFamily_familyAntisymm`: the polar family.

This file contains lemmas and auxiliary definitions only.
-/

open MulOpposite Set Filter Manifold Module
open scoped Manifold ContDiff Topology
open Manifold3.KKT (familyModel)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

/-- The exchange of the two points with the parameter kept. -/
def exchangeVectors : (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →L[ℝ]
    ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap swapVectors

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}

/-- Half the difference of a family and of its exchange. -/
def familyAntisymm
    (Ω : ℝ → P.E → P.E → (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) (t : ℝ) (p q : P.E) :
    (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ) :=
  (2⁻¹ : ℝ) • (Ω t p q - exchangeArguments.compContinuousAlternatingMap
    ((Ω t q p).compContinuousLinearMap exchangeVectors))

/-- The odd part of a diagonal part in the two indices. -/
def diagonalAntisymm
    (ρ : ℝ × P.E → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
    (x : ℝ × P.E) : (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  (2⁻¹ : ℝ) • (ρ x - exchangeArguments.compContinuousAlternatingMap (ρ x))

variable {Ω : ℝ → P.E → P.E → (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ : ℝ × P.E → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
theorem familyAntisymm_apply (t : ℝ) (p q : P.E) (v : Fin 2 → ℝ × E₃ × E₃) (ξ ζ : E) :
    familyAntisymm Ω t p q v ξ ζ =
      2⁻¹ * (Ω t p q v ξ ζ - Ω t q p (fun i => ((v i).1, (v i).2.swap)) ζ ξ) := rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
theorem diagonalAntisymm_apply (x : ℝ × P.E) (v : Fin 2 → ℝ × E₃) (ξ ζ : E) :
    diagonalAntisymm ρ x v ξ ζ = 2⁻¹ * (ρ x v ξ ζ - ρ x v ζ ξ) := rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- The components of the odd part. -/
theorem familyPairComponent_familyAntisymm (s t : M → P.E) (ξ ζ : E) :
    familyPairComponent (familyAntisymm Ω) s t ξ ζ = (2⁻¹ : ℝ) •
      (familyPairComponent Ω s t ξ ζ - Manifold.pullback familyModel familyModel
        (fun z : ℝ × (M × M) => (z.1, z.2.swap)) (familyPairComponent Ω t s ζ ξ)) := by
  funext z
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hw : HasMFDerivAt I₂ I₂ (Prod.swap : M × M → M × M) z.2
      ((ContinuousLinearMap.snd ℝ (TangentSpace (𝓡 3) z.2.1) (TangentSpace (𝓡 3) z.2.2)).prod
        (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 3) z.2.1) (TangentSpace (𝓡 3) z.2.2))) :=
    (hasMFDerivAt_snd z.2).prodMk (hasMFDerivAt_fst z.2)
  have hd : HasMFDerivAt familyModel familyModel (fun z : ℝ × (M × M) => (z.1, z.2.swap)) z _ :=
    (hasMFDerivAt_fst z).prodMk (hw.comp z (hasMFDerivAt_snd z))
  rw [Pi.smul_apply, Pi.sub_apply]
  show 2⁻¹ * (Ω z.1 (s z.2.1) (t z.2.2) v ξ ζ -
      Ω z.1 (t z.2.2) (s z.2.1) (fun i => ((v i).1, (v i).2.swap)) ζ ξ) =
    2⁻¹ * (Ω z.1 (s z.2.1) (t z.2.2) v ξ ζ - Manifold.pullback familyModel familyModel
      (fun z : ℝ × (M × M) => (z.1, z.2.swap)) (familyPairComponent Ω t s ζ ξ) z v)
  rw [Manifold.pullback_apply, hd.mfderiv]
  rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- At a value where the family is an odd kernel the odd part is that kernel. -/
theorem familySlice_familyAntisymm {t : ℝ}
    {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)}
    (h : ∀ p q, P.proj p ≠ P.proj q → familySlice Ω t p q = L p q)
    (hL : ∀ p q : P.E, P.proj p ≠ P.proj q → ∀ (v : Fin 2 → EuclideanSpace ℝ (Fin 3)
      × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E), L q p (fun i => (v i).swap) ζ ξ = -L p q v ξ ζ)
    {p q : P.E} (hne : P.proj p ≠ P.proj q) :
    familySlice (familyAntisymm Ω) t p q = L p q := by
  ext v ξ ζ
  show 2⁻¹ * (familySlice Ω t p q v ξ ζ -
    familySlice Ω t q p (fun i => (v i).swap) ζ ξ) = L p q v ξ ζ
  rw [h p q hne, h q p hne.symm, hL p q hne]
  ring

variable {B : LinearMap.BilinForm ℝ E} [T2Space M] [FiniteDimensional ℝ E]
  {o : Manifold.Orientation (𝓡 3) M}
  {τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}

/-- **The odd part of a closed form with the polar value on the face is a polar family.** -/
theorem isPolarFamily_familyAntisymm (hd : IsFamilyData o τ α)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i p => τ 0 p (EuclideanSpace.single i 1)) univ)
    (hB : ∀ x y, B x y = B y x)
    (he : ∀ (t : ℝ) (a b : G) (p q : P.E) (v : Fin 2 → ℝ × EuclideanSpace ℝ (Fin 3)
      × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E), Ω t (op a • p) (op b • q) v ξ ζ =
        Ω t p q v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G b ζ))
    (hsc : ∀ (U W : Set M) (s t : M → P.E), IsParallelSection Θ U s → IsParallelSection Θ W t →
      ∀ ξ ζ : E, Manifold.IsSmoothFormOn familyModel (univ ×ˢ ((U ×ˢ W) ∩ distinctPairs M))
          (familyPairComponent Ω s t ξ ζ) ∧
        ∀ z ∈ (univ : Set ℝ) ×ˢ ((U ×ˢ W) ∩ distinctPairs M),
          Manifold.extDeriv familyModel (familyPairComponent Ω s t ξ ζ) z = 0)
    (hρe : ∀ (t : ℝ) (a : G) (p : P.E) (v : Fin 2 → ℝ × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
      ρ (t, op a • p) v ξ ζ = ρ (t, p) v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G a ζ))
    (hρz : HasZeroContraction I G B ρ)
    (hv : ∀ (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ (ξ ζ : E) (x₀ : M),
      HasFaceValue familyModel (familyChartPair x₀) (univ ×ˢ chartPairDomain x₀ U) familyDepth
        familyFace (familyPairComponent Ω s s ξ ζ) fun q =>
          (show (ℝ × PolarSpace) [⋀^Fin 2]→L[ℝ] ℝ from
            Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) (𝓘(ℝ, ℝ).prod (𝓡 3)) (familyPlace x₀)
              (familyDiagComponent ρ s ξ ζ) q) -
            B ξ ζ • angularForm (fun q => framedDirection x₀ (τ q.1) (q.2.1, q.2.2.2))
              (familyConnection α x₀) q) :
    IsPolarFamily Θ B τ α (familyAntisymm Ω) (diagonalAntisymm ρ) := by
  have hsc' : ∀ (U W : Set M) (s t : M → P.E), IsParallelSection Θ U s →
      IsParallelSection Θ W t → ∀ ξ ζ : E,
      Manifold.IsSmoothFormOn familyModel (univ ×ˢ ((U ×ˢ W) ∩ distinctPairs M))
          (familyPairComponent (familyAntisymm Ω) s t ξ ζ) ∧
        ∀ z ∈ (univ : Set ℝ) ×ˢ ((U ×ˢ W) ∩ distinctPairs M),
          Manifold.extDeriv familyModel (familyPairComponent (familyAntisymm Ω) s t ξ ζ) z = 0 := by
    intro U W s t hs ht ξ ζ
    set S : Set (ℝ × (M × M)) := univ ×ˢ ((U ×ˢ W) ∩ distinctPairs M)
    set S' : Set (ℝ × (M × M)) := univ ×ˢ ((W ×ˢ U) ∩ distinctPairs M)
    have hS : IsOpen S := isOpen_univ.prod ((hs.1.prod ht.1).inter isOpen_distinctPairs)
    have hX : ∀ z ∈ S, ContMDiffAt familyModel familyModel ∞
        (fun z : ℝ × (M × M) => (z.1, z.2.swap)) z := fun z _ =>
      contMDiffAt_fst.prodMk ((contMDiffAt_snd.prodMk contMDiffAt_fst).comp z contMDiffAt_snd)
    have hmaps : MapsTo (fun z : ℝ × (M × M) => (z.1, z.2.swap)) S S' := fun z hz =>
      ⟨mem_univ _, ⟨hz.2.1.2, hz.2.1.1⟩, Ne.symm hz.2.2⟩
    obtain ⟨h₁, h₁d⟩ := hsc U W s t hs ht ξ ζ
    obtain ⟨h₂, h₂d⟩ := hsc W U t s ht hs ζ ξ
    have h₂' := h₂.pullback hS hX hmaps
    rw [familyPairComponent_familyAntisymm]
    refine ⟨(h₁.sub h₂').smul _, fun z hz => ?_⟩
    rw [Manifold.extDeriv_smul, Pi.smul_apply, h₁.extDeriv_sub h₂' hz, h₁d z hz,
      h₂.extDeriv_pullback hS hX hmaps hz,
      pullback_apply_congr (f := fun z : ℝ × (M × M) => (z.1, z.2.swap)) (η' := 0)
        ((h₂d _ (hmaps hz)).trans rfl), Manifold.pullback_zero]
    simp
  have hall := fun (U W : Set M) (s t : M → P.E) (hs : IsParallelSection Θ U s)
      (ht : IsParallelSection Θ W t) => smooth_closed_of_components (familyAntisymm Ω) s t
    (fun ξ ζ => (hsc' U W s t hs ht ξ ζ).1) fun ξ ζ => (hsc' U W s t hs ht ξ ζ).2
  refine ⟨fun t a b p q v ξ ζ => ?_, fun U W s t hs ht p₀ => ?_,
    fun U W s t hs ht z h1 h2 h3 => (hall U W s t hs ht).2 z ⟨mem_univ _, ⟨h1, h2⟩, h3⟩,
    fun t p q _ v ξ ζ => ?_, fun t a p v ξ ζ => ?_, fun x v ξ ζ => ?_, fun b hb x v a => ?_,
    fun x₀ U s hs ξ ζ => ?_⟩
  · exact congrArg₂ (fun x y : ℝ => 2⁻¹ * (x - y)) (he t a b p q v ξ ζ) (he t b a q p _ ζ ξ)
  · exact ((hall U W s t hs ht).1 p₀).mono fun z hz =>
      ⟨hz.1, mem_univ _, ⟨hz.2.1, hz.2.2.1⟩, hz.2.2.2⟩
  · rw [familyAntisymm_apply, familyAntisymm_apply]
    simp only [Prod.swap_swap, Prod.mk.eta]
    ring
  · exact congrArg₂ (fun x y : ℝ => 2⁻¹ * (x - y)) (hρe t a p v ξ ζ) (hρe t a p v ζ ξ)
  · rw [diagonalAntisymm_apply, diagonalAntisymm_apply]
    ring
  · have : LieGroup I (minSmoothness ℝ 3) G := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact LieGroup.of_le (I := I) (n := ∞) (WithTop.coe_le_coe.2 le_top)
    have h0 := hρz b hb x v a
    have h1 : ∑ c, ∑ d, structureConstant I (G := G) B b a c d * ρ x v (b d) (b c) = 0 := by
      rw [Finset.sum_comm, ← neg_eq_zero, ← Finset.sum_neg_distrib]
      refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) h0
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun d _ => by
        rw [structureConstant_swap (G := G) (B := B) (I := I) b a c d, neg_mul, neg_neg]
    simp only [diagonalAntisymm_apply, mul_left_comm _ (2⁻¹ : ℝ), mul_sub, ← Finset.mul_sum,
      Finset.sum_sub_distrib, h0, h1, sub_self, mul_zero]
  · have hX := hasFaceValue_exchange hd hτ x₀ hs.1 (familyDiagComponent ρ s ζ ξ) (B ζ ξ)
      (hv U s hs ζ ξ x₀)
    obtain ⟨F, hF, hFp, hFf⟩ := ((((hv U s hs ξ ζ x₀).sub hX).smul (2⁻¹ : ℝ)).congr
      (η' := familyPairComponent (familyAntisymm Ω) s s ξ ζ) fun y _ _ => by
        rw [familyPairComponent_familyAntisymm]).congr_value (v' := fun q =>
      (show (ℝ × PolarSpace) [⋀^Fin 2]→L[ℝ] ℝ from
        Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) (𝓘(ℝ, ℝ).prod (𝓡 3)) (familyPlace x₀)
          (familyDiagComponent (diagonalAntisymm ρ) s ξ ζ) q) -
        B ξ ζ • angularForm (fun q => framedDirection x₀ (τ q.1) (q.2.1, q.2.2.2))
          (familyConnection α x₀) q) fun q _ _ => by
      refine congrArg (fun A : (ℝ × PolarSpace) [⋀^Fin 2]→L[ℝ] ℝ =>
        A.compContinuousLinearMap familyFace) (ContinuousAlternatingMap.ext fun u => ?_)
      simp only [Pi.smul_apply, Pi.sub_apply]
      generalize angularForm (fun q => framedDirection x₀ (τ q.1) (q.2.1, q.2.2.2))
        (familyConnection α x₀) q = A₁
      have hp : ∀ η : (y : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) y [⋀^Fin 2]→L[ℝ] ℝ,
          Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) (𝓘(ℝ, ℝ).prod (𝓡 3)) (familyPlace x₀) η q u =
            η (familyPlace x₀ q) fun i => mfderiv 𝓘(ℝ, ℝ × PolarSpace) (𝓘(ℝ, ℝ).prod (𝓡 3))
              (familyPlace x₀) q (u i) := fun η => Manifold.pullback_apply ..
      show 2⁻¹ * ((Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) (𝓘(ℝ, ℝ).prod (𝓡 3)) (familyPlace x₀)
            (familyDiagComponent ρ s ξ ζ) q u - B ξ ζ * A₁ u) -
          (Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) (𝓘(ℝ, ℝ).prod (𝓡 3)) (familyPlace x₀)
            (familyDiagComponent ρ s ζ ξ) q u + B ζ ξ * A₁ u)) =
        Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) (𝓘(ℝ, ℝ).prod (𝓡 3)) (familyPlace x₀)
          (familyDiagComponent (diagonalAntisymm ρ) s ξ ζ) q u - B ξ ζ * A₁ u
      rw [hp, hp, hp, hB ζ ξ]
      show _ = 2⁻¹ * (familyDiagComponent ρ s ξ ζ (familyPlace x₀ q) (fun i => mfderiv
          𝓘(ℝ, ℝ × PolarSpace) (𝓘(ℝ, ℝ).prod (𝓡 3)) (familyPlace x₀) q (u i)) -
        familyDiagComponent ρ s ζ ξ (familyPlace x₀ q) fun i => mfderiv
          𝓘(ℝ, ℝ × PolarSpace) (𝓘(ℝ, ℝ).prod (𝓡 3)) (familyPlace x₀) q (u i)) - _
      ring
    refine ⟨F, hF, fun q hq hpos => hFp q ⟨mem_univ _, hq⟩ hpos, fun q hq h0 a b ha hb => ?_⟩
    have hab : ∀ i, familyFace (![a, b] i) = ![a, b] i := by
      intro i
      fin_cases i
      exacts [familyFace_of_depth_eq_zero ha, familyFace_of_depth_eq_zero hb]
    have he' := congrArg (fun A : (ℝ × PolarSpace) [⋀^Fin 2]→L[ℝ] ℝ => A ![a, b])
      (hFf q ⟨mem_univ _, hq⟩ h0)
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, hab]
      at he'
    refine he'.trans ?_
    generalize angularForm (fun q => framedDirection x₀ (τ q.1) (q.2.1, q.2.2.2))
      (familyConnection α x₀) q = A₁
    show familyDiagComponent (diagonalAntisymm ρ) s ξ ζ (familyPlace x₀ q)
        (fun i => mfderiv 𝓘(ℝ, ℝ × PolarSpace) (𝓘(ℝ, ℝ).prod (𝓡 3)) (familyPlace x₀) q
          (![a, b] i)) - B ξ ζ * A₁ ![a, b] =
      diagonalAntisymm ρ (q.1, s (chartPair x₀ q.2).1)
          ![placeDifferential x₀ q a, placeDifferential x₀ q b] ξ ζ - B ξ ζ * A₁ ![a, b]
    have hfun : (fun i => placeDifferential x₀ q (![a, b] i)) =
        ![placeDifferential x₀ q a, placeDifferential x₀ q b] :=
      funext fun i => by fin_cases i <;> rfl
    rw [← hfun, (hasMFDerivAt_familyPlace hq.1).mfderiv]
    rfl

end Gauge.AxelrodSinger

end
