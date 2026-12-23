/-
Regular structures for long necks on the product of the target with planes.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Embedding
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NearRegular
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TargetEmbedding

/-!
# The structures of a neck

Two transverse isotropic submanifolds of the product of a fibre with planes have regular discs, also
those with poles, for structures near the complex one on the product of the target with the planes.

## Main results

* `SymplecticKhovanov.exists_isClosedEmbedding_planes`: products of submanifolds with planes.
* `SymplecticKhovanov.IsPoleTarget.exists_isNeckPath`: the structures.
-/

open Set Function EmbeddedKahler HeegaardFloer SeidelSmith FurtherProofs.SeidelSmith
open scoped Manifold ContDiff Topology ENNReal
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (IsRegularDisc)
open Manifold.IsChartExtension (restrictPath)

noncomputable section

universe u

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

section Product

variable {d N : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- **The product of a closed submanifold with planes** is one. -/
theorem isClosedEmbedding_planes {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] {e : X → W}
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ e) (hec : Topology.IsClosedEmbedding e)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) e x))
    {L : W × (Fin N → ℂ) →L[ℝ] W'} (hL : Injective L) :
    ContMDiff 𝓘(ℝ, Fin (d + N) → ℂ) 𝓘(ℝ, W') ∞ (fun p : X × (Fin N → ℂ) => L (e p.1, p.2)) ∧
      Topology.IsClosedEmbedding (fun p : X × (Fin N → ℂ) => L (e p.1, p.2)) ∧
      ∀ p, Injective (mfderiv 𝓘(ℝ, Fin (d + N) → ℂ) 𝓘(ℝ, W')
        (fun p : X × (Fin N → ℂ) => L (e p.1, p.2)) p) := by
  refine ⟨L.contDiff.contMDiff.comp (((he.comp contMDiff_fst).prodMk_space contMDiff_snd).comp
    contMDiff_ofJoined), (LinearMap.isClosedEmbedding_of_injective (f := L.toLinearMap)
      (LinearMap.ker_eq_bot.2 hL)).comp (hec.prodMap Topology.IsClosedEmbedding.id), fun p => ?_⟩
  have h1 := ((he p.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    (hasMFDerivAt_joinFst (d := d) (n := N) p)
  have h2 := hasMFDerivAt_joinSnd (d := d) (n := N) p
  have h3 := L.hasFDerivAt.hasMFDerivAt.comp p
    (show HasMFDerivAt 𝓘(ℝ, Fin (d + N) → ℂ) 𝓘(ℝ, W × (Fin N → ℂ))
      (fun p : X × (Fin N → ℂ) => (e p.1, p.2)) p _ from ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩)
  rw [show (fun p : X × (Fin N → ℂ) => L (e p.1, p.2)) = L ∘ fun p => (e p.1, p.2) from rfl,
    h3.mfderiv]
  refine hL.comp fun v w hvw => (joinEquiv d N).symm.injective ?_
  have h4 := Prod.ext_iff.1 hvw
  exact Prod.ext (hinj p.1 h4.1) h4.2

/-- The same for an isometry on a part of the submanifold. -/
theorem exists_isClosedEmbedding_planes {E P : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    [FiniteDimensional ℂ P] {e : X → ℝ × E × E}
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ × E × E) ∞ e) (hec : Topology.IsClosedEmbedding e)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ × E × E) e x))
    (T : (E × (Fin N → ℂ)) ≃L[ℝ] P) :
    ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (f : X × (Fin N → ℂ) → W) (L : P →ₗᵢ[ℝ] W) (c : W),
      ContMDiff 𝓘(ℝ, Fin (d + N) → ℂ) 𝓘(ℝ, W) ∞ f ∧ Topology.IsClosedEmbedding f ∧
        (∀ p, Injective (mfderiv 𝓘(ℝ, Fin (d + N) → ℂ) 𝓘(ℝ, W) f p)) ∧
          ∀ x y ζ, e x = (1, y, 0) → f (x, ζ) = c + L (T (y, ζ)) := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let _ : InnerProductSpace ℝ P := InnerProductSpace.complexToReal
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : FiniteDimensional ℝ P := FiniteDimensional.complexToReal P
  let B : (ℝ × E × E) × (Fin N → ℂ) →L[ℝ] WithLp 2 (P × WithLp 2 (ℝ × E)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
      ((T.toContinuousLinearMap.comp
        (((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
          (ContinuousLinearMap.fst ℝ _ _))).prod (ContinuousLinearMap.snd ℝ _ _))).prod
        ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
          (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
            ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
              (ContinuousLinearMap.fst ℝ _ _))))))
  have hB : ∀ r y y' ζ, B ((r, y, y'), ζ) = WithLp.toLp 2 (T (y, ζ), WithLp.toLp 2 (r, y')) :=
    fun r y y' ζ => rfl
  have hL : Injective B := by
    rintro ⟨⟨r, y, y'⟩, ζ⟩ ⟨⟨r₁, y₁, y₁'⟩, ζ₁⟩ h
    rw [hB, hB, (WithLp.toLp_injective 2).eq_iff, Prod.mk.injEq, T.injective.eq_iff,
      (WithLp.toLp_injective 2).eq_iff] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
    rfl
  obtain ⟨h1, h2, h3⟩ := isClosedEmbedding_planes (N := N) he hec hinj hL
  refine ⟨WithLp 2 (P × WithLp 2 (ℝ × E)), inferInstance, inferInstance, inferInstance, _,
    { toFun := fun y => WithLp.toLp 2 (y, 0), map_add' := fun x y => ?_, map_smul' := fun r y => ?_,
      norm_map' := fun y => ?_ },
    WithLp.toLp 2 (0, WithLp.toLp 2 (1, 0)), h1, h2, h3, fun x y ζ hx => ?_⟩
  · rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero]
  · rw [← WithLp.toLp_smul, Prod.smul_mk, smul_zero]
    rfl
  · exact WithLp.norm_toLp_fst 2 _ _ y
  · refine (congrArg (fun p => B (p, ζ)) hx).trans ((hB 1 y 0 ζ).trans ?_)
    exact congrArg (WithLp.toLp 2) (Prod.ext (zero_add _).symm (add_zero _).symm)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {ι : M → E} {j : M → X} {e : X → ℝ × E × E}

/-- **Regular structures on a product with planes**, for an extension of a Kähler submanifold that
is itself a closed submanifold. -/
theorem exists_isNeckPath_planes (hj : Manifold.IsChartExtension (Fin d → ℂ) j)
    (hι : IsKahlerEmbedding (d := d) ι)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ × E × E) ∞ e) (hec : Topology.IsClosedEmbedding e)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ × E × E) e x)) {B : Set M}
    (heB : ∀ x ∈ B, ∀ᶠ y in 𝓝 x, e (j y) = (1, ι y, 0)) {s : ℝ} (hs : 0 < s)
    {Tα Tβ : Set (M × (Fin N → ℂ))} (hT : IsStraightPair (d := d + N) Tα Tβ)
    (hα : IsClosed (Prod.map j id '' Tα)) (hβ : IsClosed (Prod.map j id '' Tβ))
    (hfin : (Tα ∩ Tβ).Finite) (hαB : ∀ p ∈ Tα, p.1 ∈ B) (hβB : ∀ p ∈ Tβ, p.1 ∈ B)
    (hα' : ∀ x ∈ Tα, ∀ v ∈ tangentVectors (d := d + N) Tα x,
      ∀ w ∈ tangentVectors (d := d + N) Tα x, inducedForm (planesEmbedding s N ι) x v w = 0)
    (hβ' : ∀ x ∈ Tβ, ∀ v ∈ tangentVectors (d := d + N) Tβ x,
      ∀ w ∈ tangentVectors (d := d + N) Tβ x, inducedForm (planesEmbedding s N ι) x v w = 0)
    {U : Set (M × (Fin N → ℂ))} (hU : IsOpen U) (hTU : Tα ∩ Tβ ⊆ U) (hUB : ∀ p ∈ U, p.1 ∈ B)
    {T : Set ℝ} (hTo : IsOpen T)
    (hT' : (T ∩ Ioo (0 : ℝ) 1).Nonempty) {c : ℝ} (hc : 1 < c) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) :
    ∃ C ⊆ U, ∃ K, IsNeckPath (d := d + N) p c T C Tα Tβ (Prod.map j id : _ → X × (Fin N → ℂ))
      (planesEmbedding s N ι) K := by
  obtain ⟨W, _, _, _, f, L, c₀, hf, hfc, hfd, hfe⟩ :=
    exists_isClosedEmbedding_planes he hec hinj (planesEquiv N E hs.ne')
  refine exists_isNeckPath (A := {p : M × (Fin N → ℂ) | p.1 ∈ B}) (isChartExtension_prodMap hj)
    (isKahlerEmbedding_planesEmbedding hs hι) ?_ hf hfc hfd L (c₀ := c₀) (fun p hp => ?_) hT hα hβ
    hfin hαB hβB hα' hβ' hU hTU hUB hTo hT' hc hp hp'
  · rw [complexStructurePath_prod]
    exact isAlmostComplexPath_prodPath hI ComplexStructurePath.isAlmostComplexPath_smul_I
  · filter_upwards [(continuous_fst.tendsto p).eventually (heB p.1 hp)] with q hq
    exact hfe _ _ _ hq

end Product

variable {n N : ℕ} {M Z X : Type*} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [TopologicalSpace Z] [ChartedSpace (Fin (2 * n) → ℂ) Z] [TopologicalSpace X]
  [ChartedSpace (Fin (2 * n) → ℂ) X] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X]
  {ι : M → Slice n} {κ : Z → Slice n} {j : M → X} {i : Z → X}

/-- **The structures of a neck** on the product of the target with planes. -/
theorem IsPoleTarget.exists_isNeckPath [T2Space X] [SecondCountableTopology X]
    (h : IsPoleTarget ι κ j i) (hι : IsKahlerEmbedding (d := 2 * n) ι)
    (hκ : IsKahlerEmbedding (d := 2 * n) κ) {s : ℝ} (hs : 0 < s) {Tα Tβ : Set (M × (Fin N → ℂ))}
    (hT : IsStraightPair (d := 2 * n + N) Tα Tβ) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
    (hfin : (Tα ∩ Tβ).Finite) {B : Set M} (hB : IsCompact B) (hαB : ∀ p ∈ Tα, p.1 ∈ B)
    (hβB : ∀ p ∈ Tβ, p.1 ∈ B)
    (hα' : ∀ x ∈ Tα, ∀ v ∈ tangentVectors (d := 2 * n + N) Tα x,
      ∀ w ∈ tangentVectors (d := 2 * n + N) Tα x, inducedForm (planesEmbedding s N ι) x v w = 0)
    (hβ' : ∀ x ∈ Tβ, ∀ v ∈ tangentVectors (d := 2 * n + N) Tβ x,
      ∀ w ∈ tangentVectors (d := 2 * n + N) Tβ x, inducedForm (planesEmbedding s N ι) x v w = 0)
    {U : Set (M × (Fin N → ℂ))} (hU : IsOpen U) (hTU : Tα ∩ Tβ ⊆ U) {T : Set ℝ} (hTo : IsOpen T)
    (hT' : (T ∩ Ioo (0 : ℝ) 1).Nonempty) {c : ℝ} (hc : 1 < c) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) :
    ∃ C ⊆ U, ∃ K, IsNeckPath (d := 2 * n + N) p c T C Tα Tβ
      (Prod.map j id : _ → X × (Fin N → ℂ)) (planesEmbedding s N ι) K := by
  have hemb : Topology.IsClosedEmbedding ι := ⟨hι.1.isEmbedding, hι.2.1⟩
  have : LocallyCompactSpace M := hemb.locallyCompactSpace
  obtain ⟨C, hC, hTC, hCU⟩ := exists_compact_between hfin.isCompact hU hTU
  have hjc : Continuous j := h.isChartExtension.isOpenEmbedding.continuous
  obtain ⟨e, he, hec, hed, heA⟩ := h.exists_isClosedEmbedding hι hκ
    ((hB.union (hC.image continuous_fst)).image hjc).isClosed
  have hcl (S : Set (M × (Fin N → ℂ))) (hS : IsClosed S) (hSB : ∀ p ∈ S, p.1 ∈ B) :
      IsClosed (Prod.map j id '' S) := by
    have : CompactSpace B := isCompact_iff_compactSpace.1 hB
    have h1 : Topology.IsClosedEmbedding fun b : B => j b :=
      (hjc.comp continuous_subtype_val).isClosedEmbedding
        (h.isChartExtension.isOpenEmbedding.injective.comp Subtype.val_injective)
    have h2 := (h1.prodMap (Topology.IsClosedEmbedding.id (X := Fin N → ℂ))).isClosedMap _
      (hS.preimage (f := Prod.map (Subtype.val : B → M) id) (by fun_prop))
    convert h2 using 1
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(⟨p.1, hSB p hp⟩, p.2), hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, hp, rfl⟩
  obtain ⟨C', h1, K, h2⟩ := exists_isNeckPath_planes h.isChartExtension hι
    (h.isAlmostComplexPath_complexStructurePath hι hκ) he hec hed heA hs hT (hcl Tα hα hαB)
    (hcl Tβ hβ hβB) hfin (fun p hp => Or.inl (hαB p hp)) (fun p hp => Or.inl (hβB p hp)) hα' hβ'
    isOpen_interior hTC (fun p hp => Or.inr (mem_image_of_mem _ (interior_subset hp))) hTo hT' hc hp
    hp'
  exact ⟨C', (h1.trans interior_subset).trans hCU, K, h2⟩

end SymplecticKhovanov
