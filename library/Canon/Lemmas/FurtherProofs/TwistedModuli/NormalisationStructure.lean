/-
The complex structure of the normalisation of a complex variety.
-/
import Canon.Lemmas.FurtherProofs.TwistedModuli.DenseManifold
import Canon.Lemmas.FurtherProofs.TwistedModuli.FinitePoints
import Canon.Lemmas.FurtherProofs.TwistedModuli.HolomorphicCharts
import Canon.Lemmas.FurtherProofs.TwistedModuli.Normalisation
import Canon.Lemmas.StatementNotions.CompactSupport.ProperPoints

/-!
# The complex structure of the normalisation

Let `Z` be an integral proper complex scheme whose points contain a dense open complex manifold
`M₀`, and suppose that the space of points has arbitrarily small open sets that meet `M₀` in
connected sets. Then the normalisation of `Z` has the same space of points, and `M₀` is an open
complex manifold in it.

## Main results

* `TwistedModuli.exists_normalisation_homeomorph`
-/

open CategoryTheory AlgebraicGeometry Set Filter Topology StatementNotions SchemePoints
open Scheme.ValuedPoints FurtherTheory.AnalyticPoints FurtherTheory.Faithful
open scoped Manifold ContDiff

noncomputable section

namespace TwistedModuli

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M₀ : Type} [TopologicalSpace M₀]
  [ChartedSpace H M₀] {J : ∀ x : M₀, TangentSpace I x →L[ℝ] TangentSpace I x}
  {Z : Over (Spec (CommRingCat.of ℂ))} {j : M₀ → analyticPoints Z}

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M₀]

/-- The complement of the zeros of a regular function is dense in the manifold. -/
theorem mem_closure_evalOrZero_ne_zero [LocallyOfFiniteType Z.hom] [IsIntegral Z.left]
    (hj : IsOpenEmbedding j) {U : Z.left.Opens} (hU : IsAffineOpen U) {u : Γ(Z.left, U)}
    (hu : u ≠ 0) {O : Set M₀} (hO : IsOpen O) (hOU : ∀ x ∈ O, j x ∈ pointsIn U) :
    O ⊆ closure {x ∈ O | evalOrZero u (j x) ≠ 0} := fun x hx => by
  have h1 : (Z.left.basicOpen u : Set Z.left).Nonempty :=
    nonempty_iff_ne_empty.2 fun h0 => hu ((basicOpen_eq_bot_iff _).1
      (TopologicalSpace.Opens.ext h0))
  refine mem_closure_iff_nhds.2 fun N hN => ?_
  obtain ⟨_, ⟨y, hy, rfl⟩, hyu⟩ := mem_closure_iff_nhds.1 (dense_pointsIn h1 (j x)) _
    (hj.isOpenMap.image_mem_nhds (inter_mem hN (hO.mem_nhds hx)))
  refine ⟨y, hy.1, hy.2, ?_⟩
  rw [evalOrZero_of_mem _ (hOU y hy.2)]
  exact (mem_pointsIn_basicOpen hU u _ (hOU y hy.2)).1 hyu

/-- **The normalisation of a complex variety whose points are a manifold with singularities that do
not disconnect it** has the same points, with the same complex structure. -/
theorem exists_normalisation_homeomorph [IsProper Z.hom] [IsIntegral Z.left] {M : Type*}
    [TopologicalSpace M] (Ψ : M ≃ₜ analyticPoints Z) {i : M₀ → M} (hd : DenseRange i)
    (hc : ∀ m, ∀ N ∈ 𝓝 m, ∃ V ⊆ N, IsOpen V ∧ m ∈ V ∧ IsPreconnected (i ⁻¹' V))
    (hJ : IsComplexStructure I (fun x => Ψ (i x)) J) :
    ∃ (X : Over (Spec (CommRingCat.of ℂ))) (ν : X ⟶ Z) (Φ : analyticPoints X ≃ₜ M),
      IsFinite ν.left ∧ Function.Surjective ν.left ∧ IsIntegral X.left ∧
        (∀ x, IsIntegrallyClosed (X.left.presheaf.stalk x)) ∧ (∀ x, Ψ (Φ x) = map ν x) ∧
          IsComplexStructure I (fun x => Φ.symm (i x)) J := by
  obtain ⟨X, ν, hν, hX, hXn, hr, hf⟩ := exists_normalisation (genericPoint Z.left)
  have : LocallyOfFiniteType X.hom := by
    rw [← Over.w ν]
    infer_instance
  have : IsProper X.hom := by
    rw [← Over.w ν]
    infer_instance
  have hν' : range ν.left = univ := hr.trans (genericPoint_closure _)
  have hs : Function.Surjective (map ν) := fun p => exists_map_eq ν (hν' ▸ mem_univ _)
  have hi : IsOpenEmbedding i := .of_comp i Ψ.isOpenEmbedding hJ.1
  have hinj : Function.Injective (map ν) := by
    refine injective_map_of_isPreconnected ν hf Ψ.isInducing
      (hs.range_eq.trans Ψ.surjective.range_eq.symm) fun m U u hU hmU hu N hN => ?_
    obtain ⟨V, hVN, hV, hmV, hVc⟩ := hc m (N ∩ Ψ ⁻¹' pointsIn U)
      (inter_mem hN (Ψ.continuous.continuousAt.preimage_mem_nhds
        ((isOpen_pointsIn U).mem_nhds hmU)))
    refine ⟨V, hV.mem_nhds hmV, hVN.trans inter_subset_left, ?_⟩
    have h1 := isPreconnected_holomorphic_ne_zero (hV.preimage hi.continuous) hVc
      (fun x _ => hasHolomorphicFunctionsAt hJ x) (u := fun x => evalOrZero u (Ψ (i x)))
      (fun x hx => isHolomorphicFunctionAt_regularFunction hJ u (hVN hx).2)
      (mem_closure_evalOrZero_ne_zero hJ.1 hU (fun h0 => hu (by rw [h0, map_zero]))
        (hV.preimage hi.continuous) fun x hx => (hVN hx).2)
    refine (h1.image i hi.continuous.continuousOn).subset_closure ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact hx
    · refine mem_closure_iff_nhds.2 fun N' hN' => ?_
      have h2 : ∀ᶠ z in 𝓝 y, evalOrZero u (Ψ z) ≠ 0 := ContinuousAt.eventually_ne
        ((continuousAt_evalOrZero u (hVN hy.1).2).comp Ψ.continuous.continuousAt) hy.2
      obtain ⟨_, ⟨hx, hxV, hxu⟩, x, rfl⟩ := mem_closure_iff_nhds.1 (hd y) _
        (inter_mem hN' (inter_mem (hV.mem_nhds hy.1) h2))
      exact ⟨i x, hx, x, ⟨hxV, hxu⟩, rfl⟩
  have : T2Space (analyticPoints Z) := t2Space_analyticPoints
  have : CompactSpace (analyticPoints X) := compactSpace_analyticPoints
  let e : analyticPoints X ≃ₜ analyticPoints Z :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (map ν) ⟨hinj, hs⟩)
      (continuous_map ν)
  let j (x : M₀) : analyticPoints X := (e.trans Ψ.symm).symm (i x)
  have hj (x : M₀) : map ν (j x) = Ψ (i x) :=
    Ψ.symm_apply_eq.1 ((e.trans Ψ.symm).apply_symm_apply (i x))
  have hjo : IsOpenEmbedding j := (e.trans Ψ.symm).symm.isOpenEmbedding.comp hi
  have hjU {U : Z.left.Opens} {x : M₀} : j x ∈ pointsIn (ν.left ⁻¹ᵁ U) ↔ Ψ (i x) ∈ pointsIn U := by
    rw [← map_mem_pointsIn, hj]
  refine ⟨X, ν, e.trans Ψ.symm, hν, range_eq_univ.1 hν', hX, hXn, fun x => Ψ.apply_symm_apply _,
    hjo, fun {W} f => ?_, fun x v hv => hJ.2.2 x v fun {W} f hf => ?_⟩
  · -- functions over affine open sets
    have h1 {U : Z.left.Opens} (hU : IsAffineOpen U) (b : Γ(X.left, ν.left ⁻¹ᵁ U)) (x : M₀)
        (hx : j x ∈ pointsIn (ν.left ⁻¹ᵁ U)) :
        IsHolomorphicFunctionAt I (fun x => J x) (fun x => evalOrZero b (j x)) x := by
      obtain ⟨a, u, hu, hua⟩ := hf hU (basePoint (j x)) (mem_pointsIn_iff.1 hx) b
      have hO : IsOpen {x | j x ∈ pointsIn (ν.left ⁻¹ᵁ U)} :=
        (isOpen_pointsIn _).preimage hjo.continuous
      have hO' := hO.mem_nhds hx
      refine isHolomorphicFunctionAt_of_mul_eq (hasHolomorphicFunctionsAt hJ x)
        (u := fun x => evalOrZero u (Ψ (i x))) (w := fun x => evalOrZero a (Ψ (i x))) ?_ ?_ ?_ ?_ ?_
      · filter_upwards [hO'] with y hy
        exact (continuousAt_evalOrZero b hy).comp hjo.continuous.continuousAt
      · filter_upwards [hO'] with y hy
        exact isHolomorphicFunctionAt_regularFunction hJ u (hjU.1 hy)
      · filter_upwards [hO'] with y hy
        exact isHolomorphicFunctionAt_regularFunction hJ a (hjU.1 hy)
      · filter_upwards [hO'] with y hy
        have h2 := congrArg (evalHom (j y) hy) hua
        rwa [map_mul, ← evalOrZero_map ν hy, ← evalOrZero_map ν hy, hj,
          ← evalOrZero_of_mem b hy] at h2
      · refine (mem_closure_iff_frequently.1 (mem_closure_evalOrZero_ne_zero hJ.1 hU
          (fun h0 => hu (by rw [h0, map_zero])) hO (fun y hy => hjU.1 hy) hx)).mono fun y hy => hy.2
    have h2 (x : M₀) (hx : j x ∈ pointsIn W) :
        IsHolomorphicFunctionAt I (fun x => J x) (regularFunction j f) x := by
      obtain ⟨U, hU, hxU, -⟩ :=
        exists_isAffineOpen_mem_and_subset (x := basePoint (Ψ (i x))) (U := ⊤) trivial
      replace hxU : j x ∈ pointsIn (ν.left ⁻¹ᵁ U) := hjU.2 (mem_pointsIn_iff.2 hxU)
      obtain ⟨a, b, hb, hab⟩ := exists_eq_div (hU.preimage ν.left) f hxU hx
      have hO := ((isOpen_pointsIn _).preimage hjo.continuous).mem_nhds hxU
      have hb' : ∀ᶠ y in 𝓝 x, evalOrZero b (j y) ≠ 0 := ContinuousAt.eventually_ne
        ((continuousAt_evalOrZero b hxU).comp hjo.continuous.continuousAt)
        ((evalOrZero_of_mem b hxU).trans_ne hb)
      refine isHolomorphicFunctionAt_of_mul_eq (hasHolomorphicFunctionsAt hJ x)
        (u := fun x => evalOrZero b (j x)) (w := fun x => evalOrZero a (j x)) ?_ ?_ ?_ ?_
          hb'.frequently
      · filter_upwards [((isOpen_pointsIn _).preimage hjo.continuous).mem_nhds hx] with y hy
        exact (continuousAt_evalOrZero f hy).comp hjo.continuous.continuousAt
      · filter_upwards [hO] with y hy using h1 hU b y hy
      · filter_upwards [hO] with y hy using h1 hU a y hy
      · filter_upwards [hO, hb'] with y hy hyb
        rw [evalOrZero_of_mem b hy] at hyb ⊢
        obtain ⟨hyW, h3⟩ := hab (j y) hy hyb
        rw [regularFunction, evalOrZero_of_mem f hyW, h3, evalOrZero_of_mem a hy,
          mul_div_cancel₀ _ hyb]
    exact ⟨fun x hx => (h2 x hx).1.contMDiffWithinAt, fun x hx => (h2 x hx).2⟩
  · have h1 : regularFunction (fun x => Ψ (i x)) f =ᶠ[𝓝 x] regularFunction j (ν.left.app W f) := by
      filter_upwards [(hJ.isOpen_pointsOver W).mem_nhds hf] with y hy
      rw [regularFunction, ← hj, evalOrZero_map ν (hjU.2 hy), ← evalOrZero_of_mem]
      rfl
    exact (congrArg (fun L : E →L[ℝ] ℂ => L v) h1.mfderiv_eq).trans (hv _ (hjU.2 hf))

end TwistedModuli
