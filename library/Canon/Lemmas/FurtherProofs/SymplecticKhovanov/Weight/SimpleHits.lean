/-
The zeros of the resultant along the discs of the total space are simple.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.DottedJets
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.RootFunctions
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalFormula
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalRegular

/-!
# Simple hits in the total space

The resultant of the first row is a holomorphic function of the total space of the discs with poles.
For generic structures its zeros along the discs of small index are simple, as far as they lie over
the manifold and near the middle line of the bigon, where the structures are multiplication by `i`.
The same holds along the discs with a dot at the centre, where the index may be larger by one.

## Main definitions

* `SymplecticKhovanov.hitRegion`: this part of the total space.

## Main results

* `SymplecticKhovanov.IsPoleTarget.exists_isGδ_dense_hasSimpleHits`
-/

open EmbeddedKahler FloerAnalysis HeegaardFloer Metric SeidelSmith Set
open Manifold (IsChartExtension)
open FurtherProofs.SeidelSmith
open scoped ContDiff Manifold

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

section Product

variable {d n : ℕ} {X B : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B] {O : Set X} {f : X → ℂ}

/-- The derivative of a holomorphic function of the first factor. -/
theorem derivAt_comp_fst_apply (hf : IsHolomorphicFunction (complexStructurePath (d := d) X) O f)
    {p : X × B} (hp : p.1 ∈ O) (v : Fin (d + n) → ℂ) :
    derivAt (E := Fin (d + n) → ℂ) (f ∘ Prod.fst) p v =
      derivAt (E := Fin d → ℂ) f p.1 ((joinEquiv d n).symm v).1 := by
  obtain ⟨v, rfl⟩ := (joinEquiv d n).surjective v
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact derivAt_comp_fst v.1 v.2 ((hf.contMDiffOn.contMDiffAt
    (hf.isOpen.mem_nhds hp)).mdifferentiableAt (by simp))

/-- A holomorphic function of the first factor is a holomorphic function of the product. -/
theorem isHolomorphicFunction_comp_fst
    (hf : IsHolomorphicFunction (complexStructurePath (d := d) X) O f) :
    IsHolomorphicFunction (complexStructurePath (d := d + n) (X × B)) (Prod.fst ⁻¹' O)
      (f ∘ Prod.fst) where
  isOpen := hf.isOpen.preimage continuous_fst
  contMDiffOn := (hf.contMDiffOn.comp contMDiff_fst.contMDiffOn fun p hp => hp).comp
    contMDiff_ofJoined.contMDiffOn fun p hp => hp
  holomorphic s hs p hp v := by
    have h1 := derivAt_comp_fst_apply (B := B) (n := n) hf hp
    have h2 (v : Fin (d + n) → ℂ) : ((joinEquiv d n).symm (Complex.I • v)).1 =
        Complex.I • ((joinEquiv d n).symm v).1 := by rw [joinEquiv_symm_smul, Prod.smul_fst]
    exact (h1 _).trans ((congrArg (derivAt (E := Fin d → ℂ) f p.1) (h2 v)).trans
      ((hf.holomorphic s hs p.1 hp _).trans (congrArg _ (h1 v).symm)))

end Product

/-- The places of the strip and the points of the total space that lie over the manifold and near
the middle line of the bigon. -/
def hitRegion {M X : Type*} (N : ℕ) (j : M → X) : Set (ℝ × (X × (Fin N → ℂ)) × PlanePair) :=
  {b | b.2.1.1 ∈ range j ∧ b.1 ∈ Ioo 0 1 ∧ (b.1, b.2.2) ∈ middleRegion}

theorem isOpen_hitRegion {M X : Type*} {N : ℕ} [TopologicalSpace X] {j : M → X}
    (hj : IsOpen (range j)) : IsOpen (hitRegion N j) :=
  (hj.preimage (continuous_fst.comp (continuous_fst.comp continuous_snd))).inter
    ((isOpen_Ioo.preimage continuous_fst).inter (isOpen_middleRegion.preimage
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))

/-- A disc over a translate of the bigon is in this region where it lies over the manifold and near
the middle line. -/
theorem mem_hitRegion {M X : Type*} [TopologicalSpace X] {N : ℕ} {j : M → X} {θ : ℝ}
    {w : C(closedBall (0 : ℂ) 1, (X × (Fin N → ℂ)) × PlanePair)} (hw : IsOverBigon θ w) {q : ℂ}
    (hq : q.re ∈ Ioo (0 : ℝ) 1) (hqθ : q + θ * Complex.I ∈ middleStrip)
    (hj : (stripForm w (Complex.equivRealProdCLM q)).1.1 ∈ range j) :
    (q.re, stripForm w (Complex.equivRealProdCLM q)) ∈ hitRegion N j := by
  have hs : Complex.equivRealProdCLM q ∈ HeegaardFloer.strip :=
    ⟨Ioo_subset_Icc_self hq, mem_univ _⟩
  refine ⟨hj, hq, ?_⟩
  rw [hw _ hs]
  exact planeBigon_mem_middleRegion ⟨hs.1, mem_univ _⟩ (by
    convert hqθ using 1
    apply Complex.ext <;> simp)

namespace IsPoleTarget

variable {m N : ℕ} {M P X : Type} [TopologicalSpace M] [ChartedSpace (Fin (2 * (m + 1)) → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin (2 * (m + 1)) → ℂ) ∞ M] [TopologicalSpace P]
  [ChartedSpace (Fin (2 * (m + 1)) → ℂ) P] [TopologicalSpace X]
  [ChartedSpace (Fin (2 * (m + 1)) → ℂ) X] {ι : M → Slice (m + 1)} {κ : P → Slice (m + 1)}
  {j : M → X} {i : P → X} {r : X → Fin 2 → Fin (m + 1) → ℂ} (h : IsPoleTarget ι κ j i)
  (hι : IsKahlerEmbedding (d := 2 * (m + 1)) ι) (hκ : IsKahlerEmbedding (d := 2 * (m + 1)) κ)

include h hι hκ

/-- **Double zeros of the resultant** in the total space. -/
theorem exists_splitsDoubleZeros (hr : IsFirstRow ι κ j i r) {μ : Fin (2 * (m + 1)) → ℂ}
    (hμ : Function.Injective μ) (hY : range ι = fibre (m + 1) μ) :
    ∃ e : Fin (2 * (m + 1)) × Fin 2 → (X × (Fin N → ℂ)) × PlanePair → ℂ,
      (∀ a, IsHolomorphicFunction
        (complexStructurePath (d := 2 * (m + 1) + N + (1 + 1)) _) univ (e a)) ∧
      SplitsDoubleZeros (d := 2 * (m + 1) + N) (hitRegion N j)
        (fun p => coeffResultant (r p.1.1)) e := by
  obtain ⟨e, he, hs⟩ := hr.exists_rootFunctions h hι hκ hμ hY
  have hE := hr.isHolomorphicFunction h hι hκ contDiff_coeffResultant
  have key {f : X → ℂ} (hf : IsHolomorphicFunction
      (complexStructurePath (d := 2 * (m + 1)) X) univ f) (p : (X × (Fin N → ℂ)) × PlanePair)
      (w : Fin (2 * (m + 1)) → ℂ) : derivAt (E := Fin (2 * (m + 1) + N + (1 + 1)) → ℂ)
        (fun p : (X × (Fin N → ℂ)) × PlanePair => f p.1.1) p
          (joinEquiv _ _ (joinEquiv _ _ (w, 0), 0)) =
            derivAt (E := Fin (2 * (m + 1)) → ℂ) f p.1.1 w := by
    refine (derivAt_comp_fst_apply (isHolomorphicFunction_comp_fst hf) (mem_univ _) _).trans
      ((derivAt_comp_fst_apply hf (mem_univ _) _).trans ?_)
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hv (w : Fin (2 * (m + 1)) → ℂ) : joinEquiv (2 * (m + 1) + N) (1 + 1)
      (joinEquiv _ _ (w, 0), 0) ∈ verticalVectors (2 * (m + 1) + N) (1 + 1) := by
    change ((joinEquiv _ _).symm _).2 = 0
    rw [ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨fun a p => e a p.1.1, fun a => isHolomorphicFunction_comp_fst
    (isHolomorphicFunction_comp_fst (he a)), fun b hb h0 hd => ?_⟩
  obtain ⟨a, a', h1, h2, h3⟩ := hs b.2.1.1 hb.1 h0 (ContinuousLinearMap.ext fun w =>
    (key hE b.2 w).symm.trans (hd _ (hv w)))
  refine ⟨a, a', h1, h2, fun c c' => ?_⟩
  obtain ⟨w, hw, hw'⟩ := h3 c c'
  exact ⟨_, hv w, (key (he a) b.2 w).trans hw, (key (he a') b.2 w).trans hw'⟩

end IsPoleTarget

/-- On this region the structures of the total space are multiplication by `i`. -/
theorem IsTotalStructure.isComplexOn_hitRegion {d N : ℕ} {M X : Type} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [Nonempty M] {j : M → X}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : M → E} {s R ρ : ℝ}
    {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))}
    {O : Set ((X × (Fin N → ℂ)) × PlanePair)}
    {A : EndomorphismPath 𝓘(ℝ, Fin (d + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
    {hj : IsChartExtension (Fin d → ℂ) j} (hA : IsTotalStructure hj ι s R ρ J O A) :
    IsComplexOn A (hitRegion N j) :=
  ⟨isOpen_hitRegion hj.isOpenEmbedding.isOpen_range, fun t p hp v => DFunLike.congr_fun
    (hA.eq_complexStructurePath t (Ioo_subset_Icc_self hp.2.1) p hp.2.2) v⟩

/-- **The zeros of the resultant are simple** for generic structures among those that are changed
over the start region, also along the discs whose centres satisfy one of countably many
conditions. -/
theorem IsPoleTarget.exists_isGδ_dense_hasSimpleHits {n N : ℕ} (hn : n ≠ 0) {M P X : Type}
    [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M]
    [TopologicalSpace P] [ChartedSpace (Fin (2 * n) → ℂ) P] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ P]
    [TopologicalSpace X] [ChartedSpace (Fin (2 * n) → ℂ) X] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X]
    [IsManifold 𝓘(ℂ, Fin (2 * n) → ℂ) ω X] [T2Space X] [SecondCountableTopology X] [Nonempty M]
    {ι : M → Slice n} {κ : P → Slice n} {j : M → X} {i : P → X} (h : IsPoleTarget ι κ j i)
    {hι : IsKahlerEmbedding (d := 2 * n) ι} (hκ : IsKahlerEmbedding (d := 2 * n) κ)
    {r : X → Fin 2 → Fin n → ℂ} (hr : IsFirstRow ι κ j i r) {μ : Fin (2 * n) → ℂ}
    (hμ : Function.Injective μ) (hY : range ι = fibre n μ) {s R ρ : ℝ} {hs : 0 < s}
    {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin (2 * n + N) → ℂ) (M × (Fin N → ℂ))}
    {O O' : Set ((X × (Fin N → ℂ)) × PlanePair)}
    {A : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
    (hA : IsTotalStructure h.isChartExtension ι s R ρ J O A)
    {η : Slice n → Slice n [⋀^Fin (2 * n)]→ₗ[ℂ] ℂ} {L₀ : Set M} {V : Set (M × (Fin N → ℂ))}
    {deg : M × (Fin N → ℂ) → ℤ} (hP : IsShiftedPair hs hι η L₀ V deg) (hρ : 5 ≤ ρ) {R₁ : ℝ}
    (hR₁ : R₁ ≤ R) (hL₀ : ∀ m ∈ L₀, ‖ι m‖ < R₁)
    (hO' : startRegion N ι j R₁ (ρ + 1) (1 / 4) (1 / 8) (1 / 4) ⊆ O') {a : Type*} [Countable a]
    {H : a → PointCondition (2 * n + N + (1 + 1)) ((X × (Fin N → ℂ)) × PlanePair)}
    (hH : ∀ k, ∀ q ∈ (H k).fibre 0, ∀ c : ℂ,
      ∃ v ∈ verticalVectors (2 * n + N) (1 + 1), (H k).form q v = c) :
    ∃ G : Set (shearedOff (fun ζ => (isChartExtension_prodMap (B := Fin N → ℂ)
        h.isChartExtension).extendPath (J (bend ζ))) O'
          (startRegion N ι j R₁ (ρ + 1) (1 / 4) (1 / 8) (1 / 4)) A),
      IsGδ G ∧ Dense G ∧ ∀ B ∈ G,
        HasSimpleHits (d := 2 * n + N) B.1 (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
          (movingSet (fun _ => id) (Prod.map j id '' V)) (hitRegion N j)
            (fun p => coeffResultant (r p.1.1)) ∧
        ∀ k, HasSimpleDottedHits (d := 2 * n + N) B.1
          (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
          (movingSet (fun _ => id) (Prod.map j id '' V)) (hitRegion N j)
            (fun p => coeffResultant (r p.1.1)) (H k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hj := isChartExtension_prodMap (n := N) (B := Fin N → ℂ) h.isChartExtension
  have hT := hj.isStraightPair_image hP.isStraightPair
  obtain ⟨hcl, hcl'⟩ := hP.isClosed_image h.isChartExtension.isOpenEmbedding
  obtain ⟨N', e₀, T⟩ := h.exists_isStripTarget hι hκ hT hcl hcl' (by
    rw [← image_inter hj.isOpenEmbedding.injective]
    exact hP.finite_inter.image _)
  obtain ⟨e, he, hs⟩ := h.exists_splitsDoubleZeros (N := N) hι hκ hr hμ hY
  have hE := isHolomorphicFunction_comp_fst (n := 1 + 1) (B := PlanePair)
    (isHolomorphicFunction_comp_fst (n := N) (B := Fin N → ℂ)
      (hr.isHolomorphicFunction h hι hκ contDiff_coeffResultant))
  set U := startRegion N ι j R₁ (ρ + 1) (1 / 4) (1 / 8) (1 / 4)
  have hU : IsOpen U := isOpen_startRegion hι.1.contMDiff.continuous
    h.isChartExtension.isOpenEmbedding.isOpenMap
  have hI := h.isAlmostComplexPath_totalSpace hκ hι N
  have hB := fun B (hB : B ∈ shearedOff (fun ζ => hj.extendPath (J (bend ζ))) O' U A) =>
    hA.of_mem_shearedOff hR₁ hB
  have hmeet : ∀ B ∈ shearedOff (fun ζ => hj.extendPath (J (bend ζ))) O' U A, ∀ x y u,
      IsDiscBetween (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
        (movingSet (fun _ => id) (Prod.map j id '' V)) B x y u → (∃ z, (u z).2 ∉ restRegion) →
          ∃ q ∈ HeegaardFloer.strip, stripForm u q ∈ U := fun B hB x y u hu hne => by
    by_contra hU
    push Not at hU
    have hu' := isDiscBetween_of_notMem hB.2 hu hU
    obtain ⟨q, hq, hqU⟩ := exists_stripForm_mem_startRegion (ι := ι) (j := j) (c := 1 / 4)
      (δ := 1 / 8) (ε := 1 / 4) hB.1 hu hne (by rw [prodMap_image_prod, image_id]) hL₀
        (fun t k => by
          rw [← StripPath.stripArc_eq_stripForm u t ⟨1, right_mem_Icc.2 zero_le_one⟩]
          exact (hA.norm_plane_le hP hρ hu' _ k).trans_lt (lt_add_one ρ))
        (by norm_num) (by norm_num)
    exact hU q hq hqU
  obtain ⟨G, hG, hGd, h1⟩ := SymplecticKhovanov.exists_isGδ_dense_hasSimpleHits
    (isStraightPair_planes hT) hI T hU hO' (fun B h => (hB B h).isTamedPath hP) hmeet
      (fun B h => (hB B h).isComplexOn_hitRegion)
        (isOpen_hitRegion h.isChartExtension.isOpenEmbedding.isOpen_range) hE he hs
  choose G' hG' hGd' h2 using fun k => exists_isGδ_dense_hasSimpleDottedHits
    (isStraightPair_planes hT) hI T hU hO' (fun B h => (hB B h).isTamedPath hP) hmeet
      (fun B h => (hB B h).isComplexOn_hitRegion)
        (isOpen_hitRegion h.isChartExtension.isOpenEmbedding.isOpen_range) hE he hs (hH k)
  have := T.isClosedEmbedding.isEmbedding.t2Space
  have := T.isClosedEmbedding.isEmbedding.secondCountableTopology
  have : BaireSpace (shearedOff (fun ζ => hj.extendPath (J (bend ζ))) O' U A) :=
    baireSpace_shearedOff
  exact ⟨G ∩ ⋂ k, G' k, hG.inter (.iInter hG'), hGd.inter_of_Gδ hG (.iInter hG')
    (dense_iInter_of_Gδ hG' hGd'), fun A hA => ⟨h1 A hA.1, fun k => h2 k A (mem_iInter.1 hA.2 k)⟩⟩

end SymplecticKhovanov
