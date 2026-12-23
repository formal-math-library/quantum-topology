/-
Regular dots for generic structures of the total space.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.GenericPoints
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.DotCondition
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.RegularDots
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalDots

/-!
# Regular dots for generic structures

In the total space of the discs with poles conditions on the centre of a disc are cut out
transversally for generic structures at all discs that leave the region of rest.  So almost every
value of a function of the manifold is regular for generic structures.

## Main results

* `SymplecticKhovanov.surjective_form_lineCondition`: the derivative of the slope is onto.
* `SymplecticKhovanov.IsPoleTarget.exists_isGδ_dense_areRegularAt`
* `SymplecticKhovanov.IsPoleTarget.ae_exists_isGδ_dense_isRegularValue`
-/

open EmbeddedKahler FloerAnalysis Function HeegaardFloer MeasureTheory Metric SeidelSmith Set
open FloerAnalysis.Orientation (IsTamedPath)
open Manifold.IsChartExtension (restrictPath)
open FurtherProofs.SeidelSmith
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

/-- The derivative of the slope of a line takes all values, if the lines can be moved by
conjugation. -/
theorem surjective_form_lineCondition {d N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] {v : M → Matrix (Fin 2) (Fin 2) ℂ}
    (hv : ∀ a b, ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ fun x => v x a b)
    (hS : ∀ x, v x ∈ singularMatrices)
    (hconj : ∀ (x : M) (T : Matrix (Fin 2) (Fin 2) ℂ), ∃ w : Fin d → ℂ, ∀ a b,
      derivAt (E := Fin d → ℂ) (fun x => v x a b) x w = (T * v x - v x * T) a b)
    {p : M × (Fin N → ℂ)} (hp : p.1 ∈ (lineCondition v hv).source) :
    Surjective (((lineCondition v hv).comap (d := d + N) (contMDiff_fst.comp
      contMDiff_ofJoined)).form p) := fun z => by
  have hk : ContMDiff 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, ℝ) ∞ fun _ : Fin N → ℂ => (0 : ℝ) := contMDiff_const
  have h1 := fun (q : M × (Fin N → ℂ)) (hq : q.1 ∈ (lineCondition v hv).source) =>
    toFun_turningLine hv (c := (lineCondition v hv).toFun p.1) (hk := hk) (p := q) rfl hq
  obtain ⟨w, hw⟩ := exists_form_turningLine_eq hv hS (p := p) (hk := hk)
    ⟨(mem_source_turningLine_iff hv rfl).2 hp, (h1 p hp).trans (sub_self _)⟩ (hconj p.1) z
  exact ⟨_, (DFunLike.congr_fun (PointCondition.form_eq_of_sub_eq (c := 0)
    (fun q hq => (sub_zero _).trans (h1 q hq)) hp) _).symm.trans hw⟩

namespace IsPoleTarget

variable {n N : ℕ} {M P X : Type} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M] [TopologicalSpace P] [ChartedSpace (Fin (2 * n) → ℂ) P]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ P] [TopologicalSpace X] [ChartedSpace (Fin (2 * n) → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X] [T2Space X] [SecondCountableTopology X] {ι : M → Slice n}
  {κ : P → Slice n} {j : M → X} {i : P → X} (h : IsPoleTarget ι κ j i)
  (hι : IsKahlerEmbedding (d := 2 * n) ι) (hκ : IsKahlerEmbedding (d := 2 * n) κ) [Nonempty M]
  {L₀ : Set M} {V : Set (M × (Fin N → ℂ))}
  (hT : IsStraightPair (d := 2 * n + N) (L₀ ×ˢ antidiagonal N) V) (hL₀ : IsCompact L₀)
  (hV : IsClosed V) (hVc : ∃ C, IsCompact C ∧ ∀ p ∈ V, p.1 ∈ C)
  (hfin : ((L₀ ×ˢ antidiagonal N) ∩ V).Finite)
  {J : PlanePair → EndomorphismPath 𝓘(ℝ, Fin (2 * n + N) → ℂ) (M × (Fin N → ℂ))}
  (hJ : ∀ ζ, IsTamedPath (L₀ ×ˢ antidiagonal N) V (J ζ))
  {O : Set ((X × (Fin N → ℂ)) × PlanePair)}
  {A₀ : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
  {R ρ c δ ε : ℝ} (hO : startRegion N ι j R ρ c δ ε ⊆ O) (hR : ∀ m ∈ L₀, ‖ι m‖ < R)
  (hρ : ∀ x y u, IsDiscBetween (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
    (movingSet (fun _ => id) (Prod.map j id '' V)) A₀ x y u →
      ∀ t k, ‖(stripForm u (1, t)).1.2 k‖ < ρ)
  (hc : δ ^ 2 < 2 * c ^ 2) (hε : 0 < ε)

include h hι hκ hT hL₀ hV hVc hfin hJ hO hR hρ hc hε

/-- **Conditions on the centre of a disc** are cut out transversally for generic structures at the
discs that leave the region of rest. -/
theorem exists_isGδ_dense_areRegularAt {I : Type*} [Finite I]
    {H : I → PointCondition (2 * n + N + (1 + 1)) ((X × (Fin N → ℂ)) × PlanePair)}
    (hH : ∀ q, (∀ a, q ∈ (H a).fibre 0) → ∀ z : I → ℂ,
      ∃ v ∈ verticalVectors (2 * n + N) (1 + 1), ∀ a, (H a).form q v = z a) :
    ∃ G : Set (shearedOff (fun ζ => (isChartExtension_prodMap (B := Fin N → ℂ)
        h.isChartExtension).extendPath (J ζ)) O (startRegion N ι j R ρ c δ ε) A₀),
      IsGδ G ∧ Dense G ∧ ∀ A ∈ G, ∀ x y u,
        IsDiscBetween (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
          (movingSet (fun _ => id) (Prod.map j id '' V)) A.1 x y u → (∃ z, (u z).2 ∉ restRegion) →
            (∀ a, stripForm u PointCondition.centre ∈ (H a).fibre 0) →
              PointCondition.AreRegularAt H 4
                (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
                (movingSet (fun _ => id) (Prod.map j id '' V)) A.1 x y u := by
  have hj := h.isChartExtension
  have hj' := isChartExtension_prodMap (n := N) (B := Fin N → ℂ) hj
  have hjc := hj.isOpenEmbedding.continuous
  have hTc : IsClosed (Prod.map j (id : (Fin N → ℂ) → _) '' (L₀ ×ˢ antidiagonal N)) := by
    rw [prodMap_image_prod, image_id]
    exact (hL₀.image hjc).isClosed.prod isClosed_antidiagonal
  obtain ⟨C, hC, hVC⟩ := hVc
  have hVc : IsClosed (Prod.map j (id : (Fin N → ℂ) → _) '' V) := by
    refine isClosed_image_of_subset hj'.isOpenEmbedding.isInducing hV
      ((hC.image hjc).isClosed.prod isClosed_univ) ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨mem_image_of_mem j (hVC p hp), mem_univ _⟩
    · rintro ⟨_, z⟩ ⟨⟨m, -, rfl⟩, -⟩
      exact ⟨(m, z), rfl⟩
  have hT' := hj'.isStraightPair_image hT
  obtain ⟨m, e, T⟩ := h.exists_isStripTarget hι hκ hT' hTc hVc (by
    rw [← image_inter hj'.isOpenEmbedding.injective]
    exact hfin.image _)
  refine SymplecticKhovanov.exists_isGδ_dense_areRegularAt (isStraightPair_planes hT')
    (h.isAlmostComplexPath_totalSpace hκ hι N) T
    (isOpen_startRegion hι.1.contMDiff.continuous hj.isOpenEmbedding.isOpenMap) hO
    (fun A hA => hA.1.isTamedPath_extendPath hj' hJ) (fun A hA x y u hu hne => ?_) hH
  by_contra hU
  push Not at hU
  have hu' := isDiscBetween_of_notMem hA.2 hu hU
  obtain ⟨q, hq, hqU⟩ := exists_stripForm_mem_startRegion (ι := ι) (j := j) hA.1 hu hne
    (by rw [prodMap_image_prod, image_id]) hR (hρ x y u hu') hc hε
  exact hU q hq hqU

/-- **Almost every value of a function of the manifold is regular** for generic structures. -/
theorem ae_exists_isGδ_dense_isRegularValue [IsManifold 𝓘(ℂ, Fin (2 * n) → ℂ) ω M] (hε' : ε ≤ 1)
    {H : PointCondition (2 * n + N) (M × (Fin N → ℂ))} (hH : ∀ q ∈ H.source, Surjective (H.form q))
    {J' : ℝ → EndomorphismPath 𝓘(ℝ, Fin (2 * n + N) → ℂ) (M × (Fin N → ℂ))}
    {deg : ℝ → M × (Fin N → ℂ) → ℤ}
    {A₁ : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
    (hA₁ : A₁ ∈ shearedOff (fun ζ => (isChartExtension_prodMap (B := Fin N → ℂ)
      h.isChartExtension).extendPath (J ζ)) O (startRegion N ι j R ρ c δ ε) A₀)
    (hC : IsComparison J' (fun _ => id) (L₀ ×ˢ antidiagonal N) V deg
      (restrictPath (Prod.map (Prod.map j id) id) A₁)) :
    ∀ᵐ z : ℂ, ∃ G : Set (shearedOff (fun ζ => (isChartExtension_prodMap (B := Fin N → ℂ)
        h.isChartExtension).extendPath (J ζ)) O (startRegion N ι j R ρ c δ ε) A₀),
      IsGδ G ∧ Dense G ∧ ∀ A ∈ G, (H.comap (contMDiff_fst.comp contMDiff_ofJoined)).IsRegularValue 4
        (restingSet (L₀ ×ˢ antidiagonal N)) (movingSet (fun _ => id) V)
          (restrictPath (Prod.map (Prod.map j id) id) A.1) z := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hj := isChartExtension_prodMap (n := N) (B := Fin N → ℂ) h.isChartExtension
  have hj' := isChartExtension_prodMap (n := 1 + 1) (B := PlanePair) hj
  have : T2Space M := h.isChartExtension.isOpenEmbedding.isEmbedding.t2Space
  obtain ⟨k, hk⟩ : ∃ k : C((M × (Fin N → ℂ)) × PlanePair, (X × (Fin N → ℂ)) × PlanePair),
    ⇑k = Prod.map (Prod.map j id) id := ⟨⟨_, hj'.isOpenEmbedding.continuous⟩, rfl⟩
  let H₁ : PointCondition (2 * n + N + (1 + 1)) ((M × (Fin N → ℂ)) × PlanePair) :=
    H.comap (contMDiff_fst.comp contMDiff_ofJoined)
  filter_upwards [hC.ae_isRegularValue hp hp' H₁] with z hz
  obtain ⟨H₂, hfib, hform⟩ : ∃ H₂ : PointCondition (2 * n + N + (1 + 1))
      ((X × (Fin N → ℂ)) × PlanePair), H₂.fibre 0 = Prod.map (Prod.map j id) id '' H₁.fibre z ∧
        ∀ q ∈ H₁.source, H₂.form (Prod.map (Prod.map j id) id q) = H₁.form q := by
    let H₂ : PointCondition (2 * n + N + (1 + 1)) ((M × (Fin N → ℂ)) × PlanePair) :=
      { H₁ with
        toFun := fun q => H₁.toFun q - z
        contMDiffOn := H₁.contMDiffOn.sub contMDiffOn_const }
    have h1 (q) (_ : q ∈ H₁.source) : H₂.toFun q - 0 = H₁.toFun q - z := sub_zero _
    exact ⟨H₂.extend hj', (H₂.fibre_extend hj' 0).trans (congrArg _
      (PointCondition.fibre_eq_of_sub_eq rfl h1)), fun q hq =>
        (H₂.form_extend hj' hq).trans (PointCondition.form_eq_of_sub_eq h1 hq)⟩
  have hsurj (q) (hq : ∀ _ : Unit, q ∈ H₂.fibre 0) (a : Unit → ℂ) :
      ∃ v ∈ verticalVectors (2 * n + N) (1 + 1), ∀ i, H₂.form q v = a i := by
    obtain ⟨q, hq', rfl⟩ := hfib.le (hq ())
    obtain ⟨w, hw⟩ := hH q.1 hq'.1 (a ())
    refine ⟨joinEquiv _ _ (w, 0), ?_, fun _ => ?_⟩
    · change ((joinEquiv _ _).symm _).2 = 0
      rw [ContinuousLinearEquiv.symm_apply_apply]
    · rw [hform q hq'.1]
      exact (derivAt_comp_fst w 0 ((H.contMDiffOn.contMDiffAt
        (H.isOpen_source.mem_nhds hq'.1)).mdifferentiableAt (by simp))).trans hw
  obtain ⟨G, hG, hGd, hGr⟩ := h.exists_isGδ_dense_areRegularAt hι hκ hT hL₀ hV hVc hfin hJ hO hR hρ
    hc hε hsurj
  refine ⟨G, hG, hGd, fun A hA => hz _ (A.2.1.restrict.isTamedPath_planes hJ) (fun s hs q hq => ?_)
    fun x y u hu ⟨ζ, hζ⟩ huz => ?_⟩
  · have h1 : Prod.map (Prod.map j id) id q ∉ startRegion N ι j R ρ c δ ε := fun h1 => by
      rcases bend_of_mem_restRegion hq with h2 | h2
      · exact h1.2.2.1.ne' h2
      · exact (h1.2.2.2.trans_le hε').ne h2
    exact (A.2.2 s hs _ h1).trans (hA₁.2 s hs _ h1).symm
  · have hAt := A.2.1.isTamedPath_extendPath hj hJ
    have hAt' := A.2.1.restrict.isTamedPath_planes hJ
    replace hGr := hGr A hA
    rw [← image_restingSet, ← image_movingSet, ← hk] at hAt hGr
    rw [← hk] at hj' hAt' hu hfib hform ⊢
    have hi := hj'.isOpenEmbedding.injective
    have hu' := isDiscBetween_of_isWhitneyDisk (x := k x) (y := k y) (u := k.comp u)
      (Tα := k '' restingSet (L₀ ×ˢ antidiagonal N)) (Tβ := k '' movingSet (fun _ => id) V)
      ((isWhitneyDisk_comp_iff hi).2 (by
        rw [preimage_image_eq _ hi, preimage_image_eq _ hi]
        exact hu.isWhitneyDisk)) ((isHolomorphicDisk_comp_iff hj'.isSmoothEmbedding
          hj'.intertwinesPaths_restrictPath).2 hu.isHolomorphicDisk)
    refine (PointCondition.isRegularAt_comp_iff hj' (isStraightPair_planes hT) hAt hAt' hp hp' hu
      (hform _ huz.1)).1 ((hGr _ _ _ hu' ⟨ζ, ?_⟩ fun _ => ?_).isRegularAt ())
    · rwa [ContinuousMap.comp_apply, hk]
    · rw [show stripForm (k.comp u) _ = k (stripForm u _) from
        MaslovTransport.diskExtension_comp _ u _]
      exact hfib.ge (mem_image_of_mem k huz)

end IsPoleTarget

end SymplecticKhovanov
