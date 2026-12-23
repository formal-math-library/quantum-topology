/-
Open and closed parts of a taut balanced sutured manifold.
-/
import Canon.Bridge.Proofs.Sutured.NotTaut.SidedSmoothing
import Canon.Bridge.Proofs.Sutured.NotTaut.Sides
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.ComponentPieces

/-!
# Open and closed parts of taut sutured manifolds

A surface in an open and closed part of a sutured manifold that is homologous to `R` there, together
with the cheaper ones of the halves of `R` in the other components, is homologous to `R`.  So a part
of a taut balanced sutured manifold is taut.  As the components of such a manifold are balanced, so
are all its parts.

## Main results

* `MonopoleKnot.Sides.isTaut_restrictPart`
* `MonopoleKnot.Sides.isBalanced_restrictPart_of_isTaut`
-/

open Set Filter Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

open FarFloer.Sutured FarFloer.Sutured.TautFlow Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {U : Opens M} [CompactSpace U] (hU : IsClosed (U : Set M))

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace U] in
/-- An open and closed part and the components outside it make up the manifold. -/
theorem exists_outer_components (hU : IsClosed (U : Set M)) :
    ∃ (ι : Type) (_ : Fintype ι) (V : Option ι → Opens M), V none = U ∧
      (∀ c, IsClosed (V c : Set M)) ∧ (∀ c, ConnectedSpace (V (some c))) ∧
      Pairwise (fun c d => Disjoint (V c : Set M) (V d)) ∧ ∀ x, ∃ c, x ∈ V c := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  have : Finite (ConnectedComponents M) := inferInstance
  let ι := {c : ConnectedComponents M // Disjoint (ConnectedComponents.mk ⁻¹' {c}) (U : Set M)}
  let W : ι → Opens M := fun c => ⟨ConnectedComponents.mk ⁻¹' {c.1},
    (isOpen_discrete _).preimage ConnectedComponents.continuous_coe⟩
  refine ⟨ι, Fintype.ofFinite _, fun c => c.elim U W, rfl, fun c => ?_, fun c => ?_,
    fun c d h => ?_, fun x => ?_⟩
  · rcases c with - | c
    exacts [hU, (isClosed_discrete {c.1}).preimage ConnectedComponents.continuous_coe]
  · obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe c.1
    refine isConnected_iff_connectedSpace.1 ?_
    show IsConnected (ConnectedComponents.mk ⁻¹' {c.1})
    rw [← hx, connectedComponents_preimage_singleton]
    exact isConnected_connectedComponent
  · rcases c with - | c <;> rcases d with - | d
    exacts [absurd rfl h, d.2.symm, c.2,
      (disjoint_singleton.2 fun e => h (congrArg some (Subtype.ext e))).preimage _]
  · by_cases hx : x ∈ U
    · exact ⟨none, hx⟩
    · refine ⟨some ⟨ConnectedComponents.mk x, disjoint_left.2 fun y hy hyU => hx ?_⟩, rfl⟩
      rw [mem_preimage, mem_singleton_iff, ConnectedComponents.coe_eq_coe'] at hy
      exact IsClopen.connectedComponent_subset ⟨hU, U.2⟩ hyU
        (connectedComponent_eq hy ▸ mem_connectedComponent)

/-- **An open and closed part of a taut balanced sutured manifold is taut.** -/
theorem isTaut_restrictPart (ht : γ.IsTaut) (hb : γ.IsBalanced) :
    (restrictPart γ U hU).IsTaut := by
  classical
  obtain ⟨ι, _, V, rfl, hV, hVc, hd, hcov⟩ := exists_outer_components hU
  have : ∀ c, CompactSpace (V c) := fun c => isCompact_iff_compactSpace.1 (hV c).isCompact
  obtain ⟨a, b, ha, hb', hle⟩ := exists_complexities ht V hV hd hcov
  have hhalf : ∀ c : ι, ∃ G, NotTaut.IsSidedHeight (restrictPart γ (V (some c)) (hV _)) G ∧
      Surface.HasChiMinus ↥(G ⁻¹' {0}) (min (a (some c)) (b (some c))) := fun c => by
    have := hVc c
    obtain ⟨h₁, h₂, -⟩ := exists_pushedHalves (restrictPart γ (V (some c)) (hV _))
      (show Subtype.val ⁻¹' γ.tori = ∅ by rw [hb.tori_eq_empty, preimage_empty])
      (isLoopIncompressible_restrictPart (hV _) ht.2.2.1) (not_sphere_restrictPart (hV _) ht.2.1)
      (ha _) (hb' _)
    rcases le_total (a (some c)) (b (some c)) with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  choose G₀ hG₀ hG₀q using hhalf
  set γ' := restrictPart γ (V none) hU
  refine ⟨isIrreducible_of_isClopen ht.1 ⟨hU, (V none).2⟩, not_sphere_restrictPart hU ht.2.1,
    isLoopIncompressible_restrictPart hU ht.2.2.1, a none + b none, ?_, fun S c' hS hc' => ?_⟩
  · let P : Set γ'.surfaceR := Subtype.val ⁻¹' γ'.rPlus
    let Q : Set γ'.surfaceR := Subtype.val ⁻¹' γ'.rMinus
    have hPQ : IsCompl P Q := isCompl_iff.2 ⟨γ'.disjoint_rPlus_rMinus.preimage _,
      codisjoint_iff.2 (eq_univ_of_forall fun x => x.2)⟩
    have hP : IsOpen P := hPQ.eq_compl ▸
      (γ'.isClosed_rMinus.preimage continuous_subtype_val).isOpen_compl
    have hQ : IsOpen Q := hPQ.symm.eq_compl ▸
      (γ'.isClosed_rPlus.preimage continuous_subtype_val).isOpen_compl
    have h := FarFloer.hasChiMinus_sum (S := γ'.surfaceR) (fun s : Bool => bif s then P else Q)
      (a := fun s => bif s then a none else b none) (by rintro (_ | _); exacts [hQ, hP])
      (by rintro (_ | _) (_ | _) h; exacts [absurd rfl h, hPQ.disjoint.symm, hPQ.disjoint,
        absurd rfl h]) (union_eq_iUnion.symm.trans hPQ.sup_eq_top) ?_
    · simpa using h
    · rintro (_ | _)
      · exact (hb' none).of_homeomorph (Canon.preimageSubsetHomeomorph subset_union_right).symm
      · exact (ha none).of_homeomorph (Canon.preimageSubsetHomeomorph subset_union_left).symm
  · obtain ⟨G, q, hG, hq, hqc⟩ := NotTaut.exists_isSidedHeight_of_isHomologousToR γ' hS hc'
    have h := hle (fun c => c.rec G G₀) (fun c => c.elim q fun c => min (a (some c)) (b (some c)))
      (fun c => by cases c; exacts [hG, hG₀ _]) fun c => by cases c; exacts [hq, hG₀q _]
    rw [Fintype.sum_option, Fintype.sum_option, mul_add, Finset.mul_sum] at h
    have : ∑ c : ι, 2 * min (a (some c)) (b (some c)) ≤ ∑ c : ι, (a (some c) + b (some c)) :=
      Finset.sum_le_sum fun c _ => by omega
    simp only [Option.elim] at h
    omega

/-- **An open and closed part of a taut balanced sutured manifold is balanced.** -/
theorem isBalanced_restrictPart_of_isTaut (ht : γ.IsTaut) (hb : γ.IsBalanced) :
    (restrictPart γ U hU).IsBalanced := by
  have hU' : IsClopen (U : Set M) := ⟨hU, U.2⟩
  refine ⟨fun x => ?_, ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy, hyb⟩ := hb.1 x
    have hsub := hU'.connectedComponent_subset x.2
    have hpre : IsPreconnected (Subtype.val ⁻¹' connectedComponent (x : M) : Set U) := by
      rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image,
        image_preimage_eq_of_subset fun z hz => ⟨⟨z, hsub hz⟩, rfl⟩]
      exact isPreconnected_connectedComponent
    exact ⟨⟨y, hsub hy⟩, hpre.subset_connectedComponent
      (show (x : M) ∈ connectedComponent (x : M) from mem_connectedComponent) hy, hyb⟩
  · obtain ⟨ι, _, V, rfl, hV, hVc, hd, hcov⟩ := exists_outer_components hU
    have : ∀ c, CompactSpace (V c) := fun c => isCompact_iff_compactSpace.1 (hV c).isCompact
    obtain ⟨a, b, ha, hb', -⟩ := exists_complexities ht V hV hd hcov
    choose _ p hp _ _ using fun c => (ha c).exists_hasEulerChar_discs
    choose _ m hm _ _ using fun c => (hb' c).exists_hasEulerChar_discs
    have hsum : ∀ (R : Set M) (x : Option ι → ℤ),
        (∀ c, Canon.HasEulerChar ↥(Subtype.val ⁻¹' R : Set (V c)) (x c)) →
          Canon.HasEulerChar R (∑ c, x c) := fun R x h => by
      refine (Canon.HasEulerChar.iUnion_sum (fun c => (Subtype.val ⁻¹' (V c : Set M) : Set R))
        (fun c => (V c).2.preimage continuous_subtype_val) Finset.univ
        (fun c _ d _ h => (hd h).preimage _) x fun c _ =>
          (h c).of_homeomorph (preimageValHomeomorph _ _).symm).of_homeomorph
        ((Homeomorph.setCongr ?_).trans (Homeomorph.Set.univ R))
      exact eq_univ_of_forall fun x => mem_iUnion₂.2
        ((hcov x).imp fun c h => ⟨Finset.mem_univ c, h⟩)
    have hpm := hb.2.1
    simp only [AlgebraicTopology.eulerCharacteristic_eq_other,
      (hsum _ p hp).eulerCharacteristic_eq, (hsum _ m hm).eulerCharacteristic_eq] at hpm
    have hc : ∀ c, p (some c) = m (some c) := fun c => by
      have := hVc c
      have h := (isBalanced_restrictPart (hV (some c)) ht hb).2.1
      rwa [AlgebraicTopology.eulerCharacteristic_eq_other,
        AlgebraicTopology.eulerCharacteristic_eq_other, (hp _).eulerCharacteristic_eq,
        (hm _).eulerCharacteristic_eq] at h
    rw [AlgebraicTopology.eulerCharacteristic_eq_other,
      AlgebraicTopology.eulerCharacteristic_eq_other, (hp none).eulerCharacteristic_eq,
      (hm none).eulerCharacteristic_eq]
    rw [Fintype.sum_option, Fintype.sum_option, Finset.sum_congr rfl fun c _ => hc c] at hpm
    exact add_right_cancel hpm
  · obtain ⟨y, hy, hyA⟩ := hb.2.2 x hx
    have hsub : connectedComponentIn ((𝓡∂ 3).boundary M) (x : M) ⊆ U :=
      isPreconnected_connectedComponentIn.subset_isClopen hU' ⟨_, mem_connectedComponentIn hx, x.2⟩
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hyA
    obtain ⟨k, rfl⟩ := exists_partIndex_eq γ hU (hsub hy)
    have hpre : IsPreconnected
        (Subtype.val ⁻¹' connectedComponentIn ((𝓡∂ 3).boundary M) (x : M) : Set U) := by
      rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image,
        image_preimage_eq_of_subset fun z hz => ⟨⟨z, hsub hz⟩, rfl⟩]
      exact isPreconnected_connectedComponentIn
    exact ⟨⟨_, hsub hy⟩, hpre.subset_connectedComponentIn
      (show (x : M) ∈ connectedComponentIn _ (x : M) from mem_connectedComponentIn hx)
      (preimage_mono (connectedComponentIn_subset _ _)) hy, mem_iUnion.2 ⟨k, p, hp, rfl⟩⟩

end FurtherProofs.MonopoleKnot.Sides
