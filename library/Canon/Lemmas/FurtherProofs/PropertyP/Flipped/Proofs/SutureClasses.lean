/-
Pieces with several classes of sutures are taut.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.EdgeSutures
import Canon.Lemmas.FurtherProofs.PropertyP.Flipped.Proofs.RootParity

/-!
# Tautness by classes of sutures

Let the sutures of a piece be sorted into `n ≥ 2` classes, each with an odd number of sutures, and
let there be for each class a map of the piece to the circle which has no square root just on the
sutures of this class and of a fixed one.  Then each component of a competitor has as its boundary
either an odd number of sutures of every class or an even number of every class.  So no component is
a disc, and one has at least `n` boundary circles: the Euler characteristic is at most `2 - n`.

## Main results

* `FurtherProofs.PropertyP.isTaut_of_sutureClasses`
-/

noncomputable section

open Set Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {g : N → ℝ}
  {ι : Type*} [Finite ι] {K : ι → Set N}

/-- The sutures in a component of a competitor bound its Euler characteristic, and those on which a
map of the piece to the circle has no square root are even in number. -/
private theorem exists_hasEulerChar_component (hN : IsOrientableManifold 3 N)
    (hg : P.IsCompetitor g) (hK : ∀ i, IsConnected (K i)) (hc : ∀ i, IsClosed (K i))
    (hd : Pairwise (Disjoint on K)) (hU : ⋃ i, K i = P.sutures) (x : ↥(P.side ∩ g ⁻¹' {0}))
    {I : Set ι}
    (hI : ∀ i, i ∈ I ↔ ∃ y ∈ connectedComponent x, (y : N) ∈ K i) :
    ∃ χ, HasEulerChar (connectedComponent x) χ ∧ (I = ∅ → χ ≤ 0) ∧ (I.Nonempty → χ ≤ 2 - I.ncard) ∧
      ∀ a : N → ℂ, ContinuousOn a P.side → (∀ y ∈ P.side, ‖a y‖ = 1) →
        Even {i | i ∈ I ∧ ¬ HasRootOn a (K i)}.ncard := by
  have hL : P.side ∩ g ⁻¹' {0} = {y | y ∈ univ ∧ 0 ≤ P.height y ∧ g y = 0} := by
    simp only [mem_univ, true_and]
    rfl
  have hreg (y) (hy : y ∈ P.side ∩ g ⁻¹' {0}) := hg.regular y hy.1 hy.2
  have htr (y) (hy : y ∈ P.side ∩ g ⁻¹' {0}) (h0 : P.height y = 0) :=
    surjective_mfderiv_swap_pair (hg.contMDiff.mdifferentiableAt (by simp))
      (P.isCompactSide.contMDiff.mdifferentiableAt (by simp)) (hg.transverse y h0 hy.2)
  obtain ⟨χ, hχ, -, -, h0⟩ := exists_hasEulerChar_component_levelPart hN P.isCompactSide
    hg.contMDiff isOpen_univ hL hg.isCompact hreg htr x
  obtain ⟨hM, hB⟩ := isTopologicalManifoldWithBoundary_levelPart P.isCompactSide
    hg.contMDiff isOpen_univ hL hg.isCompact hreg htr
  have := isCompact_iff_compactSpace.1 hg.isCompact
  have := hM.locallyPathConnectedSpace
  have := isCompact_iff_compactSpace.1 (isClosed_connectedComponent (x := x)).isCompact
  have := Subtype.connectedSpace (isConnected_connectedComponent (x := x))
  have hCo := (isOpen_connectedComponent (x := x)).isOpenEmbedding_subtypeVal
  have hC := (isOrientableManifold_levelPart hN P.isCompactSide hg.contMDiff isOpen_univ hL
    hg.isCompact hreg htr ⟨x.1, x.2⟩).of_isOpenEmbedding hCo
  let j : connectedComponent x → N := fun y => y.1.1
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  let K' : I → Set (connectedComponent x) := fun i => j ⁻¹' K i
  have hKL : ∀ i, K i ⊆ P.side ∩ g ⁻¹' {0} := fun i =>
    ((subset_iUnion K i).trans hU.subset).trans hg.sutures_subset
  have hjK : ∀ i, j '' K' i = K i := fun i => by
    refine (image_preimage_eq_inter_range).trans (inter_eq_left.2 ?_)
    obtain ⟨y, hy, hyK⟩ := (hI i).1 i.2
    refine ((hK i).isPreconnected.subset_connectedComponentIn hyK (hKL i)).trans ?_
    rw [connectedComponentIn_eq_image y.2, ← connectedComponent_eq hy]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  have hK' : ∀ i, IsConnected (K' i) := fun i =>
    ⟨(((hjK i).symm ▸ hK i : IsConnected (j '' K' i)).nonempty).of_image,
      hj.isInducing.isPreconnected_image.1 ((hjK i).symm ▸ (hK i).isPreconnected)⟩
  have hc' : ∀ i, IsClosed (K' i) := fun i => (hc i).preimage hj.continuous
  have hd' : Pairwise (Disjoint on K') := fun i i' hne =>
    (hd fun h => hne (Subtype.ext h)).preimage j
  have hU' : ⋃ i, K' i = manifoldBoundary 2 (connectedComponent x) := by
    ext y
    rw [← mem_manifoldBoundary_iff_of_isOpenEmbedding hCo, hB, mem_iUnion]
    refine ⟨fun ⟨i, hi⟩ => (hU.subset (mem_iUnion_of_mem _ hi)).1, fun h => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hU.superset ⟨h, (hg.zero_iff _ h).1 y.1.2.2⟩)
    exact ⟨⟨i, (hI i).2 ⟨y.1, y.2, hi⟩⟩, hi⟩
  refine ⟨χ, hχ, fun hI0 => h0 (fun y hy hy0 => ?_) ⟨fun e => ?_⟩, fun hI0 => ?_,
    fun a ha ha1 => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hU.superset ⟨hy0, (hg.zero_iff _ hy0).1 y.2.2⟩)
    exact hI0.subset ((hI i).2 ⟨y, hy, hi⟩)
  · exact (hg.not_sphere x x.2).false
      (((Homeomorph.setCongr (connectedComponentIn_eq_image x.2)).trans
        (IsEmbedding.subtypeVal.homeomorphImage (connectedComponent x)).symm).trans e)
  · obtain ⟨k, b, hb, -, -⟩ := hC.exists_isSurfaceOfType ⟨x, mem_connectedComponent⟩
    obtain ⟨σ⟩ := hb.boundaryComponents
    have h1 : I.ncard = b := by
      rw [← Nat.card_coe_set_eq, ← FinitePieces.card_connectedComponents hK' hc' hd', hU',
        Nat.card_congr σ, Nat.card_fin]
    have h2 : 0 < b := h1 ▸ (ncard_pos (toFinite I)).2 hI0
    rw [hχ.unique (hb.hasEulerChar h2), h1, surfaceEulerChar]
    omega
  · have h1 := even_ncard_not_hasRootOn hC (a := a ∘ j)
      (ha.comp_continuous hj.continuous fun y => y.1.2.1) (fun y => ha1 _ y.1.2.1) hK' hc' hd' hU'
    have h2 : ∀ i : I, HasRootOn (a ∘ j) (K' i) ↔ HasRootOn a (K i) := fun i => by
      rw [hasRootOn_comp_iff hj, hjK]
    rw [← ncard_image_of_injective _ Subtype.val_injective] at h1
    convert h1 using 2
    ext i
    refine ⟨fun h => ⟨⟨i, h.1⟩, fun h' => h.2 ((h2 _).1 h'), rfl⟩, ?_⟩
    rintro ⟨i, h, rfl⟩
    exact ⟨i.2, fun h' => h ((h2 i).2 h')⟩

/-- If a finite set has an odd number of elements, so has one of the fibres of a function on it. -/
private theorem exists_odd_fibre {β : Type*} {s : Set ι} (hs : Odd s.ncard) (f : ι → β) :
    ∃ i ∈ s, Odd {j | f j = f i ∧ j ∈ s}.ncard := by
  classical
  have := Fintype.ofFinite ι
  by_contra! h
  refine Nat.not_even_iff_odd.2 hs ?_
  rw [ncard_eq_toFinset_card', Finset.card_eq_sum_card_image f]
  refine Finset.even_sum _ fun b hb => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
  have h1 := Nat.not_odd_iff_even.1 (h i (mem_toFinset.1 hi))
  rw [ncard_eq_toFinset_card'] at h1
  refine (congrArg (fun s : Finset ι => Even s.card) ?_).mpr h1
  ext j
  simp [and_comm]

/-- **Tautness by classes of sutures.**  A piece in which spheres bound balls is taut, if both parts
of its edge have the Euler characteristic `2 - n`, where `n ≥ 2` is the number of classes of
sutures, each class has an odd number of them, and for each class there is a map of the piece to the
circle which has no square root just on the sutures of this class and of a fixed one. -/
theorem isTaut_of_sutureClasses (hN : IsOrientableManifold 3 N)
    (hb : Chartwise.SpheresBoundBalls {x | 0 < P.height x}) {κ : Type*} [Finite κ] [Nontrivial κ]
    (hp : eulerCharacteristic P.rPlus = 2 - Nat.card κ)
    (hm : eulerCharacteristic P.rMinus = 2 - Nat.card κ)
    (hK : ∀ i, IsConnected (K i)) (hc : ∀ i, IsClosed (K i)) (hd : Pairwise (Disjoint on K))
    (hU : ⋃ i, K i = P.sutures) {c : ι → κ} (hodd : ∀ k, Odd {i | c i = k}.ncard) (k₀ : κ)
    (ha : ∀ k ≠ k₀, ∃ a : N → ℂ, ContinuousOn a P.side ∧ (∀ x ∈ P.side, ‖a x‖ = 1) ∧
      ∀ i, ¬ HasRootOn a (K i) ↔ c i = k ∨ c i = k₀) : P.IsTaut := by
  classical
  refine ⟨hb, hp.trans hm.symm, fun g hg => hp.symm ▸ ?_⟩
  have hn : 2 ≤ Nat.card κ := Finite.one_lt_card
  have hKL : ∀ i, K i ⊆ P.side ∩ g ⁻¹' {0} := fun i =>
    ((subset_iUnion K i).trans hU.subset).trans hg.sutures_subset
  -- the component of a suture
  choose p hpK using fun i => (hK i).nonempty
  let f : ι → Set ↥(P.side ∩ g ⁻¹' {0}) := fun i => connectedComponent ⟨p i, hKL i (hpK i)⟩
  have hf : ∀ i x, f i = connectedComponent x ↔ ∃ y ∈ connectedComponent x, (y : N) ∈ K i := by
    refine fun i x => ⟨fun h => ⟨_, h.subset mem_connectedComponent, hpK i⟩, fun ⟨y, hy, hyK⟩ => ?_⟩
    have h1 := (hK i).isPreconnected.subset_connectedComponentIn (hpK i) (hKL i) hyK
    rw [connectedComponentIn_eq_image (hKL i (hpK i))] at h1
    obtain ⟨z, hz, hzy⟩ := h1
    obtain rfl : z = y := Subtype.ext hzy
    exact (connectedComponent_eq hz).trans (connectedComponent_eq hy).symm
  let w : Set ↥(P.side ∩ g ⁻¹' {0}) → ℤ := fun C =>
    if Odd {i | f i = C ∧ c i = k₀}.ncard then 2 - Nat.card κ else 0
  have hw : ∀ C, w C ≤ 0 := fun C => by
    simp only [w]
    split_ifs <;> omega
  have hχ : ∀ x, ∃ χ, HasEulerChar (connectedComponent x) χ ∧ χ ≤ w (connectedComponent x) := by
    intro x
    obtain ⟨χ, hχ, h0, h1, h2⟩ := exists_hasEulerChar_component hN hg hK hc hd hU x
      (I := {i | f i = connectedComponent x}) fun i => hf i x
    refine ⟨χ, hχ, ?_⟩
    have hpar : ∀ k, Odd {i | f i = connectedComponent x ∧ c i = k}.ncard ↔
        Odd {i | f i = connectedComponent x ∧ c i = k₀}.ncard := by
      intro k
      rcases eq_or_ne k k₀ with rfl | hk
      · rfl
      obtain ⟨a, ha, ha1, har⟩ := ha k hk
      have h3 := h2 a ha ha1
      have h4 : {i | f i = connectedComponent x ∧ ¬ HasRootOn a (K i)} =
          {i | f i = connectedComponent x ∧ c i = k} ∪
            {i | f i = connectedComponent x ∧ c i = k₀} := by
        ext i
        exact (and_congr_right' (har i)).trans and_or_left
      have h5 : Disjoint {i | f i = connectedComponent x ∧ c i = k}
          {i | f i = connectedComponent x ∧ c i = k₀} :=
        disjoint_left.2 fun i hi hi' => hk (hi.2.symm.trans hi'.2)
      refine Nat.even_add'.1 ?_
      rw [← ncard_union_eq h5, ← h4]
      exact h3
    by_cases ho : Odd {i | f i = connectedComponent x ∧ c i = k₀}.ncard
    · have h3 : c '' {i | f i = connectedComponent x} = univ := eq_univ_of_forall fun k => by
        obtain ⟨i, hi, hik⟩ := nonempty_of_ncard_ne_zero ((hpar k).2 ho).pos.ne'
        exact ⟨i, hi, hik⟩
      have h4 := ncard_image_le (f := c) (toFinite {i | f i = connectedComponent x})
      rw [h3, ncard_univ] at h4
      have h5 := h1 (Nonempty.of_image (f := c) (h3 ▸ univ_nonempty))
      simp only [w, if_pos ho]
      omega
    · simp only [w, if_neg ho]
      rcases eq_empty_or_nonempty {i | f i = connectedComponent x} with h3 | ⟨i, hi⟩
      · exact h0 h3
      have h4 := Nat.not_odd_iff_even.1 fun h => ho ((hpar (c i)).1 h)
      have h5 := ncard_le_ncard (s := {j | f j = connectedComponent x ∧ c j = c i})
        (t := {i | f i = connectedComponent x}) fun j hj => hj.1
      have h6 : 0 < {j | f j = connectedComponent x ∧ c j = c i}.ncard :=
        (ncard_pos (toFinite _)).2 ⟨i, hi, rfl⟩
      have h7 := h1 ⟨i, hi⟩
      obtain ⟨m, hm⟩ := h4
      omega
  obtain ⟨hfin, -⟩ := exists_hasEulerChar_levelPart hN P.isCompactSide hg.contMDiff isOpen_univ
    (show P.side ∩ g ⁻¹' {0} = {x | x ∈ univ ∧ 0 ≤ P.height x ∧ g x = 0} from
      Set.ext fun x => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩)
    hg.isCompact (fun x hx => hg.regular x hx.1 hx.2)
    fun x hx h0 => surjective_mfderiv_swap_pair (hg.contMDiff.mdifferentiableAt (by simp))
      (P.isCompactSide.contMDiff.mdifferentiableAt (by simp)) (hg.transverse x h0 hx.2)
  obtain ⟨χ, hχ, hle⟩ := exists_hasEulerChar_of_components hfin w hχ
  rw [hχ.eulerCharacteristic_eq]
  obtain ⟨i, -, hi⟩ := exists_odd_fibre (hodd k₀) f
  have hwi : w (f i) = 2 - Nat.card κ := if_pos hi
  rw [← hwi]
  refine hle.trans ?_
  rw [← Finset.add_sum_erase _ w (hfin.mem_toFinset.2 (mem_range_self _) : f i ∈ _)]
  exact add_le_of_nonpos_right (Finset.sum_nonpos fun C _ => hw C)

end FurtherProofs.PropertyP

end
