/-
Lemmas only: triples of the surgery on the old binding of an open book with one more twist.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.SharedSurgery
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.Assembly
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.SideTransport

/-!
# Triples placed at a side of the surgery on the new binding

The triples of a turned around two-handle all have a nonzero product when one has.  This needs only
that the side at which a triple is placed is the lower side of a Morse function with the germ of the
tube, so it holds for a triple of the surgery on the old binding of an open book which is placed at
a side of a triple of the surgery on the new one, with one more twist.

## Main results

* `FurtherProofs.OpenBook.hasNonzeroProduct_of_isSideHeight`: triples placed at two such sides.
* `FurtherProofs.OpenBook.hasNonzeroProduct_skipTube`: the statement above.
-/

open Set Filter Function Topology FloerAnalysis HeegaardFloer Canon HandleCalculus
open GaugeAnalysis.KnotExterior FurtherProofs.ContactClass
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open FloerTheory.TriangleEdges (triple)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.OpenBook

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

section Bends

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {E : DualTube X X₀ T} {D D' : MultiDiagram 3} {S S' : Set X.carrier} {F F' : X.carrier → ℝ}

/-- The level function of a tube is at most two. -/
theorem levelFn_le_two (x : X.carrier) : levelFn T x ≤ 2 := by
  by_cases hx : x ∈ range (T 0)
  · obtain ⟨⟨t, w⟩, rfl⟩ := hx
    rw [levelFn_apply]
    generalize ‖w‖ ^ 2 - 1 = s
    rcases le_total s 1 with h | h
    · linarith [profile_of_le h]
    · rcases le_total s 2 with h' | h'
      · have := Real.smoothTransition.nonneg (s - 1)
        unfold GaugeAnalysis.KnotExterior.profile
        nlinarith
      · linarith [profile_of_two_le h']
  · linarith [levelFn_of_notMem T hx]

/-- **Common bends** of two sides about the tube. -/
theorem exists_bends_of_isSideHeight
    (hF : IsSideHeight (levelFn T) (fun x => levelFn T x - 1) F)
    (hF' : IsSideHeight (levelFn T) (fun x => levelFn T x - 1) F')
    (hS : ∀ x, 0 < levelFn T x → (x ∈ S ↔ F x < 0))
    (hS' : ∀ x, 0 < levelFn T x → (x ∈ S' ↔ F' x < 0)) (hT : T.closedTube ⊆ S)
    (hT' : T.closedTube ⊆ S') :
    ∃ V V', Relation.ReflTransGen (HandleCalculus.IsBendOff T.closedTube) S V ∧
      Relation.ReflTransGen (HandleCalculus.IsBendOff T.closedTube) S' V' ∧
      HandleCalculus.IsFlowMovableOff 3 T.closedTube V V' := by
  obtain ⟨Y, hY⟩ := exists_isEdgePair (contMDiff_levelFn T)
    (fun x => surjective_mfderiv_levelFn T) levelFn_le_two
  rw [show T.closedTube = {x | levelFn T x ≤ 0} from Set.ext mem_closedTube_iff_levelFn] at hT hT' ⊢
  exact hY.exists_bends hF hF' hS hS' fun x hx => iff_of_true (hT hx) (hT' hx)

/-- Chains of bends off the tube are followed. -/
theorem exists_of_isBendOff_chain {U V : Set X₀.carrier} {e : D.Surface → X₀.carrier}
    (h : IsTurnedTriple E D U e) (hU : MOV.IsSide (M := (reversed X₀).toClosed) U)
    (hc : Relation.ReflTransGen (HandleCalculus.IsBendOff E.tube.closedTube) U V) :
    ∃ (D' : MultiDiagram 3) (e' : D'.Surface → X₀.carrier), IsTurnedTriple E D' V e' ∧
      MOV.IsSide (M := (reversed X₀).toClosed) V ∧
      ∀ s, HasNonzeroProduct D' 0 1 2 (placedGenerators V e' s) ↔
        HasNonzeroProduct D 0 1 2 (placedGenerators U e s) := by
  have : ConnectedSpace (reversed X₀).toClosed.carrier := X₀.connectedSpace
  induction hc with
  | refl => exact ⟨D, e, h, hU, fun _ => Iff.rfl⟩
  | tail _ hb ih =>
    obtain ⟨D', e', h', hU', hQ⟩ := ih
    obtain ⟨D'', e'', h'', hQ'⟩ := h'.exists_of_isBendOff hU' hb
    exact ⟨D'', e'', h'', isSide_of_isBendOff (M := (reversed X₀).toClosed) hU' hb,
      fun s => (hQ' s).trans (hQ s)⟩

/-- **Triples placed at two sides** which are the complements of lower sides about the tube: when
the product of the first one is not zero, so is that of the second one. -/
theorem hasNonzeroProduct_of_isSideHeight {e : D.Surface → X₀.carrier}
    {e' : D'.Surface → X₀.carrier}
    (hF : IsSideHeight (levelFn T) (fun x => levelFn T x - 1) F)
    (hF' : IsSideHeight (levelFn T) (fun x => levelFn T x - 1) F')
    (hS : ∀ x, 0 < levelFn T x → (x ∈ S ↔ F x < 0))
    (hS' : ∀ x, 0 < levelFn T x → (x ∈ S' ↔ F' x < 0)) (hT : T.closedTube ⊆ S)
    (hT' : T.closedTube ⊆ S') (h : IsTurnedTriple E D (E.toBase ⁻¹' (closure S)ᶜ) e)
    (hU : MOV.IsSide (M := (reversed X₀).toClosed) (E.toBase ⁻¹' (closure S)ᶜ))
    (hX : MOV.IsSide (M := (reversed X).toClosed) (closure S)ᶜ)
    (h' : IsTurnedTriple E D' (E.toBase ⁻¹' (closure S')ᶜ) e')
    (hU' : MOV.IsSide (M := (reversed X₀).toClosed) (E.toBase ⁻¹' (closure S')ᶜ)) {s : X₀.SpinClass}
    (hQ : HasNonzeroProduct D 0 1 2 (placedGenerators (E.toBase ⁻¹' (closure S)ᶜ) e s)) :
    HasNonzeroProduct D' 0 1 2 (placedGenerators (E.toBase ⁻¹' (closure S')ᶜ) e' s) := by
  have : ConnectedSpace (reversed X).toClosed.carrier := X.connectedSpace
  obtain ⟨V', V, hV', hV, hf⟩ := exists_bends_of_isSideHeight hF' hF hS' hS hT' hT
  have hlift : ∀ {A B : Set X.carrier},
      Relation.ReflTransGen (HandleCalculus.IsBendOff T.closedTube) A B →
      Relation.ReflTransGen (HandleCalculus.IsBendOff E.tube.closedTube)
        (E.toBase ⁻¹' (closure A)ᶜ) (E.toBase ⁻¹' (closure B)ᶜ) := fun h =>
    Relation.ReflTransGen.lift (fun V : Set X.carrier => E.toBase ⁻¹' (closure V)ᶜ)
      (fun _ _ h => isBendOff_preimage (isBendOff_compl_closure h)) _ _ h
  have hXV : MOV.IsSide (M := (reversed X).toClosed) (closure V)ᶜ := by
    clear hf
    induction hV with
    | refl => exact hX
    | tail _ hb ih =>
      exact isSide_of_isBendOff (M := (reversed X).toClosed) ih (isBendOff_compl_closure hb)
  obtain ⟨D₂, e₂, h₂, hU₂, hQ₂⟩ := exists_of_isBendOff_chain h hU (hlift hV)
  obtain ⟨D₃, e₃, h₃, -, hQ₃⟩ := exists_of_isBendOff_chain h' hU' (hlift hV')
  -- the second triple is moved to the side and the basepoint of the first one
  obtain ⟨H, hH, h0, hHT, hHU⟩ := exists_isotopy_preimage (E := E) hf
  obtain ⟨h₄, hs₄⟩ := h₃.move hH h0 hHT
  rw [hHU] at h₄ hs₄
  let w : Fin D₂.k := Fin.cast h₂.one.symm 0
  let w' : Fin D₃.k := Fin.cast h₃.one.symm 0
  obtain ⟨y, hy⟩ := (h₂.placed.range_eq.trans h₄.placed.range_eq.symm).subset
    (mem_range_self (D₂.w w))
  obtain ⟨G, hG, hG0, hGT, hGU, hGw⟩ := h₄.exists_pointMove hU₂ (D₃.w w') y
  obtain ⟨h₅, hs₅⟩ := h₄.move hG hG0 hGT
  rw [hGU] at h₅ hs₅
  rw [← hQ₃, ← hs₄, ← hs₅]
  refine h₂.hasNonzeroProduct_of_same_side h₅ hU₂
    (by rwa [image_preimage_eq _ E.toBase.surjective]) (fun m m' => ?_) ((hQ₂ s).2 hQ)
  have := h₂.one
  have := h₃.one
  rw [show m = w from Fin.ext (by omega), show m' = w' from Fin.ext (by omega)]
  exact (hGw.trans hy).symm

end Bends

/-- The tube of a turned two-handle triple is in the interior of the upper body. -/
theorem closedTube_subset_interior {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1}
    {T : Knot.Tube K} {W : BasedCobordism X X₀} {c : X.carrier × unitInterval → W.bordism.carrier}
    {h : W.IsTwoHandle T c} {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
    {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
    (σ : TurnedTwoHandleTriple h D₀ J₀ D J) : T.closedTube ⊆ interior D.upperBody := by
  rw [interior_upperBody]
  exact fun x hx => (σ.surfaceEquiv.2.2.1 hx).2

variable {N X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) N.carrier 1} {T : Knot.Tube K}
  {B : DualTube N X (backTurn T)} {E : DualTube X X₀ B.tube} {W : BasedCobordism X X₀}
  {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle B.tube c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
  {W' : BasedCobordism N X₀} {c' : N.carrier × unitInterval → W'.bordism.carrier}
  {h' : W'.IsTwoHandle T c'} {D₀' : AnalyticDiagram (-X₀.orientation)} {J₀' : D₀'.StructurePath}
  {D' : AnalyticDiagram (-N.orientation)} {J' : D'.StructurePath}

/-- The identification keeps the closures of sets about the tube. -/
theorem toBase_mem_closure_iff {A : Set X.carrier} (hA : range (B.knot 0) ⊆ A) (y : X.carrier) :
    B.toBase y ∈ closure (B.toBase '' A) ↔ y ∈ closure A := by
  by_cases hy : y ∈ range (B.knot 0)
  · exact iff_of_true (subset_closure (mem_image_of_mem _ (hA hy))) (subset_closure (hA hy))
  · rw [mem_closure_iff_frequently, mem_closure_iff_frequently,
      ← (B.isLocalDiffeomorphAt_toBase hy).map_nhds_eq', frequently_map]
    simp only [B.toBase.injective.mem_set_image]

/-- **Triples of the surgery on the old binding** placed at the side of a triple of the surgery on
the new one have a nonzero product when the triples of the surgery on the old binding have one. -/
theorem hasNonzeroProduct_skipTube (σ : TurnedTwoHandleTriple h D₀ J₀ D J)
    (hd : 0 < D₀.genus + 1 - 1)
    (hE : ∀ y, E.toBase y ∉ B.tube.closedTube → W.bordism.outEnd y = c (E.toBase y, 1))
    (σ' : TurnedTwoHandleTriple h' D₀' J₀' D' J') (hd' : 0 < D₀'.genus + 1 - 1)
    (hE' : ∀ y, (skipTube B E).toBase y ∉ T.closedTube →
      W'.bordism.outEnd y = c' ((skipTube B E).toBase y, 1))
    {Q : MultiDiagram 3} {e : Q.Surface → X₀.carrier}
    (hQ : IsTurnedTriple (skipTube B E) Q (interior D₀.lowerBody) e) {s : X₀.SpinClass}
    (hs : HasNonzeroProduct (triple σ'.toTripleData hd') 0 1 2 (D₀'.spinGenerators s)) :
    HasNonzeroProduct Q 0 1 2 (placedGenerators (interior D₀.lowerBody) e s) := by
  obtain ⟨F, hF, hFD⟩ := exists_isSideHeight_of_turnedTwoHandleTriple σ
  obtain ⟨G, hG, hGF⟩ := exists_isSideHeight_backTurn B hF
  obtain ⟨F', hF', hFD'⟩ := exists_isSideHeight_of_turnedTwoHandleTriple σ'
  obtain ⟨h₁, hs₁, hU₁, hL₁, he₁⟩ := isTurnedTriple_triple σ' hd' hE'
  obtain ⟨-, -, hU, -, he⟩ := isTurnedTriple_triple σ hd hE
  have hT := closedTube_subset_interior σ
  have he₂ : (skipTube B E).toBase ⁻¹' (closure (B.toBase '' interior D.upperBody))ᶜ =
      interior D₀.lowerBody := by
    rw [← he]
    exact Set.ext fun y => not_congr (toBase_mem_closure_iff
      ((range_core_subset_closedTube B.tube).trans hT) (E.toBase y))
  rw [← hs₁] at hs
  rw [← he₁] at h₁ hU₁ hs
  rw [← he₂] at hQ hU ⊢
  refine hasNonzeroProduct_of_isSideHeight hF' hG hFD' (fun x hx => ?_)
    (closedTube_subset_interior σ') (fun x hx => ?_) h₁ hU₁ hL₁ hQ hU hs
  · obtain ⟨y, rfl⟩ := B.toBase.surjective x
    rw [levelFn_toBase] at hx
    rw [B.toBase.injective.mem_set_image, hFD y hx, hGF y hx]
  · obtain ⟨y, rfl⟩ := B.toBase.surjective x
    rw [B.toBase.injective.mem_set_image]
    refine hT ((B.toBase_mem_closedTube_iff y).1 ?_)
    rwa [closedTube_backTurn]

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
