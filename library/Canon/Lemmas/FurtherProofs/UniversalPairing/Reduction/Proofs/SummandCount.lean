/-
The irreducible summands of closed oriented three-manifolds.
-/
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Equivalent
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.CutDecomposition
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.Irreducible
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.TopologicalModel
import Canon.Lemmas.FieldTheoryResults.UniversalPairing.Connectivity

/-!
# Counting irreducible summands

Each closed oriented three-manifold, connected or not, is a sum of irreducible manifolds and
copies of the product of a circle and a sphere.  For each class of oriented manifolds we count the
irreducible summands of that class, other than the sphere, in all components together, and we
count the copies of the product.

## Main definitions and results

* `UniversalPairing.hasCounts_toTopological`: decompositions exist and have the same counts.
-/

open Set Metric Filter Function Topology TopManifold BordismB KneserMilnor
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The three-sphere. -/
private abbrev S3 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- A homeomorphism carries the pieces along. -/
theorem cutComponents_image {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] (Φ : X ≃ₜ X')
    (F : Set (Set X)) : cutComponents ((Φ '' ·) '' F) = (Φ '' ·) '' cutComponents F := by
  have hcut : cut ((Φ '' ·) '' F) = Φ '' cut F := by rw [cut, cut, Φ.image_compl, image_sUnion]
  rw [cutComponents, hcut]
  ext P
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, Φ.image_connectedComponentIn hx⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨Φ x, mem_image_of_mem Φ hx, Φ.image_connectedComponentIn hx⟩

/-- Counts pass to homeomorphic manifolds. -/
theorem HasCounts.of_homeomorphic {M M' : OrientedManifold.{0} 3} (h : HasCounts M)
    (hM : M.Homeomorphic M') : HasCounts M' := by
  obtain ⟨Φ, hΦ⟩ := hM
  have hs : M'.orientation.PreservesOn M.orientation Φ.symm univ := by
    have := preservesOn_leftInverse isOpen_univ
      (Φ.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal) hΦ (g := Φ.symm)
      fun x _ => Φ.symm_apply_apply x
    rwa [image_univ, Φ.range_coe] at this
  have hback : ∀ F : Set (Set M'.carrier), IsDecomposition F →
      ∃ G : Set (Set M.carrier), IsDecomposition G ∧ F = (Φ '' ·) '' G := by
    refine fun F hF => ⟨_, (hF.image Φ.symm hs).1, ?_⟩
    rw [← image_comp]
    exact (image_id F).symm.trans (image_congr fun S _ => (Φ.toEquiv.image_symm_image S).symm)
  refine ⟨?_, fun F hF => ?_, fun F F' hF hF' => ?_⟩
  · obtain ⟨F, hF⟩ := h.exists_isDecomposition
    exact ⟨_, (hF.image Φ hΦ).1⟩
  · obtain ⟨G, hG, rfl⟩ := hback F hF
    exact cutComponents_image Φ G ▸ (h.finite_cutComponents G hG).image _
  · obtain ⟨G, hG, rfl⟩ := hback F hF
    obtain ⟨G', hG', rfl⟩ := hback F' hF'
    obtain ⟨-, h1, h2⟩ := hG.image Φ hΦ
    obtain ⟨-, h3, h4⟩ := hG'.image Φ hΦ
    obtain ⟨h5, h6⟩ := h.isEquivalent G G' hG hG'
    exact ⟨by rw [h1, h3, h5], fun Y hY => by rw [h2, h4, h6 Y hY]⟩

/-- A connected space which is not cut is one piece. -/
theorem cutComponents_empty {X : Type*} [TopologicalSpace X] [ConnectedSpace X] :
    cutComponents (∅ : Set (Set X)) = {univ} :=
  cutComponents_eq_of_partition (by rintro _ rfl; exact isOpen_univ)
    (by rintro _ rfl; exact isPreconnected_univ) (by rintro _ rfl; exact univ_nonempty)
    (pairwise_singleton _ _) (by simp [cut])

/-- A connected manifold which is itself a good piece need not be cut. -/
theorem isDecomposition_empty {M : OrientedManifold.{0} 3} [ConnectedSpace M.carrier]
    (h : IsGoodPiece (univ : Set M.carrier)) : IsDecomposition (∅ : Set (Set M.carrier)) :=
  ⟨⟨finite_empty, pairwiseDisjoint_empty, by simp⟩, by simpa [cutComponents_empty] using h⟩

/-- A sphere is a trivial piece. -/
theorem isTrivialPiece_univ {X : Type*} [TopologicalSpace X] (Φ : X ≃ₜ S3) :
    IsTrivialPiece (univ : Set X) :=
  ⟨Φ, Φ.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal, by simp⟩

/-- A compact connected oriented three-manifold has counts. -/
theorem hasCounts_of_connected (M : OrientedManifold.{0} 3) [CompactSpace M.carrier]
    [ConnectedSpace M.carrier] : HasCounts M := by
  have := M.isTopologicalManifold.t2Space
  have := M.isTopologicalManifold.locallyPathConnectedSpace
  exact ⟨exists_isDecomposition M, fun F hF => hF.isSphereFamily.finite_cutComponents,
    fun F G hF hG => hF.isEquivalent hG⟩

/-- The disjoint union of closed manifolds consists of the two manifolds. -/
theorem isTwoParts_sum (A B : ClosedOrientedManifold 3) :
    IsTwoParts (A := toTopological A) (B := toTopological B) (M := toTopological (A.sum B))
      Sum.inl Sum.inr where
  left := .inl
  right := .inr
  preservesOn_left := preservesOn_toTopological (X := A) (X' := A.sum B) isOpen_univ
    (IsOpenEmbedding.inl.comp isOpen_univ.isOpenEmbedding_subtypeVal) fun x _ =>
      subset_closure ⟨isLocalDiffeomorphAt_inl x,
        Manifold.Orientation.preserves_inl A.orientation B.orientation x⟩
  preservesOn_right := preservesOn_toTopological (X := B) (X' := A.sum B) isOpen_univ
    (IsOpenEmbedding.inr.comp isOpen_univ.isOpenEmbedding_subtypeVal) fun x _ =>
      subset_closure ⟨isLocalDiffeomorphAt_inr x,
        Manifold.Orientation.preserves_inr A.orientation B.orientation x⟩
  disjoint := isCompl_range_inl_range_inr.disjoint
  cover := range_inl_union_range_inr

/-- Diffeomorphic manifolds are homeomorphic, with their orientations. -/
theorem homeomorphic_toTopological {X X' : ClosedOrientedManifold 3}
    (h : DiffeoClass.mk X = DiffeoClass.mk X') :
    (toTopological X).Homeomorphic (toTopological X') := by
  obtain ⟨φ, hφ⟩ := DiffeoClass.mk_eq_mk.1 h
  exact ⟨φ.toHomeomorph, preservesOn_toTopological (X := X) (X' := X') isOpen_univ
    (φ.toHomeomorph.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal) fun x _ =>
      subset_closure ⟨φ.isLocalDiffeomorph x, hφ x⟩⟩

/-- **Closed oriented three-manifolds have decompositions**, and all of them have the same
counts. -/
theorem hasCounts_toTopological (X : ClosedOrientedManifold 3) : HasCounts (toTopological X) := by
  induction X using ClosedOrientedManifold.induction_on_components with
  | hdiff M N φ hφ h =>
    exact h.of_homeomorphic (homeomorphic_toTopological (DiffeoClass.mk_eq_mk.2 ⟨φ, hφ⟩))
  | hempty =>
    have : IsEmpty (toTopological (.empty 3)).carrier :=
      inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 3).carrier)
    have hF : ∀ F : Set (Set (toTopological (.empty 3)).carrier), IsDecomposition F → F = ∅ :=
      fun F hF => eq_empty_of_forall_notMem fun S hS =>
        isEmptyElim (hF.isSphereFamily.isBicollared S hS).isConnected.nonempty.some
    have h0 : cutComponents (∅ : Set (Set (toTopological (.empty 3)).carrier)) = ∅ :=
      eq_empty_of_forall_notMem fun _ ⟨x, _⟩ => isEmptyElim x
    refine ⟨⟨∅, ⟨finite_empty, pairwiseDisjoint_empty, by simp⟩, by simp [h0]⟩, fun F h => ?_,
      fun F G h h' => ?_⟩
    · rw [hF F h, h0]
      exact finite_empty
    · rw [hF F h, hF G h']
      exact IsEquivalent.refl _
  | hsum C N hC hN =>
    have : CompactSpace (toTopological C).carrier := C.compactSpace
    have : ConnectedSpace (toTopological C).carrier := hC
    exact (isTwoParts_sum C N).hasCounts (hasCounts_of_connected _) hN

/-- Decompositions of homeomorphic manifolds have the same counts. -/
theorem counts_eq_of_homeomorphic {M M' : OrientedManifold.{0} 3} (h : M.Homeomorphic M')
    (hM' : HasCounts M') {F : Set (Set M.carrier)} {F' : Set (Set M'.carrier)}
    (hF : IsDecomposition F) (hF' : IsDecomposition F') :
    excess F = excess F' ∧ ∀ Y : OrientedManifold.{0} 3, ¬ Nonempty (Y.carrier ≃ₜ S3) →
      capCount F Y = capCount F' Y := by
  obtain ⟨Φ, hΦ⟩ := h
  obtain ⟨h1, h2, h3⟩ := hF.image Φ hΦ
  obtain ⟨h4, h5⟩ := hM'.isEquivalent _ F' h1 hF'
  exact ⟨h2.symm.trans h4, fun Y hY => (h3 Y).symm.trans (h5 Y hY)⟩

/-- Homeomorphic manifolds cap the same pieces. -/
theorem capCount_congr {M Y Y' : OrientedManifold.{0} 3} (h : Y.Homeomorphic Y')
    (F : Set (Set M.carrier)) : capCount F Y = capCount F Y' :=
  congrArg ncard (Set.ext fun _ => and_congr_right fun _ =>
    ⟨fun hP => hP.of_homeomorphic h, fun hP => hP.of_homeomorphic (Homeomorphic.symm h)⟩)

/-- A decomposition of a closed oriented three-manifold. -/
def decomposition (X : ClosedOrientedManifold 3) : Set (Set (toTopological X).carrier) :=
  (hasCounts_toTopological X).exists_isDecomposition.choose

/-- The chosen family is a decomposition. -/
theorem isDecomposition_decomposition (X : ClosedOrientedManifold 3) :
    IsDecomposition (decomposition X) :=
  (hasCounts_toTopological X).exists_isDecomposition.choose_spec

open scoped Classical in
/-- The number of summands of `X` of the class of `P`; zero for a sphere. -/
def pieceCount (X P : ClosedOrientedManifold 3) : ℕ :=
  if Nonempty (P.carrier ≃ₜ S3) then 0 else capCount (decomposition X) (toTopological P)

/-- Only finitely many classes occur as summands. -/
theorem finite_support_pieceCount (X : ClosedOrientedManifold 3) :
    (support fun P : DiffeoClass 3 => pieceCount X P.out).Finite := by
  have hF := isDecomposition_decomposition X
  have hM := (toTopological X).isTopologicalManifold
  have := hM.t2Space
  have := hM.locallyPathConnectedSpace
  have key : ∀ P : DiffeoClass 3, pieceCount X P.out ≠ 0 →
      ∃ U ∈ cutComponents (decomposition X), CapsTo U (toTopological P.out) := by
    intro P hP
    rw [pieceCount] at hP
    split_ifs at hP
    · exact absurd rfl hP
    · obtain ⟨U, hU, hc⟩ := nonempty_of_ncard_ne_zero hP
      exact ⟨U, hU, hc⟩
  choose! U hU hc using key
  refine Finite.of_injOn (f := U) (t := cutComponents (decomposition X)) hU ?_
    ((hasCounts_toTopological X).finite_cutComponents _ hF)
  intro P hP P' hP' e
  obtain ⟨hUc, hUn, -⟩ := cutComponents_spec (hU P hP)
  have : ConnectedSpace P.out.carrier := by
    obtain ⟨-, g, hg, -⟩ := hc P hP
    have : PreconnectedSpace P.out.carrier :=
      hg.preconnectedSpace (toTopological P.out).isTopologicalManifold hUc
    exact ⟨⟨g hUn.some⟩⟩
  have h := mk_eq_mk_of_homeomorphic ((hc P hP).unique (hF.isSphereFamily.isOpen_of_mem (hU P hP))
    hUc hUn (e ▸ hc P' hP'))
  exact (Quotient.out_eq P).symm.trans (h.trans (Quotient.out_eq P'))

/-- **The irreducible summands**: for each class of closed oriented three-manifolds other than the
sphere, the number of irreducible summands of that class in all components. -/
def summandCount (X : DiffeoClass 3) : DiffeoClass 3 →₀ ℕ :=
  .ofSupportFinite (fun P => pieceCount X.out P.out) (finite_support_pieceCount X.out)

/-- **The number of summands which are products of a circle and a sphere**, in all components. -/
def handleNumber (X : DiffeoClass 3) : ℤ :=
  excess (decomposition X.out) - 1 + FieldTheoryResults.UniversalPairing.componentNumber X

/-- The sum of a quantity over the irreducible summands other than the sphere. -/
def primeSum (c : DiffeoClass 3 → ℝ) (X : DiffeoClass 3) : ℝ :=
  (summandCount X).sum fun P n => n * c P

end UniversalPairing
