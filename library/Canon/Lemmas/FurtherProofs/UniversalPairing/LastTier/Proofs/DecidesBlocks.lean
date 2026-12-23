/-
A chain of functions of closed three-manifolds decides the blocks with the same flat bundles.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Chains
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.SideExchange
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.SideFinite
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.SplitCases
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.TameKinds
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.TorusExchange
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.TorusMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.FreeSides
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.TypedParts
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.Defect
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.FinitePairs

/-!
# Manifolds with the same flat bundles are decided

Two connected irreducible three-manifolds over one surface have the same flat bundles, and their
boundary is incompressible.  Then they are equivalent, or three chains of functions decide them: two
numbers of tori in the fundamental group, the moments of the labels of pieces with marks, and those
of the labels of pieces with a given type, too.  If the first chain has no defect, then the marks of
the two manifolds correspond.  If the second one has none, then the pieces correspond, and so do the
parts that are seen from the boundary.  If the third one has none, then the correspondence keeps the
types of the Seifert pieces, and the manifolds are equivalent.

## Main results

* `UniversalPairing.equiv_or_decides`: the three chains.
* `UniversalPairing.exists_decides_blocks`: one chain for all these manifolds.
-/

open BordismB Function Metric MulAction Set FieldTheoryResults.UniversalPairing
open NormalSurfaces.TorusUniqueness
open Canon (Piece TwoSidedCut)
open LowDimensionalTopology.Chambers
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

variable {S : ClosedOrientedManifold 2} [Nonempty S.carrier]

section End

variable {A : Bool → SigmaManifold S}
  [∀ x, ConnectedSpace (A x).carrier] {J : Type} {M : ConnectedComponents S.carrier → Type}
  {s t : J → ConnectedComponents S.carrier} {W : ∀ x, BasedMarks (A x) (Fin 3) M s t}
  {C : ∀ x, TwoSidedCut (A x).carrier} {hC : ∀ x, IsTorusSide (C x) (W x).arc}
  {Λ : Type*} {Q : Λ → Type} {F : ∀ k x, FreePieces (W x) Bool (Q k)} {T : ∀ k, Set (Q k)}
  {K R : Set Λ} {κ : Λ} {r : Q κ}
  {ν : ∀ x, Piece (W x).base (C x).surfaceᶜ ⊕ Piece (W x).base (torusBoundary (A x).carrier) →
    (W x).Pt}
  {near torus : ∀ x, (Piece (W x).base (C x).surfaceᶜ ⊕
      Piece (W x).base (torusBoundary (A x).carrier)) ×
    (Piece (W x).base (C x).surfaceᶜ ⊕ Piece (W x).base (torusBoundary (A x).carrier)) → (W x).Pt}

variable (hT : ∀ k x, (F k x).IsTame (T k))
  (hp : ∀ x, (hC x).IsMarked (FreePieces.marking fun k => F k x) K R r (ν x) (near x) (torus x))
  (h : ∀ {ι : Type} [Fintype ι] (k : ι → Λ), ∃ j q β,
    IsMarkedCompletion (FreePieces.marking fun i => F (k i) false).total
      (W false).boundaryHom (fun k z => .inl ((W false).mark k z))
      (FreePieces.marking fun i => F (k i) true).total (W true).boundaryHom
      (fun k z => .inl ((W true).mark k z)) j q β ∧
    (hC false).RespectsBoundary (hC true) (fun v => .inl (ν false v))
      (fun v => .inl (near false v)) (fun v => .inl (ν true v)) (fun v => .inl (near true v)) j q β)
include hT hp h

/-- **The end**: two manifolds with the same free pieces are equivalent. -/
theorem equiv_of_forall_exists_isMarkedCompletion
    (htype : ∀ v ∈ (hC true).freeVertices, HasTypedPiece (FreePieces.marking fun k => F k false)
      (FreePieces.marking fun k => F k true) (hC false).tree (hC true).tree
      (hC false).freeVertices (ν false) (ν true) v) : (A false).Equiv (A true) := by
  have := (W false).finite
  have := fun l => (hT l false).finite
  exact IsTorusSide.equiv_of_forall_isMarkedCompletion (hp false) (hp true) h htype

variable [∀ x, PathConnectedSpace (A x).carrier] [∀ x, LocallyPathConnectedSpace (A x).carrier]
  {E : ∀ x, TopBandFamily (A x).carrier}

/-- **The seen parts** of two manifolds with the same free pieces correspond. -/
theorem exists_arcEquiv_of_forall_exists_isMarkedCompletion (hE : ∀ x, IsPartFamily
      (torusBoundary_subset_compl (hC x).range_subset_interior) (hC x).seen (E x)) :
    ∃ ψ : ArcEquiv (boundaryPartMap (A false) (E false)) (boundaryPartMap (A true) (E true)),
      (∀ t D, D.map (ψ.groupEquiv t).toMonoidHom ∈
          arcSubgroups (interMap (E true).ends (boundaryPart (A true) (E true)))
            (boundaryPartMap (A true) (E true) t) ↔
        D ∈ arcSubgroups (interMap (E false).ends (boundaryPart (A false) (E false)))
          (boundaryPartMap (A false) (E false) t)) ∧
      ∀ {B : ∀ x, TopBandFamily (A x).carrier} (hB : ∀ x, IsOuterBands (C x) (B x))
        (φ : ArcEquiv (boundaryPartMap (A false) (B false)) (boundaryPartMap (A true) (B true))),
        ArcEquiv.Extends (σ := boundaryPartMap (A false) (B false))
          (σ' := boundaryPartMap (A true) (B true))
          (ε := .inclusion ((hE false).boundaryPart_subset (hB false)))
          (ε' := .inclusion ((hE true).boundaryPart_subset (hB true))) ψ φ := by
  have := (W false).finite
  have := fun l => (hT l false).finite
  obtain ⟨ψ, h1, h2⟩ := IsTorusSide.exists_arcEquiv_seen (hp false) (hp true) h (hE false) (hE true)
  exact ⟨ψ, h1, fun hB φ => h2 (hB false) (hB true) φ⟩

end End

section Pair

attribute [local instance] conjSubgroup

variable {A : Bool → SigmaManifold S} [∀ x, ConnectedSpace (A x).carrier]
  (hirr : ∀ x, Manifold3.IsIrreducible (A x).carrier)
  (hinj : ∀ x p, Injective (FundamentalGroup.map (boundaryInclusion (A x)) p))

include hirr hinj in
/-- **The outer pieces of two blocks with the same flat bundles** correspond. -/
theorem nonempty_arcEquiv_of_sameBundles {F : ∀ x, TopBandFamily (A x).carrier}
    (hF : ∀ x, HasTorusCollars (A x) (F x))
    (hF' : ∀ x (v : OuterPiece (A x) (F x)), IsGeomAtoroidal v.1)
    (h : SameBundles (.mk (A false)) (.mk (A true))) :
    Nonempty (ArcEquiv (boundaryPartMap (A false) (F false))
      (boundaryPartMap (A true) (F true))) := by
  have := fun x => ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) (A x).carrier
  have : ∀ x, PathConnectedSpace (A x).carrier := fun x =>
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨j, q, hj, hq⟩ := exists_isCompletionMap_of_boundaryMass_eq (sameBundles_mk.1 h)
    (a := Classical.arbitrary _) (b := Classical.arbitrary _)
    (fun _ => PathConnectedSpace.somePath _ _) (fun _ => PathConnectedSpace.somePath _ _)
  obtain ⟨φ, -⟩ := exists_arcEquiv (hirr _) (hirr _) (hinj _) (hinj _) (hF' _) (hF' _) (hF _) (hF _)
    hj _ _ hq
  exact ⟨φ⟩

/-- **The three chains on two blocks** with the same flat bundles. -/
theorem decides_of_toral [LinearOrder (LabelData PieceKind.Index)]
    [LinearOrder (LabelData TypedKind.Index)]
    (hirr : ∀ x, Manifold3.IsIrreducible (A x).carrier)
    (hinj : ∀ x p, Injective (FundamentalGroup.map (boundaryInclusion (A x)) p))
    (hAB : SameBundles (.mk (A false)) (.mk (A true)))
    (htor : ∀ {x} {X : ClosedOrientedManifold 3} {i : C((A x).carrier, X.carrier)},
      IsPart A x i → IsToral X)
    (hs : ∀ x s, ¬ (FundamentalGroup.map (boundaryInclusion (A x)) s).range.FiniteIndex)
    {a : ∀ x, (A x).carrier} {g : ∀ x (k : ConnectedComponents S.carrier),
      Path (a x) (boundaryInclusion (A x) (Quotient.out k))} {C : ∀ x, TwoSidedCut (A x).carrier}
    (hC : ∀ x, IsTorusSide (C x) (g x)) (hadj : ∀ x, ∃ v w, (hC x).tree.Adj v w) :
    (LeadsNegative fun i => defect (torusFunction i) (.mk (A false)) (.mk (A true))) ∧
      ((∀ i, defect (torusFunction i) (.mk (A false)) (.mk (A true)) = 0) →
        (LeadsNegative fun p => defect (labelChain PieceKind.pieces p) (.mk (A false))
          (.mk (A true))) ∧
        ((∀ p, defect (labelChain PieceKind.pieces p) (.mk (A false)) (.mk (A true)) = 0) →
          Decides (labelChain TypedKind.pieces) (A false) (A true))) := by
  have := fun x => ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) (A x).carrier
  have : ∀ x, PathConnectedSpace (A x).carrier := fun x =>
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  choose F hF using fun x => (hC x).isLeastCut.exists_isOuterBands (hirr x) (hinj x)
  obtain ⟨φ⟩ := nonempty_arcEquiv_of_sameBundles hirr hinj (fun x => (hF x).hasTorusCollars)
    (fun x => (hF x).isGeomAtoroidal) hAB
  have hst : ∀ {x y a b} {X : ClosedOrientedManifold 3} {i j}
      (h : (A x).IsUnionAlong (A y) a b X i j) (x₀ : X.carrier), _ ∧ _ := fun h x₀ =>
    ⟨isSurfaceTree_union hirr hinj (fun x => (hC x).exists_not_commute)
      (fun x => hs x (Classical.arbitrary _)) φ h
      (htor (isPart_left h)) x₀, (htor (isPart_left h)).finite_tori x₀⟩
  have hcount := leadsNegative_torusFunction hinj hst
  refine ⟨hcount.1, fun h0 => ?_⟩
  have hA := marksAgree hinj htor (fun h x₀ => (hst h x₀).1) φ (hcount.2 h0)
  have hT : ∀ {x y a' b' X i j} (h : (A x).IsUnionAlong (A y) a' b' X i j),
      IsTiedTree (FundamentalGroup X.carrier (unionLeft h (a x)))
        (seamGraph (range (unionLeft h)) (range (unionRight h)) (unionLeft h (a x))) :=
    fun h => (hst h _).1.toIsTiedTree
  have htf : ∀ {x y a' b' X i j} (h : (A x).IsUnionAlong (A y) a' b' X i j)
      (γ : FundamentalGroup X.carrier (unionLeft h (a x))), IsOfFinOrder γ → γ = 1 :=
    fun h => (hst h _).1.eq_one
  have hfin := finite_sideMarks hA hinj hT htf fun h =>
    (htor (isPart_left h)).isFiniteAt_marks _
  let U := unionMarks (g := g) (hA := hA) (hinj := hinj) (hfin := hfin) (outer := outerLoop φ g)
    (s := fun r => r.2.1) (t := fun r => r.1) (existsUnique_sideMark hT htf)
  have hW : MatchesArcs (basedMarks g hA hinj hfin (s := fun r => r.2.1) (t := fun r => r.1)
      (outerLoop φ g)) :=
    matchesArcs_of_arcEquiv hirr hinj (fun x => (hF x).isGeomAtoroidal)
      (fun x => (hF x).hasTorusCollars) φ (p := fun r => r.2.2) (fun _ => rfl) fun _ => rfl
  have hpc : ∀ {x y a' b' X i j}, (A x).IsUnionAlong (A y) a' b' X i j →
      PathConnectedSpace X.carrier := fun {_ _ _ _ X _ _} h =>
    have := (htor (isPart_left h)).connectedSpace
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hpiece : ∀ (k : TypedKind) {x y a' b' X i j}, (A x).IsUnionAlong (A y) a' b' X i j →
      Finite (k.pieces.SpacePiece X.carrier) := fun k x y _ _ X i j h =>
    have := hpc h
    k.pieces.finite_spacePiece _
      (k.isFiniteAt ((htor (isPart_left h)).isFiniteAt_pieces (unionLeft h (a x))))
  choose X₀ a₀ b₀ i₀ j₀ h₀ using fun x => SigmaManifold.exists_isUnion (A x) (A x)
  have hU : U.HasCommonParts := hasCommonParts_unionMarks φ htor hT htf
  have hcomp : ∀ {k : PieceKind}, k ≠ .fibre → U.IsComparable k.pieces :=
    hU.isComparable fun hi _ _ _ _ hf hk =>
      have := (htor hi).connectedSpace
      keepsPairs_unionMarks hi (fun h x₀ => (hst h x₀).1) hf hk
  have hE : ∀ k : PieceKind, U.IsExchange k.pieces (U.kindPieces h₀ k) := by
    have key (k : PieceKind) (hk : k ≠ .fibre) :
        U.IsExchange k.pieces fun x => U.freePieces k.pieces (h₀ x) :=
      hU.isExchange (hcomp hk) (hpiece (.all k)) h₀
    rintro (⟨Q, hQ⟩ | ⟨Q, hQ, T₀, hT₀⟩ | _ | ⟨m, n⟩)
    exacts [key (.rigid Q hQ) nofun, key (.dart Q hQ T₀ hT₀) nofun,
      isExchange_exceptionalFibres φ htor (fun h x₀ => (hst h x₀).1) (hpiece (.all .fibre)),
      key (.torus m n) nofun]
  have hfibre : ∀ x, ∃ inc, U.IsInclusion exceptionalFibres (innerFibres g hA hinj hfin
      (fun r => r.2.1) (fun r => r.1) (outerLoop φ g) x) (isPart_left (h₀ x)) inc := fun x =>
    have := (htor (isPart_left (h₀ x))).connectedSpace
    have ⟨inc, h, _⟩ := exists_isInclusion_innerFibres (h₀ x) (fun x₀ => (hst (h₀ x) x₀).1)
      (unionLeft (h₀ x) (a x))
    ⟨inc, h⟩
  have htame : ∀ (k : TypedKind) x, (U.typedPieces h₀ k x).IsTame k.generators := fun k x =>
    UnionMarks.isTame_typedPieces hU (hfibre x).choose_spec (fun k =>
      have := hpc (h₀ x)
      k.pieces.finite_spacePiece _ (k.isFiniteAt
        ((htor (isPart_left (h₀ x))).isFiniteAt_pieces (unionLeft (h₀ x) (a x))))) k
  -- the marks next to the tori
  have hC' : ∀ x, IsTorusSide (C x) (basedMarks g hA hinj hfin (s := fun r => r.2.1)
    (t := fun r => r.1) (outerLoop φ g) x).arc := hC
  choose w near torus hK hnear using fun x => (hC' x).exists_isEdgeMarking (U := U) (h₀ := h₀)
    (hadj x) hs (htor (isPart_left (h₀ x))) (hst (h₀ x) _).1
    (footprint_sideMark (a := a) hA (isPart_left (h₀ x)))
  let _ (k : PieceKind) (x) : MulAction (FundamentalGroup (A x).carrier (a x))
    (U.kindPieces h₀ k x).Pt := (U.kindPieces h₀ k x).action
  let _ (k : TypedKind) (x) : MulAction (FundamentalGroup (A x).carrier (a x))
    (U.typedPieces h₀ k x).Pt := (U.typedPieces h₀ k x).action
  have hU' := fun x => footprint_sideMark (a := a) hA (isPart_left (h₀ x))
  have hp := fun x => (hC' x).isMarked_kindPieces U h₀ (w x) (hU' x) (hK x)
  have hp' := fun x => (hC' x).isMarked_typedPieces U h₀ (w x) (hU' x) (hK x)
  refine ⟨(U.leadsNegative hE hW).1, fun h1 => ?_⟩
  have key := fun {κ} [Fintype κ] (k : κ → PieceKind) =>
    U.exists_isMarkedCompletion hE hW h1 k fun i => htame (.all (k i))
  have hTP : U.HasTypedParts := by
    choose E hE using fun x => (hC' x).exists_isPartFamily_seen
    obtain ⟨ψ, hψ, hext⟩ := exists_arcEquiv_of_forall_exists_isMarkedCompletion
      (W := basedMarks g hA hinj hfin (outerLoop φ g)) (hC := hC') (fun k => htame (.all k)) hp
      (fun k => by
        obtain ⟨j, q, β, h⟩ := key k
        exact ⟨j, q, β, h, respectsBoundary (l := k) hfin htor hT htf hF φ hC hnear (hp false)
          (hp true) h⟩) hE
    exact hasTypedParts_unionMarks (fun x => (hE x).boundaryPart_subset (hF x)) (hext hF φ) hψ htor
      hT htf fun {x y _ _ _ _ _} h =>
        have := (htor (isPart_left h)).connectedSpace
        (hC' x).hasFreeSides h (hE x) _ (hinj y) (hirr y) (htor (isPart_left h)) _
  have hE' : ∀ k : TypedKind, U.IsExchange k.pieces (U.typedPieces h₀ k) := by
    intro k
    cases k with
    | all k => exact hE k
    | ofType k hk T => exact hTP.isExchange (hcomp hk) T (hpiece (.ofType k hk T)) h₀
  refine ⟨(U.leadsNegative hE' hW).1, fun h2 => ?_⟩
  have key' := fun {κ} [Fintype κ] (k : κ → TypedKind) =>
    U.exists_isMarkedCompletion hE' hW h2 k fun i => htame (k i)
  refine equiv_of_forall_exists_isMarkedCompletion (W := basedMarks g hA hinj hfin (outerLoop φ g))
    (hC := hC') htame hp' (fun k => ?_) ?_
  · obtain ⟨j, q, β, h⟩ := key' k
    exact ⟨j, q, β, h, respectsBoundary (l := k) hfin htor hT htf hF φ hC hnear (hp' false)
      (hp' true) h⟩
  · exact fun v hv => (hC' false).hasTypedPiece_typedPieces U h₀ (hC' true) hirr
      (fun x => htor (isPart_left (h₀ x))) hU'
      (fun _ => ne_fibre_of_mem_edgeKinds) (w false) (w true) (hp' true).isEdgeMarking
      (fun k b hb _ => by
        obtain ⟨l, c, z, -, h⟩ := (hnear true).exists_eq_smul hb
        exact ⟨c, l, z, h.symm⟩) hv

end Pair

section Blocks

variable {A : Bool → SigmaManifold S} [∀ x, ConnectedSpace (A x).carrier]

/-- **Two blocks with the same flat bundles** are equivalent, or the three chains decide them. -/
theorem equiv_or_decides [LinearOrder (LabelData PieceKind.Index)]
    [LinearOrder (LabelData TypedKind.Index)]
    (hirr : ∀ x, Manifold3.IsIrreducible (A x).carrier)
    (hS : ∀ p : S.carrier,
      IsEmpty (connectedComponent p ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hinj : ∀ x p, Injective (FundamentalGroup.map (boundaryInclusion (A x)) p))
    (h : SameBundles (.mk (A false)) (.mk (A true))) : (A false).Equiv (A true) ∨
    (LeadsNegative fun i => defect (torusFunction i) (.mk (A false)) (.mk (A true))) ∧
      ((∀ i, defect (torusFunction i) (.mk (A false)) (.mk (A true)) = 0) →
        (LeadsNegative fun p => defect (labelChain PieceKind.pieces p) (.mk (A false))
          (.mk (A true))) ∧
        ((∀ p, defect (labelChain PieceKind.pieces p) (.mk (A false)) (.mk (A true)) = 0) →
          Decides (labelChain TypedKind.pieces) (A false) (A true))) := by
  obtain hE | ⟨htorus, hs, hc⟩ := equiv_or_exists_torus hirr hS hinj h
  · exact .inl hE
  have := fun x => ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) (A x).carrier
  have : ∀ x, PathConnectedSpace (A x).carrier := fun x =>
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  choose C hC using fun x => exists_isTorusSide (hirr x) (hinj x) (hc x (Classical.arbitrary _))
    fun k => PathConnectedSpace.somePath _ _
  by_cases hadj : ∀ x, ∃ v w, (hC x).tree.Adj v w
  · exact .inr (decides_of_toral hirr hinj h (fun hi => hi.isToral hirr hinj htorus
      fun x => hs x (Classical.arbitrary _)) hs hC hadj)
  push Not at hadj
  obtain ⟨x, hx⟩ := hadj
  cases x with
  | false => exact .inl ((hC false).equiv_of_forall_not_adj (hC true) hx h)
  | true => exact .inl (SigmaManifold.Class.mk_eq_mk.1 (SigmaManifold.Class.mk_eq_mk.2
      ((hC true).equiv_of_forall_not_adj (hC false) hx fun G _ _ => (h G).symm)).symm)

end Blocks

/-- **A chain of functions of closed three-manifolds** which decides the blocks with the same flat
bundles. -/
theorem exists_decides_blocks :
    ∃ (ι : Type 1) (_ : LinearOrder ι) (_ : WellFoundedLT ι) (c : ι → DiffeoClass 3 → ℝ),
      (∀ i P, c i P.reverse = c i P) ∧
        ∀ {S : ClosedOrientedManifold 2} (A B : SigmaManifold S), Nonempty S.carrier →
          ConnectedSpace A.carrier → ConnectedSpace B.carrier →
          Manifold3.IsIrreducible A.carrier → Manifold3.IsIrreducible B.carrier →
          (∀ p : S.carrier,
            IsEmpty (connectedComponent p ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →
          (∀ p, Injective (FundamentalGroup.map (boundaryInclusion A) p)) →
          (∀ p, Injective (FundamentalGroup.map (boundaryInclusion B) p)) →
          SameBundles (.mk A) (.mk B) → Decides c A B := by
  obtain ⟨ι, hι, hwf, c, hc, h⟩ := exists_decides_of_chains torusFunction_reverse PieceKind.pieces
    TypedKind.pieces
  refine ⟨ι, hι, hwf, c, hc, fun {S} A B hne hAc hBc hA hB hS hAi hBi hAB => ?_⟩
  let M : Bool → SigmaManifold S := fun x => if x then B else A
  have : ∀ x, ConnectedSpace (M x).carrier := Bool.forall_bool.2 ⟨hAc, hBc⟩
  by_cases hE : A.Equiv B
  · exact decides_of_equiv hE
  · exact h fun [_] [_] => (equiv_or_decides (A := M) (Bool.forall_bool.2 ⟨hA, hB⟩) hS
      (Bool.forall_bool.2 ⟨hAi, hBi⟩) hAB).resolve_left hE

end UniversalPairing
