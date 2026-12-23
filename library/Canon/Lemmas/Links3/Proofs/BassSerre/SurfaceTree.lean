/-
The tree of the surface of a union and the graph of the pieces of its universal cover.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.SideUnion
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Cover
import Canon.Published3.BassSerre.PieceGraph

/-!
# The tree of the surface of a union

The proofs build the tree of the surface of a union from classes of paths.  The pieces over a part
of the union are the path components of what lies over the part in the universal cover.  So the tree
is the graph of the pieces of the universal cover over the two parts.

## Main results

* `Published3.Links.SurfaceTree.exists_equiv_adj_iff`: the graph of two sets.
* `Published3.Links.SurfaceTree.liveTree_adj_iff`: the tree of the surface of a union.
-/

open Set BordismB FiniteGauge FieldTheoryResults.UniversalPairing UniversalPairing MulAction
open Canon (Piece IsUniversalCover)
open Published3.BassSerre (pieceGraph)

noncomputable section

namespace Published3.Links.SurfaceTree

section Cover

variable {E M : Type*} [TopologicalSpace E] [TopologicalSpace M] {p : E → M}
  (hp : IsUniversalCover p) (e₀ : E)

/-- The pieces over a subset are the path components of what lies over it in the universal
cover. -/
def pieceEquiv (A : Set M) : ZerothHomotopy (p ⁻¹' A) ≃ Piece (p e₀) A :=
  .ofBijective (Quotient.lift (fun e => hp.pieceAt e₀ A e e.2) fun e e' h =>
    (hp.pieceAt_eq_iff e₀ e.2 e'.2).2 (joinedIn_iff_joined e.2 e'.2 |>.2 h)) <| by
      refine ⟨fun v w => ?_, fun v => ?_⟩
      · obtain ⟨e, rfl⟩ := ZerothHomotopy.mk_surjective v
        obtain ⟨e', rfl⟩ := ZerothHomotopy.mk_surjective w
        exact fun h => Quotient.sound ((joinedIn_iff_joined e.2 e'.2).1
          ((hp.pieceAt_eq_iff e₀ e.2 e'.2).1 h))
      · obtain ⟨e, he, rfl⟩ := hp.exists_pieceAt_eq e₀ v
        exact ⟨.mk ⟨e, he⟩, rfl⟩

/-- The graph of two sets has an edge between a piece over the first and one over the second when
some point of the universal cover is in both. -/
theorem seamGraph_adj_inl_inr_iff {K L : Set M} (v : ZerothHomotopy (p ⁻¹' K))
    (w : ZerothHomotopy (p ⁻¹' L)) :
    (seamGraph K L (p e₀)).Adj (.inl (pieceEquiv hp e₀ K v)) (.inr (pieceEquiv hp e₀ L w)) ↔
      (pieceGraph p K L).Adj (.inl v) (.inr w) := by
  rw [seamGraph_adj_inl_inr]
  constructor
  · rintro ⟨e, h1, h2⟩
    obtain ⟨z, hz, rfl⟩ := hp.exists_pieceAt_eq e₀ e
    obtain rfl := (pieceEquiv hp e₀ K).injective (a₁ := .mk ⟨z, hz.1⟩) h1
    obtain rfl := (pieceEquiv hp e₀ L).injective (a₁ := .mk ⟨z, hz.2⟩) h2
    exact ⟨_, ⟨z, hz⟩, rfl, rfl⟩
  · rintro ⟨_, z, rfl, h⟩
    simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_self, or_false] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hp.pieceAt e₀ _ z z.2, rfl, rfl⟩

/-- The edges of the graph of two sets are those of the graph of the pieces. -/
theorem seamGraph_adj_iff {K L : Set M}
    (v w : ZerothHomotopy (p ⁻¹' K) ⊕ ZerothHomotopy (p ⁻¹' L)) :
    (seamGraph K L (p e₀)).Adj ((pieceEquiv hp e₀ K).sumCongr (pieceEquiv hp e₀ L) v)
      ((pieceEquiv hp e₀ K).sumCongr (pieceEquiv hp e₀ L) w) ↔ (pieceGraph p K L).Adj v w := by
  rcases v with v | v <;> rcases w with w | w
  · refine iff_of_false not_seamGraph_adj_inl_inl ?_
    rintro ⟨_, z, -, h⟩
    simp at h
  · exact seamGraph_adj_inl_inr_iff hp e₀ v w
  · exact (SimpleGraph.adj_comm _ _ _).trans ((seamGraph_adj_inl_inr_iff hp e₀ w v).trans
      (Graph.adj_comm _ _))
  · refine iff_of_false not_seamGraph_adj_inr_inr ?_
    rintro ⟨_, z, -, h⟩
    simp at h

include hp in
/-- **The graph of two sets** is the graph of the pieces of the universal cover over the two
sets. -/
theorem exists_equiv_adj_iff {e₀ : E} {x₀ : M} (h₀ : p e₀ = x₀) {K L : Set M} (h : x₀ ∈ K) :
    ∃ φ : Piece x₀ K ⊕ Piece x₀ L ≃ ZerothHomotopy (p ⁻¹' K) ⊕ ZerothHomotopy (p ⁻¹' L),
      φ (.inl (.of h (.refl x₀))) = .inl (.mk ⟨e₀, show p e₀ ∈ K from h₀ ▸ h⟩) ∧
        ∀ v w, (seamGraph K L x₀).Adj v w ↔ (pieceGraph p K L).Adj (φ v) (φ w) := by
  subst h₀
  refine ⟨((pieceEquiv hp e₀ K).sumCongr (pieceEquiv hp e₀ L)).symm, ?_, fun v w => ?_⟩
  · refine (Equiv.symm_apply_eq _).2 (congrArg Sum.inl (congrArg (Piece.of h) ?_))
    exact (hp.pathClass_eq (.refl e₀)).symm
  · rw [← seamGraph_adj_iff hp e₀, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end Cover

variable {S : ClosedOrientedManifold 2} {A : Bool → SigmaManifold S} {x y : Bool}
  {a' : EuclideanHalfSpace 1 × S.carrier → (A x).carrier}
  {b' : EuclideanHalfSpace 1 × S.carrier → (A y).carrier} {X : ClosedOrientedManifold 3}
  {i : (A x).carrier → X.carrier} {j : (A y).carrier → X.carrier}
  (h : (A x).IsUnionAlong (A y) a' b' X i j) {a : ∀ x, (A x).carrier}
  {g : ∀ x (k : ConnectedComponents S.carrier),
    Path (a x) (boundaryInclusion (A x) (Quotient.out k))} {hA : MarksAgree A}
  {hinj : ∀ x s, Function.Injective (FundamentalGroup.map (boundaryInclusion (A x)) s)}
  {hfin : ∀ x, Finite (orbitRel.Quotient (FundamentalGroup (A x).carrier (a x)) (sideMarks a x))}
  {R : Type} {s t : R → ConnectedComponents S.carrier}
  {outer : ∀ x, R → FundamentalGroup (A x).carrier (a x)}

/-- **The tree of the surface of a union** is the graph of the pieces of the universal cover over
the two parts.  The vertex of the first part is the piece of the base point. -/
theorem liveTree_adj_iff [∀ x, ConnectedSpace (A x).carrier] [ConnectedSpace X.carrier] (hglue)
    (hT : IsTiedTree (FundamentalGroup X.carrier (unionLeft h (a x)))
      (seamGraph (range (unionLeft h)) (range (unionRight h)) (unionLeft h (a x))))
    (htf : ∀ γ : FundamentalGroup X.carrier (unionLeft h (a x)), IsOfFinOrder γ → γ = 1)
    {E : Type*} [TopologicalSpace E] {p : E → X.carrier} (hp : IsUniversalCover p) {e₀ : E}
    (h₀ : p e₀ = unionLeft h (a x)) :
    let T := liveTree (g := g) (hA := hA) (hinj := hinj) (hfin := hfin) (s := s) (t := t)
      (outer := outer) h hglue hT htf
    ∃ φ : T.Vertex ≃ ZerothHomotopy (p ⁻¹' range (unionLeft h)) ⊕
        ZerothHomotopy (p ⁻¹' range (unionRight h)),
      φ T.left = .inl (.mk ⟨e₀, a x, h₀.symm⟩) ∧ ∀ v w, T.tree.Adj v w ↔
        (pieceGraph p (range (unionLeft h)) (range (unionRight h))).Adj (φ v) (φ w) :=
  exists_equiv_adj_iff hp h₀ (mem_range_self (a x))

end Published3.Links.SurfaceTree
