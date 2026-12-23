/-
The free pieces of a manifold with boundary, and the labels of unions.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.UnionMarks

/-!
# Free pieces

The pieces of a union of two manifolds with the same boundary are the free pieces of the first part
and others.  When the first part is exchanged for a manifold that looks the same from the boundary,
the sum over the other pieces of a function of their holonomies and marks does not change.  If this
holds for pieces of several kinds, then the labels from all these kinds are additive up to a
function of the marks.

## Main definitions

* `UniversalPairing.FreePieces`: the free pieces of one kind of a manifold with marks.
* `UniversalPairing.UnionMarks.IsExchange`: the sum over the other pieces does not change.

## Main results

* `UniversalPairing.UnionMarks.exists_isCut`: the labels of unions.
-/

open Function Set FiniteGauge BordismB MulAction

noncomputable section

namespace UniversalPairing

variable {m : ℕ} {S : ClosedOrientedManifold m} {C R : Type}
  {M : ConnectedComponents S.carrier → Type} {s t : R → ConnectedComponents S.carrier}

/-- **Free pieces** of one kind: a set with an action of the fundamental group, whose members carry
elements of the group and points. -/
structure FreePieces {A : SigmaManifold S} (W : BasedMarks A C M s t) (O Q : Type) where
  /-- The pieces. -/
  Pt : Type
  [action : MulAction (FundamentalGroup A.carrier W.base) Pt]
  /-- The points at a piece. -/
  op : O → Pt → W.Pt
  /-- The elements of the group that belong to a piece. -/
  val : Q → Pt → FundamentalGroup A.carrier W.base
  op_smul (o : O) (x : FundamentalGroup A.carrier W.base) (p : Pt) : op o (x • p) = x • op o p
  val_smul (q : Q) (x : FundamentalGroup A.carrier W.base) (p : Pt) :
    val q (x • p) = x * val q p * x⁻¹

namespace FreePieces

variable {A : SigmaManifold S} {W : BasedMarks A C M s t} {O Q : Type} (F : FreePieces W O Q)

instance : MulAction (FundamentalGroup A.carrier W.base) F.Pt :=
  F.action

variable {G E : Type} [Group G] [MulAction G E]

/-- The sum over the free pieces of a function of their holonomies and of the values at their
points. -/
def weight (u : PieceWeight G E O Q) {c : E → C} {h : FundamentalGroup A.carrier W.base →* G}
    (φ : W.MapOver c h) : ℝ :=
  ∑ᶠ a : orbitRel.Quotient (FundamentalGroup A.carrier W.base) F.Pt,
    u.toFun (fun q => h (F.val q a.out)) fun o => φ.1 (F.op o a.out)

/-- The free pieces of a family of kinds. -/
def marking {ι : Type*} {O Q : ι → Type} (F : ∀ i, FreePieces W (O i) (Q i)) :
    PieceMarking O Q C (FundamentalGroup A.carrier W.base) W.Pt fun i => (F i).Pt where
  col := W.col
  op i := (F i).op
  val i := (F i).val
  col_smul := W.col_smul
  op_smul i := (F i).op_smul
  val_smul i := (F i).val_smul

end FreePieces

namespace UnionMarks

variable {A : Bool → SigmaManifold S} {V : GroupPoints C} {W : ∀ x, BasedMarks (A x) C M s t}
  (U : UnionMarks V W)

/-- **Exchange of the first part**: the sum over the pieces of a union less that over the free
pieces of its first part depends on the first part through its transport along the arcs alone. -/
def IsExchange {O Q : Type} (L : GroupPieces V O Q) (F : ∀ x, FreePieces (W x) O Q) : Prop :=
  ∀ {G E : Type} [Group G] [Finite G] [MulAction G E] [Finite E] {c : E → C},
    (∀ (g : G) e, c (g • e) = c e) → ∀ (u : PieceWeight G E O Q) {x x' y a b X i j a' b' X' i' j'}
    (h : (A x).IsUnionAlong (A y) a b X i j) (h' : (A x').IsUnionAlong (A y) a' b' X' i' j')
    {ρ : PathTransport X.carrier G} {ρ' : PathTransport X'.carrier G} (f : V.SpaceMap c ρ)
    (f' : V.SpaceMap c ρ'), ρ.comap (unionRight h) = ρ'.comap (unionRight h') →
    (∀ w, (U.restrict (isPart_right h) f).1 w = (U.restrict (isPart_right h') f').1 w) →
    (∀ r, ((ρ.comap (unionLeft h)).toFun ((W x).arc (s r)))⁻¹ *
        (ρ.comap (unionLeft h)).holonomyHom (W x).base ((W x).outer r) *
        (ρ.comap (unionLeft h)).toFun ((W x).arc (t r)) =
      ((ρ'.comap (unionLeft h')).toFun ((W x').arc (s r)))⁻¹ *
        (ρ'.comap (unionLeft h')).holonomyHom (W x').base ((W x').outer r) *
        (ρ'.comap (unionLeft h')).toFun ((W x').arc (t r))) →
    L.pieceSum u f - (F x).weight u (U.restrict (isPart_left h) f) =
      L.pieceSum u f' - (F x').weight u (U.restrict (isPart_left h') f')

variable {ι : Type} [Fintype ι] {O Q : ι → Type} {L : ∀ i, GroupPieces V (O i) (Q i)}
  {F : ∀ i x, FreePieces (W x) (O i) (Q i)} {G E : Type} [Group G] [Finite G] [MulAction G E]
  [Finite E] {c : E → C}

/-- **The labels of unions** from several kinds of pieces. -/
theorem exists_isCut (hF : ∀ i, U.IsExchange (L i) (F i)) (u : ∀ i, PieceWeight G E (O i) (Q i))
    (hc : ∀ (g : G) e, c (g • e) = c e) :
    ∃ κ, (closedLabelling L u c hc (m + 1)).IsCut
      (fun x => ((W x).labelling (FreePieces.marking fun i => F i x) c u).full) κ := by
  refine (U.restriction L u hc fun x => FreePieces.marking fun i => F i x).exists_isCut
    (U.label_eq_of_flip L u hc _) fun {x x' y _ _ _ _ _ _ _ _ _ _} h h' {_ _} f f' hr hm => ?_
  refine (Finset.sum_sub_distrib _ _).symm.trans
    (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_sub_distrib _ _))
  exact hF i hc (u i) h h' f f' (Sigma.mk.inj hr).1
    (fun w => congrArg (fun q : Σ σ : PathTransport (A y).carrier G,
      (W y).MapOver c (σ.holonomyHom (W y).base) => q.2.1 w) hr)
    fun r => congrFun (Prod.ext_iff.1 hm).2 r

end UnionMarks

end UniversalPairing
