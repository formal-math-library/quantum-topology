/-
The chain of the labels from a list of kinds of pieces, on two manifolds with marks.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Decides
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.FreePieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.States.CommonPieces

/-!
# The chain of labels on two manifolds with marks

Two manifolds with the same boundary have points that are the marks of all their unions, and free
pieces of every kind on a list, such that one part of a union can be exchanged.  Then the first
defect of the chain of labels from this list that is not zero is negative.  If all defects are zero,
then the fundamental groups of the two manifolds have a common profinite completion which identifies
the marks and the free pieces of finitely many kinds.

## Main definitions

* `UniversalPairing.MatchesArcs`: all common completions match the arcs between components of `S`.
* `UniversalPairing.FreePieces.IsTame`: free pieces with finitely many orbits and known stabilisers.

## Main results

* `UniversalPairing.UnionMarks.leadsNegative`: the defects.
* `UniversalPairing.UnionMarks.exists_isMarkedCompletion`: the common completion.
-/

open BordismB MulAction

noncomputable section

namespace UniversalPairing

section Data

variable {m : ℕ} {S : ClosedOrientedManifold m} {C R : Type}
  {M : ConnectedComponents S.carrier → Type} {s t : R → ConnectedComponents S.carrier}

/-- All common completions of two manifolds, and of the first one with itself, match the arcs
between components of `S`. -/
def MatchesArcs {A : Bool → SigmaManifold S} (W : ∀ x, BasedMarks (A x) C M s t) : Prop :=
  ∀ e q α e' q' α', (W false).IsCompletion (W false) e q α →
    (W false).IsCompletion (W true) e' q' α' → ∀ r,
      (q (s r))⁻¹ * e ((W false).outer r) * q (t r) =
        (q' (s r))⁻¹ * e' ((W true).outer r) * q' (t r)

/-- The free pieces have finitely many orbits, and the elements `T` of a piece generate its
stabiliser. -/
structure FreePieces.IsTame {A : SigmaManifold S} {W : BasedMarks A C M s t} {O Q : Type}
    (F : FreePieces W O Q) (T : Set Q) : Prop where
  finite : Finite (orbitRel.Quotient (FundamentalGroup A.carrier W.base) F.Pt)
  val_smul_self : ∀ q ∈ T, ∀ y, F.val q y • y = y
  stabilizer_le : ∀ y, stabilizer (FundamentalGroup A.carrier W.base) y ≤
    Subgroup.closure ((fun q => F.val q y) '' T)

end Data

namespace UnionMarks

variable {S : ClosedOrientedManifold 2} [Nonempty S.carrier] {A : Bool → SigmaManifold S}
  [∀ x, ConnectedSpace (A x).carrier] {R : Type} {M : ConnectedComponents S.carrier → Type}
  {s t : R → ConnectedComponents S.carrier} {W : ∀ x, BasedMarks (A x) (Fin 3) M s t}
  (U : UnionMarks marks W) {K : Type*} {Q : K → Type} {L : ∀ k, GroupPieces marks Bool (Q k)}
  {F : ∀ k x, FreePieces (W x) Bool (Q k)}

/-- **The chain of labels** on two manifolds with marks and free pieces: its first defect that is
not zero is negative, and if all defects are zero, then the moments of all labels agree. -/
theorem leadsNegative [LinearOrder (LabelData Q)] (hF : ∀ k, U.IsExchange (L k) (F k))
    (hW : MatchesArcs W) :
    (LeadsNegative fun p => defect (labelChain L p) (.mk (A false)) (.mk (A true))) ∧
      ((∀ p, defect (labelChain L p) (.mk (A false)) (.mk (A true)) = 0) →
        ∀ {κ : Type} [Fintype κ] (k : κ → K) (d : ℕ) (G E : Type) [Group G] [Finite G]
          [MulAction G E] [Finite E] (c : E → Fin 3), (∀ (g : G) e, c (g • e) = c e) →
          ∀ (u : ∀ i, PieceWeight G E Bool (Q (k i))) τ μ,
            labelMoment (fun x => (W x).labelling (FreePieces.marking fun i => F (k i) x) c u)
                false τ μ d =
              labelMoment (fun x => (W x).labelling (FreePieces.marking fun i => F (k i) x) c u)
                true τ μ d) := by
  let _ := LabelData.group (Q := Q)
  have := LabelData.finite_group (Q := Q)
  let _ := LabelData.mulAction (Q := Q)
  have := LabelData.finite_set (Q := Q)
  let _ := LabelData.fintype (Q := Q)
  let β : ∀ (l : LabelData Q) x, Labelling l.G (∀ k, M k → l.E) ((∀ k, M k → l.E) × (R → l.G))
    (A x) := fun l x => (W x).labelling (FreePieces.marking fun i => F (l.kind i) x) l.colour
      l.weight
  have hβ : ∀ l : LabelData Q, ∃ κ, (l.labelling L 3).IsCut (fun x => (β l x).full) κ :=
    fun l => U.exists_isCut (fun i => hF (l.kind i)) l.weight l.colour_smul
  choose κ hκ using hβ
  have key := leadsNegative_labelChain (α := fun l x => (β l x).full) hκ fun d h l τ μ z =>
    markMoment_full_eq (fun z => markMoment_eq_of_labelMoment_eq W
      (fun x => FreePieces.marking fun i => F (l.kind i) x) hW
      (fun i hi G E _ _ _ _ c hc u τ μ => h i hi ⟨G, E, l.ι, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, c, hc, l.kind, u⟩ τ μ)
      l.colour_smul l.weight τ μ z) z
  exact ⟨key.1, fun h κ _ k d G E _ _ _ _ c hc u τ μ => key.2 h d ⟨G, E, κ, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, c, hc, k, u⟩ τ μ⟩

/-- **Two manifolds on which all defects of the chain are zero** have a common profinite completion
of their fundamental groups with all marks and with the free pieces of finitely many kinds. -/
theorem exists_isMarkedCompletion [LinearOrder (LabelData Q)]
    (hF : ∀ k, U.IsExchange (L k) (F k)) (hW : MatchesArcs W)
    (h : ∀ p, defect (labelChain L p) (.mk (A false)) (.mk (A true)) = 0) {κ : Type} [Fintype κ]
    (k : κ → K) {T : ∀ i, Set (Q (k i))} (hT : ∀ i x, (F (k i) x).IsTame (T i)) :
    ∃ j q β, IsMarkedCompletion (FreePieces.marking fun i => F (k i) false).total
      (W false).boundaryHom (fun k z => .inl ((W false).mark k z))
      (FreePieces.marking fun i => F (k i) true).total (W true).boundaryHom
      (fun k z => .inl ((W true).mark k z)) j q β :=
  have := fun x i => (hT i x).finite
  exists_isMarkedCompletion_of_labelMoment_eq W (fun x => FreePieces.marking fun i => F (k i) x)
    (fun x i => (hT i x).val_smul_self) (fun x i => (hT i x).stabilizer_le) (fun _ => rfl)
    ((U.leadsNegative hF hW).2 h k)

end UnionMarks

end UniversalPairing
