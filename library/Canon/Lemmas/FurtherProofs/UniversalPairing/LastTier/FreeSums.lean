/-
The free pieces of a part of a union as pieces of the union.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.FreePieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Places

/-!
# Sums over the pieces that are not free

The free pieces of a part of a union are pieces of the union.  When the other pieces of two unions
correspond, with equal values, the sum over all pieces less the sum over the free ones is the same.

## Main definitions

* `UniversalPairing.UnionMarks.IsInclusion`: the free pieces as pieces of a union.

## Main results

* `UniversalPairing.UnionMarks.IsInclusion.pieceSum_sub_eq`: the exchange of pieces.
-/

open Function Set FiniteGauge BordismB MulAction

noncomputable section

namespace UniversalPairing

variable {m : ℕ} {S : ClosedOrientedManifold m} {A : Bool → SigmaManifold S} {C R : Type}
  {M : ConnectedComponents S.carrier → Type} {s t : R → ConnectedComponents S.carrier}
  {V : GroupPoints C} {W : ∀ x, BasedMarks (A x) C M s t} (U : UnionMarks V W) {O Q : Type}
  (L : GroupPieces V O Q)

namespace UnionMarks

/-- **The free pieces of a part as pieces of a union.** -/
structure IsInclusion {x : Bool} (F : FreePieces (W x) O Q) {X : ClosedOrientedManifold (m + 1)}
    {i : C((A x).carrier, X.carrier)} (hi : IsPart A x i)
    (inc : F.Pt → L.Pt (FundamentalGroup X.carrier (i (W x).base))) : Prop where
  op_eq (o : O) (p : F.Pt) : L.op o (inc p) = U.mark hi (F.op o p)
  val_eq (q : Q) (p : F.Pt) : L.val q (inc p) = FundamentalGroup.map i _ (F.val q p)
  map_conj (g : FundamentalGroup (A x).carrier (W x).base) (p : F.Pt) :
    L.map (MulAut.conj (FundamentalGroup.map i _ g)) (inc p) = inc (g • p)
  /-- Free pieces are conjugate in the group of the part alone. -/
  exists_smul_eq {g : FundamentalGroup X.carrier (i (W x).base)} {p q : F.Pt}
    (h : L.map (MulAut.conj g) (inc p) = inc q) :
    ∃ k : FundamentalGroup (A x).carrier (W x).base, k • p = q

namespace IsInclusion

variable {U L} {x : Bool} {F : FreePieces (W x) O Q} {X : ClosedOrientedManifold (m + 1)}
  {i : C((A x).carrier, X.carrier)} {hi : IsPart A x i}
  {inc : F.Pt → L.Pt (FundamentalGroup X.carrier (i (W x).base))} (h : U.IsInclusion L F hi inc)
include h

/-- The orbits of free pieces are pieces of the union. -/
theorem injective : Injective fun c : orbitRel.Quotient
    (FundamentalGroup (A x).carrier (W x).base) F.Pt => L.spacePiece (inc c.out) := by
  intro c d hcd
  obtain ⟨g, hg⟩ := L.spacePiece_eq_iff.1 hcd
  obtain ⟨k, hk⟩ := h.exists_smul_eq hg
  rw [← Quotient.out_eq c, ← Quotient.out_eq d]
  exact (Quotient.sound (orbitRel_apply.2 ⟨k, hk⟩)).symm

/-- The free pieces of the union. -/
theorem range_eq : Set.range (fun c : orbitRel.Quotient
      (FundamentalGroup (A x).carrier (W x).base) F.Pt => L.spacePiece (inc c.out)) =
    Set.range fun p => L.spacePiece (inc p) := by
  refine Subset.antisymm (Set.range_comp_subset_range Quotient.out fun p => L.spacePiece (inc p)) ?_
  rintro _ ⟨p, rfl⟩
  obtain ⟨k, hk⟩ := orbitRel_apply.1 (Quotient.mk_out
    (s := orbitRel (FundamentalGroup (A x).carrier (W x).base) F.Pt) p)
  have hk' := (h.map_conj k p).trans (congrArg inc hk)
  exact ⟨Quotient.mk _ p, (L.spacePiece_eq_iff.2 ⟨_, hk'⟩).symm⟩

variable {G E : Type} [Group G] [MulAction G E] (u : PieceWeight G E O Q) {c : E → C}
  {ρ : PathTransport X.carrier G}

/-- The sum over the free pieces. -/
theorem weight_eq (f : V.SpaceMap c ρ) : F.weight u (U.restrict hi f) = ∑ᶠ c : orbitRel.Quotient
    (FundamentalGroup (A x).carrier (W x).base) F.Pt, L.value u f (L.spacePiece (inc c.out)) := by
  refine finsum_congr fun c => ?_
  have h1 : ∀ g, (ρ.comap i).holonomyHom (W x).base g =
      ρ.holonomyHom (i (W x).base) (FundamentalGroup.map i _ g) := fun g => by
    induction g using Quotient.inductionOn with
    | _ γ => rfl
  change _ = u.toFun (fun q => ρ.holonomyHom _ (L.val q _)) fun o => f.toFun _ (L.op o _)
  simp only [h.op_eq, h.val_eq, h1]
  rfl

variable {x' : Bool} {F' : FreePieces (W x') O Q} {Y : ClosedOrientedManifold (m + 1)}
  {i' : C((A x').carrier, Y.carrier)} {hi' : IsPart A x' i'}
  {inc' : F'.Pt → L.Pt (FundamentalGroup Y.carrier (i' (W x').base))}
  (h' : U.IsInclusion L F' hi' inc') {σ : PathTransport Y.carrier G}
include h'

/-- **The exchange of pieces.**  If the pieces of two unions that are not free correspond, with
equal values, then the sum over all pieces less the sum over the free ones is the same. -/
theorem pieceSum_sub_eq [Finite (L.SpacePiece X.carrier)] [Finite (L.SpacePiece Y.carrier)]
    {R : L.SpacePiece X.carrier → L.SpacePiece Y.carrier → Prop}
    (hR : IsPartnership (Set.range fun p => L.spacePiece (inc p))
      (Set.range fun p => L.spacePiece (inc' p)) R)
    (hR' : IsPartnership (Set.range fun p => L.spacePiece (inc' p))
      (Set.range fun p => L.spacePiece (inc p)) (flip R)) (f : V.SpaceMap c ρ)
    (f' : V.SpaceMap c σ) (hw : ∀ {z z'}, R z z' → L.value u f z = L.value u f' z') :
    L.pieceSum u f - F.weight u (U.restrict hi f) =
      L.pieceSum u f' - F'.weight u (U.restrict hi' f') := by
  rw [← h.range_eq, ← h'.range_eq] at hR hR'
  rw [h.weight_eq, h'.weight_eq]
  exact finsum_sub_finsum_eq h.injective h'.injective hR hR' hw

end IsInclusion

end UnionMarks

end UniversalPairing
