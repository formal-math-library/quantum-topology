/-
The exchange of one part of a union for pieces with types.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.SolidExchange
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Kinds

/-!
# Pieces with types in a union

Two unions have a common part, and the pieces whose marks come from this part correspond.  If the
correspondence respects a natural property, then the pieces with this property correspond.  The type
of a fibre class is such a property when the common subgroup of the two unions keeps the types of
the classes that come from the common part.  So the first part of a union can be exchanged for
pieces with a type, too.

## Main definitions

* `UniversalPairing.UnionMarks.KeepsTypes`: the types of the classes of a common part.
* `UniversalPairing.UnionMarks.HasTypedParts`: unions that can be compared, with types.

## Main results

* `UniversalPairing.UnionMarks.IsPieceExchange.restrict`: pieces with a natural property.
* `UniversalPairing.UnionMarks.HasTypedParts.isExchange`: the exchange.
-/

open Function BordismB

noncomputable section

namespace UniversalPairing

variable {m : ℕ} {S : ClosedOrientedManifold m} {A : Bool → SigmaManifold S} {J : Type}
  {M : ConnectedComponents S.carrier → Type} {s t : J → ConnectedComponents S.carrier}

namespace UnionMarks

section Restrict

variable {C O Q : Type} {V : GroupPoints C} {W : ∀ x, BasedMarks (A x) C M s t}
  {U : UnionMarks V W} {L : GroupPieces V O Q} {x : Bool} {X X' : ClosedOrientedManifold (m + 1)}
  {i : C((A x).carrier, X.carrier)} {i' : C((A x).carrier, X'.carrier)} {hi : IsPart A x i}
  {hi' : IsPart A x i'} {R : L.Pt (FundamentalGroup X.carrier (i (W x).base)) →
    L.Pt (FundamentalGroup X'.carrier (i' (W x).base)) → Prop}
  {P : ∀ {Γ : Type} [Group Γ], L.Pt Γ → Prop}
  {hP : ∀ {Γ Γ' : Type} [Group Γ] [Group Γ'] (e : Γ ≃* Γ') (a : L.Pt Γ), P a → P (L.map e a)}

/-- **The pieces with a natural property correspond**, if corresponding pieces both have it. -/
theorem IsPieceExchange.restrict (hR : U.IsPieceExchange L hi hi' R)
    (h : ∀ {p p'} {w : O → (W x).Pt}, (∀ o, L.op o p = U.mark hi (w o)) → R p p' → P p → P p') :
    U.IsPieceExchange (L.restrict P hP) hi hi' fun a a' => R a.1 a'.1 where
  exists_partner {p w} hp := by
    obtain ⟨p', hp'⟩ := hR.exists_partner hp
    exact ⟨⟨p', h hp hp' p.2⟩, hp'⟩
  eq h h' := Subtype.ext (hR.eq h h')
  op_eq h _ _ := hR.op_eq h
  val_eq h _ _ := hR.val_eq h
  map_conj h := hR.map_conj h
  exists_conj h h' g hg := (hR.exists_conj h h' (congrArg Subtype.val hg)).imp fun _ =>
    Subtype.ext

end Restrict

variable {W : ∀ x, BasedMarks (A x) (Fin 3) M s t} (U : UnionMarks marks W)

section Types

variable {x : Bool} {X X' : ClosedOrientedManifold (m + 1)} {i : C((A x).carrier, X.carrier)}
  {i' : C((A x).carrier, X'.carrier)} {hi : IsPart A x i} {hi' : IsPart A x i'} {H : Type} [Group H]

variable (hi) in
/-- **The fibre classes of a common part have the same types in two unions**, seen from a common
subgroup. -/
def KeepsTypes (f : H →* FundamentalGroup X.carrier (i (W x).base))
    (f' : H →* FundamentalGroup X'.carrier (i' (W x).base)) : Prop :=
  ∀ {t u : H} {w : (W x).Pt}, (U.mark hi w).IsFibre (f t) → ∀ {ε : Bool} {g r : ℕ} {α : Fin r → ℕ}
    {β : Fin r → ℤ}, HasSeifertType ε g α β (f t) (f u) → HasSeifertType ε g α β (f' t) (f' u)

variable {U} {Q : Type} {L : GroupPieces marks Bool Q}
  {f : H →* FundamentalGroup X.carrier (i (W x).base)}
  {f' : H →* FundamentalGroup X'.carrier (i' (W x).base)}

/-- Corresponding pieces have the same types. -/
theorem IsCommonPart.holds (h : U.IsCommonPart hi hi' f f') (h' : U.KeepsTypes hi f f') {R}
    (hR : U.IsPieceExchange L hi hi' R) {p p'} (hp : R p p')
    (hval : ∀ q, ∃ x, f x = L.val q p ∧ f' x = L.val q p') {w : Bool → (W x).Pt}
    (hw : ∀ o, L.op o p = U.mark hi (w o)) {T : SeifertType Q} (hT : T.Holds L p) :
    T.Holds L p' := by
  obtain ⟨_, _, _, _, hf⟩ := h.exists_isVertexMap
  obtain ⟨t, ht, ht'⟩ := hval T.fibre
  obtain ⟨u, hu, hu'⟩ := hval T.circle
  have h1 : (U.mark hi (w T.mark)).IsFibre (f t) := by
    rw [← hw, ht]
    exact hT.1
  have h2 : (U.mark hi (w T.mark)).Agree f f' (U.mark hi' (w T.mark)) := by
    refine h.agree _ (.inl ?_)
    rw [h1.choose_spec]
    trivial
  refine ⟨?_, ?_⟩
  · have h3 : L.op T.mark p' = _ := hR.op_eq hp (hw T.mark)
    rw [← ht', h3]
    exact h2.isFibre hf.injective h1
  · rw [← ht', ← hu']
    exact h' h1 (by rw [ht, hu]; exact hT.2)

/-- **The pieces with a given type correspond**, as the pieces do. -/
theorem HasPieceExchange.ofType (hL : U.HasPieceExchange hi hi' f f' L)
    (h : U.IsCommonPart hi hi' f f') (h1 : U.KeepsTypes hi f f') (h2 : U.KeepsTypes hi' f' f)
    (T : SeifertType Q) : U.HasPieceExchange hi hi' f f' (L.ofType T) := by
  obtain ⟨R, hR, hR', hval⟩ := hL
  exact ⟨fun p p' => R p.1 p'.1, hR.restrict fun hw hp => h.holds h1 hR hp (hval hp) hw,
    hR'.restrict fun hw hp => h.symm.holds h2 hR' hp
      (fun q => (hval hp q).imp fun _ => And.symm) hw, fun hp => hval hp⟩

end Types

/-- **Unions that can be compared, with types**: two unions with a common part have a common
subgroup over it which keeps the types of the fibre classes of this part. -/
structure HasTypedParts : Prop extends U.HasCommonParts where
  exists_keepsTypes_left {x y a b X i j y' a' b' X' i' j'} (h : (A x).IsUnionAlong (A y) a b X i j)
    (h' : (A x).IsUnionAlong (A y') a' b' X' i' j') : ∃ (H : Type) (_ : Group H),
      ∃ f f', U.IsCommonPart (H := H) (isPart_left h) (isPart_left h') f f' ∧
        U.KeepsTypes (isPart_left h) f f' ∧ U.KeepsTypes (isPart_left h') f' f
  exists_keepsTypes_right {G : Type} [Group G] {x x' y a b X i j a' b' X' i' j'}
    (h : (A x).IsUnionAlong (A y) a b X i j) (h' : (A x').IsUnionAlong (A y) a' b' X' i' j')
    {ρ : PathTransport X.carrier G} {ρ' : PathTransport X'.carrier G} :
    ρ.comap (unionRight h) = ρ'.comap (unionRight h') →
    (∀ r, ((ρ.comap (unionLeft h)).toFun ((W x).arc (s r)))⁻¹ *
        (ρ.comap (unionLeft h)).holonomyHom (W x).base ((W x).outer r) *
        (ρ.comap (unionLeft h)).toFun ((W x).arc (t r)) =
      ((ρ'.comap (unionLeft h')).toFun ((W x').arc (s r)))⁻¹ *
        (ρ'.comap (unionLeft h')).holonomyHom (W x').base ((W x').outer r) *
        (ρ'.comap (unionLeft h')).toFun ((W x').arc (t r))) →
    ∃ (H : Type) (_ : Group H), ∃ f f',
      U.IsCommonPart (H := H) (isPart_right h) (isPart_right h') f f' ∧
        (U.KeepsTypes (isPart_right h) f f' ∧ U.KeepsTypes (isPart_right h') f' f) ∧
          ∀ x, ρ.holonomyHom _ (f x) = ρ'.holonomyHom _ (f' x)

variable {U}

/-- **Exchange of the first part** for pieces with a type. -/
theorem HasTypedParts.isExchange (hU : U.HasTypedParts) {Q : Type} {L : GroupPieces marks Bool Q}
    (hL : U.IsComparable L) (T : SeifertType Q)
    (hfin : ∀ {x y a b X i j}, (A x).IsUnionAlong (A y) a b X i j →
      Finite ((L.ofType T).SpacePiece X.carrier))
    {y₀ : Bool → Bool} {a₀ : ∀ x, EuclideanHalfSpace 1 × S.carrier → (A x).carrier}
    {b₀ : ∀ x, EuclideanHalfSpace 1 × S.carrier → (A (y₀ x)).carrier}
    {X₀ : Bool → ClosedOrientedManifold (m + 1)} {i₀ : ∀ x, (A x).carrier → (X₀ x).carrier}
    {j₀ : ∀ x, (A (y₀ x)).carrier → (X₀ x).carrier}
    (h₀ : ∀ x, (A x).IsUnionAlong (A (y₀ x)) (a₀ x) (b₀ x) (X₀ x) (i₀ x) (j₀ x)) :
    U.IsExchange (L.ofType T) fun x => U.freePieces (L.ofType T) (h₀ x) := by
  refine UnionMarks.isExchange (L := L.ofType T) hU.injective_mark (fun p => hL.keepsPoints p.1)
    (fun h => (hU.nonempty_liveTree h).some) (fun h p => hL.exists_mem_live _ p.1) hU.injective_map
    (fun h => ⟨hU.pathConnectedSpace h, hfin h⟩) ?_ ?_ h₀
  · intro x y a b X i j y' a' b' X' i' j' h h'
    obtain ⟨H, _, f, f', hf, h1, h2⟩ := hU.exists_keepsTypes_left h h'
    obtain ⟨R, hR, hR', -⟩ := (hL.hasPieceExchange hf).ofType hf h1 h2 T
    exact ⟨R, hR, hR'⟩
  · intro G _ x x' y a b X i j a' b' X' i' j' h h' ρ ρ' hρ harc
    obtain ⟨H, _, f, f', hf, ⟨h1, h2⟩, hol⟩ := hU.exists_keepsTypes_right h h' hρ harc
    obtain ⟨R, hR, hR', hval⟩ := (hL.hasPieceExchange hf).ofType hf h1 h2 T
    refine ⟨R, hR, hR', fun p p' hp q => ?_⟩
    obtain ⟨x, hx, hx'⟩ := hval hp q
    rw [← hx, ← hx', hol]

end UnionMarks

end UniversalPairing
