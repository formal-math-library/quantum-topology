/-
The exchange of one part of a union for pieces that are sorted by the tree of the surface.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.FreeSums
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.LiveTree

/-!
# Pieces of a union, sorted by the tree of the surface

The marks of a piece of a union of two manifolds with boundary `S` live at a common vertex of the
tree of `S`.  Either all of them come from the second part, or the piece is a free piece of the
first part: the elements of the group which it carries belong to the first part as well.

Let the pieces of two unions with a common part whose marks come from this part correspond, with the
same values and marks in the part.  Then the free pieces do not depend on the union, and the sum
over the other pieces of a function of their holonomies and marks does not change when the first
part is exchanged.

## Main definitions

* `UniversalPairing.UnionMarks.freePieces`: the free pieces of the first part of a union.
* `UniversalPairing.UnionMarks.IsPieceExchange`: one half of a correspondence of the pieces of two
  unions with a common part.

## Main results

* `UniversalPairing.UnionMarks.isExchange`: the sums over the other pieces.
-/

open Function Set FiniteGauge BordismB MulAction FundamentalGroup

noncomputable section

namespace UniversalPairing

variable {m : ℕ} {S : ClosedOrientedManifold m} {A : Bool → SigmaManifold S} {C : Type}
  {M : ConnectedComponents S.carrier → Type} {J : Type} {s t : J → ConnectedComponents S.carrier}
  {V : GroupPoints C} {W : ∀ x, BasedMarks (A x) C M s t} {O Q : Type}

/-- The elements that a piece carries keep its points. -/
def GroupPieces.KeepsPoints (L : GroupPieces V O Q) : Prop :=
  ∀ {Γ : Type} [Group Γ] (p : L.Pt Γ) (q : Q) (o : O),
    V.map (MulAut.conj (L.val q p)) (L.op o p) = L.op o p

namespace UnionMarks

variable (U : UnionMarks V W) (L : GroupPieces V O Q) {x y : Bool}
  {a : EuclideanHalfSpace 1 × S.carrier → (A x).carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → (A y).carrier} {X : ClosedOrientedManifold (m + 1)}
  {i : (A x).carrier → X.carrier} {j : (A y).carrier → X.carrier}

/-- **The free pieces of the first part of a union**: the pieces whose marks are a free family of
this part, and whose elements of the group come from this part. -/
def freePieces (h : (A x).IsUnionAlong (A y) a b X i j) : FreePieces (W x) O Q where
  Pt := {p : L.Pt (FundamentalGroup X.carrier (unionLeft h (W x).base)) × (O → (W x).Pt) ×
      (Q → FundamentalGroup (A x).carrier (W x).base) //
    (∀ o, L.op o p.1 = U.mark (isPart_left h) (p.2.1 o)) ∧
      (∀ q, L.val q p.1 = FundamentalGroup.map (unionLeft h) _ (p.2.2 q)) ∧ (W x).IsFree p.2.1}
  action :=
    { smul g p := ⟨(L.map (MulAut.conj (FundamentalGroup.map (unionLeft h) _ g)) p.1.1,
          fun o => g • p.1.2.1 o, fun q => g * p.1.2.2 q * g⁻¹),
        fun o => by rw [L.op_map, p.2.1, ← U.mark_smul],
        fun q => by rw [L.val_map, p.2.2.1, map_mul, map_mul, map_inv, MulAut.conj_apply],
        p.2.2.2.smul g⟩
      one_smul p := Subtype.ext (Prod.ext (by
        change L.map (MulAut.conj (FundamentalGroup.map (unionLeft h) _ 1)) p.1.1 = p.1.1
        rw [map_one, map_one]
        exact L.map_refl _) (Prod.ext (funext fun o => one_smul _ _)
          (funext fun q => by
            change 1 * p.1.2.2 q * 1⁻¹ = p.1.2.2 q
            group)))
      mul_smul g k p := Subtype.ext (Prod.ext (by
        change L.map (MulAut.conj (FundamentalGroup.map (unionLeft h) _ (g * k))) p.1.1 =
          L.map (MulAut.conj (FundamentalGroup.map (unionLeft h) _ g))
            (L.map (MulAut.conj (FundamentalGroup.map (unionLeft h) _ k)) p.1.1)
        rw [← L.map_trans, map_mul, map_mul]
        rfl) (Prod.ext (funext fun o => mul_smul _ _ _)
          (funext fun q => by
            change g * k * p.1.2.2 q * (g * k)⁻¹ = g * (k * p.1.2.2 q * k⁻¹) * g⁻¹
            group))) }
  op o p := p.1.2.1 o
  val q p := p.1.2.2 q
  op_smul _ _ _ := rfl
  val_smul _ _ _ := rfl

/-- **One half of a correspondence of the pieces of two unions with a common part**, for pieces
whose marks come from the common part. -/
structure IsPieceExchange {X X' : ClosedOrientedManifold (m + 1)} {i : C((A x).carrier, X.carrier)}
    {i' : C((A x).carrier, X'.carrier)} (hi : IsPart A x i) (hi' : IsPart A x i')
    (R : L.Pt (FundamentalGroup X.carrier (i (W x).base)) →
      L.Pt (FundamentalGroup X'.carrier (i' (W x).base)) → Prop) : Prop where
  exists_partner {p} {w : O → (W x).Pt} : (∀ o, L.op o p = U.mark hi (w o)) → ∃ p', R p p'
  eq {p p' r'} (h : R p p') (h' : R p r') : p' = r'
  op_eq {p p'} (h : R p p') {o : O} {w : (W x).Pt} : L.op o p = U.mark hi w →
    L.op o p' = U.mark hi' w
  val_eq {p p'} (h : R p p') {q : Q} {v : FundamentalGroup (A x).carrier (W x).base} :
    L.val q p = FundamentalGroup.map i _ v → L.val q p' = FundamentalGroup.map i' _ v
  map_conj {p p'} (h : R p p') (g : FundamentalGroup (A x).carrier (W x).base) :
    R (L.map (MulAut.conj (FundamentalGroup.map i _ g)) p)
      (L.map (MulAut.conj (FundamentalGroup.map i' _ g)) p')
  exists_conj {p p' r r'} (h : R p p') (h' : R r r') {g} :
    L.map (MulAut.conj g) p = r → ∃ g', L.map (MulAut.conj g') p' = r'

variable {U L}

section Free

variable (hmark : ∀ {x X i} (hi : IsPart A x (X := X) i), Injective (U.mark hi))
  {h : (A x).IsUnionAlong (A y) a b X i j} (T : U.LiveTree h) {y₀ : Bool} {a₀ b₀ X₀ i₀ j₀}
  {h₀ : (A x).IsUnionAlong (A y₀) a₀ b₀ X₀ i₀ j₀}
  (hinj : Injective (FundamentalGroup.map (unionLeft h₀) (W x).base)) {R₀}
  (hR : U.IsPieceExchange L (isPart_left h) (isPart_left h₀) R₀)
  (hR' : U.IsPieceExchange L (isPart_left h₀) (isPart_left h) (flip R₀))

/-- A free piece of the first part of one union as a piece of another one. -/
def inclusion (p : (U.freePieces L h₀).Pt) :
    L.Pt (FundamentalGroup X.carrier (unionLeft h (W x).base)) :=
  (hR'.exists_partner p.2.1).choose

theorem inclusion_rel (p : (U.freePieces L h₀).Pt) : R₀ (inclusion hR' p) p.1.1 :=
  (hR'.exists_partner p.2.1).choose_spec

include hmark T hinj hR in
/-- **The free pieces do not depend on the union.** -/
theorem isInclusion :
    U.IsInclusion L (U.freePieces L h₀) (isPart_left h) (inclusion hR') where
  op_eq o p := hR'.op_eq (inclusion_rel hR' p) (p.2.1 o)
  val_eq q p := hR'.val_eq (inclusion_rel hR' p) (p.2.2.1 q)
  map_conj g p := hR'.eq (hR'.map_conj (inclusion_rel hR' p) g) (inclusion_rel hR' (g • p))
  exists_smul_eq {g p r} e := by
    obtain ⟨k, rfl⟩ := T.exists_map_eq (hmark _) r.2.2.2 (w := p.1.2.1) (g := g) fun o => by
      rw [← hR'.op_eq (inclusion_rel hR' p) (p.2.1 o), ← L.op_map, e]
      exact hR'.op_eq (inclusion_rel hR' r) (r.2.1 o)
    have e1 : L.map (MulAut.conj (FundamentalGroup.map (unionLeft h₀) _ k)) p.1.1 = r.1.1 :=
      hR.eq (hR.map_conj (inclusion_rel hR' p) k) (e.symm ▸ inclusion_rel hR' r)
    refine ⟨k, Subtype.ext (Prod.ext e1 (Prod.ext (funext fun o => ?_) (funext fun q => ?_)))⟩
    · refine hmark (isPart_left h₀) ?_
      rw [← r.2.1, ← e1, L.op_map, p.2.1]
      exact U.mark_smul _ _ _
    · refine hinj ?_
      rw [← r.2.2.1, ← e1, L.val_map, p.2.2.1]
      change FundamentalGroup.map (unionLeft h₀) _ (k * p.1.2.2 q * k⁻¹) = _
      rw [map_mul, map_mul, map_inv, MulAut.conj_apply]

include hmark T hR in
/-- A piece whose marks are a free family of the first part is a free piece. -/
theorem exists_inclusion_eq (hL : L.KeepsPoints) {p} {w : O → (W x).Pt} (hw : (W x).IsFree w)
    (hp : ∀ o, L.op o p = U.mark (isPart_left h) (w o)) : ∃ r, inclusion hR' r = p := by
  obtain ⟨p', hpp⟩ := hR.exists_partner hp
  have hv : ∀ q, ∃ v, FundamentalGroup.map (unionLeft h) _ v = L.val q p := fun q =>
    T.exists_map_eq (hmark _) hw fun o => by rw [← hp, hL]
  choose v hv using hv
  let r : (U.freePieces L h₀).Pt :=
    ⟨(p', w, v), fun o => hR.op_eq hpp (hp o), fun q => hR.val_eq hpp (hv q).symm, hw⟩
  exact ⟨r, hR'.eq (inclusion_rel hR' r) hpp⟩

end Free

section Second

variable {x' : Bool} {a' b' X' i' j'} (h : (A x).IsUnionAlong (A y) a b X i j)
  (h' : (A x').IsUnionAlong (A y) a' b' X' i' j')

/-- Pieces of two unions with the same marks, which come from the common second part. -/
def SecondRel (R : L.Pt (FundamentalGroup X.carrier (unionRight h (W y).base)) →
    L.Pt (FundamentalGroup X'.carrier (unionRight h' (W y).base)) → Prop)
    (z : L.SpacePiece X.carrier) (z' : L.SpacePiece X'.carrier) : Prop :=
  ∃ p p', R p p' ∧ L.spacePiece p = z ∧ L.spacePiece p' = z' ∧ ∃ w : O → (W y).Pt,
    ∀ o, L.op o p = U.mark (isPart_right h) (w o) ∧ L.op o p' = U.mark (isPart_right h') (w o)

variable {h h'} {R : L.Pt (FundamentalGroup X.carrier (unionRight h (W y).base)) →
    L.Pt (FundamentalGroup X'.carrier (unionRight h' (W y).base)) → Prop}

theorem flip_secondRel : flip (U.SecondRel h h' R) = U.SecondRel h' h (flip R) := by
  funext z' z
  refine propext ⟨?_, ?_⟩ <;> rintro ⟨p, p', hp, h1, h2, w, hw⟩ <;>
    exact ⟨p', p, hp, h2, h1, w, fun o => (hw o).symm⟩

variable (hmark : ∀ {x X i} (hi : IsPart A x (X := X) i), Injective (U.mark hi))
  (T : U.LiveTree h) (hL : L.KeepsPoints)
  (hT : ∀ p : L.Pt (FundamentalGroup X.carrier (unionLeft h (W x).base)),
    ∃ v, ∀ o, v ∈ T.live (L.op o p)) [PathConnectedSpace X.carrier]
  (hR : U.IsPieceExchange L (isPart_right h) (isPart_right h') R) {y₀ : Bool} {a₀ b₀ X₀ i₀ j₀}
  {h₀ : (A x).IsUnionAlong (A y₀) a₀ b₀ X₀ i₀ j₀} {R₀}
  (hR₀ : U.IsPieceExchange L (isPart_left h) (isPart_left h₀) R₀)
  (hR₀' : U.IsPieceExchange L (isPart_left h₀) (isPart_left h) (flip R₀))

include hmark T hL hT hR hR₀ in
/-- **The pieces that are not free correspond.** -/
theorem isPartnership (F' : Set (L.SpacePiece X'.carrier)) :
    IsPartnership (range fun p => L.spacePiece (inclusion hR₀' p)) F' (U.SecondRel h h' R) where
  eq := by
    rintro z z' t' ⟨p, p', hp, rfl, rfl, -⟩ ⟨r, r', hr, e, rfl, -⟩
    obtain ⟨g, hg⟩ := L.spacePiece_eq_iff.1 e.symm
    exact L.spacePiece_eq_iff.2 (hR.exists_conj hp hr hg)
  mem := by
    rintro z z' ⟨p, p', hp, rfl, rfl, w, hw⟩ ⟨r, hr⟩
    obtain ⟨γ, hγ⟩ := Quotient.exact hr
    obtain ⟨o, ho⟩ := T.exists_notMem_range (hmark _) r.2.2.2 γ
    refine (ho ⟨w o, ?_⟩).elim
    rw [← (hw o).1, ← hR₀'.op_eq (inclusion_rel hR₀' r) (r.2.1 o), ← L.op_map]
    exact congrArg (L.op o) hγ.symm
  exists_partner := by
    intro z hz
    obtain ⟨p, rfl⟩ := L.spacePiece_surjective (unionLeft h (W x).base) z
    obtain ⟨v, hv⟩ := hT p
    rcases T.exists_or hv with ⟨γ, hγ⟩ | ⟨g, w, hw, hg⟩
    · choose w hw using hγ
      have hp : ∀ o, L.op o (L.map (fundamentalGroupMulEquivOfPath γ) p) =
        U.mark (isPart_right h) (w o) := fun o => (L.op_map _ _ _).trans (hw o).symm
      obtain ⟨p', hp'⟩ := hR.exists_partner hp
      exact ⟨_, _, p', hp', (Quotient.sound ⟨γ, rfl⟩ : L.spacePiece p = _).symm, rfl, w,
        fun o => ⟨hp o, hR.op_eq hp' (hp o)⟩⟩
    · obtain ⟨r, hr⟩ := exists_inclusion_eq hmark T hR₀ hR₀' hL hw
        (p := L.map (MulAut.conj g) p) fun o => (L.op_map _ _ _).trans (hg o)
      exact (hz ⟨r, (L.spacePiece_eq_iff.2 ⟨g, hr.symm⟩).symm⟩).elim

end Second

/-- **Exchange of the first part** for pieces whose marks live at a common vertex of the tree of the
surface. -/
theorem isExchange (hmark : ∀ {x X i} (hi : IsPart A x (X := X) i), Injective (U.mark hi))
    (hL : L.KeepsPoints)
    (T : ∀ {x y a b X i j} (h : (A x).IsUnionAlong (A y) a b X i j), U.LiveTree h)
    (hT : ∀ {x y a b X i j} (h : (A x).IsUnionAlong (A y) a b X i j)
      (p : L.Pt (FundamentalGroup X.carrier (unionLeft h (W x).base))),
      ∃ v, ∀ o, v ∈ (T h).live (L.op o p))
    (hinj : ∀ {x y a b X i j} (h : (A x).IsUnionAlong (A y) a b X i j),
      Injective (FundamentalGroup.map (unionLeft h) (W x).base))
    (hX : ∀ {x y a b X i j}, (A x).IsUnionAlong (A y) a b X i j →
      PathConnectedSpace X.carrier ∧ Finite (L.SpacePiece X.carrier))
    (hleft : ∀ {x y a b X i j y' a' b' X' i' j'} (h : (A x).IsUnionAlong (A y) a b X i j)
      (h' : (A x).IsUnionAlong (A y') a' b' X' i' j'),
      ∃ R, U.IsPieceExchange L (isPart_left h) (isPart_left h') R ∧
        U.IsPieceExchange L (isPart_left h') (isPart_left h) (flip R))
    (hright : ∀ {G : Type} [Group G] {x x' y a b X i j a' b' X' i' j'}
      (h : (A x).IsUnionAlong (A y) a b X i j) (h' : (A x').IsUnionAlong (A y) a' b' X' i' j')
      {ρ : PathTransport X.carrier G} {ρ' : PathTransport X'.carrier G},
      ρ.comap (unionRight h) = ρ'.comap (unionRight h') →
      (∀ r, ((ρ.comap (unionLeft h)).toFun ((W x).arc (s r)))⁻¹ *
          (ρ.comap (unionLeft h)).holonomyHom (W x).base ((W x).outer r) *
          (ρ.comap (unionLeft h)).toFun ((W x).arc (t r)) =
        ((ρ'.comap (unionLeft h')).toFun ((W x').arc (s r)))⁻¹ *
          (ρ'.comap (unionLeft h')).holonomyHom (W x').base ((W x').outer r) *
          (ρ'.comap (unionLeft h')).toFun ((W x').arc (t r))) →
      ∃ R, U.IsPieceExchange L (isPart_right h) (isPart_right h') R ∧
        U.IsPieceExchange L (isPart_right h') (isPart_right h) (flip R) ∧
        ∀ p p', R p p' → ∀ q, ρ.holonomyHom _ (L.val q p) = ρ'.holonomyHom _ (L.val q p'))
    {y₀ : Bool → Bool} {a₀ : ∀ x, EuclideanHalfSpace 1 × S.carrier → (A x).carrier}
    {b₀ : ∀ x, EuclideanHalfSpace 1 × S.carrier → (A (y₀ x)).carrier}
    {X₀ : Bool → ClosedOrientedManifold (m + 1)} {i₀ : ∀ x, (A x).carrier → (X₀ x).carrier}
    {j₀ : ∀ x, (A (y₀ x)).carrier → (X₀ x).carrier}
    (h₀ : ∀ x, (A x).IsUnionAlong (A (y₀ x)) (a₀ x) (b₀ x) (X₀ x) (i₀ x) (j₀ x)) :
    U.IsExchange L fun x => U.freePieces L (h₀ x) := by
  intro G E _ _ _ _ c hc u x x' y a b X i j a' b' X' i' j' h h' ρ ρ' f f' hρ hf harc
  obtain ⟨R, hR, hR', hval⟩ := hright h h' hρ harc
  obtain ⟨R₀, hR₀, hR₀'⟩ := hleft h (h₀ x)
  obtain ⟨R₁, hR₁, hR₁'⟩ := hleft h' (h₀ x')
  have := (hX h).1
  have := (hX h).2
  have := (hX h').1
  have := (hX h').2
  refine (isInclusion hmark (T h) (hinj _) hR₀ hR₀').pieceSum_sub_eq u
    (isInclusion hmark (T h') (hinj _) hR₁ hR₁')
    (isPartnership hmark (T h) hL (hT h) hR hR₀ hR₀' _) ?_ f f' ?_
  · rw [flip_secondRel]
    exact isPartnership hmark (T h') hL (hT h') hR' hR₁ hR₁' _
  · rintro _ _ ⟨p, p', hp, rfl, rfl, w, hw⟩
    change u.toFun _ _ = u.toFun _ _
    congr 1
    · exact funext fun q => hval p p' hp q
    · funext o
      rw [(hw o).1, (hw o).2]
      exact hf (w o)

end UnionMarks

end UniversalPairing
