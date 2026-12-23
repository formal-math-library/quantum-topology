/-
The exchange of one part of a union for solid pieces and framed darts.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.AgreeingMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.PieceExchange

/-!
# Solid pieces and framed darts of a union

Let the fundamental groups of two unions with a common part have a common subgroup `H` that contains
the group of this part and is the stabiliser of a vertex of a tree in both, such that the marks from
the common part agree over `H`.  Then the solid pieces with an isomorphism from a given group whose
marks come from the common part correspond, and so do the framed darts.  So the first part of a
union can be exchanged for these two kinds of pieces.

## Main definitions

* `UniversalPairing.HomRel`: pieces that come from one homomorphism to `H`.
* `UniversalPairing.UnionMarks.IsCommonPart`: a common subgroup over a common part.
* `UniversalPairing.UnionMarks.HasPieceExchange`: pieces that correspond over a common subgroup.
* `UniversalPairing.UnionMarks.HasCommonParts`: unions that can be compared.
* `UniversalPairing.UnionMarks.IsComparable`: kinds of pieces that can be compared.

## Main results

* `UniversalPairing.UnionMarks.HasCommonParts.isExchange`: the exchange of the first part.
* `UniversalPairing.UnionMarks.HasCommonParts.isComparable_markedRigidPieces`,
  `UniversalPairing.UnionMarks.HasCommonParts.isComparable_framedDarts`: the two kinds.
-/

open Function Set BordismB MulAction

noncomputable section

namespace UniversalPairing

variable {R Q : Type} [Group Q] {r : R → Q}
  {P : ∀ {Γ : Type} [Group Γ], (Q →* Γ) → Mark Γ → Mark Γ → Prop}
  {hP : ∀ {Γ Γ' : Type} [Group Γ] [Group Γ'] (e : Γ ≃* Γ') (θ : Q →* Γ) (v w : Mark Γ),
    P θ v w → P (e.toMonoidHom.comp θ) (v.map e) (w.map e)}
  {H Γ Γ' : Type} [Group H] [Group Γ] [Group Γ'] (f : H →* Γ) (f' : H →* Γ')

/-- **Pieces that come from one homomorphism to `H`**, with marks that agree over `H`. -/
def HomRel (p : (GroupPieces.ofHom r P hP).Pt Γ) (p' : (GroupPieces.ofHom r P hP).Pt Γ') : Prop :=
  (∃ η : Q →* H, f.comp η = p.1.1 ∧ f'.comp η = p'.1.1) ∧ ∀ o, (p.1.2 o).Agree f f' (p'.1.2 o)

theorem flip_homRel : flip (HomRel (r := r) (P := P) (hP := hP) f f') = HomRel f' f := by
  funext p' p
  exact propext ⟨fun ⟨⟨η, h, h'⟩, ha⟩ => ⟨⟨η, h', h⟩, fun o => (ha o).symm⟩,
    fun ⟨⟨η, h, h'⟩, ha⟩ => ⟨⟨η, h', h⟩, fun o => (ha o).symm⟩⟩

variable {f f'} {p : (GroupPieces.ofHom r P hP).Pt Γ} {p' q' : (GroupPieces.ofHom r P hP).Pt Γ'}

theorem HomRel.unique (hf : Injective f) (h : HomRel f f' p p') (h' : HomRel f f' p q') :
    p' = q' := by
  obtain ⟨⟨η, h1, h2⟩, h3⟩ := h
  obtain ⟨⟨η', h1', h2'⟩, h3'⟩ := h'
  obtain rfl : η = η' := MonoidHom.ext fun x => hf (DFunLike.congr_fun (h1.trans h1'.symm) x)
  exact Subtype.ext (Prod.ext (h2.symm.trans h2') (funext fun o => (h3 o).unique hf (h3' o)))

theorem HomRel.map_conj (h : HomRel f f' p p') (x : H) :
    HomRel f f' ((GroupPieces.ofHom r P hP).map (MulAut.conj (f x)) p)
      ((GroupPieces.ofHom r P hP).map (MulAut.conj (f' x)) p') := by
  obtain ⟨⟨η, h1, h2⟩, h3⟩ := h
  refine ⟨⟨(MulAut.conj x).toMonoidHom.comp η, ?_, ?_⟩, fun o => (h3 o).map_conj x⟩
  · refine MonoidHom.ext fun y => Eq.trans ?_ (congrArg (MulAut.conj (f x))
      (DFunLike.congr_fun h1 y))
    simp
  · refine MonoidHom.ext fun y => Eq.trans ?_ (congrArg (MulAut.conj (f' x))
      (DFunLike.congr_fun h2 y))
    simp

namespace Mark

/-- The elements of a solid piece keep it. -/
theorem IsRigid.map_conj_eq {K : Subgroup Γ} {w : Mark Γ} (hw : w.IsRigid K) {g : Γ} (hg : g ∈ K) :
    w.map (MulAut.conj g) = w := by
  obtain ⟨hK, rfl⟩ := hw
  simp only [Mark.map, Mark.rigid.injEq]
  exact Subgroup.mem_normalizer_iff_map_conj_eq.1 (Subgroup.le_normalizer hg)

/-- The elements of a commutative subgroup keep the marks at it. -/
theorem IsAt.map_conj_eq {T : Subgroup Γ} {w : Mark Γ} (hw : w.IsAt T)
    (hT : ∀ g ∈ T, ∀ k ∈ T, Commute g k) {g : Γ} (hg : g ∈ T) : w.map (MulAut.conj g) = w := by
  cases w with
  | fibre c hc =>
    obtain ⟨t, ht, rfl⟩ := hw
    simp only [Mark.map, Mark.fibre.injEq]
    exact congrArg PowerClass.mk (by simp [(hT g hg t ht).eq])
  | rigid => exact hw.elim
  | torus T' hT' =>
    obtain rfl := hw
    simp only [Mark.map, Mark.torus.injEq]
    exact Subgroup.mem_normalizer_iff_map_conj_eq.1 (Subgroup.le_normalizer hg)

end Mark

/-- **Kinds of pieces that are homomorphisms onto solid pieces.**  The second mark is the solid
piece as well, or it is at a commutative subgroup which contains the values of the piece. -/
structure IsSolidKind (r : R → Q)
    (P : ∀ {Γ : Type} [Group Γ], (Q →* Γ) → Mark Γ → Mark Γ → Prop) : Prop where
  isRigid {Γ : Type} [Group Γ] {θ : Q →* Γ} {v w : Mark Γ} : P θ v w → v.IsRigid θ.range
  isRigid_or {Γ : Type} [Group Γ] {θ : Q →* Γ} {v w : Mark Γ} : P θ v w → w.IsRigid θ.range ∨
    ∃ T ≤ θ.range, (∀ g ∈ T, ∀ k ∈ T, Commute g k) ∧ w.IsAt T ∧ ∀ q, θ (r q) ∈ T
  transfer {H Γ Γ' : Type} [Group H] [Group Γ] [Group Γ'] {f : H →* Γ} {f' : H →* Γ'} :
    Injective f → Injective f' → ∀ {η : Q →* H} {v w : Mark Γ} {v' w' : Mark Γ'},
      P (f.comp η) v w → v.Agree f f' v' → w.Agree f f' w' → P (f'.comp η) v' w'

section SolidKind

variable (hL : IsSolidKind r P)
include hL

/-- The second mark of a piece that comes from `H` has a solid side. -/
theorem IsSolidKind.hasSolidSide {θ : Q →* Γ} {v w : Mark Γ} (h : P θ v w)
    (hf : θ.range ≤ f.range) : w.HasSolidSide f := by
  rcases hL.isRigid_or h with hw | ⟨T, hT, -, hw, -⟩
  · exact hw.hasSolidSide
  · exact hw.hasSolidSide (hL.isRigid h).choose hf hT

/-- The values of a piece keep its marks. -/
theorem IsSolidKind.keepsPoints : (GroupPieces.ofHom r P hP).KeepsPoints := by
  intro Γ _ p q o
  cases o
  · exact (hL.isRigid p.2).map_conj_eq ⟨r q, rfl⟩
  · rcases hL.isRigid_or p.2 with hw | ⟨T, -, hT, hw, hq⟩
    · exact hw.map_conj_eq ⟨r q, rfl⟩
    · exact hw.map_conj_eq hT (hq q)

end SolidKind

variable {m : ℕ} {S : ClosedOrientedManifold m} {A : Bool → SigmaManifold S} {J : Type}
  {M : ConnectedComponents S.carrier → Type} {s t : J → ConnectedComponents S.carrier}
  {W : ∀ x, BasedMarks (A x) (Fin 3) M s t} (U : UnionMarks marks W)

namespace UnionMarks

section Exchange

variable {x : Bool} {X X' : ClosedOrientedManifold (m + 1)} {i : C((A x).carrier, X.carrier)}
  {i' : C((A x).carrier, X'.carrier)} (hi : IsPart A x i) (hi' : IsPart A x i')

/-- **A common subgroup of two unions with a common part**: it contains the group of this part, it
is the stabiliser of a vertex of a tree in both, and the marks from the common part agree over it.
-/
structure IsCommonPart (f : H →* FundamentalGroup X.carrier (i (W x).base))
    (f' : H →* FundamentalGroup X'.carrier (i' (W x).base)) : Prop where
  exists_isVertexMap : ∃ (V : Type) (_ : MulAction (FundamentalGroup X.carrier (i (W x).base)) V)
    (T : SimpleGraph V) (v : V), IsVertexMap T v f
  exists_isVertexMap' : ∃ (V : Type)
    (_ : MulAction (FundamentalGroup X'.carrier (i' (W x).base)) V) (T : SimpleGraph V) (v : V),
      IsVertexMap T v f'
  exists_comp_eq : ∃ k : FundamentalGroup (A x).carrier (W x).base →* H,
    f.comp k = FundamentalGroup.map i (W x).base ∧ f'.comp k = FundamentalGroup.map i' (W x).base
  agree (w : (W x).Pt) : (U.mark hi w).HasSolidSide f ∨ (U.mark hi' w).HasSolidSide f' →
    (U.mark hi w).Agree f f' (U.mark hi' w)

variable {U hi hi'} {f : H →* FundamentalGroup X.carrier (i (W x).base)}
  {f' : H →* FundamentalGroup X'.carrier (i' (W x).base)}

theorem IsCommonPart.symm (h : U.IsCommonPart hi hi' f f') : U.IsCommonPart hi' hi f' f :=
  ⟨h.2, h.1, h.3.imp fun _ => And.symm, fun w hw => (h.4 w hw.symm).symm⟩

/-- **The pieces of two unions with marks from a common part** correspond. -/
theorem IsCommonPart.isPieceExchange (h : U.IsCommonPart hi hi' f f') (hL : IsSolidKind r P) :
    U.IsPieceExchange (GroupPieces.ofHom r P hP) hi hi' (HomRel f f') := by
  obtain ⟨V, _, T, v, hf⟩ := h.exists_isVertexMap
  obtain ⟨_, _, _, _, hf'⟩ := h.exists_isVertexMap'
  obtain ⟨k, hk, hk'⟩ := h.exists_comp_eq
  have side {p : (GroupPieces.ofHom r P hP).Pt (FundamentalGroup X.carrier (i (W x).base))}
      {η : Q →* H} (hη : f.comp η = p.1.1) (o : Bool) : (p.1.2 o).HasSolidSide f := by
    cases o
    · exact (hL.isRigid p.2).hasSolidSide
    · exact hL.hasSolidSide p.2 (by rintro _ ⟨q, rfl⟩; exact ⟨η q, DFunLike.congr_fun hη q⟩)
  exact {
    exists_partner := fun {p w} hp => by
      have h1 : (U.mark hi (w false)).IsRigid p.1.1.range := hp false ▸ hL.isRigid p.2
      obtain ⟨η, h2, -⟩ := (h.agree (w false) (.inl h1.hasSolidSide)).exists_comp_eq hf.injective h1
      have hp' (o : Bool) : (p.1.2 o).Agree f f' (U.mark hi' (w o)) := by
        have e : p.1.2 o = U.mark hi (w o) := hp o
        exact e ▸ h.agree (w o) (.inl (e ▸ side h2 o))
      exact ⟨⟨(f'.comp η, fun o => U.mark hi' (w o)),
        hL.transfer hf.injective hf'.injective (h2 ▸ p.2) (hp' false) (hp' true)⟩,
          ⟨η, h2, rfl⟩, hp'⟩
    eq := HomRel.unique hf.injective
    op_eq := fun {p p'} hpp o w hp => by
      obtain ⟨⟨η, h1, -⟩, h2⟩ := hpp
      have e : p.1.2 o = U.mark hi w := hp
      exact (h2 o).unique hf.injective (e ▸ h.agree w (.inl (e ▸ side h1 o)))
    val_eq := fun {p p'} hpp q v hp => by
      obtain ⟨⟨η, h1, h2⟩, -⟩ := hpp
      have e : η (r q) = k v := hf.injective ((DFunLike.congr_fun h1 (r q)).trans
        (hp.trans (DFunLike.congr_fun hk v).symm))
      exact (DFunLike.congr_fun h2 (r q)).symm.trans
        ((congrArg f' e).trans (DFunLike.congr_fun hk' v))
    map_conj := fun {p p'} hpp g => by
      rw [← hk, ← hk']
      exact hpp.map_conj (k g)
    exists_conj := fun {p p' q q'} hpp hqq g hg => by
      have hmem : ∀ {p : (GroupPieces.ofHom r P hP).Pt _} {p' : (GroupPieces.ofHom r P hP).Pt _},
          HomRel f f' p p' → ∀ y, p.1.1 y ∈ stabilizer _ v := fun h y => by
        obtain ⟨⟨η, h1, -⟩, -⟩ := h
        exact hf.range_eq.le ⟨η y, DFunLike.congr_fun h1 y⟩
      obtain ⟨hK, -⟩ := hL.isRigid p.2
      obtain ⟨u, -, hu⟩ := hK.isRigidPiece.1.existsUnique_le_stabilizer hf.toIsCommutativeTree
      have e : v = g⁻¹ • v := (hu v ?_).trans (hu _ ?_).symm
      · obtain ⟨x, rfl⟩ := hf.range_eq.ge (show g ∈ stabilizer _ v from eq_inv_smul_iff.1 e)
        exact ⟨f' x, HomRel.unique hf.injective (hpp.map_conj x) (hg ▸ hqq)⟩
      · rintro _ ⟨y, rfl⟩
        exact hmem hpp y
      · rintro _ ⟨y, rfl⟩
        have h1 : (g * p.1.1 y * g⁻¹) • v = v := by
          have := hmem hqq y
          rwa [← hg] at this
        rw [mem_stabilizer_iff, eq_inv_smul_iff, smul_smul, smul_smul]
        exact h1 }

variable (U hi hi' f f') in
/-- **Pieces that correspond over a common subgroup** of two unions with a common part. -/
def HasPieceExchange (L : GroupPieces marks Bool R) : Prop :=
  ∃ C, U.IsPieceExchange L hi hi' C ∧ U.IsPieceExchange L hi' hi (flip C) ∧
    ∀ {p p'}, C p p' → ∀ q, ∃ x, f x = L.val q p ∧ f' x = L.val q p'

theorem IsCommonPart.hasPieceExchange_ofHom (h : U.IsCommonPart hi hi' f f')
    (hL : IsSolidKind r P) : U.HasPieceExchange hi hi' f f' (.ofHom r P hP) := by
  refine ⟨HomRel f f', h.isPieceExchange hL, ?_, ?_⟩
  · rw [flip_homRel]
    exact h.symm.isPieceExchange hL
  rintro _ _ ⟨⟨η, h1, h2⟩, -⟩ q
  exact ⟨η (r q), DFunLike.congr_fun h1 (r q), DFunLike.congr_fun h2 (r q)⟩

end Exchange

section Common

variable {U} {x y : Bool} {a : EuclideanHalfSpace 1 × S.carrier → (A x).carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → (A y).carrier} {X : ClosedOrientedManifold (m + 1)}
  {i : (A x).carrier → X.carrier} {j : (A y).carrier → X.carrier}
  {h : (A x).IsUnionAlong (A y) a b X i j} (T : U.LiveTree h)
  (hU : ∀ {x X i} (hi : IsPart A x (X := X) i) {w : Mark (FundamentalGroup X.carrier _)}
    {T : Subgroup _}, w.IsAt T → T ≤ (FundamentalGroup.map i (W x).base).range →
      w ∈ range (U.mark hi))
include hU

/-- A mark at a subgroup lives at the vertices that the subgroup fixes. -/
theorem LiveTree.mem_live_of_isAt
    {w : Mark (FundamentalGroup X.carrier (unionLeft h (W x).base))} {T' : Subgroup _}
    (hw : w.IsAt T') {v : T.Vertex} (hv : T' ≤ stabilizer _ v) : v ∈ T.live w := by
  by_cases hr : v ∈ range T.right
  · obtain ⟨p, rfl⟩ := hr
    refine T.right_mem_live.2 (hU (isPart_right h) (hw.map _) ?_)
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨c, hc⟩ := T.stabilizer_right p ▸ hv hg
    exact ⟨c, (MulEquiv.symm_apply_eq _).1 hc⟩
  · obtain ⟨g, rfl⟩ := T.exists_smul_left hr
    refine T.smul_mem_live_iff.2 (T.left_mem_live.2 (hU (isPart_left h) (hw.map _) ?_))
    rintro _ ⟨k, hk, rfl⟩
    refine T.stabilizer_left.le ?_
    have h1 : k • g • T.left = g • T.left := hv hk
    change (g⁻¹ * k * g⁻¹⁻¹) • T.left = T.left
    rw [inv_inv, mul_smul, mul_smul, h1, inv_smul_smul]

/-- Two marks that a subgroup keeps live at a common vertex, if one of them is at this subgroup. -/
theorem LiveTree.exists_mem_live
    {v w : Mark (FundamentalGroup X.carrier (unionLeft h (W x).base))} {T' : Subgroup _}
    (hw : w.IsAt T') (hvT : ∀ g ∈ T', v.map (MulAut.conj g) = v)
    (hwT : ∀ g ∈ T', w.map (MulAut.conj g) = w) : (T.live v ∩ T.live w).Nonempty :=
  IsSubtree.inter_nonempty T.isTree T.adj_smul (T.isSubtree v) (T.isSubtree w) (L := T')
    (fun g hg _ hu => (congrArg T.live (hvT g hg)).le (T.smul_mem_live g hu))
    (fun g hg _ hu => (congrArg T.live (hwT g hg)).le (T.smul_mem_live g hu))
    fun _ _ hu => T.mem_live_of_isAt hU hw hu

end Common

/-- **Unions that can be compared**: every union has a tree of the surface on which the marks live,
marks at a subgroup of a part come from this part, and two unions with a common part have a common
subgroup over it, also for flat bundles that agree on the common part and along the arcs of the
other part. -/
structure HasCommonParts : Prop where
  injective_mark {x X i} (hi : IsPart A x (X := X) i) : Injective (U.mark hi)
  mem_range_mark {x X i} (hi : IsPart A x (X := X) i) {w : Mark (FundamentalGroup X.carrier _)}
    {T : Subgroup _} : w.IsAt T → T ≤ (FundamentalGroup.map i (W x).base).range →
      w ∈ range (U.mark hi)
  injective_map {x y a b X i j} (h : (A x).IsUnionAlong (A y) a b X i j) :
    Injective (FundamentalGroup.map (unionLeft h) (W x).base)
  pathConnectedSpace {x y a b X i j} :
    (A x).IsUnionAlong (A y) a b X i j → PathConnectedSpace X.carrier
  nonempty_liveTree {x y a b X i j} (h : (A x).IsUnionAlong (A y) a b X i j) :
    Nonempty (U.LiveTree h)
  exists_left {x y a b X i j y' a' b' X' i' j'} (h : (A x).IsUnionAlong (A y) a b X i j)
    (h' : (A x).IsUnionAlong (A y') a' b' X' i' j') : ∃ (H : Type) (_ : Group H),
      ∃ f f', U.IsCommonPart (H := H) (isPart_left h) (isPart_left h') f f'
  exists_right {G : Type} [Group G] {x x' y a b X i j a' b' X' i' j'}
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
        ∀ x, ρ.holonomyHom _ (f x) = ρ'.holonomyHom _ (f' x)

variable {U}

variable (U) in
/-- **Kinds of pieces that can be compared**: the values of a piece keep its marks, which live at a
common vertex, and the pieces of two unions with a common part correspond. -/
structure IsComparable (L : GroupPieces marks Bool R) : Prop where
  keepsPoints : L.KeepsPoints
  exists_mem_live {x y a b X i j} {h : (A x).IsUnionAlong (A y) a b X i j} (T : U.LiveTree h)
    (p : L.Pt (FundamentalGroup X.carrier (unionLeft h (W x).base))) :
      ∃ v, ∀ o, v ∈ T.live (L.op o p)
  hasPieceExchange {x X X' i i'} {hi : IsPart A x (X := X) i} {hi' : IsPart A x (X := X') i'}
    {H : Type} [Group H] {f f'} : U.IsCommonPart (H := H) hi hi' f f' →
      U.HasPieceExchange hi hi' f f' L

/-- **Exchange of the first part** for the kinds of pieces that can be compared. -/
theorem HasCommonParts.isExchange (hU : U.HasCommonParts) {L : GroupPieces marks Bool R}
    (hL : U.IsComparable L)
    (hfin : ∀ {x y a b X i j}, (A x).IsUnionAlong (A y) a b X i j →
      Finite (L.SpacePiece X.carrier))
    {y₀ : Bool → Bool} {a₀ : ∀ x, EuclideanHalfSpace 1 × S.carrier → (A x).carrier}
    {b₀ : ∀ x, EuclideanHalfSpace 1 × S.carrier → (A (y₀ x)).carrier}
    {X₀ : Bool → ClosedOrientedManifold (m + 1)} {i₀ : ∀ x, (A x).carrier → (X₀ x).carrier}
    {j₀ : ∀ x, (A (y₀ x)).carrier → (X₀ x).carrier}
    (h₀ : ∀ x, (A x).IsUnionAlong (A (y₀ x)) (a₀ x) (b₀ x) (X₀ x) (i₀ x) (j₀ x)) :
    U.IsExchange L fun x => U.freePieces L (h₀ x) := by
  refine UnionMarks.isExchange hU.injective_mark hL.keepsPoints
    (fun h => (hU.nonempty_liveTree h).some) (fun h => hL.exists_mem_live _) hU.injective_map
    (fun h => ⟨hU.pathConnectedSpace h, hfin h⟩) ?_ ?_ h₀
  · intro x y a b X i j y' a' b' X' i' j' h h'
    obtain ⟨H, _, f, f', hf⟩ := hU.exists_left h h'
    obtain ⟨C, h1, h2, -⟩ := hL.hasPieceExchange hf
    exact ⟨C, h1, h2⟩
  · intro G _ x x' y a b X i j a' b' X' i' j' h h' ρ ρ' hρ harc
    obtain ⟨H, _, f, f', hf, hol⟩ := hU.exists_right h h' hρ harc
    obtain ⟨C, h1, h2, h3⟩ := hL.hasPieceExchange hf
    refine ⟨C, h1, h2, fun p p' hp q => ?_⟩
    obtain ⟨x, hx, hx'⟩ := h3 hp q
    rw [← hx, ← hx', hol]

/-- Homomorphisms onto solid pieces can be compared. -/
theorem HasCommonParts.isComparable_ofHom (hU : U.HasCommonParts) {L : GroupPieces marks Bool R}
    (hL : IsSolidKind r P) (hP : ∃ hP, L = .ofHom r P hP) : U.IsComparable L := by
  obtain ⟨hP, rfl⟩ := hP
  refine ⟨hL.keepsPoints (hP := hP), fun T p => ?_, fun h => h.hasPieceExchange_ofHom (hP := hP) hL⟩
  obtain ⟨v, h1, h2⟩ : (T.live (p.1.2 false) ∩ T.live (p.1.2 true)).Nonempty := by
    rcases hL.isRigid_or p.2 with hw | ⟨T', hT', hcomm, hw, -⟩
    · obtain ⟨_, hv⟩ := hL.isRigid p.2
      obtain ⟨_, hw⟩ := hw
      rw [hv, hw, inter_self]
      exact (T.isSubtree _).nonempty
    · exact T.exists_mem_live hU.mem_range_mark hw
        (fun g hg => (hL.isRigid p.2).map_conj_eq (hT' hg)) fun g => hw.map_conj_eq hcomm
  exact ⟨v, fun o => by cases o <;> assumption⟩

/-- A homomorphism onto a solid piece that comes from `H` is carried to the other group. -/
theorem _root_.UniversalPairing.Mark.Agree.isRigidMarking {f : H →* Γ} {f' : H →* Γ'}
    (hf : Injective f) (hf' : Injective f') {η : Q →* H} {v : Mark Γ} {v' : Mark Γ'}
    (h : IsRigidMarking (f.comp η)) (hv : v.IsRigid (f.comp η).range) (hv' : v.Agree f f' v') :
    IsRigidMarking (f'.comp η) ∧ v'.IsRigid (f'.comp η).range := by
  obtain ⟨η', e, hK⟩ := hv'.exists_comp_eq hf hv
  obtain rfl : η' = η := MonoidHom.ext fun x => hf (DFunLike.congr_fun e x)
  exact ⟨⟨hf'.comp (Injective.of_comp h.1), hK.1.isRigidPiece⟩, hK⟩

section Kinds

/-- Isomorphisms with solid pieces. -/
theorem isSolidKind_markedRigidPieces : IsSolidKind (id : Q → Q) fun θ v w =>
    IsRigidMarking θ ∧ v.IsRigid θ.range ∧ w.IsRigid θ.range where
  isRigid h := h.2.1
  isRigid_or h := .inl h.2.2
  transfer hf hf' _ _ _ _ _ h hv hw := ⟨(hv.isRigidMarking hf hf' h.1 h.2.1).1,
    (hv.isRigidMarking hf hf' h.1 h.2.1).2, (hw.isRigidMarking hf hf' h.1 h.2.2).2⟩

/-- Isomorphisms with solid pieces, with a mark at a flat. -/
theorem isSolidKind_framedDarts {T₀ : Subgroup Q} (hT₀ : IsFlat T₀) :
    IsSolidKind (Subtype.val : T₀ → Q) fun θ v w =>
      (IsRigidMarking θ ∧ v.IsRigid θ.range) ∧ w.IsAt (T₀.map θ) where
  isRigid h := h.1.2
  isRigid_or {Γ _ θ _ _} h := by
    refine .inr ⟨T₀.map θ, Subgroup.map_le_range θ T₀, ?_, h.2, fun q => ⟨q.1, q.2, rfl⟩⟩
    rintro _ ⟨g, hg, rfl⟩ _ ⟨k, hk, rfl⟩
    exact (hT₀.commute hg hk).map θ
  transfer hf hf' η _ _ _ _ h hv hw := by
    refine ⟨hv.isRigidMarking hf hf' h.1.1 h.1.2, ?_⟩
    rw [← Subgroup.map_map] at h ⊢
    exact hw.isAt hf h.2

/-- **Solid pieces can be compared.** -/
theorem HasCommonParts.isComparable_markedRigidPieces (hU : U.HasCommonParts) :
    U.IsComparable (markedRigidPieces Q) :=
  hU.isComparable_ofHom isSolidKind_markedRigidPieces ⟨_, rfl⟩

/-- **Framed darts can be compared.** -/
theorem HasCommonParts.isComparable_framedDarts (hU : U.HasCommonParts) {T₀ : Subgroup Q}
    (hT₀ : IsFlat T₀) : U.IsComparable (framedDarts T₀) :=
  hU.isComparable_ofHom (isSolidKind_framedDarts hT₀) ⟨_, rfl⟩

end Kinds

end UnionMarks

end UniversalPairing
