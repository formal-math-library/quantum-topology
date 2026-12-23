import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.EntrySets
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.ChernClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.EntryCoordinates
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.Product
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.ThomPurity

/-!
# Thom classes of entries of matrices

Let all strands of a web have the colour one. Then all entries of the matrices of the web in the
blocks of the vertices are coordinates, and every set of them has a Thom class. We transfer the
properties of the Thom classes of coordinates.

## Main definitions

* `FurtherNotions.WebsterWilliamson.entryOpen E k`: the open part where the entries in `E` have no
  common zero.
* `FurtherNotions.WebsterWilliamson.entryThom`: the Thom class of the entries in a set.

## Main results

* `FurtherNotions.WebsterWilliamson.isIso_map_entryThom`: purity.
* `FurtherNotions.WebsterWilliamson.map_chernPow_comp_entryThom`: products with Chern classes.
* `FurtherNotions.WebsterWilliamson.closedPair_comp_entryThom`: the union of two sets.
-/

universe w

open CategoryTheory DerivedCategory Abelian WebsterWilliamson QuotientStack Web
open OpenPart.Coordinates StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {N : ℕ} {W : Web N} {k : Type} (E : W.Vertex → Set (Fin N × Fin N))

/-- If all strands have the colour one, then every set of entries is a union of blocks. -/
theorem isBlockUnion_flags : W.flags.IsBlockUnion E := fun _ _ _ _ _ h hi hj ↦ by
  obtain rfl : _ = _ := hi
  obtain rfl : _ = _ := hj
  exact h

/-- The open part where some entries have no common zero. -/
abbrev entryOpen (k : Type) [CommRing k] : OpenPart (W.flags.stack k) :=
  nonzeroPart (isBlockUnion_flags E) k

/-- The entries in a set. -/
abbrev EntriesIn : Type :=
  {p : W.Vertex × Fin N × Fin N // p.2 ∈ E p.1}

variable {E}

/-- The number of entries in a disjoint union. -/
theorem natCard_entriesIn [Finite W.Vertex] {E' E'' : W.Vertex → Set (Fin N × Fin N)}
    (hu : ∀ a, E' a ∪ E'' a = E a) (hd : ∀ a, Disjoint (E' a) (E'' a)) :
    Nat.card (EntriesIn E) = Nat.card (EntriesIn E') + Nat.card (EntriesIn E'') := by
  have h₁ : {p : W.Vertex × Fin N × Fin N | p.2 ∈ E p.1} =
      {p | p.2 ∈ E' p.1} ∪ {p | p.2 ∈ E'' p.1} := Set.ext fun p ↦ by simp [← hu]
  have h₂ : Disjoint {p : W.Vertex × Fin N × Fin N | p.2 ∈ E' p.1} {p | p.2 ∈ E'' p.1} :=
    Set.disjoint_left.2 fun p hp hp' ↦ Set.disjoint_left.1 (hd p.1) hp hp'
  exact (congrArg Set.ncard h₁).trans (Set.ncard_union_eq h₂)

variable (hE : ∀ a, ∀ p ∈ E a, W.vertex a p.1 = W.vertex a p.2)

include hE in
/-- A list of the entries in a set. -/
theorem isEntryFamily {r : ℕ} (e : Fin r ≃ EntriesIn E) :
    IsEntryFamily (V := W.flags) fun t ↦ (e t).1 where
  injective := Subtype.val_injective.comp e.injective
  vertex_eq t := hE _ _ (e t).2
  eq_of_left _ _ h := h
  eq_of_right _ _ h := h

variable [Field k]

variable (k) in
/-- The entries in a set as coordinates. -/
def entryCoordinates {r : ℕ} (e : Fin r ≃ EntriesIn E) :
    (⊤ : OpenPart (W.flags.stack k)).Coordinates r :=
  (isEntryFamily hE e).coordinates k fun _ _ _ _ _ ↦ trivial

/-- The open part where the entries have no common zero. -/
theorem isOff_entryOpen {r : ℕ} (e : Fin r ≃ EntriesIn E) :
    (entryCoordinates k hE e).IsOff (entryOpen E k) := fun A _ _ x ↦ by
  refine .of_eq (congrArg (· = ⊤) (congrArg Ideal.span (Set.ext fun c ↦ ?_)))
  constructor
  · rintro ⟨a, q, hq, rfl⟩
    exact ⟨_, ⟨e.symm ⟨(a, q), hq⟩, rfl⟩, congrArg (fun t : EntriesIn E ↦
      (W.flags.points _ x t.1.1).1.1 t.1.2.1 t.1.2.2) (e.apply_symm_apply _)⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨_, _, (e t).2, rfl⟩

/-- Some entries are a part of the coordinates. -/
theorem isPart_of_eq {V : Web N} {m n : ℕ} {e : Fin n → V.Vertex × Fin N × Fin N}
    {e' : Fin m → V.Vertex × Fin N × Fin N} (he : IsEntryFamily e) (he' : IsEntryFamily e')
    {σ : Fin m → Fin n} (h : ∀ t, e (σ t) = e' t) {U U' : OpenPart (V.stack k)} {hU} {hU'} :
    (he'.coordinates k (U := U') hU').IsPart (he.coordinates k (U := U) hU) σ := by
  obtain rfl : e ∘ σ = e' := funext h
  exact ⟨.id _, fun _ ↦ rfl, Map.isSmooth_id, rfl⟩

variable [Finite W.Vertex] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {r : ℕ} (hr : Nat.card (EntriesIn E) = r) {b b' : ℤ} (h : b + r = b')

/-- The Thom class of the entries in a set. -/
def entryThom : (Charts.closedPart F ℤ_[ℓ] (entryOpen E k) false).obj
    (constantTwist F ℓ (W.flags.stack k) b) ⟶ constantTwist F ℓ (W.flags.stack k) b' :=
  thomMap c (entryCoordinates k hE (Finite.equivFinOfCardEq hr).symm)
    (isOff_entryOpen hE (Finite.equivFinOfCardEq hr).symm).mem_iff h

/-- **Purity.** The Thom class is an isomorphism on the sections with support in the zeros of the
entries. -/
theorem isIso_map_entryThom [Finite W.Edge] :
    IsIso ((Charts.closedPart F ℤ_[ℓ] (entryOpen E k) true).map (entryThom hE c hr h)) :=
  have : Finite W.flags.Edge := ‹Finite W.Edge›
  (isEntryFamily hE (Finite.equivFinOfCardEq hr).symm).isIso_closedPart_map_thomMap c
    (U := ⊤) (fun _ _ _ _ _ ↦ trivial) (isOff_entryOpen hE (Finite.equivFinOfCardEq hr).symm) h

/-- The Thom class commutes with the powers of the classes of the strands. -/
theorem map_chernPow_comp_entryThom (x : W.Edge) (p : Fin N) {i : ℕ} {b₁ b₁' : ℤ}
    (h₁ : b₁ + r = b₁') (hi : b + i = b₁) (hi' : b' + i = b₁') :
    (Charts.closedPart F ℤ_[ℓ] (entryOpen E k) false).map
        (chernPow c (W.flags.strandCharacter k x p fun _ ↦ id) i hi) ≫ entryThom hE c hr h₁ =
      entryThom hE c hr h ≫ chernPow c (W.flags.strandCharacter k x p fun _ ↦ id) i hi' :=
  map_chernPow_comp_thomMap c (entryCoordinates k hE (Finite.equivFinOfCardEq hr).symm)
    (isOff_entryOpen hE (Finite.equivFinOfCardEq hr).symm).mem_iff
      (W.flags.edges.strandCharacter k x p fun _ ↦ id) h h₁ hi hi'

variable {E' E'' : W.Vertex → Set (Fin N × Fin N)}
  (hE' : ∀ a, ∀ p ∈ E' a, W.vertex a p.1 = W.vertex a p.2)
  (hE'' : ∀ a, ∀ p ∈ E'' a, W.vertex a p.1 = W.vertex a p.2) (hu : ∀ a, E' a ∪ E'' a = E a)
  {r' r'' : ℕ} (hr' : Nat.card (EntriesIn E') = r')
  (hr'' : Nat.card (EntriesIn E'') = r'') {b₁ : ℤ} (h' : b₁ + r' = b') (h'' : b + r'' = b₁)

/-- **Products.** The Thom class of a disjoint union is the product of the Thom classes. -/
theorem closedPair_comp_entryThom :
    (isUnion_nonzeroPart (k := k) (isBlockUnion_flags E) (isBlockUnion_flags E')
        (isBlockUnion_flags E'') hu).closedPair F ℤ_[ℓ] (constantTwist F ℓ (W.flags.stack k) b) ≫
      (Charts.closedPart F ℤ_[ℓ] (entryOpen E' k) false).map (entryThom hE'' c hr'' h'') ≫
        entryThom hE' c hr' h' = entryThom hE c hr h := by
  let e := (Finite.equivFinOfCardEq hr).symm
  let e' := (Finite.equivFinOfCardEq hr').symm
  let e'' := (Finite.equivFinOfCardEq hr'').symm
  let σ (t : Fin r'') : Fin r := e.symm ⟨(e'' t).1, hu _ ▸ .inr (e'' t).2⟩
  let τ (t : Fin r') : Fin r := e.symm ⟨(e' t).1, hu _ ▸ .inl (e' t).2⟩
  have hστ : Function.Surjective (Sum.elim σ τ) := fun t ↦ by
    obtain h | h := (hu _).ge (e t).2
    · refine ⟨.inr (e'.symm ⟨(e t).1, h⟩), ?_⟩
      simp [τ]
    · refine ⟨.inl (e''.symm ⟨(e t).1, h⟩), ?_⟩
      simp [σ]
  refine closedPair_comp_thomMap c (isPart_of_eq (isEntryFamily hE e) (isEntryFamily hE'' e'')
    (σ := σ) fun t ↦ ?_) (isPart_of_eq (isEntryFamily hE e) (isEntryFamily hE' e')
      (σ := τ) fun t ↦ ?_) ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hστ, ?_⟩)
        (isOff_entryOpen hE e) (isOff_entryOpen hE'' e'') (isOff_entryOpen hE' e') _ h h'' h'
  · exact congrArg Subtype.val (e.apply_symm_apply _)
  · exact congrArg Subtype.val (e.apply_symm_apply _)
  · simp
    lia

end FurtherNotions.WebsterWilliamson
