import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.Pieces
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.Purity
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.WebGroup

/-!
# Purity for the entries of the matrices of a web

Two disjoint unions of blocks of the matrices of a web have open substacks where they are not zero.
Take the constant sheaf on the complement of the first one, and its sections with support in the
complement of the second one. They are the constant sheaf where both are zero, with a twist and a
shift.

## Main definition

* `WebsterWilliamson.Web.entryFunction W k a p`: an entry, as a function on the space.

## Main results

* `WebsterWilliamson.Web.haveFreeValues_entryFunction`: the entries have free values.
* `WebsterWilliamson.Web.nonempty_closedPart_nonzeroPart_iso`: purity.
-/

open CategoryTheory DerivedCategory Limits StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Web

open QuotientStack

variable {N : ℕ} (W : Web N) (k : Type)

/-- An entry of the matrix of a vertex, as a function on the space of a web. -/
def entryFunction [CommRing k] (a : W.Vertex) (p : Fin N × Fin N) :
    SemiInvariant (W.stack k).spaceStack :=
  .ofSubsingleton (fun A _ _ x ↦ (W.points A x a).1.1 p.1 p.2) fun _ _ _ _ _ _ _ _ ↦ rfl

/-- The entries in a set. -/
def entryFunctions [CommRing k] (E : W.Vertex → Set (Fin N × Fin N)) :
    Set (SemiInvariant (W.stack k).spaceStack) :=
  {c | ∃ a, ∃ p ∈ E a, W.entryFunction k a p = c}

variable {W k} {E E' : W.Vertex → Set (Fin N × Fin N)}

/-- The entries in the blocks of the vertices have free values, also if other entries are zero. -/
theorem haveFreeValues_entryFunction [Field k] (h : ∀ a, Disjoint (E a) (E' a))
    (hE : ∀ a, ∀ p ∈ E a, W.vertex a p.1 = W.vertex a p.2)
    (V : OpenPart (W.stack k).spaceStack) : HaveFreeValues V (W.entryFunctions k E')
      fun p : {p : W.Vertex × Fin N × Fin N // p.2 ∈ E p.1} ↦ W.entryFunction k p.1.1 p.1.2 := by
  classical
  intro A _ _ I hI x _ hx v hv
  choose u hu using fun a i j ↦ Ideal.Quotient.mk_surjective ((W.points _ x a).1.1 i j)
  let M (a : W.Vertex) : Matrix (Fin N) (Fin N) A := .of fun i j ↦
    if h : (i, j) ∈ E a then v ⟨(a, i, j), h⟩
      else if (i, j) ∈ E' a ∨ W.vertex a i ≠ W.vertex a j then 0 else u a i j
  choose g hg hg' using fun a ↦ blockSubgroup.exists_map_eq hI (M := M a) (g := W.points _ x a)
    (by
      ext i j
      change Ideal.Quotient.mk I (dite _ _ _) = _
      split_ifs with h₁ h₂
      · exact hv ⟨(a, i, j), h₁⟩
      · refine (map_zero _).trans (h₂.elim (fun h₂ ↦ ?_) ((W.points _ x a).2 i j)).symm
        exact hx _ ⟨a, _, h₂, rfl⟩
      · exact hu a i j) fun i j hij ↦ (dif_neg fun h ↦ hij (hE a _ h)).trans (if_pos (.inr hij))
  refine ⟨(W.points A).symm g, (W.points _).injective (funext hg'), ?_, fun ⟨⟨a, i, j⟩, h⟩ ↦ ?_⟩
  · rintro _ ⟨a, ⟨i, j⟩, hij, rfl⟩
    exact congr($(hg a) i j).trans ((dif_neg fun h' ↦ (h a).ne_of_mem h' hij rfl).trans
      (if_pos (.inl hij)))
  · exact congr($(hg a) i j).trans (dif_pos h)

/-- The complement of the open substack where a union of blocks is not zero. -/
theorem isComplement_nonzeroPart [CommRing k] (hE : W.IsBlockUnion E) :
    (W.stack k).fromSpace.IsComplement (nonzeroPart hE k) (W.entryFunctions k E) := by
  refine fun A _ _ x ↦ .of_eq (congrArg (Ideal.span · = ⊤) (Set.ext fun c ↦ ⟨?_, ?_⟩))
  · rintro ⟨a, p, hp, rfl⟩
    exact ⟨_, ⟨a, p, hp, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, p, hp, rfl⟩, rfl⟩
    exact ⟨a, p, hp, rfl⟩

theorem IsBlockUnion.union (hE : W.IsBlockUnion E) (hE' : W.IsBlockUnion E') :
    W.IsBlockUnion fun a ↦ E a ∪ E' a :=
  fun a i j i' j' h hi hj ↦ h.imp (hE a i j i' j' · hi hj) (hE' a i j i' j' · hi hj)

open _root_.FurtherNotions.WebsterWilliamson in
/-- **Purity for the entries of the matrices of a web.** -/
theorem nonempty_closedPart_nonzeroPart_iso [Finite W.Vertex] [Finite W.Edge] [Field k] [Fintype k]
    {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ}
    [Fact ℓ.Prime] [NeZero (ℓ : k)] {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O]
    [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O]
    (hE : W.IsBlockUnion E)
    (hE' : W.IsBlockUnion E') (h : ∀ a, Disjoint (E a) (E' a))
    (hv : ∀ a, ∀ p ∈ E a, W.vertex a p.1 = W.vertex a p.2) {q : Oˣ} (hq : (q : O) = Nat.card k)
    (u : Oˣ) {r : ℕ} (hr : Nat.card {p : W.Vertex × Fin N × Fin N // p.2 ∈ E p.1} = r) :
    Nonempty ((Charts.closedPart F O (nonzeroPart hE k) true).obj
        ((Charts.closedPart F O (nonzeroPart hE' k) false).obj ((Plus.singleFunctor _ 0).obj
          (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) ∅))) ≅
      ((Charts.closedPart F O (nonzeroPart (hE.union hE') k) false).obj
        ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O)
          (scalarAut _ (q ^ r * u)) ∅)))⟦(0 - 2 * r : ℤ)⟧) := by
  subst hr
  let c (p : {p : W.Vertex × Fin N × Fin N // p.2 ∈ E p.1}) := W.entryFunction k p.1.1 p.1.2
  have h₁ : Set.range c = W.entryFunctions k E := by
    ext s
    constructor
    · rintro ⟨⟨⟨a, p⟩, hp⟩, rfl⟩
      exact ⟨a, p, hp, rfl⟩
    · rintro ⟨a, p, hp, rfl⟩
      exact ⟨⟨(a, p), hp⟩, rfl⟩
  have h₂ : W.entryFunctions k E' ∪ Set.range c = W.entryFunctions k fun a ↦ E a ∪ E' a := by
    rw [h₁]
    ext s
    constructor
    · rintro (⟨a, p, hp, rfl⟩ | ⟨a, p, hp, rfl⟩)
      exacts [⟨a, p, .inr hp, rfl⟩, ⟨a, p, .inl hp, rfl⟩]
    · rintro ⟨a, p, hp | hp, rfl⟩
      exacts [.inr ⟨a, p, hp, rfl⟩, .inl ⟨a, p, hp, rfl⟩]
  exact nonempty_closedPart_closedPart_iso (W.isConnectedCover_fromSpace k F)
    (haveFreeValues_entryFunction h hv) (h₁ ▸ isComplement_nonzeroPart hE)
      (h₂ ▸ isComplement_nonzeroPart (hE.union hE')) hq u (isComplement_nonzeroPart hE')

end WebsterWilliamson.Web
