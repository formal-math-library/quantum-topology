import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.LetterMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.TwistedSections
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.WebPurity

/-!
# The sections for the levels of letters

The pieces of the weight filtration are direct images of sections that are restricted to a closed
substack for some letters, and have support in a closed substack for the other ones. By purity, they
are the sections that are restricted to the closed substack for all letters, with a twist and a
shift.

## Main results

* `WebsterWilliamson.Web.natCard_kernelEntries`: the number of the entries in the first columns of
  square blocks.
* `FurtherNotions.WebsterWilliamson.nonempty_sections_constantTwist_iso`: the sections for all levels.
-/

open CategoryTheory DerivedCategory Functor WebsterWilliamson QuotientStack Web
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

variable {N : ℕ} {W : Web N} {ι : Type} {m : ι → ℕ} {κ : ∀ t, W.Corner (m t)}
  (hκ : Function.Injective fun t ↦ W.right (κ t).vertex)

namespace WebsterWilliamson.Web

include hκ in
/-- The entries in the first columns of different square blocks are different. -/
theorem disjoint_kernelEntries {I J : ι → ℕ} (h : ∀ t, I t = 0 ∨ J t = 0) (a : W.Vertex) :
    Disjoint (kernelEntries κ I a) (kernelEntries κ J a) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, rfl, -, j, hj, -⟩ ⟨t', ht', -, j', hj', -⟩
  obtain rfl := hκ (congrArg W.right ht')
  obtain h | h := h t' <;> lia

/-- The entries in the first columns, for the letters of two families. -/
theorem kernelEntries_union {I J L : ι → ℕ} (h : ∀ t, I t = 0 ∧ J t = L t ∨ I t = L t ∧ J t = 0)
    (a : W.Vertex) : kernelEntries κ I a ∪ kernelEntries κ J a = kernelEntries κ L a := by
  ext p
  constructor
  · rintro (⟨t, ht, hi, j, hj, hp⟩ | ⟨t, ht, hi, j, hj, hp⟩) <;>
      exact ⟨t, ht, hi, j, by obtain h | h := h t <;> lia, hp⟩
  · rintro ⟨t, ht, hi, j, hj, hp⟩
    obtain h | h := h t
    · exact .inr ⟨t, ht, hi, j, by lia, hp⟩
    · exact .inl ⟨t, ht, hi, j, by lia, hp⟩

include hκ in
/-- The number of the entries in the first columns of square blocks. -/
theorem natCard_kernelEntries [Fintype ι] {J : ι → ℕ} (hJ : ∀ t, J t ≤ m t) :
    Nat.card {p : W.Vertex × Fin N × Fin N // p.2 ∈ kernelEntries κ J p.1} = ∑ t, m t * J t := by
  let f (x : Σ t, Fin (m t) × Fin (J t)) :
      {p : W.Vertex × Fin N × Fin N // p.2 ∈ kernelEntries κ J p.1} :=
    ⟨((κ x.1).vertex, (κ x.1).row x.2.1, (κ x.1).col (Fin.castLE (hJ x.1) x.2.2)),
      x.1, rfl, ⟨_, rfl⟩, _, x.2.2.2, rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨t, i, j⟩ ⟨t', i', j'⟩ h
      obtain rfl : t = t' := hκ (congrArg W.right congr($(h).1.1))
      obtain rfl := (κ t).row.injective congr($(h).1.2.1)
      obtain rfl := Fin.castLE_injective (hJ t) ((κ t).col.injective congr($(h).1.2.2))
      rfl
    · rintro ⟨p, t, h, ⟨i, hi⟩, j, hj, hj'⟩
      exact ⟨⟨t, i, j, hj⟩, Subtype.ext (Prod.ext h (Prod.ext hi hj'))⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  simp

end WebsterWilliamson.Web

namespace FurtherNotions.WebsterWilliamson

open Charts

/-- Functors that commute with shifts. -/
theorem nonempty_comp_shift_iso {C : Type*} [Category* C] [HasShift C ℤ] (A B G : C ⥤ C)
    [A.CommShift ℤ] [B.CommShift ℤ] [G.CommShift ℤ] {X Y : C} {a b c : ℤ} (h : a + b = c)
    (e : B.obj (A.obj X) ≅ (G.obj Y)⟦a⟧) :
    Nonempty ((A ⋙ B).obj (X⟦b⟧) ≅ G.obj (Y⟦c⟧)) :=
  ⟨((A ⋙ B).commShiftIso b).app X ≪≫ (shiftFunctor C b).mapIso e ≪≫
    (shiftFunctorAdd' C a b c h).symm.app _ ≪≫ (G.commShiftIso c).symm.app Y⟩

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]

/-- Purity for the entries of the matrices of a web, with names for the union of the entries and for
the sheaves. -/
theorem nonempty_closedPart_iso_of_eq {V : Web N} [Finite V.Vertex] [Finite V.Edge]
    {E E' E'' : V.Vertex → Set (Fin N × Fin N)} (hE : V.IsBlockUnion E) (hE' : V.IsBlockUnion E')
    (hE'' : V.IsBlockUnion E'') (h : ∀ a, E a ∪ E' a = E'' a) (h' : ∀ a, Disjoint (E a) (E' a))
    (hv : ∀ a, ∀ p ∈ E a, V.vertex a p.1 = V.vertex a p.2) {r : ℕ}
    (hr : Nat.card {p : V.Vertex × Fin N × Fin N // p.2 ∈ E p.1} = r)
    {X Y : WeilSheaf (V.stack k) F ℤ_[ℓ]} {b c : ℤ} (hX : X = constantSheaf F ℓ ∅ b)
    (hY : Y = constantSheaf F ℓ ∅ c) (hb : c + r = b) :
    Nonempty ((closedPart F ℤ_[ℓ] (nonzeroPart hE k) true).obj
        ((closedPart F ℤ_[ℓ] (nonzeroPart hE' k) false).obj ((Plus.singleFunctor _ 0).obj X)) ≅
      ((closedPart F ℤ_[ℓ] (nonzeroPart hE'' k) false).obj
        ((Plus.singleFunctor _ 0).obj Y))⟦(0 - 2 * r : ℤ)⟧) := by
  obtain rfl : (fun a ↦ E a ∪ E' a) = E'' := funext h
  obtain rfl : hE.union hE' = hE'' := rfl
  let q : ℤ_[ℓ]ˣ := (isUnit_natCard k ℓ).unit
  have h₁ : q ^ (-c) = q ^ r * q ^ (-b) := by
    rw [← zpow_natCast, ← zpow_add, ← hb, neg_add_rev, add_neg_cancel_left]
  replace hX : X = locallyConstantSheaf F (adicQuotients ℓ ℤ_[ℓ]) (scalarAut _ (q ^ (-b))) ∅ := hX
  replace hY : Y = locallyConstantSheaf F (adicQuotients ℓ ℤ_[ℓ])
    (scalarAut _ (q ^ r * q ^ (-b))) ∅ := h₁ ▸ hY
  subst hX hY
  exact nonempty_closedPart_nonzeroPart_iso (F := F) (ℓ := ℓ) hE hE' h' hv (q := q) rfl
    (q ^ (-b)) hr

variable [Fintype ι] {σ : ι → ℤˣ} {A : ι → ℕ} [Finite W.Vertex] [Finite W.Edge]

/-- **The sections for all levels** are restrictions to the closed substack where the first columns
of all letters vanish. -/
theorem nonempty_sections_constantTwist_iso (hA : ∀ t, A t ≤ m t)
    {E : (kernelWeb κ A).Vertex → Set (Fin N × Fin N)} (hE : (kernelWeb κ A).IsBlockUnion E)
    (h : ∀ a, E a = kernelEntries κ A a) {U : OpenPart ((kernelWeb κ A).stack k)}
    (hU : U = nonzeroPart hE k) {r : ℕ} (hr : ∑ t, m t * {t | σ t = -1}.indicator A t = r) {b c : ℤ}
    (hb : c + r = b) :
    Nonempty (((kernelOver k hκ σ A).sections F ℓ).obj (constantTwist F ℓ _ b) ≅
      (closedPart F ℤ_[ℓ] U false).obj (constantTwist F ℓ _ c)) := by
  subst hU
  have : Finite (kernelWeb κ A).Vertex := ‹Finite W.Vertex›
  have : Finite (kernelWeb κ A).Edge := ‹Finite W.Edge›
  have h₁ (t) : {t | σ t = -1}.indicator A t = 0 ∧ {t | σ t = 1}.indicator A t = A t ∨
      {t | σ t = -1}.indicator A t = A t ∧ {t | σ t = 1}.indicator A t = 0 := by
    obtain h | h := Int.units_eq_one_or (σ t) <;> simp [Set.indicator, h]
  have hI (s : ℤˣ) := isBlockUnion_kernelEntries_of_eq_or A hκ (J := {t | σ t = s}.indicator A)
    fun t ↦ Set.indicator_eq_zero_or_self _ _ t
  obtain ⟨e⟩ := nonempty_closedPart_iso_of_eq (V := kernelWeb κ A) (k := k) (F := F) (ℓ := ℓ)
    (hI (-1)) (hI 1) hE (fun a ↦ (kernelEntries_union (κ := κ) h₁ a).trans (h a).symm)
    (fun a ↦ disjoint_kernelEntries hκ (fun t ↦ (h₁ t).imp And.left And.right) a) (by
      rintro _ p ⟨t, rfl, ⟨i, hi⟩, j, -, hj⟩
      exact hi ▸ hj ▸ (κ t).vertex_eq i j)
    ((natCard_kernelEntries hκ fun t ↦ (Set.indicator_le_self _ _ t).trans (hA t)).trans hr)
    rfl rfl hb
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F ℤ_[ℓ] (nonzeroPart (hI (-1)) k) true
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F ℤ_[ℓ] (nonzeroPart (hI 1) k) false
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F ℤ_[ℓ] (nonzeroPart hE k) false
  exact nonempty_comp_shift_iso (closedPart F ℤ_[ℓ] (nonzeroPart (hI 1) k) false)
    (closedPart F ℤ_[ℓ] (nonzeroPart (hI (-1)) k) true)
    (closedPart F ℤ_[ℓ] (nonzeroPart hE k) false) (by lia) e

end FurtherNotions.WebsterWilliamson
