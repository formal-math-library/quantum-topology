/-
Blocks of at most one strand, and 2-morphisms moved along equalities of weights.
-/
import Canon.Lemmas.FoamCategories.Rickard.Terms

/-!
# Blocks of at most one strand

The idempotents of blocks of at most one strand are identities, and moving a 2-morphism to an
equal target weight keeps its diagram and is injective.
-/

universe u v w

open KacMoody CategoryTheory Bicategory PresentedBicategory

noncomputable section

namespace FoamCat

/-- A 2-morphism moved to another weight by an equality of weights keeps its diagram. -/
theorem conj_cell {X : Type u} {L : Type v} {G : Type w} {k : Type*} [CommRing k]
    {act : L → X → X} {reg : G → X} {dom cod : G → List L}
    {R : X → List L → List L → Set (PreCell k L G)}
    {a b d : PresentedBicategory k act reg dom cod R} {f g : a ⟶ b} {f' g' : a ⟶ d} (e : b ⟶ d)
    (p : f' = f ≫ e) (q : g ≫ e = g') {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a.as f.1 g.1) (he : e.1 = []) :
    ∃ hm', eqToHom p ≫ (cell f g m hm ▷ e) ≫ eqToHom q = cell f' g' m hm' := by
  subst p q
  refine ⟨by
    show m ∈ cells k act reg dom cod a.as (e.1 ++ f.1) (e.1 ++ g.1)
    rw [he]; exact hm, ?_⟩
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, cell_whiskerRight]
  refine cell_congr ?_
  rw [he, whisk_nil]

variable {I : Type u} {X : Type v} [AddCommGroup X]
  (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ) [Fact (IsBubbleCompatible α h Q c)]
  (i : I) (lam : X)

/-- The idempotent of a block of at most one strand is the identity. -/
theorem blockIdem_of_le_one {m : ℕ} (hm : m ≤ 1) (μ : X) (ε : ℤˣ) (u v : List (Letter I)) :
    (blockIdem k α μ ε i m u v : PreCell k (Letter I) (Gen I X (LeftGen I X))) = 1 := by
  interval_cases m <;> simp [blockIdem, longCross, stairDots]

/-- The word of an equality of weights is empty. -/
theorem U_eqToHom_val {a b : U k α h Q c} (e : a = b) : (eqToHom e).1 = [] := by
  subst e; rfl

/-- Two 2-morphisms that agree after moving them to another weight agree. -/
theorem eq_of_conj {B : Type u} [Bicategory.{w, v} B] {a b d : B} (e : b = d) {f g : a ⟶ b}
    {f' g' : a ⟶ d} (p : f' = f ≫ eqToHom e) (q : g ≫ eqToHom e = g') (η θ : f ⟶ g)
    (h : eqToHom p ≫ (η ▷ eqToHom e) ≫ eqToHom q = eqToHom p ≫ (θ ▷ eqToHom e) ≫ eqToHom q) :
    η = θ := by
  have h1 := (cancel_mono (eqToHom q)).1 ((cancel_epi (eqToHom p)).1 h)
  subst e
  exact (cancel_mono (ρ_ g).inv).1 ((cancel_epi (ρ_ f).hom).1
    ((whiskerRight_id η).symm.trans (h1.trans (whiskerRight_id θ))))

/-- A 2-morphism is zero if it is zero after moving it to another weight. -/
theorem eq_zero_of_conj {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
    {a b d : B} (e : b = d) {f g : a ⟶ b} {f' g' : a ⟶ d} (p : f' = f ≫ eqToHom e)
    (q : g ≫ eqToHom e = g') (η : f ⟶ g)
    (h0 : eqToHom p ≫ (η ▷ eqToHom e) ≫ eqToHom q = 0) : η = 0 := by
  have h1 : η ▷ eqToHom e = 0 := by
    rw [← cancel_epi (eqToHom p), ← cancel_mono (eqToHom q), Category.assoc, h0]
    simp
  subst e
  have h2 := (whiskerRight_id η).symm.trans h1
  rw [← cancel_epi (ρ_ f).hom, ← cancel_mono (ρ_ g).inv, Category.assoc, h2]
  simp
  rfl

end FoamCat

end
