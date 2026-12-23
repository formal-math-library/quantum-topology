/-
Homotopy classes of maps of a smoothing stacked with an invertible complex.
-/
import Canon.Lemmas.FoamCategories.Kirby.WhiskerBijective

/-!
# Maps of blocks

A block of a movie is, up to homotopy, one shifted smoothing stacked with a word of crossings.
If the morphisms between two shifted smoothings are the multiples of one morphism, in one way,
then so are the homotopy classes of chain maps between the blocks.

## Main results

* `FoamCat.exists_eq_map_stackAbove_smul`: spanning.
* `FoamCat.eq_zero_of_map_stackAbove_smul`: freeness.
-/

open CategoryTheory Limits BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {a b c : ℕ}

/-- One summand, as a complex that can be stacked. -/
abbrev summandKom {n : ℕ} (r : ℤ) (P : ShiftedDotted k n) : TangleKom k n :=
  ⟨oneSummand _ r P, boundedAbove_oneSummand _ _⟩

/-- Stacking with the identity of a complex keeps the zero map. -/
theorem map_stackHom_zero_right (C : TangleKom k (b + c)) {X X' : TangleKom k (a + b)} :
    toHtpy.map (stackHom (Y := X) (Y' := X') (𝟙 C.1) 0) = 0 := by
  rw [← zero_smul k (0 : X.1 ⟶ X'.1), stackHom_smul_right, zero_smul, Functor.map_zero]

section Above

variable (C : TangleKom k (b + c)) (C' : TangleKom k (c + b))
  (e : HomotopyEquiv (C'.stack C).1 (straightKom k b).1)
  {P P' : ShiftedDotted k (a + b)} {D : P ⟶ P'} (r : ℤ)

include e

/-- **Spanning**: every class of maps of smoothings below an invertible complex is a multiple
of the class of the generator. -/
theorem exists_eq_map_stackAbove_smul (e' : HomotopyEquiv (C.stack C').1 (straightKom k c).1)
    (hD : ∀ φ : P ⟶ P', ∃ s : k, φ = s • D)
    (g : toHtpy.obj (C.stack (summandKom r P)).1 ⟶ toHtpy.obj (C.stack (summandKom r P')).1) :
    ∃ s : k, g = toHtpy.map
      (stackHom (Y := summandKom r P) (Y' := summandKom r P') (𝟙 C.1)
        (oneSummandHom r (s • D))) := by
  obtain ⟨f, hf, -⟩ := stackAbove_bijective C C' e e'
    (X := summandKom r P) (X' := summandKom r P') g
  obtain ⟨φ, hφ⟩ := (map_oneSummandHom_bijective r).2 (toHtpy.map f)
  obtain ⟨s, rfl⟩ := hD φ
  exact ⟨s, hf.symm.trans (map_stackHom_congr rfl hφ.symm)⟩

/-- **Freeness**: no nonzero multiple of the generator dies below an invertible complex. -/
theorem eq_zero_of_map_stackAbove_smul (hD : ∀ s : k, s • D = 0 → s = 0) {s : k}
    (h : toHtpy.map (stackHom (Y := summandKom r P) (Y' := summandKom r P') (𝟙 C.1)
      (oneSummandHom r (s • D))) = 0) : s = 0 := by
  refine hD s ((map_oneSummandHom_bijective r).1 ?_)
  refine (stackAbove_injective C C' e (X := summandKom r P) (X' := summandKom r P') (f' := 0)
    (h.trans (map_stackHom_zero_right C).symm)).trans ?_
  exact congrArg toHtpy.map (HomologicalComplex.hom_ext _ _ fun _ => rfl)

end Above

end FoamCat
