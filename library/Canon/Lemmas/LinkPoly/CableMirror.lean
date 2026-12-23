/-
Cables and multi-brackets of the mirror image of a link diagram.
-/
import Canon.Lemmas.Diagram.Cable
import Canon.Lemmas.Diagram.Resolve
import Canon.Lemmas.LinkPoly.Iso
import Canon.Lemmas.LinkPoly.MultiBracket
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Cables and multi-brackets of the mirror image

The mirror image of a diagram has the arcs and the components of the diagram, so its cables are
the mirror images of the cables of the diagram.  Hence the Kauffman multi-bracket of the mirror
image at `A` is the multi-bracket of the diagram at `A⁻¹`, and the expression that defines the
coloured Jones polynomials, written out, changes by `A ↦ A⁻¹`.

## Main results

* `Diagram.PD.cable_mirror`: the cable of the mirror image is the mirror image of the cable.
* `LinkPoly.multiBracketAt_mirror`: the multi-bracket of the mirror image at `A` is the
  multi-bracket at `A⁻¹`.
* `LinkPoly.coloredJonesSum_mirror`, `LinkPoly.coloredJonesSum_unit_T_mirror`: the coloured Jones
  expression of the mirror image, at a unit of a commutative ring and for Laurent polynomials.
-/

/-! ### The cable of the mirror image -/

namespace Diagram

namespace PD

/-- The numbers of copies of the strands are the same for a diagram and its mirror image. -/
theorem mirror_strandMult (D : PD) (m : D.Component → ℕ) :
    D.mirror.strandMult m = D.strandMult m := rfl

/-- The search for the next crossing kept in a cable is the same for a diagram and its mirror
image. -/
theorem mirror_nextInCableAux (D : PD) (m : D.Component → ℕ) (f : ℕ) :
    ∀ d : D.Dart, D.mirror.nextInCableAux m f d = D.nextInCableAux m f d := by
  induction f with
  | zero => intro d; rfl
  | succ f ih =>
    intro d
    show (if D.InCable m (D.edge d).1 then D.edge d
      else D.mirror.nextInCableAux m f (D.opp (D.edge d))) =
      (if D.InCable m (D.edge d).1 then D.edge d else D.nextInCableAux m f (D.opp (D.edge d)))
    rw [ih]

/-- The next crossing kept in a cable along a strand is the same for a diagram and its mirror
image. -/
theorem mirror_nextInCable (D : PD) (m : D.Component → ℕ) :
    D.mirror.nextInCable m = D.nextInCable m :=
  funext fun d => D.mirror_nextInCableAux m (4 * D.numCrossings) d

/-- The darts on the sides of the grids of a cable are the same for a diagram and its mirror
image. -/
theorem mirror_cableEntry (D : PD) (m : D.Component → ℕ) :
    D.mirror.cableEntry m = D.cableEntry m := rfl

/-- The arcs leaving the grids of a cable are the same for a diagram and its mirror image. -/
theorem mirror_cableExit (D : PD) (m : D.Component → ℕ) :
    D.mirror.cableExit m = D.cableExit m := by
  funext d p
  unfold cableExit
  rw [mirror_cableEntry, mirror_nextInCable, mirror_strandMult]

/-- The arcs of a cable are the same for a diagram and its mirror image. -/
theorem mirror_cableEdge (D : PD) (m : D.Component → ℕ) :
    D.mirror.cableEdge m = D.cableEdge m := by
  funext x
  unfold cableEdge
  rw [mirror_cableExit, mirror_strandMult]
  rfl

/-- The numbering of the crossings of a cable is the same for a diagram and its mirror image. -/
theorem mirror_cableCode (D : PD) (m : D.Component → ℕ) :
    D.mirror.cableCode m = D.cableCode m := rfl

/-- The triples of the crossings of a cable are the same for a diagram and its mirror image. -/
theorem mirror_cableTriple (D : PD) (m : D.Component → ℕ) :
    D.mirror.cableTriple m = D.cableTriple m := by
  funext x
  unfold cableTriple
  rw [mirror_cableCode]
  rfl

/-- The numbers of the crossings of a cable are the same for a diagram and its mirror image. -/
theorem mirror_cableLabel (D : PD) (m : D.Component → ℕ) :
    D.mirror.cableLabel m = D.cableLabel m := by
  funext x₀ t
  unfold cableLabel
  rw [mirror_cableCode]
  rfl

/-- A sum over a finite type of values that are kept or replaced by zero does not depend on the
enumeration of the type nor on how the conditions are decided. -/
theorem sum_ite_congr_inst {α : Type*} (inst₁ inst₂ : Fintype α) (p q : α → Prop)
    (d₁ : DecidablePred p) (d₂ : DecidablePred q) (f : α → ℕ) (h : ∀ i, p i ↔ q i) :
    (@Finset.sum α ℕ _ (@Finset.univ α inst₁) fun i => @ite ℕ (p i) (d₁ i) (f i) 0) =
      @Finset.sum α ℕ _ (@Finset.univ α inst₂) fun i => @ite ℕ (q i) (d₂ i) (f i) 0 := by
  have hi : inst₁ = inst₂ := Subsingleton.elim _ _
  subst hi
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hp : p i
  · rw [if_pos hp, if_pos ((h i).1 hp)]
  · rw [if_neg hp, if_neg fun hq => hp ((h i).2 hq)]

/-- The cable of the mirror image is the mirror image of the cable. -/
theorem cable_mirror (D : PD) (m : D.Component → ℕ) :
    D.mirror.cable m = (D.cable m).mirror := by
  refine mk_eq_mk ?_ ?_ ?_ _ _ _ _ _ _
  · have h : D.mirror.cableArc m = D.cableArc m := by
      show (fun d : Fin (∑ c : D.Crossing, D.strandMult m (c, 1) * D.strandMult m (c, 0)) ×
          ZMod 4 => (D.mirror.cableLabel m d.1
          (D.mirror.cableEdge m (D.mirror.cableTriple m d.1, d.2)).1,
        (D.mirror.cableEdge m (D.mirror.cableTriple m d.1, d.2)).2)) =
        fun d => (D.cableLabel m d.1 (D.cableEdge m (D.cableTriple m d.1, d.2)).1,
        (D.cableEdge m (D.cableTriple m d.1, d.2)).2)
      rw [mirror_cableLabel, mirror_cableEdge, mirror_cableTriple]
      rfl
    exact (D.mirror.cable_edge m).trans (h.trans (D.cable_edge m).symm)
  · show (fun d : Fin (∑ c : D.Crossing, D.strandMult m (c, 1) * D.strandMult m (c, 0)) ×
        ZMod 4 => !D.isOver ((D.mirror.cableTriple m d.1).1, d.2)) =
      fun d => !D.isOver ((D.cableTriple m d.1).1, d.2)
    rw [mirror_cableTriple]
  · exact sum_ite_congr_inst _ _ _ _ _ _ m fun i => Iff.rfl

end PD

end Diagram

namespace LinkPoly

open Diagram LaurentPolynomial Polynomial

variable {R : Type*} [CommRing R]

/-! ### The multi-bracket of the mirror image -/

/-- The sum defining a multi-bracket does not depend on the enumeration of the components nor on
how their equality is decided. -/
theorem sum_piFinset_prod_coeff_mul_congr_inst {ι R : Type*} [CommRing R] (i₁ i₂ : Fintype ι)
    (d₁ d₂ : DecidableEq ι) (p : ι → Polynomial R) (f g : (ι → ℕ) → R) (h : ∀ m, f m = g m) :
    (∑ m ∈ @Fintype.piFinset ι d₁ i₁ _ (fun i => (p i).support),
      (@Finset.prod ι R _ (@Finset.univ ι i₁) fun i => (p i).coeff (m i)) * f m) =
      ∑ m ∈ @Fintype.piFinset ι d₂ i₂ _ (fun i => (p i).support),
        (@Finset.prod ι R _ (@Finset.univ ι i₂) fun i => (p i).coeff (m i)) * g m := by
  have hi : i₁ = i₂ := Subsingleton.elim _ _
  have hd : d₁ = d₂ := Subsingleton.elim _ _
  subst hi hd
  exact Finset.sum_congr rfl fun m _ => by rw [h]

/-- The multi-bracket of the mirror image of a diagram at `A` is the multi-bracket of the diagram
at `A⁻¹`. -/
theorem multiBracketAt_mirror {R : Type*} [CommRing R] (A : Rˣ) (D : PD)
    (p : D.Component → Polynomial R) :
    multiBracketAt A D.mirror p = multiBracketAt A⁻¹ D p := by
  unfold multiBracketAt
  exact sum_piFinset_prod_coeff_mul_congr_inst _ _ _ _ p _ _ fun m => by
    rw [D.cable_mirror, bracketAt_mirror]

/-! ### The coloured Jones expression of the mirror image -/

/-- The coloured Jones expression of the mirror image at `A`, written out, is the expression of
the diagram at `A⁻¹`: the orientation of the mirror image has the directions of the orientation
of the diagram, so the writhe changes its sign. -/
theorem coloredJonesSum_mirror (A : Rˣ) (D : PD) (o : D.Orientation) (o' : D.mirror.Orientation)
    (h : o'.out = o.out) (n : ℕ) :
    ((((-1 : Rˣ) ^ (n - 1) * A⁻¹ ^ (n ^ 2 - 1)) ^ D.mirror.writhe o' : Rˣ) : R) *
        (-1) ^ ((n - 1) * Fintype.card D.mirror.Component) *
        multiBracketAt A D.mirror (fun _ => Chebyshev.S R ((n : ℤ) - 1)) =
      ((((-1 : Rˣ) ^ (n - 1) * (A⁻¹)⁻¹ ^ (n ^ 2 - 1)) ^ D.writhe o : Rˣ) : R) *
        (-1) ^ ((n - 1) * Fintype.card D.Component) *
        multiBracketAt A⁻¹ D (fun _ => Chebyshev.S R ((n : ℤ) - 1)) := by
  have hk : Fintype.card D.mirror.Component = Fintype.card D.Component :=
    Fintype.card_congr (Equiv.refl _)
  have hu : ((-1 : Rˣ) ^ (n - 1) * A⁻¹ ^ (n ^ 2 - 1)) ^ (-D.writhe o) =
      ((-1 : Rˣ) ^ (n - 1) * (A⁻¹)⁻¹ ^ (n ^ 2 - 1)) ^ D.writhe o := by
    rw [zpow_neg, ← inv_zpow, mul_inv, ← inv_pow, ← inv_pow, inv_neg_one]
  rw [D.mirror_writhe o o' h, hk, hu]
  exact congrArg _ (multiBracketAt_mirror A D _)

/-- The coloured Jones expression of the mirror image in the ring of Laurent polynomials, written
out, is the image of the expression of the diagram under `A ↦ A⁻¹`. -/
theorem coloredJonesSum_unit_T_mirror (D : PD) (o : D.Orientation) (o' : D.mirror.Orientation)
    (h : o'.out = o.out) (n : ℕ) :
    ((((-1 : ℤ[T;T⁻¹]ˣ) ^ (n - 1) * (isUnit_T (R := ℤ) 1).unit⁻¹ ^ (n ^ 2 - 1)) ^
          D.mirror.writhe o' : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        (-1) ^ ((n - 1) * Fintype.card D.mirror.Component) *
        multiBracketAt (isUnit_T (R := ℤ) 1).unit D.mirror
          (fun _ => Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1)) =
      invert (((((-1 : ℤ[T;T⁻¹]ˣ) ^ (n - 1) * (isUnit_T (R := ℤ) 1).unit⁻¹ ^ (n ^ 2 - 1)) ^
          D.writhe o : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        (-1) ^ ((n - 1) * Fintype.card D.Component) *
        multiBracketAt (isUnit_T (R := ℤ) 1).unit D
          (fun _ => Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1))) := by
  have hu : invert ((((-1 : ℤ[T;T⁻¹]ˣ) ^ (n - 1) * (isUnit_T (R := ℤ) 1).unit⁻¹ ^ (n ^ 2 - 1)) ^
      D.writhe o : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      ((((-1 : ℤ[T;T⁻¹]ˣ) ^ (n - 1) * ((isUnit_T (R := ℤ) 1).unit⁻¹)⁻¹ ^ (n ^ 2 - 1)) ^
        D.writhe o : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) := by
    have h1 := Units.coe_map ((invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹])
      (((-1 : ℤ[T;T⁻¹]ˣ) ^ (n - 1) * (isUnit_T (R := ℤ) 1).unit⁻¹ ^ (n ^ 2 - 1)) ^ D.writhe o)
    rw [map_zpow, map_mul, map_pow, map_pow, map_inv, map_invert_unit_T] at h1
    have h2 : Units.map ((invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) (-1) =
        -1 := by
      apply Units.ext
      simp
    rw [h2] at h1
    exact h1.symm
  have hm : invert (multiBracketAt (isUnit_T (R := ℤ) 1).unit D
      (fun _ => Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1))) =
      multiBracketAt (isUnit_T (R := ℤ) 1).unit⁻¹ D
        (fun _ => Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1)) := by
    have h1 := map_multiBracketAt ((invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹])
      (isUnit_T (R := ℤ) 1).unit D (fun _ => Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1))
    simp only [Chebyshev.map_S] at h1
    rw [← map_invert_unit_T]
    exact h1
  rw [coloredJonesSum_mirror _ D o o' h n, map_mul, map_mul, map_pow, map_neg, map_one, hu, hm]

end LinkPoly
