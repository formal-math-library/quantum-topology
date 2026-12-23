/-
The Crane–Yetter state sums of graded lines on the complex projective plane.
-/
import Canon.Lemmas.FurtherTheory.CraneYetter.ClosedManifolds
import Canon.Lemmas.FurtherTheory.CraneYetter.ProjectivePlaneSquares
import Canon.Lemmas.SingularCohomology.Zero
import Canon.Lemmas.TensorCat.VecG.GaussSum

/-!
# The state sums of the complex projective plane

For the graded vector spaces of a finite abelian group whose braiding is a bicharacter, every
triangulation of the complex projective plane has the state sum `N * p₊` and, with the reversed
orientation, `N * p₋`: the dimension times the Gauss sum of the twist or of its inverse.

## Main results

* `FurtherTheory.LineStateSum.eq_premodularDim_mul_gaussSum`
* `FurtherTheory.LineStateSum.eq_premodularDim_mul_gaussSum_neg`
-/

universe u

open CategoryTheory Module groupCohomology groupCohomology.mulAbelianCocycles₃ Kirby
open TensorCat TensorCat.VecG AlgebraicTopology CraneYetter
open scoped Manifold

namespace FurtherTheory.LineStateSum

variable {k : Type u} [Field k] {A : Type} [AddCommGroup A] [Finite A]
  {ζ : mulAbelianCocycles₃ (Multiplicative A) kˣ} {o : Manifold.Orientation (𝓡 4) ProjectivePlane}
  {T : TriangulationB ProjectivePlane} {s : k}

/-- The state sum of the projective plane, when the square of a class of value `a` takes the value
`ε * (a, a)` on a fundamental cycle. -/
theorem eq_premodularDim_mul_gaussSum_aux (hζ : ∀ a b c, ζ.1.1 a b c = 1)
    (h : IsStateSum k (twist ζ) ProjectivePlane o T s) {c : singularChain ProjectivePlane 4}
    (hc : Manifold.IsFundamentalCycle o c) (ε : ℤˣ)
    {v : singularCohomologyB ℤ ProjectivePlane A 2 ≃ A}
    (hv : ∀ φ : singularCocyclesB ℤ ProjectivePlane A 2,
      Finsupp.linearCombination ℤ (cochainCup (braidPairing hζ) 2 2 φ.1 φ.1) c =
        (ε : ℤ) • braidPairing hζ (v (Submodule.Quotient.mk φ)) (v (Submodule.Quotient.mk φ))) :
    s = premodularDim k (twist ζ) * gaussSum k (twist ζ) ε := by
  have := ProjectivePlaneSquare.simplyConnectedSpace
  have := subsingleton_singularCohomology_one (R := ℤ) (X := ProjectivePlane) (A := A)
  have := Fintype.ofFinite A
  rw [eq_finsum_cohomology (Q := fun x => Additive.toMul ((ε : ℤ) • braidPairing hζ (v x) (v x)))
      hζ h hc fun φ => (hv φ).symm,
    Nat.card_congr (singularCohomologyZeroEquivOfPathConnected _ _ _).toEquiv,
    Nat.card_unique (α := singularCohomologyB ℤ ProjectivePlane A 1), Nat.cast_one, div_one,
    premodularDim_twist, gaussSum_twist, Nat.card_congr (Multiplicative.toAdd (α := A)),
    finsum_comp_equiv (f := fun a => ((Additive.toMul ((ε : ℤ) • braidPairing hζ a a) : kˣ) : k)) v,
    finsum_eq_sum_of_fintype, ← Equiv.sum_comp (Multiplicative.toAdd (α := A))]
  exact congrArg _ (Finset.sum_congr rfl fun a _ => Units.val_zpow_eq_zpow_val _ _)

/-- **The state sum of the complex projective plane** for graded lines is the dimension times the
Gauss sum. -/
theorem eq_premodularDim_mul_gaussSum (hζ : ∀ a b c, ζ.1.1 a b c = 1)
    (h : IsStateSum k (twist ζ) ProjectivePlane ProjectivePlane.orientation T s) :
    s = premodularDim k (twist ζ) * gaussSum k (twist ζ) 1 := by
  obtain ⟨c, hc⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace ProjectivePlane.orientation
    (n := 4) finrank_euclideanSpace_fin
  obtain ⟨v, hv⟩ := ProjectivePlaneSquare.exists_lineValue A
  exact eq_premodularDim_mul_gaussSum_aux hζ h hc 1 fun φ =>
    (hv c hc (braidPairing hζ) φ).trans (one_smul ℤ _).symm

/-- With the reversed orientation the state sum of the complex projective plane is the dimension
times the Gauss sum of the inverse twist. -/
theorem eq_premodularDim_mul_gaussSum_neg (hζ : ∀ a b c, ζ.1.1 a b c = 1)
    (h : IsStateSum k (twist ζ) ProjectivePlane (-ProjectivePlane.orientation) T s) :
    s = premodularDim k (twist ζ) * gaussSum k (twist ζ) (-1) := by
  obtain ⟨c, hc⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace ProjectivePlane.orientation
    (n := 4) finrank_euclideanSpace_fin
  obtain ⟨v, hv⟩ := ProjectivePlaneSquare.exists_lineValue A
  refine eq_premodularDim_mul_gaussSum_aux hζ h hc.neg (-1) (v := v) fun φ => ?_
  rw [map_neg, hv c hc (braidPairing hζ) φ, Units.val_neg, Units.val_one, neg_one_smul]

end FurtherTheory.LineStateSum
