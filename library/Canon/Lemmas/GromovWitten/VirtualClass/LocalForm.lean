/-
Virtual integrals over the stable maps with a fixed branch divisor.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.FixedForm
import Canon.Lemmas.GromovWitten.VirtualClass.GraphEuler

/-!
# Virtual integrals over the maps with a fixed branch divisor

Near the stable maps with a fixed branch divisor `p` the space of stable maps to the sphere is the
zero set of the residues, a section of a bundle over an orbifold.  So the product of a class `a`
with the class of `p` under the branch map has a virtual integral there: the integral of `a` over
the maps that the multiplicative group fixes, against the Euler class of the residues and the branch
points.  There is exactly one linear form on the equivariant cohomology of the space which respects
the parameter and has these values.

## Main definitions

* `GromovWitten.FixedMaps.localForm`: the integral over the maps with a fixed branch divisor.
* `GromovWitten.FixedMaps.HasLocalForms`: the linear forms with these values.

## Main results

* `GromovWitten.FixedMaps.existsUnique_hasLocalForms`: there is exactly one.
-/

open GromovWitten.TorusKnotBrane StableMappingClass.Moduli StableMappingClass.Recon
open AlgebraicTopology Polynomial
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] nonzeroSeqAction

variable {g d : ℕ}

/-- **The integral near the maps with the branch divisor** `p = j [0] + (r - j) [∞]`: the virtual
integral of the product with the class of `p` under the branch map.  Near the fixed maps with a
graph `Γ` the space is the set of zeros of the residues in the chart of `Γ`, divided by a finite
group (`exists_isOpenEmbedding_graphChart`).  There the class of `p` is that of the branch points
(`VertexChart.map_thomClass_sideForm`), and `graphEuler` is the Euler class of the residues and the
branch points (`isSidesEuler_graphModel`).  The integral is a polynomial in the parameter. -/
def localForm (hd : 0 < d) : ℕ → MapCohomology g d →ₗ[ℂ] ℂ[X] :=
  fixedForm hd fun _ _ _ Γ => (graphEuler hd Γ).map (evenRing (VertexModuli Γ)).val.toRingHom

/-- The value of the integral at a number, as a sum over the graphs. -/
theorem eval_localForm (hd : 0 < d) (j : ℕ) (x : MapCohomology g d) (t : ℂ) :
    (localForm hd j x).eval t = sumFixedGraph g d 0 fun Γ =>
      if ∑ v, branchNumber Γ (.inl v) = j then
        graphIntegral (fun v => Γ.genus v) (numPoints Γ ![])
          ((graphPullback hd Γ x).eval (algebraMap ℂ _ t) *
            ((graphEuler hd Γ).eval (algebraMap ℂ _ t)).1) / ∏ k, (Γ.degree k : ℂ)
      else 0 := by
  refine (eval_fixedForm j x t).trans (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl
    fun a _ => Finset.sum_congr rfl fun b _ =>
      congrArg (· / _) (Finset.sum_congr rfl fun Γ _ => ?_))
  refine congrArg (fun y => ite _ (graphIntegral _ _ y / _) _)
    ((eval₂_mul_noncomm _ _ fun _ => (Algebra.commutes _ _).symm).trans (congrArg (_ * ·) ?_))
  exact eval_map_apply (evenRing (VertexModuli Γ)).val.toRingHom (algebraMap ℂ _ t)

/-- The linear form `c` on the equivariant cohomology of the space of stable maps **has the
integrals near the fixed branch divisors as values**: it respects the parameter, and for a fixed
branch divisor `p` and a class `a` its value at the product of `a` with the class of `p` under the
branch map is the integral `localForm` of `a` near the maps with the branch divisor `p`. -/
def HasLocalForms {r : ℕ} (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d)
    (c : MapCohomology g d →ₗ[ℂ] ℂ[T;T⁻¹]) : Prop :=
  have := StableMap.continuousSMul (g := g) (n := 0) hd
  (∀ a, c (a * borelParameter _) = LaurentPolynomial.T 1 * c a) ∧ ∀ (j : Fin (r + 1)) a,
    c (a * ComplexCohomology.pullback (homotopyQuotientMap id (branchMap hd hr)
      (branchMap_smul hd hr)) (pointClass j)) = (localForm hd j a).toLaurent

/-- **There is exactly one form** with these values. -/
theorem existsUnique_hasLocalForms {r : ℕ} (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d) :
    ∃! c, HasLocalForms hd hr c :=
  have := StableMap.continuousSMul (g := g) (n := 0) hd
  existsUnique_fixedForm hr

end GromovWitten.FixedMaps
