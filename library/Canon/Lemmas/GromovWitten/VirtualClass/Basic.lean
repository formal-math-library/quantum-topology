/-
The virtual class of the space of stable maps to the sphere.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Iff

/-!
# The virtual class of the space of stable maps

Near every stable map to the sphere the space of these maps is the set of zeros of a section of a
bundle over an orbifold: of the residues of polar parts on curves.  This is the obstruction theory
of the maps.  The virtual class is the linear form on the equivariant cohomology of the space which
is on all these open sets the localised Euler class of the section.  There is exactly one, and it
has the class of every other chart of the same obstruction theory.

## Main definitions

* `GromovWitten.FixedMaps.IsVirtualClass`: the virtual class.

## Main results

* `GromovWitten.FixedMaps.existsUnique_isVirtualClass`: there is exactly one.
* `GromovWitten.FixedMaps.isVirtualClass_iff_hasClass`: it has the class of every chart.
* `GromovWitten.FixedMaps.isVirtualClass_iff_eval₂_eq`: the virtual localisation formula.
-/

open AlgebraicTopology GromovWitten.TorusKnotBrane StableMappingClass.Recon
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] nonzeroSeqAction

variable {g d r : ℕ}

/-- The parameter in the equivariant cohomology of the space of stable maps. -/
def mapParameter (hd : 0 < d) : MapCohomology g d :=
  have := StableMap.continuousSMul (g := g) (n := 0) hd
  borelParameter _

/-- The **virtual class** of the space of stable maps `f : C → ℙ¹` of genus `g` and degree `d`: the
class of the obstruction theory of the maps on the whole space.  It is a linear form `c` on the
equivariant cohomology, with values in the Laurent polynomials in the parameter `T` as in the
localised equivariant theory.  It respects the parameter, and every stable map lies in a chart whose
class it has.

A chart (`residueObstructionChart`) describes an open set of maps as the zeros of a section `s` of a
bundle `O` over an orbifold `V`: the vectors of `V` are polar parts on curves, and `s` takes their
residues with the regular differentials.  At every zero the derivative of `s` is the obstruction of
the map (`exists_obstructionSequence`).  The form `c` has the class of the chart if its value at
every class with support in this open set is the integral over `V` of the product with the pull-back
by `s` of the Thom class of `O`: the localised Euler class of `s`.

There is exactly one virtual class (`existsUnique_isVirtualClass`).  It is the virtual fundamental
class of Behrend and Fantechi, which the cycles of the normal cones define
(`isVirtualFundamentalClass_iff`).  It lowers even degrees by twice the virtual dimension
`2 g - 2 + 2 d` (`IsVirtualClass.exists_eq_C_mul_T_sub`), and it has the class of every other chart
of this obstruction theory (`isVirtualClass_iff_hasClass`).  Virtual localisation gives its values
(`isVirtualClass_iff_eval₂_eq`).  Over a general branch divisor it counts the stable maps, one over
the number of automorphisms for each (`IsVirtualClass.apply_pointClass_eq_finsum`).  The stable maps
are those of complex algebraic curves (`StableMap.exists_moduliMap`). -/
def IsVirtualClass (hd : 0 < d) (c : MapCohomology g d →ₗ[ℂ] ℂ[T;T⁻¹]) : Prop :=
  (∀ x, c (x * mapParameter hd) = LaurentPolynomial.T 1 * c x) ∧
    ∀ f, ∃ (a b e : ℕ) (Γ : FixedGraph g d 0 a b e),
      f ∈ Set.range (residueObstructionChart hd Γ).toSpace ∧
        (residueObstructionChart hd Γ).HasClass (isOrbifoldAtlas_graphAtlas Γ) c

/-- The virtual class is the form with the integrals near the fixed branch divisors as values. -/
theorem isVirtualClass_iff_hasLocalForms (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d)
    {c : MapCohomology g d →ₗ[ℂ] ℂ[T;T⁻¹]} : IsVirtualClass hd c ↔ HasLocalForms hd hr c :=
  (hasLocalForms_iff_forall_exists hd hr).symm

/-- **There is exactly one virtual class.** -/
theorem existsUnique_isVirtualClass (hd : 0 < d) :
    ∃! c : MapCohomology g d →ₗ[ℂ] ℂ[T;T⁻¹], IsVirtualClass hd c := by
  have hr : 2 * g + 2 * d - 2 + 2 = 2 * g + 2 * d := by omega
  simp_rw [isVirtualClass_iff_hasLocalForms hd hr]
  exact existsUnique_hasLocalForms hd hr

/-- **The virtual class is the class of the obstruction theory of the maps**: a linear form over the
polynomials in the parameter is the virtual class exactly when it has the class of every chart whose
deformations and obstructions have the Euler classes of this obstruction theory.  The charts cover
the whole space (`exists_forall_mem_range_toSpace`). -/
theorem isVirtualClass_iff_hasClass (hd : 0 < d) {c : MapCohomology g d →ₗ[ℂ] ℂ[T;T⁻¹]} :
    IsVirtualClass hd c ↔ (∀ x, c (x * mapParameter hd) = LaurentPolynomial.T 1 * c x) ∧
      ∀ {a b e : ℕ} (Γ : FixedGraph g d 0 a b e) (K : GraphObstructionChart hd Γ), K.IsOfMaps →
        K.HasClass (isOrbifoldAtlas_graphAtlas Γ) c := by
  have hr : 2 * g + 2 * d - 2 + 2 = 2 * g + 2 * d := by omega
  refine ⟨fun hc => ⟨hc.1, fun Γ K hK => ((isVirtualClass_iff_hasLocalForms hd hr).1 hc).hasClass
    hK⟩, fun ⟨h1, h2⟩ => ⟨h1, fun f => ?_⟩⟩
  obtain ⟨a, b, e, Γ, h⟩ := exists_forall_mem_range_toSpace hd f
  exact ⟨a, b, e, Γ, h _, h2 Γ _ (isOfMaps_residueObstructionChart hd Γ)⟩

/-- **The virtual localisation formula**: the value of the virtual class at an equivariant class `x`
is the integral over the space of fixed maps of the restriction of `x`, divided by the Euler class
of the virtual normal bundle. -/
theorem isVirtualClass_iff_eval₂_eq (hd : 0 < d) {c : MapCohomology g d →ₗ[ℂ] ℂ[T;T⁻¹]} :
    IsVirtualClass hd c ↔ ∀ x (t : ℂˣ), LaurentPolynomial.eval₂ (.id ℂ) t (c x) =
      FixedSpace.integral ((FixedSpace.restrict x).eval (algebraMap ℂ _ (t : ℂ)) *
        FixedSpace.inverseNormalClass (t : ℂ)) :=
  have hr : 2 * g + 2 * d - 2 + 2 = 2 * g + 2 * d := by omega
  (isVirtualClass_iff_hasLocalForms hd hr).trans hasLocalForms_iff_eval₂_eq

end GromovWitten.FixedMaps
