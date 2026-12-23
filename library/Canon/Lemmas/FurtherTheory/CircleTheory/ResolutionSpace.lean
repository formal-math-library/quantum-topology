/-
The resolutions of a tangle without end points as tensor powers of the algebra of a circle.
-/
import Canon.Khovanov.ArcAlgebra.Bimodule
import Canon.Khovanov.ArcAlgebra.CircleTheory

/-!
# Resolutions without end points

Without end points there is one matching below and one above, so the generators of a resolution
are the labellings of its circles and its group is the tensor power of the algebra of a circle,
with the same degrees.

## Main results

* `FurtherTheory.CircleTheory.exists_resolution_equiv`: the graded group of a resolution.
-/

open scoped TensorProduct DualNumber
open TangleB KhovanovArc

noncomputable section

namespace FurtherTheory.CircleTheory

/-- There is at most one matching of no points. -/
theorem matching_zero_eq (a b : Matching 0) : a = b :=
  Subtype.ext (funext fun p => p.elim (fun i => i.elim0) fun i => i.elim0)

/-- The generators of a resolution without end points are the labellings of the circles of any one
of its closures. -/
theorem bijective_generator (D : PD (2 * 0) (2 * 0)) (s : D.State) (a c : Matching 0) :
    Function.Bijective fun ℓ : Circle D s a c → Bool => (⟨(a, c), ℓ⟩ : Generator D s) := by
  refine ⟨fun ℓ ℓ' h => eq_of_heq (Sigma.mk.inj h).2, fun v => ?_⟩
  obtain ⟨⟨a', c'⟩, ℓ⟩ := v
  obtain rfl := matching_zero_eq a' a
  obtain rfl := matching_zero_eq c' c
  exact ⟨ℓ, rfl⟩

/-- The number of circles with `X` less the number with `1` is the sum of the degrees of the
labels. -/
theorem sum_generatorDegree {C : Type} [Fintype C] (ℓ : C → Bool) :
    ∑ i, generatorDegree (ℓ i) = ((Finset.univ.filter fun i => ℓ i = true).card : ℤ) -
      (Finset.univ.filter fun i => ℓ i = false).card := by
  rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by cases ℓ i <;> simp [generatorDegree]

/-- The group of a resolution without end points is the group that the theory gives to its
circles, with its degrees. -/
theorem exists_resolution_equiv (D : PD (2 * 0) (2 * 0)) (s : D.State) (a c : Matching 0) :
    ∃ e : (resolutionBimodule D s).carrier ≃+ (space (Circle D s a c)).carrier,
      ∀ (z : ℤ) (x : (resolutionBimodule D s).carrier),
        x ∈ (resolutionBimodule D s).deg z ↔ e x ∈ (space (Circle D s a c)).part z := by
  let g : (Circle D s a c → Bool) ≃ Generator D s :=
    Equiv.ofBijective _ (bijective_generator D s a c)
  let f : (Generator D s → ℤ) ≃ₗ[ℤ] (⨂[ℤ] _ : Circle D s a c, ℤ[ε]) :=
    (LinearEquiv.funCongrLeft ℤ ℤ g).trans (labelEquiv _).symm
  have hf : ∀ (x : Generator D s → ℤ) ℓ, labelEquiv _ (f x) ℓ = x (g ℓ) := fun x ℓ => by
    rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rfl
  have hdeg : ∀ ℓ, ∑ i, generatorDegree (ℓ i) = (g ℓ).degree := fun ℓ => by
    rw [sum_generatorDegree]
    rw [show g ℓ = (⟨(a, c), ℓ⟩ : Generator D s) from rfl]
    simp [Generator.degree]
  refine ⟨f.toAddEquiv, fun z (x : Generator D s → ℤ) => ?_⟩
  refine Iff.trans ?_ (mem_span_homogeneous_iff generatorDegree z (f x)).symm
  simp only [hf, hdeg]
  exact ⟨fun h ℓ hℓ => h _ hℓ, fun h v hv => by
    obtain ⟨ℓ, rfl⟩ := g.surjective v
    exact h ℓ hv⟩

end FurtherTheory.CircleTheory
