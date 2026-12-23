/-
The Fox–Milnor factorisation of an Alexander polynomial, from a symmetric splitting of an
infinite cyclic covering.
-/
import Canon.Lemmas.FoxMilnor.AlexanderBridge
import Canon.Lemmas.FoxMilnor.CoverSplitCharpoly
import Canon.Lemmas.FoxMilnor.Factorisation

/-!
# The Fox–Milnor factorisation from a split infinite cyclic covering

Let `q : EY → Y` be an infinite cyclic covering of a space `Y`, with `EY` path connected and
with first integral homology finitely generated under the deck transformation.  Suppose that
`EY` is, compatibly with the deck transformations, homotopy equivalent to the intersection of
two open halves `A`, `B` of a second space `E` with an action of the integers, exchanged by a
homeomorphism `r` of `E` that commutes with the action.  Suppose further that, for rational
homology and the deck transformation `t`,

* `H₂(EY)` vanishes, and the characteristic polynomial of `t` on `H₁(EY)` is associated to
  its image under `T ↦ T⁻¹`;
* the characteristic polynomial of `t` on `H₂(E)` is associated to the image under `T ↦ T⁻¹` of
  that on `H₁(E)`.

Then every Alexander polynomial of `Y` has the form `± T ^ n * f * f(T⁻¹)` with `f(1) = ± 1`
(`FoxMilnor.exists_eq_T_mul_mul_invert_of_split_covering`).

For a slice knot, `Y` is the knot complement, `E` the infinite cyclic covering of the complement
of the double of a slice disc in the `4`-sphere, and the two displayed properties are forms of
duality for the infinite cyclic coverings of `Y` and of that complement.
-/

open CategoryTheory AlgebraicTopology SingularHomology Polynomial LaurentPolynomial

namespace FoxMilnor

variable {X Y E EY : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
  [TopologicalSpace EY] [AddAction ℤ E] [AddAction ℤ EY] {p : E → X} {q : EY → Y}

/-- **The Fox–Milnor factorisation from a split infinite cyclic covering.**  Let `q : EY → Y`
and `p : E → X` be quotient covering maps for actions of the integers, `EY` path connected with
first integral homology finitely generated under the deck transformation `y ↦ 1 +ᵥ y`.  Let `A`
and `B` be open subsets of `E` that cover `E`, are stable under `e ↦ 1 +ᵥ e`, and are exchanged
by a homeomorphism `r` of `E` commuting with `e ↦ 1 +ᵥ e`; and let `h` be a homotopy equivalence
from `EY` to `A ∩ B` commuting with the two maps `1 +ᵥ ·`.  Suppose that in rational homology
`H₂(EY)` vanishes, that `H₁(EY)`, `H₁(E)`, `H₂(E)` are finite dimensional, that the
characteristic polynomial of the deck transformation on `H₁(EY)` is associated to its image
under `T ↦ T⁻¹`, and that the characteristic polynomial on `H₂(E)` is associated to the image
under `T ↦ T⁻¹` of that on `H₁(E)`.  Then every Alexander polynomial `Δ` of `Y` is
`± T ^ n * f * f(T⁻¹)` for an integer `n` and an integral Laurent polynomial `f` with
`f(1) = ± 1`. -/
theorem exists_eq_T_mul_mul_invert_of_split_covering (hp : IsAddQuotientCoveringMap p ℤ)
    (hq : IsAddQuotientCoveringMap q ℤ) [PathConnectedSpace EY]
    (hfg : ∃ s : Finset (((singularHomologyFunctor (ModuleCat ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of EY)),
      ∀ B : AddSubgroup (((singularHomologyFunctor (ModuleCat ℤ) 1).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of EY)),
        (∀ a ∈ s, a ∈ B) →
        (∀ x, (((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
            (TopCat.ofHom ⟨fun y : EY => (1 : ℤ) +ᵥ y, hq.continuous_const_vadd 1⟩)).hom x ∈ B ↔
              x ∈ B) →
        B = ⊤)
    {A B : Set E} (hA : IsOpen A) (hB : IsOpen B) (hAB : A ∪ B = Set.univ)
    (htA : ∀ e ∈ A, (1 : ℤ) +ᵥ e ∈ A) (htB : ∀ e ∈ B, (1 : ℤ) +ᵥ e ∈ B) (r : E ≃ₜ E)
    (hr : ∀ e, r ((1 : ℤ) +ᵥ e) = (1 : ℤ) +ᵥ r e) (hrA : r '' A = B)
    (h : ContinuousMap.HomotopyEquiv EY ↥(A ∩ B))
    (hh : ∀ y, ((h ((1 : ℤ) +ᵥ y) : ↥(A ∩ B)) : E) = (1 : ℤ) +ᵥ ((h y : ↥(A ∩ B)) : E))
    (hV : Subsingleton (((singularHomologyFunctor (ModuleCat ℚ) 2).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of EY)))
    (hY : ∃ _ : Module.Finite ℚ (((singularHomologyFunctor (ModuleCat ℚ) 1).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of EY)),
      Associated
        (toLaurent (LinearMap.charpoly
          (((singularHomologyFunctor (ModuleCat ℚ) 1).obj (ModuleCat.of ℚ ℚ)).map
            (TopCat.ofHom ⟨fun y : EY => (1 : ℤ) +ᵥ y, hq.continuous_const_vadd 1⟩)).hom))
        (invert (toLaurent (LinearMap.charpoly
          (((singularHomologyFunctor (ModuleCat ℚ) 1).obj (ModuleCat.of ℚ ℚ)).map
            (TopCat.ofHom ⟨fun y : EY => (1 : ℤ) +ᵥ y, hq.continuous_const_vadd 1⟩)).hom))))
    (hE : ∃ (_ : Module.Finite ℚ (((singularHomologyFunctor (ModuleCat ℚ) 1).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of E)))
      (_ : Module.Finite ℚ (((singularHomologyFunctor (ModuleCat ℚ) 2).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of E))),
      Associated
        (toLaurent (LinearMap.charpoly
          (((singularHomologyFunctor (ModuleCat ℚ) 2).obj (ModuleCat.of ℚ ℚ)).map
            (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩)).hom))
        (invert (toLaurent (LinearMap.charpoly
          (((singularHomologyFunctor (ModuleCat ℚ) 1).obj (ModuleCat.of ℚ ℚ)).map
            (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩)).hom))))
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsAlexanderPolynomial Y Δ) :
    ∃ f : ℤ[T;T⁻¹], (eval₂ (RingHom.id ℤ) 1 f = 1 ∨ eval₂ (RingHom.id ℤ) 1 f = -1) ∧
      ∃ n : ℤ, Δ = T n * (f * invert f) ∨ Δ = -(T n * (f * invert f)) := by
  obtain ⟨hΔ1, hfinY, hΔc⟩ :=
    Alexander.IsAlexanderPolynomial.eval₂_one_and_associated_charpoly_vadd hq hfg hΔ
  obtain ⟨_, hc⟩ := hY
  obtain ⟨hfin1, hfin2, hba⟩ := hE
  obtain ⟨g, h', hg, hh', hrel⟩ := exists_charpoly_mul_sq_mul_eq ℚ
    (⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩ : C(E, E))
    (⟨fun y : EY => (1 : ℤ) +ᵥ y, hq.continuous_const_vadd 1⟩ : C(EY, EY))
    hA hB hAB htA htB r hr hrA h hh hV
  refine exists_eq_T_mul_mul_invert_of_mul_eq_mul hΔ1
    (a := toLaurent (LinearMap.charpoly
      (((singularHomologyFunctor (ModuleCat ℚ) 1).obj (ModuleCat.of ℚ ℚ)).map
        (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩)).hom))
    (g := toLaurent g) (h := toLaurent h') ?_ ?_ ?_ hΔc hc hba ?_
  · exact (toLaurent_ne_zero).2 (LinearMap.charpoly_monic _).ne_zero
  · exact (toLaurent_ne_zero).2 hg
  · exact (toLaurent_ne_zero).2 hh'
  · rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, hrel]

end FoxMilnor
