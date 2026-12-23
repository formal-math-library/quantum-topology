/-
The Wall intersection number of a class of a covering of a spin 4-manifold with itself.
-/
import Canon.Lemmas.Knot.Solvable.InvolutionNumber
import Canon.Lemmas.Knot.Solvable.PushNumber
import Canon.Lemmas.Knot.Solvable.WallForm
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverManifold
import Canon.Lemmas.MixedLemmas.HalfSolvable.EvenNumber

/-!
# Self-intersection numbers

Let `E → W` be a regular covering of a compact spin 4-manifold with the group `G`, and let `x` be a
class of degree 2 of `E`.  The Wall intersection number `λ(x, x)` in `ℤ[G]` is equal to its
conjugate, and its coefficients at the elements `a` with `a² = 1` are even.  So it is a sum of an
element `f` and its conjugate, and `f` is unique up to the differences of an element and its
conjugate.  The class of `f` is the self-intersection number `μ(x)`.

## Main results

* `Supplements.exists_coeff_add`, `Supplements.exists_coeff_sub`: elements `f + f̄` and `g - ḡ`
  of a group ring.
* `Supplements.even_coeff`: the coefficients at the elements of order at most 2.
* `Supplements.exists_selfNumber`: the self-intersection number.
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold MixedLemmas
  MixedLemmas.HalfSolvable FurtherNotions.Wall

noncomputable section

namespace Supplements

section GroupRing

variable {G : Type*} [Group G]

open scoped Classical in
/-- An element of the group ring has a part that contains one of the two coefficients at `a` and
`a⁻¹`, whenever `a` and `a⁻¹` are different. -/
private theorem exists_part (D : MonoidAlgebra ℤ G) (F : ℤ → ℤ) (hF : F 0 = 0) :
    ∃ f : MonoidAlgebra ℤ G, ∀ a, f.coeff a =
      if a = a⁻¹ then F (D.coeff a) else if WellOrderingRel a a⁻¹ then D.coeff a else 0 := by
  refine ⟨.ofCoeff (.onFinset D.coeff.support (fun a => if a = a⁻¹ then F (D.coeff a) else
    if WellOrderingRel a a⁻¹ then D.coeff a else 0) fun a ha => ?_), fun _ => rfl⟩
  refine Finsupp.mem_support_iff.2 fun h => ha ?_
  rw [h, hF, ite_self, ite_self]

/-- **Sums with the conjugate.**  An element of the group ring that is equal to its conjugate and
has even coefficients at the elements `a` with `a² = 1` is the sum of an element and its
conjugate. -/
theorem exists_coeff_add {D : MonoidAlgebra ℤ G} (hD : ∀ a, D.coeff a⁻¹ = D.coeff a)
    (he : ∀ a, a * a = 1 → Even (D.coeff a)) :
    ∃ f : MonoidAlgebra ℤ G, ∀ a, D.coeff a = f.coeff a + f.coeff a⁻¹ := by
  classical
  obtain ⟨f, hf⟩ := exists_part D (· / 2) rfl
  refine ⟨f, fun a => ?_⟩
  rw [hf, hf, inv_inv, hD]
  by_cases h : a = a⁻¹
  · rw [if_pos h, if_pos h.symm, ← two_mul,
      Int.mul_ediv_cancel' (he a (mul_eq_one_iff_eq_inv.2 h)).two_dvd]
  rw [if_neg h, if_neg (Ne.symm h)]
  rcases trichotomous_of WellOrderingRel a a⁻¹ with h' | h' | h'
  · rw [if_pos h', if_neg (asymm_of WellOrderingRel h'), add_zero]
  · exact absurd h' h
  · rw [if_pos h', if_neg (asymm_of WellOrderingRel h'), zero_add]

/-- **Differences with the conjugate.**  An element of the group ring whose sum with its conjugate
is zero is the difference of an element and its conjugate. -/
theorem exists_coeff_sub {f : MonoidAlgebra ℤ G} (hf : ∀ a, f.coeff a + f.coeff a⁻¹ = 0) :
    ∃ g : MonoidAlgebra ℤ G, ∀ a, f.coeff a = g.coeff a - g.coeff a⁻¹ := by
  classical
  obtain ⟨g, hg⟩ := exists_part f (fun _ => 0) rfl
  refine ⟨g, fun a => ?_⟩
  have h0 := hf a
  rw [hg, hg, inv_inv]
  by_cases h : a = a⁻¹
  · rw [if_pos h, if_pos h.symm]
    rw [← h] at h0
    omega
  rw [if_neg h, if_neg (Ne.symm h)]
  rcases trichotomous_of WellOrderingRel a a⁻¹ with h' | h' | h'
  · rw [if_pos h', if_neg (asymm_of WellOrderingRel h'), sub_zero]
  · exact absurd h' h
  · rw [if_pos h', if_neg (asymm_of WellOrderingRel h')]
    omega

end GroupRing

variable {E W : Type} [TopologicalSpace E] [TopologicalSpace W] {o : Orientation (2 + 2) E}
  {p : C(E, W)} {e₀ : E} {N : Subgroup (FundamentalGroup.Concat W (p e₀))} [N.Normal] {x : H₂ E}
  {f : MonoidAlgebra ℤ (FundamentalGroup.Concat W (p e₀) ⧸ N)}

/-- The Wall intersection number of a class with itself is equal to its conjugate. -/
theorem coeff_inv (hW : IsSpinFourManifold W)
    (h : FurtherNotions.Wall.IsIntersectionNumber o p N x x f) (a) : f.coeff a⁻¹ = f.coeff a := by
  obtain ⟨hp, hs, _, ho, hN, -⟩ := id h
  have := hW.2.1
  obtain ⟨Λ, hΛ, hsymm, -⟩ := exists_wallForm (N := N)
    (isTopologicalManifold_of_isCoveringMap hW.1 hp.isCoveringMap) hW.1 hp hs ho hN
  obtain rfl := (hΛ x x f).1 h
  exact (hsymm x x a).symm

/-- **Even coefficients.**  The Wall intersection number of a class of a regular covering of a
compact spin 4-manifold with itself has even coefficients at the elements `a` with `a² = 1`. -/
theorem even_coeff (hW : IsSpinFourManifold W)
    (h : FurtherNotions.Wall.IsIntersectionNumber o p N x x f) {a} (ha : a * a = 1) :
    Even (f.coeff a) := by
  classical
  obtain ⟨hp, hs, _, ⟨o', ho'⟩, hN, -⟩ := id h
  have := hW.2.1
  have hE : IsTopologicalManifold (2 + 2) E :=
    isTopologicalManifold_of_isCoveringMap hW.1 hp.isCoveringMap
  obtain ⟨φ, hφ⟩ := exists_deckMulEquiv hp hN
  have h0 := (isIntersectionNumber_iff hp hs ⟨o', ho'⟩ hN hφ).1 h
  have h1 {b} (hb : b * b = 1) (hb1 : b ≠ 1) : Even (f.coeff b) := by
    obtain ⟨τ, rfl⟩ := φ.surjective b
    exact even_isIntersectionNumber_involution hE hW.1 hp hs ho'
      (fun h => hb1 (by rw [h, map_one]))
      (φ.injective (by rwa [map_mul, map_one])) (h0 τ)
  by_cases ha1 : a = 1
  swap
  · exact h1 ha ha1
  subst ha1
  by_cases hf1 : f.coeff 1 = 0
  · exact hf1 ▸ Even.zero
  have h2 := (isIntersectionNumber_push_finsum hE hW.1 hp hs ho' h0).even hW
  have h3 : ∑ᶠ τ, f.coeff (φ τ) = ∑ b ∈ f.coeff.support, f.coeff b :=
    (finsum_comp_equiv φ.toEquiv (f := fun b => f.coeff b)).trans
      (finsum_eq_sum_of_support_subset _ f.coeff.fun_support_eq.le)
  have hsymm := coeff_inv hW h
  have h4 : ∑ b ∈ f.coeff.support.erase 1, (f.coeff b : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun b _ => b⁻¹) (fun b _ => ?_) (fun b hb hb0 hbb => hb0 ?_)
      (fun b hb => ?_) fun b _ => inv_inv b
    · rw [hsymm, CharTwo.add_self_eq_zero]
    · exact (ZMod.intCast_eq_zero_iff_even).2
        (h1 (mul_eq_one_iff_eq_inv.2 hbb.symm) (Finset.ne_of_mem_erase hb))
    · simpa [hsymm] using hb
  rw [h3, ← Finset.add_sum_erase _ _ (Finsupp.mem_support_iff.2 hf1),
    ← ZMod.intCast_eq_zero_iff_even, Int.cast_add, Int.cast_sum, h4, add_zero] at h2
  exact ZMod.intCast_eq_zero_iff_even.1 h2

/-- **The self-intersection number.**  The Wall intersection number of a class of a regular covering
of a compact spin 4-manifold with itself is the sum of an element and its conjugate. -/
theorem exists_selfNumber (hW : IsSpinFourManifold W)
    (h : FurtherNotions.Wall.IsIntersectionNumber o p N x x f) :
    ∃ g : MonoidAlgebra ℤ (FundamentalGroup.Concat W (p e₀) ⧸ N),
      ∀ a, f.coeff a = g.coeff a + g.coeff a⁻¹ := by
  exact exists_coeff_add (coeff_inv hW h) fun a => even_coeff hW h

end Supplements
