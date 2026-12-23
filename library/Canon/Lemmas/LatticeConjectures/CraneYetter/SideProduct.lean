import Canon.Lemmas.LatticeConjectures.CraneYetter.BasisChange

/-!
# Contracting at the side faces one at a time

Each side face joins two factors: it enters one linearly with a vector and the other with a
covector. If at each face two weighted families of such pairs have the same contraction, the sums
over all choices at all faces of the products of the factors agree.

## Main results

* `LatticeConjectures.sum_prod_mul_prod_eq_of_contraction`: the product of the factors.
-/

namespace LatticeConjectures

variable {Q R : Type*} [Fintype Q] [DecidableEq Q] [CommSemiring R]

/-- If each index enters one factor linearly with the first of its two vectors, another with the
second and no other factor, and at each index two weighted families of pairs have the same
contraction, then the weighted sums of the products of the factors agree. -/
theorem sum_prod_mul_prod_eq_of_contraction {A : Type*} [Fintype A] {U W : Q → Type*}
    [∀ t, AddCommMonoid (U t)] [∀ t, Module R (U t)] [∀ t, AddCommMonoid (W t)]
    [∀ t, Module R (W t)] (Φ : A → (∀ t, U t × W t) → R) (src tgt : Q → A)
    (hne : ∀ t, src t ≠ tgt t)
    (hsrc : ∀ t x, ∃ f : U t →ₗ[R] R, ∀ p, Φ (src t) (Function.update x t p) = f p.1)
    (htgt : ∀ t x, ∃ g : W t →ₗ[R] R, ∀ p, Φ (tgt t) (Function.update x t p) = g p.2)
    (hoff : ∀ t a x p, a ≠ src t → a ≠ tgt t → Φ a (Function.update x t p) = Φ a x)
    {J J' : Q → Type*} [∀ t, Fintype (J t)] [∀ t, Fintype (J' t)] (c : ∀ t, J t → R)
    (v : ∀ t, J t → U t × W t) (c' : ∀ t, J' t → R) (v' : ∀ t, J' t → U t × W t)
    (hc : ∀ t (f : U t →ₗ[R] R) (g : W t →ₗ[R] R),
      ∑ i, c t i * (f (v t i).1 * g (v t i).2) = ∑ j, c' t j * (f (v' t j).1 * g (v' t j).2)) :
    ∑ i : ∀ t, J t, (∏ t, c t (i t)) * ∏ a, Φ a (fun t => v t (i t)) =
      ∑ j : ∀ t, J' t, (∏ t, c' t (j t)) * ∏ a, Φ a (fun t => v' t (j t)) := by
  classical
  refine sum_prod_mul_exchange v' v c' c (fun x => ∏ a, Φ a x) fun t x => ?_
  obtain ⟨f, hf⟩ := hsrc t x
  obtain ⟨g, hg⟩ := htgt t x
  set r := ∏ a ∈ (Finset.univ.erase (src t)).erase (tgt t), Φ a x
  have hprod : ∀ p, ∏ a, Φ a (Function.update x t p) = f p.1 * g p.2 * r := fun p => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (src t)),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨(hne t).symm, Finset.mem_univ (tgt t)⟩),
      hf, hg, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun a ha => ?_
    simp only [Finset.mem_erase] at ha
    exact hoff t a x p ha.2.1 ha.1
  simp only [hprod, ← mul_assoc, ← Finset.sum_mul]
  simp only [mul_assoc, hc]

end LatticeConjectures
