import Canon.Algebra.Homology.MatrixFactorization.KoszulFactorization
import Canon.Lemmas.MatrixFactorization.KoszulRegular

/-!
# The potential of a Koszul factorization

`Duplex.koszulFactorization` is the Koszul factorization of two sequences of elements of a
commutative ring: two modules with maps `d₀` and `d₁` between them, whose composites are the
multiplication by one element, the potential. `MatrixFactorization.Kos.potential` is that element,
computed from the list of the pairs.

## Main results

* `Published2.Links.MatrixFactorization.eq_potential_iff`: the composite of `d₀` and `d₁` is the
  multiplication by `w` if and only if `w` is the potential, for all lists over all commutative
  rings.
-/

open MatrixFactorization TensorProduct

namespace Published2.Links.MatrixFactorization

variable {S : Type*} [CommRing S]

/-- A scalar that annihilates the even module of a Koszul factorization is zero. -/
theorem eq_zero_of_forall_smul_eq_zero {s : S} : ∀ (m : ℕ) (a b : Fin m → S),
    (∀ x : (Duplex.koszulFactorization m a b).X₀, s • x = 0) → s = 0
  | 0, _, _, h => (mul_one s).symm.trans (h (1 : S))
  | 1, _, _, h => (mul_one s).symm.trans (h (1 : S))
  | m + 2, a, b, h => by
    refine eq_zero_of_forall_smul_eq_zero (m + 1) (fun i => a i.castSucc) (fun i => b i.castSucc)
      fun x => ?_
    have h1 : s • (x ⊗ₜ[S] (1 : S)) = 0 := congrArg Prod.fst (h (x ⊗ₜ[S] (1 : S), 0))
    have h2 := congrArg (TensorProduct.rid S _) h1
    rwa [map_smul, TensorProduct.rid_tmul, one_smul, map_zero] at h2

/-- The element `MatrixFactorization.Kos.potential` of a list of pairs of elements of a commutative
ring, each with a choice of one of them, is the potential of the Koszul factorization of the two
sequences of elements: the one element `w` such that the composite of its two maps is the
multiplication by `w`. -/
theorem eq_potential_iff (l : List (S × S × Bool)) (w : S) :
    w = Kos.potential l ↔
      ∀ x : (Duplex.koszulFactorization l.length (fun i => l[i].1) fun i => l[i].2.1).X₀,
        (Duplex.koszulFactorization l.length (fun i => l[i].1) fun i => l[i].2.1).d₁
          ((Duplex.koszulFactorization l.length (fun i => l[i].1) fun i => l[i].2.1).d₀ x) =
            w • x := by
  have h : Kos.potential l = ∑ i : Fin l.length, l[i].1 * l[i].2.1 :=
    (Fin.sum_univ_fun_getElem l fun p => p.1 * p.2.1).symm
  have hd (x : (Duplex.koszulFactorization l.length (fun i => l[i].1) fun i => l[i].2.1).X₀) :=
    LinearMap.congr_fun
      (Duplex.koszulFactorization l.length (fun i => l[i].1) fun i => l[i].2.1).d₁_comp_d₀ x
  rw [h]
  refine ⟨fun hw x => hw ▸ hd x, fun hw => sub_eq_zero.1 ?_⟩
  refine eq_zero_of_forall_smul_eq_zero l.length (fun i => l[i].1) (fun i => l[i].2.1) fun x => ?_
  rw [sub_smul, sub_eq_zero]
  exact (hw x).symm.trans (hd x)

end Published2.Links.MatrixFactorization
