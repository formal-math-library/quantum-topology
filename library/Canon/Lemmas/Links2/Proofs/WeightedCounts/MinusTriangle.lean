/-
The triangle map of the minus complexes is the triangle map weighted with the variables.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Map
import Canon.Lemmas.Links2.WeightedCounts.Sums

/-!
# The triangle map of the minus complexes

The proofs count the rigid triangles of each monomial in the variables `U_i` separately and put the
numbers together to a polynomial.  The official triangle map sums over the classes of triangles,
each weighted with its monomial.  The two maps are equal when any three generators are connected by
finitely many rigid triangles.

## Main results

* `Published2.Links.MinusTriangle.entry_eq`: the coefficients.
* `Published2.Links.MinusTriangle.map_eq`: the maps.
-/

open scoped Manifold TensorProduct
open HeegaardFloer FloerAnalysis FloerAnalysis.MinusTriangle Published2.WeightedCounts

noncomputable section

namespace Published2.Links.MinusTriangle

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ} {a b c : Fin d → Set S} {w : Fin l → S}
  {J : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

open Classical in
/-- The number of elements over the members of a set of classes, as a sum over the classes. -/
theorem natCard_sigma_eq {C T : Type*} {P : C → Prop} {F : C → Set T}
    [Finite (Σ c : {c // P c}, F c)] :
    (Nat.card (Σ c : {c // P c}, F c) : ZMod 2) =
      ∑ᶠ c, if P c then ((F c).ncard : ZMod 2) else 0 := by
  have := Fintype.ofFinite (Σ c : {c // P c}, F c)
  let f : (Σ c : {c // P c}, F c) → C := fun t => t.1.1
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
    (f := f) (t := Finset.univ.image f) fun t ht => Finset.mem_image_of_mem f ht, Nat.cast_sum,
    finsum_eq_sum_of_support_subset (s := Finset.univ.image f)]
  · refine Finset.sum_congr rfl fun c hc => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hc
    rw [if_pos t.1.2, ← Nat.card_coe_set_eq,
      ← Nat.card_congr (Equiv.sigmaSubtype (β := fun c : {c // P c} => F c) t.1)]
    refine congrArg _ (Nat.subtype_card _ fun s => ?_).symm
    simp [f, Subtype.ext_iff]
  · intro c hc
    rw [Function.mem_support] at hc
    by_cases h : P c
    · rw [if_pos h] at hc
      obtain ⟨t, ht⟩ : (F c).Nonempty := by
        by_contra hne
        simp [Set.not_nonempty_iff_eq_empty.1 hne] at hc
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨⟨c, h⟩, t, ht⟩, Finset.mem_univ _, rfl⟩)
    · exact absurd (if_neg h) hc

/-- **The coefficients agree** at three points that are connected by finitely many triangles in
classes of index zero. -/
theorem entry_eq {x y v : SymmetricProductSpace S d}
    (hfin : Finite (RigidTriangles a b c J x y v)) :
    entry a b c w J x y v = triangleCount a b c w MvPolynomial.X J x y v := by
  classical
  refine (finsum_congr fun k => congrArg _ ?_).trans (finsum_monomial_finsum
    (I := fun ψ => ∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0)
    (E := fun ψ n => IsTriangleExponent w ψ n)
    (m := fun ψ => ((triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ).ncard : ZMod 2)) ?_ ?_ ?_)
  · have : Finite (Σ ψ : {ψ : TriangleClass (torus a) (torus b) (torus c) x y v //
        (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧ IsTriangleExponent w ψ k},
        triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ.1) := finite_triangles (w := w) hfin k
    refine (natCard_sigma_eq (P := fun ψ => (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧
      IsTriangleExponent w ψ k) (F := fun ψ => triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ)).trans ?_
    congr!
  · refine (Set.finite_range fun p : RigidTriangles a b c J x y v => p.1.1).subset ?_
    rintro ψ ⟨hψ, hne⟩
    obtain ⟨u, hu⟩ : (triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ).Nonempty := by
      by_contra h
      simp [Set.not_nonempty_iff_eq_empty.1 h] at hne
    exact ⟨⟨⟨ψ, (hψ 0).2 rfl⟩, u, hu⟩, rfl⟩
  · intro ψ n hn
    rw [triangleWeight_eq hn, MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_fintype _ _ fun i => pow_zero _]
  · intro ψ hψ
    exact dif_neg fun ⟨n, hn⟩ => hψ n hn

/-- **The triangle maps agree** when any three generators are connected by finitely many triangles
in classes of index zero: the bilinear map of the proofs is the official map on the tensor product
for the variables of the polynomial ring. -/
theorem map_eq (hfin : ∀ (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c))
      (v : ↥(torus a ∩ torus c)), Finite (RigidTriangles a b c J x.1 y.1 v.1)) :
    TensorProduct.lift (map a b c w J) =
      WeightedCounts.triangleMap a b c w MvPolynomial.X J := by
  refine TensorProduct.ext (Finsupp.lhom_ext' fun x => LinearMap.ext_ring
    (Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_))
  simp [map, WeightedCounts.triangleMap, entry_eq (hfin _ _ _)]

end Published2.Links.MinusTriangle
