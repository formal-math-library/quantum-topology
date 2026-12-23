/-
The derivative of the Leibniz rule with a cycle in one corner.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.Corners

/-!
# Derivations and products with a cycle

Let counts `c` of triangles obey the derivative of the Leibniz rule: with counts `e` of weighted
triangles and with operators `A`, `B`, `C` of weighted discs of the three pairs.  Against a cycle of
the middle pair on which `B` vanishes, the product with the cycle commutes with the operators up to
the homotopy with the counts `e`.

## Main results

* `FurtherTheory.RibbonMaps.convolve_sum_left`, `FurtherTheory.RibbonMaps.convolve_sum_right`:
  convolutions of sums.
* `FurtherTheory.RibbonMaps.convolve_cornerSum_derived`: the homotopy.
-/

open FloerAnalysis FloerTheory.TriangleEdges FurtherTheory.FloerNaturality.Associativity
open FloerAnalysis.FlavourLevels (convolve)

noncomputable section

namespace FurtherTheory.RibbonMaps

section Sum

variable {R ι G G' G'' : Type*} [CommRing R] [Fintype ι] [Finite G']

/-- Convolutions of sums on the left. -/
theorem convolve_sum_left (a : ι → G → G' → ℤ → R) (b : G' → G'' → ℤ → R) (x : G) (z : G'')
    (n : ℤ) :
    convolve (fun x y n => ∑ i, a i x y n) b x z n = ∑ i, convolve (a i) b x z n := by
  have := Fintype.ofFinite G'
  simp only [convolve, finsum_eq_sum_of_fintype, Finset.sum_mul]
  exact (Finset.sum_congr rfl fun y _ => Finset.sum_comm).trans Finset.sum_comm

/-- Convolutions of sums on the right. -/
theorem convolve_sum_right (a : G → G' → ℤ → R) (b : ι → G' → G'' → ℤ → R) (x : G) (z : G'')
    (n : ℤ) :
    convolve a (fun x y n => ∑ i, b i x y n) x z n = ∑ i, convolve a (b i) x z n := by
  have := Fintype.ofFinite G'
  simp only [convolve, finsum_eq_sum_of_fintype, Finset.mul_sum]
  exact (Finset.sum_congr rfl fun y _ => Finset.sum_comm).trans Finset.sum_comm

end Sum

variable {X Y V : Type*} [Finite X] [Finite Y] [Finite V] {c e : X → Y → V → ℤ → ZMod 2}
  {dX A : X → X → ℤ → ZMod 2} {dY B : Y → Y → ℤ → ZMod 2} {dV C : V → V → ℤ → ZMod 2}
  (θ : Y × ↥(Set.Iic (0 : ℤ)) →₀ ZMod 2)

/-- **Products with a cycle commute with the derived operators up to homotopy.** -/
theorem convolve_cornerSum_derived (hc : ∀ x y v n, n < 0 → c x y v n = 0)
    (he : ∀ x y v n, n < 0 → e x y v n = 0) (hX : ∀ x x' n, n < 0 → dX x x' n = 0)
    (hA : ∀ x x' n, n < 0 → A x x' n = 0) (hY : ∀ y y' n, n < 0 → dY y y' n = 0)
    (hV : ∀ v v' n, n < 0 → dV v v' n = 0) (hC : ∀ v v' n, n < 0 → C v v' n = 0)
    (hB : ∀ y ∈ θ.support, ∀ y' n, B y.1 y' n = 0)
    (hθ : ∀ y' (l : ℤ), l ≤ 0 → θ.sum (fun y r => r * dY y.1 y' ((y.2 : ℤ) - l)) = 0)
    {x : X} {v : V} (h : ∀ y ∈ θ.support, ∀ n,
      convolve A (fun x' v => c x' y.1 v) x v n + convolve dX (fun x' v => e x' y.1 v) x v n +
          (convolve B (fun y' v => c x y' v) y.1 v n + convolve dY (fun y' v => e x y' v) y.1 v n) =
        convolve (fun x v' => e x y.1 v') dV x v n + convolve (fun x v' => c x y.1 v') C x v n)
    (n : ℤ) :
    convolve A (cornerSum c θ) x v n + convolve (cornerSum c θ) C x v n +
      convolve dX (cornerSum e θ) x v n + convolve (cornerSum e θ) dV x v n = 0 := by
  have hmid := sum_corner_eq_zero (c := e) θ hY hθ x v n
  rw [convolve_cornerSum_right hA hc, convolve_cornerSum_left hc hC,
    convolve_cornerSum_right hX he, convolve_cornerSum_left he hV]
  refine ((add_zero _).symm.trans (congrArg (_ + ·) hmid.symm)).trans ?_
  simp only [← Finsupp.sum_add, ← mul_add]
  refine Finset.sum_eq_zero fun y hy => mul_eq_zero_of_right _ ?_
  have h0 : convolve B (fun y' v => c x y' v) y.1 v (n + (y.2 : ℤ)) = 0 := by
    simp [convolve, hB y hy]
  have := h y hy (n + (y.2 : ℤ))
  rw [h0] at this
  linear_combination this + (convolve (fun x v' => e x y.1 v') dV x v (n + (y.2 : ℤ)) +
    convolve (fun x v' => c x y.1 v') C x v (n + (y.2 : ℤ))) * CharTwo.two_eq_zero (R := ZMod 2)

end FurtherTheory.RibbonMaps

end
