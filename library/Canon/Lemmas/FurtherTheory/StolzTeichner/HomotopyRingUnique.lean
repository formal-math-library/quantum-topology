/-
The product of loops determines the homotopy ring of a ring spectrum.
-/
import Canon.FurtherTheory.StolzTeichner.HomotopyRing.Graded
import Canon.Lemmas.Algebra.GradedRingExt

/-!
# Uniqueness of the homotopy ring of a ring spectrum

* `FurtherTheory.eq_homotopyRing_iff`: the homotopy groups of a ring spectrum have exactly one
  structure of graded ring in which the product of the classes of two loops is, up to the sign
  `(-1)ⁿˡ`, the class of their product.
-/

open DirectSum FurtherNotions

namespace FurtherTheory

open HomotopyPiece

/-- **The homotopy ring of a ring spectrum `R`** is the one structure of graded ring on the groups
`π_kR` in which the product of the classes of `p : Sᵏ⁺ⁿ → R_n` and `q : Sˡ⁺ᵐ → R_m` is `(-1)ⁿˡ` times
the class of `p · q`. -/
theorem eq_homotopyRing_iff {R : OrthogonalRing} (G : GRing (HomotopyPiece R)) :
    G = FurtherTheory.homotopyRing R ↔ ∀ {k l : ℤ} {d e n m : ℕ} (hd : (d : ℤ) = k + n)
      (hn : (-k).toNat + 2 ≤ n) (he : (e : ℤ) = l + m) (hm : (-l).toNat + 2 ≤ m)
      (p : GenLoop (Fin d) (R.X n) (R.base n)) (q : GenLoop (Fin e) (R.X m) (R.base m)),
      G.mul (ofLoop hd hn p) (ofLoop he hm q) =
        (n * l).negOnePow • ofLoop (by omega) (by omega) (R.mulLoop p q) := by
  refine ⟨fun h k l d e n m hd hn he hm p q => ?_, fun h => GRing.ext_mul fun k l x y => ?_⟩
  · rw [h]
    exact pairing_ofLoop hd hn he hm p q
  · obtain ⟨d, n, hd, hn, p, rfl⟩ := exists_ofLoop x
    obtain ⟨e, m, he, hm, q, rfl⟩ := exists_ofLoop y
    exact (h hd hn he hm p q).trans (pairing_ofLoop hd hn he hm p q).symm

end FurtherTheory
