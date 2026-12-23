/-
Chevalley generators of G(3) and F(4), and the recognition of G(3) and F(4) by them.
-/
import Canon.Lemmas.LieSuper.Kac.FFourDatum
import Canon.Lemmas.LieSuper.Kac.GThreeDatum
import Canon.Lemmas.LieSuper.Kac.SpecialLinearDatum

/-!
# Chevalley generators and recognition of `G(3)` and `F(4)`

Over an algebraically closed field of characteristic zero, a Lie superalgebra isomorphic to
`G(3)` or `F(4)` has Chevalley generators whose matrix is, up to a rescaling of its rows, the
Gram matrix `LieSuperalgebraB.gramG` or `LieSuperalgebraB.gramF`, with one odd node; and a simple
Lie superalgebra with such Chevalley generators is isomorphic to `G(3)` or `F(4)`.  The
generators come from the models `gThree` and `fFour`, and the recognition from the
isomorphism theorem for Chevalley generators.

## Main results

* `LieSuperalgebraB.IsGThree.exists_cartanDatum`, `LieSuperalgebraB.IsFFour.exists_cartanDatum`:
  the Chevalley generators.
* `LieSuperalgebraB.CartanDatum.isGThree_of_hasGram`,
  `LieSuperalgebraB.CartanDatum.isFFour_of_hasGram`: the recognition.
-/

namespace LieSuperalgebraB

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {L : Type*} [AddCommGroup L]
  [Module K L] {g : LieSuperalgebraB K L}

/-- A Lie superalgebra isomorphic to `G(3)` has Chevalley generators whose matrix is, up to a
rescaling of its rows, the Gram matrix `gramG`, with one odd node, the node `0`. -/
theorem IsGThree.exists_cartanDatum (hg : g.IsGThree) :
    ∃ d : g.CartanDatum (Fin 3), d.HasGram (gramG K) (parityAt 3 0) := by
  obtain ⟨d, hp, c, hc, hA⟩ := gThree_exists_cartanDatum_of_isAlgClosed K
  obtain ⟨d', hA', hp'⟩ := d.exists_of_isIsomorphic ((gThree_isGThree K).isIsomorphic hg)
  exact ⟨d', hp'.trans hp, c, hc, fun i j => by rw [hA', hA]⟩

/-- **Recognition of `G(3)`.** A simple Lie superalgebra with Chevalley generators whose matrix
is, up to a rescaling of its rows, the Gram matrix `gramG`, with one odd node, the node `0`, is
isomorphic to `G(3)`. -/
theorem CartanDatum.isGThree_of_hasGram (d : g.CartanDatum (Fin 3)) (hs : g.IsSimple)
    (hd : d.HasGram (gramG K) (parityAt 3 0)) : g.IsGThree := by
  obtain ⟨d', hd'⟩ := gThree_exists_cartanDatum_of_isAlgClosed K
  exact (gThree_isGThree K).of_isIsomorphic
    (d'.isIsomorphic_of_hasGram d (gThree_isSimple K) hs hd' hd)

/-- A Lie superalgebra isomorphic to `F(4)` has Chevalley generators whose matrix is, up to a
rescaling of its rows, the Gram matrix `gramF`, with one odd node, the node `0`. -/
theorem IsFFour.exists_cartanDatum (hg : g.IsFFour) :
    ∃ d : g.CartanDatum (Fin 4), d.HasGram (gramF K) (parityAt 4 0) := by
  obtain ⟨d, hp, c, hc, hA⟩ := fFour_exists_cartanDatum_of_isAlgClosed K
  obtain ⟨d', hA', hp'⟩ := d.exists_of_isIsomorphic
    (IsSubquotientOf.isIsomorphic (fFour_isFFour K) hg)
  exact ⟨d', hp'.trans hp, c, hc, fun i j => by rw [hA', hA]⟩

/-- **Recognition of `F(4)`.** A simple Lie superalgebra with Chevalley generators whose matrix
is, up to a rescaling of its rows, the Gram matrix `gramF`, with one odd node, the node `0`, is
isomorphic to `F(4)`. -/
theorem CartanDatum.isFFour_of_hasGram (d : g.CartanDatum (Fin 4)) (hs : g.IsSimple)
    (hd : d.HasGram (gramF K) (parityAt 4 0)) : g.IsFFour := by
  obtain ⟨d', hd'⟩ := fFour_exists_cartanDatum_of_isAlgClosed K
  exact IsSubquotientOf.of_isIsomorphic (fFour_isFFour K)
    (d'.isIsomorphic_of_hasGram d (fFour_isSimple K) hs hd' hd)

end LieSuperalgebraB
