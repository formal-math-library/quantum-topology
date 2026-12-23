/-
The mate of the lifted idempotent of a divided power and the idempotent of a block of downward
strands.
-/
import Canon.Lemmas.KacMoody.HalfLiftClasses
import Canon.Lemmas.KLR.NilHeckeFlip

/-!
# The mate of the lifted idempotent `b_n` on a block of downward strands

Let `s` be a colour with `Q_ss = 0`. The idempotent `b_n` of Rouquier's category `B`, a staircase
of dots followed by the crossing of all the strands, lifts to a 2-endomorphism of `E_s ^ n`
(`KacMoody.Eb`) in every 2-category presented with the generators `KacMoody.Gen` whose relations
contain the common ones. Its mate under the duality `KacMoody.adjB` between `E_s ^ n` and
`F_s ^ n` is a 2-endomorphism of `F_s ^ n` (`KacMoody.Fb`), and so is the idempotent
`KacMoody.blockIdem` of the block of `n` downward strands.

* `KacMoody.toEnd_Eb_halfUp_stair_mul_long`: the lift of `b_n` is the crossing of all the strands
  times the staircase of dots, in the nilHecke ring of the dots and crossings of `E_s ^ n`.
* `KacMoody.conjugateEquiv_halfUp_comp_blockIdem`,
  `KacMoody.blockIdem_comp_conjugateEquiv_halfUp`: the mate of the lift of `b_n` and the
  idempotent of the block of downward strands absorb each other, so that their images are
  isomorphic.

Taking mates reverses the order of composition and of the strands
(`KacMoody.conjugateEquiv_blockDot`, `KacMoody.conjugateEquiv_blockCross`), so the mate of the
lift of `b_n` is the idempotent of the nilHecke ring of `F_s ^ n` read from the other end of the
strands, and the statement is `KLRAlgebra.IsNilHecke.stair_mul_long_mul_map`.
-/

universe u v w w'

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KLRAlgebra

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {Q : I → I → MvPolynomial (Fin 2) k}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)

include hR in
/-- The lift of the idempotent `b_n` of `B` to the block `E_s ^ n` of upward strands is the
crossing of all the strands times the staircase of dots, for the dots and crossings of the
block. -/
theorem toEnd_Eb_halfUp_stair_mul_long (s : I) (hQ0 : Q s s = 0) (lam : X) (n : ℕ) :
    toEnd (Eb α regEx domEx codEx R s lam n)
        (halfUp k α lam (halfStair k s n * halfLong k s n)) =
      nilLong (blockCross (Eb α regEx domEx codEx R s lam n) 1 s [] [] n) n *
        nilStair (blockDot (Eb α regEx domEx codEx R s lam n) 1 s [] [] n) n := by
  have hW : (Eb α regEx domEx codEx R s lam n).1 = upWord (List.replicate n s) := by
    rw [Eb_val, upWord_replicate]
  have hst : halfUp (Ex := Ex) k α lam (halfStair k s n) ∈ cells k (act α) (Gen.reg regEx)
      (Gen.dom domEx) (Gen.cod codEx) lam (Eb α regEx domEx codEx R s lam n).1
      (Eb α regEx domEx codEx R s lam n).1 := by
    rw [hW]
    exact halfUp_mem_cells lam (halfStair_mem_cells s n)
  have hlg : halfUp (Ex := Ex) k α lam (halfLong k s n) ∈ cells k (act α) (Gen.reg regEx)
      (Gen.dom domEx) (Gen.cod codEx) lam (Eb α regEx domEx codEx R s lam n).1
      (Eb α regEx domEx codEx R s lam n).1 := by
    rw [hW]
    exact halfUp_mem_cells lam (halfLong_mem_cells s n)
  rw [map_mul]
  exact (toEnd_mul (Eb α regEx domEx codEx R s lam n) hst hlg).trans (congrArg₂ (· * ·)
    ((toEnd_halfUp_halfLong hR (Eb α regEx domEx codEx R s lam n) s hQ0 n (Eb_val' ..)).trans
      (toEnd_longCross (Eb α regEx domEx codEx R s lam n) 1 s [] [] n (Eb_val' ..)))
    ((congrArg (toEnd (Eb α regEx domEx codEx R s lam n)) (halfUp_halfStair lam s n)).trans
      (toEnd_stairDots (Eb α regEx domEx codEx R s lam n) 1 s [] [] n (Eb_val' ..))))

include hR in
/-- The mate of the lift of the idempotent `b_n` of `B`, under the duality between `E_s ^ n`
and `F_s ^ n`, followed by the idempotent of the block of `n` downward strands is that
idempotent. -/
theorem conjugateEquiv_halfUp_comp_blockIdem (s : I) (hQ0 : Q s s = 0) (lam : X) (n : ℕ) :
    conjugateEquiv (adjB Q hR s lam n) (adjB Q hR s lam n)
          (toEnd (Eb α regEx domEx codEx R s lam n)
            (halfUp k α lam (halfStair k s n * halfLong k s n))) ≫
        toEnd (Fb α regEx domEx codEx R s lam n)
          (blockIdem k α (wtUp α s lam n) (-1) s n [] []) =
      toEnd (Fb α regEx domEx codEx R s lam n)
        (blockIdem k α (wtUp α s lam n) (-1) s n [] []) := by
  rw [toEnd_Eb_halfUp_stair_mul_long hR s hQ0 lam n, toEnd_Fb_blockIdem s lam n]
  exact (isNilHecke_blockUp (Eb α regEx domEx codEx R s lam n) s [] [] n Q hR hQ0
      (Eb_val' ..)).stair_mul_long_mul_map
    (A := End (Eb α regEx domEx codEx R s lam n)) (B := End (Fb α regEx domEx codEx R s lam n))
    (fun x => conjugateEquiv (adjB Q hR s lam n) (adjB Q hR s lam n) x)
    (fun x y => (Bicategory.conjugateEquiv_comp (adjB Q hR s lam n) (adjB Q hR s lam n)
      (adjB Q hR s lam n) x y).symm)
    (isNilHecke_Fb Q hR s lam n hQ0) (Bicategory.conjugateEquiv_id _)
    (fun a ha => conjugateEquiv_blockDot Q hR s lam n a ha)
    (fun a ha => (conjugateEquiv_blockCross Q hR s lam n a ha).trans (neg_neg _).symm)

include hR in
/-- The idempotent of the block of `n` downward strands followed by the mate of the lift of the
idempotent `b_n` of `B`, under the duality between `E_s ^ n` and `F_s ^ n`, is that mate. -/
theorem blockIdem_comp_conjugateEquiv_halfUp (s : I) (hQ0 : Q s s = 0) (lam : X) (n : ℕ) :
    toEnd (Fb α regEx domEx codEx R s lam n)
          (blockIdem k α (wtUp α s lam n) (-1) s n [] []) ≫
        conjugateEquiv (adjB Q hR s lam n) (adjB Q hR s lam n)
          (toEnd (Eb α regEx domEx codEx R s lam n)
            (halfUp k α lam (halfStair k s n * halfLong k s n))) =
      conjugateEquiv (adjB Q hR s lam n) (adjB Q hR s lam n)
        (toEnd (Eb α regEx domEx codEx R s lam n)
          (halfUp k α lam (halfStair k s n * halfLong k s n))) := by
  rw [toEnd_Eb_halfUp_stair_mul_long hR s hQ0 lam n, toEnd_Fb_blockIdem s lam n]
  exact (isNilHecke_blockUp (Eb α regEx domEx codEx R s lam n) s [] [] n Q hR hQ0
      (Eb_val' ..)).map_mul_stair_mul_long
    (A := End (Eb α regEx domEx codEx R s lam n)) (B := End (Fb α regEx domEx codEx R s lam n))
    (fun x => conjugateEquiv (adjB Q hR s lam n) (adjB Q hR s lam n) x)
    (fun x y => (Bicategory.conjugateEquiv_comp (adjB Q hR s lam n) (adjB Q hR s lam n)
      (adjB Q hR s lam n) x y).symm)
    (isNilHecke_Fb Q hR s lam n hQ0) (Bicategory.conjugateEquiv_id _)
    (fun a ha => conjugateEquiv_blockDot Q hR s lam n a ha)
    (fun a ha => (conjugateEquiv_blockCross Q hR s lam n a ha).trans (neg_neg _).symm)

end KacMoody
