import Canon.Other.Proofs.Lemmas.Algebra.DoubleCrossing
import Canon.Published3.Braid.JucysMurphy

/-!
# Double crossings and Young–Jucys–Murphy braids

`Canon.doubleCrossing B m` is the product `B (m - 1) ⋯ B 0 * B 0 ⋯ B (m - 1)` for a sequence `B` in
a monoid. For the generators of a braid group it is the official Young–Jucys–Murphy braid of the
strand `m`, and for the images of the generators it is the image of this braid.
-/

namespace Published3.Links.JucysMurphy

open _root_.Braid

/-- A double crossing is a descending run followed by an ascending one. -/
theorem doubleCrossing_eq {M : Type*} [Monoid M] (B : ℕ → M) (m : ℕ) :
    Canon.doubleCrossing B m = Garside.descRun B 0 m * Garside.ascRun B 0 m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Canon.doubleCrossing_succ, ih, Garside.descRun_succ, Garside.ascRun_succ, zero_add]
    simp only [mul_assoc]

/-- **Double crossings.** Under a homomorphism from the braid group, the official braid of the
strand `k` goes to the double crossing of the strand `k` for the images of the generators. With the
identity it is the double crossing of the generators. -/
theorem map_jucysMurphy {M : Type*} [Monoid M] {n : ℕ} (f : BraidGroup n →* M) (k : Fin n) :
    f (Published3.Braid.jucysMurphy k) =
      Canon.doubleCrossing (fun i => f (BraidGroup.σNat n i)) k := by
  rw [Canon.map_doubleCrossing (BraidGroup.σNat n) f k fun i _ => rfl, doubleCrossing_eq]
  rfl

end Published3.Links.JucysMurphy
