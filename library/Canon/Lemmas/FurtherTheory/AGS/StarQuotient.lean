import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Star.Module

/-!
# An involution passes to a quotient algebra

Let a module `B` with a product be mapped linearly, multiplicatively and onto an algebra `𝔸`, so
that an element `p` goes to `1` and the elements with image `0` are those that `p` kills.  A
conjugate-linear involution of `B` that reverses products and fixes `p` gives exactly one `*` on
`𝔸`, for which it is a `*`-algebra.

## Main statements

* `FurtherTheory.existsUnique_starRing_of_quotient`: the algebra becomes a `*`-algebra.
-/

namespace FurtherTheory

/-- A conjugate-linear involution that reverses products and fixes `p` passes to an algebra onto
which the module maps with `p` going to `1` and the elements killed by `p` as kernel. -/
theorem existsUnique_starRing_of_quotient {k B 𝔸 : Type*} [CommRing k] [StarRing k]
    [AddCommGroup B] [Module k B] [Semiring 𝔸] [Algebra k 𝔸] {m : B → B → B} {p : B}
    {e : B →ₗ[k] 𝔸} (he : Function.Surjective e) (hmul : ∀ x y, e (m x y) = e x * e y)
    (hone : e p = 1) (hker : ∀ x, e x = 0 ↔ m p x = 0) {s : B → B}
    (hadd : ∀ x y, s (x + y) = s x + s y) (hsmul : ∀ (a : k) x, s (a • x) = star a • s x)
    (hinv : ∀ x, s (s x) = x) (hanti : ∀ x y, s (m x y) = m (s y) (s x)) (hp : s p = p) :
    ∃! _ : StarRing 𝔸, StarModule k 𝔸 ∧ ∀ x, e (s x) = star (e x) := by
  have h0 : s 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact left_eq_add.1 h
  have hwd : ∀ x y, e x = e y → e (s x) = e (s y) := fun x y h => by
    have hk : e (x - y) = 0 := by
      have h' : e (x - y) + e y = e x := by rw [← map_add, sub_add_cancel]
      rw [← h] at h'
      calc e (x - y) = e (x - y) + (e x + e (-x)) := by rw [← map_add e x, add_neg_cancel,
            map_zero, add_zero]
        _ = e x + e (-x) := by rw [← add_assoc, h']
        _ = 0 := by rw [← map_add, add_neg_cancel, map_zero]
    have hs : e (s (x - y)) = 0 := by
      have h1 := congrArg (fun z => e (s z)) ((hker _).1 hk)
      rwa [hanti, hmul, hp, hone, mul_one, h0, map_zero] at h1
    calc e (s x) = e (s (x - y)) + e (s y) := by rw [← map_add, ← hadd, sub_add_cancel]
      _ = e (s y) := by rw [hs, zero_add]
  choose r hr using he
  have hval : ∀ x, e (s (r (e x))) = e (s x) := fun x => hwd _ _ (hr _)
  let I : StarRing 𝔸 :=
    { star := fun a => e (s (r a))
      star_involutive := fun a => by beta_reduce; rw [hval, hinv, hr]
      star_mul := fun a b => by
        conv_lhs => rw [← hr a, ← hr b, ← hmul, hval, hanti, hmul]
      star_add := fun a b => by
        conv_lhs => rw [← hr a, ← hr b, ← map_add, hval, hadd, map_add] }
  refine ⟨I, ⟨⟨fun c a => ?_⟩, fun x => (hval x).symm⟩, fun J hJ => ?_⟩
  · show e (s (r (c • a))) = star c • e (s (r a))
    conv_lhs => rw [← hr a, ← map_smul, hval, hsmul, map_smul]
  · have h : J.star = I.star := funext fun a => by
      conv_lhs => rw [← hr a]
      exact (hJ.2 (r a)).symm
    obtain @⟨@⟨@⟨⟨σ⟩, _⟩, _⟩, _⟩ := J
    obtain rfl : σ = I.star := h
    rfl

end FurtherTheory
