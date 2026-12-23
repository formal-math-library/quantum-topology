/-
The two ends of a crossing of all red strands at the last strand.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.CornerTrace
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Module.LinearMap.End

/-!
# Splitting a strip at the last strand

The strips between two orders of the red strands are studied by taking away the last strand. For a
black last strand the strips of the smaller algebra induce those of the larger one from either
side, and restriction has traces. A red last strand of one order that is the first of the other
sweeps across all others, and the strip under it is the smaller strip inflated along a quotient of
the corner.

## Main definitions

* `FloerLinks.Webster.Strip.pushHom`: the product with a strip of the ring that maps to `R`, on
  the left.
* `FloerLinks.Webster.IsBlackEnd`, `FloerLinks.Webster.IsRedSweep`: the two kinds of last
  strand.
* `FloerLinks.Webster.IsExtFullStrip`: a strip without higher self-extensions whose endomorphisms
  are the corner on the left.
-/

noncomputable section

universe u

open MulOpposite BalancedTensorProduct CategoryTheory

namespace FloerLinks.Webster

variable {R R' : Type u} [Ring R] [Ring R'] {p q : R} {p' q' : R'}

namespace Strip

variable {C : Type u} [Ring C] {g : C} {hg : IsIdempotentElem g} {l : C →ₙ+* R}
  {e f : R'} {he : IsIdempotentElem e} {hf : IsIdempotentElem f} {j : R' →ₙ+* R}

/-- The product of a strip inside `R'` with a strip of `R`. -/
def pushHom : BalancedTensorProduct hf.Corner
    (Strip (NonUnitalRingHom.id R') he (NonUnitalRingHom.id R') hf) (Strip j hf l hg) →+
      Strip j he l hg :=
  lift (AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
      (fun y => mk (j x.val * y.val)
        (by rw [← mul_assoc, ← map_mul]; exact congrArg (j · * y.val) x.left_val)
        (by rw [mul_assoc, y.val_right]))
      fun y y' => ext (by simp [mul_add]))
    fun x x' => AddMonoidHom.ext fun y => ext (by simp [add_mul]))
    fun x b y => ext (by simp [mul_assoc])

@[simp] theorem val_pushHom_tmul
    (x : Strip (NonUnitalRingHom.id R') he (NonUnitalRingHom.id R') hf) (y : Strip j hf l hg) :
    (pushHom (tmulHom hf.Corner _ _ x y)).val = j x.val * y.val := rfl

end Strip

/-- A black last strand: both corners have traces to the smaller ones and the strip is induced from
the smaller one on either side. -/
structure IsBlackEnd (j : R' →ₙ+* R) (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hp' : IsIdempotentElem p') (hq' : IsIdempotentElem q') : Prop where
  /-- The trace on the left. -/
  trace_left : ∃ (ε : R →+ R') (m : ℕ) (b b' : Fin m → R), IsCornerTrace j p p' ε b b'
  /-- The trace on the right. -/
  trace_right : ∃ (ε : R →+ R') (m : ℕ) (b b' : Fin m → R), IsCornerTrace j q q' ε b b'
  /-- The strip into the smaller corner on the right is induced from the smaller strip. -/
  pull_bijective : Function.Bijective (Strip.pullHom :
    BalancedTensorProduct hp'.Corner (Strip (NonUnitalRingHom.id R) hp j hp')
      (Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq') →+
        Strip (NonUnitalRingHom.id R) hp j hq')
  /-- The strip out of the smaller corner on the left is induced from the smaller strip. -/
  push_bijective : Function.Bijective (Strip.pushHom :
    BalancedTensorProduct hq'.Corner
      (Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq')
      (Strip j hq' (NonUnitalRingHom.id R) hq) →+ Strip j hp' (NonUnitalRingHom.id R) hq)

/-- A red last strand that is first in the other order: along the quotient map `π` the strip under
it is the smaller strip, and the corner under it is the smaller corner. -/
structure IsRedSweep (j : R' →ₙ+* R) (hp' : IsIdempotentElem p') (hq : IsIdempotentElem q)
    (hq' : IsIdempotentElem q') (π : hq.Corner →+* hq'.Corner)
    (Φ : Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq' →+
      Strip j hp' (NonUnitalRingHom.id R) hq) : Prop where
  /-- The quotient map is onto. -/
  surjective : Function.Surjective π
  /-- The strips agree. -/
  bijective : Function.Bijective Φ
  /-- The left actions agree. -/
  map_smul_left : ∀ (a : hp'.Corner) x, Φ (a • x) = a • Φ x
  /-- The right action passes through `π`. -/
  map_smul_right : ∀ (b : hq.Corner) x, Φ (op (π b) • x) = op b • Φ x
  /-- The corners agree. -/
  exists_of_corner : ∀ y, j p' * y = y → y * j p' = y → ∃ a : hp'.Corner, j (cornerVal a) = y

/-- The strip from `p` to `q` has no higher self-extensions over the corner of `q`, has finite
projective dimension there, and its endomorphisms there are the corner of `p`. -/
structure IsExtFullStrip (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) : Prop where
  /-- No higher self-extensions. -/
  ext : ∀ n : ℕ, Subsingleton (Abelian.Ext
    (ModuleCat.of hq.Cornerᵐᵒᵖ (Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq))
    (ModuleCat.of hq.Cornerᵐᵒᵖ (Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq))
    (n + 1))
  /-- The endomorphisms. -/
  full : Function.Bijective fun a : hp.Corner => DistribSMul.toLinearMap hq.Cornerᵐᵒᵖ
    (Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq) a
  /-- Finite projective dimension. -/
  dimension : ∃ d, HasProjectiveDimensionLT
    (ModuleCat.of hq.Cornerᵐᵒᵖ (Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq)) d

end FloerLinks.Webster

end
