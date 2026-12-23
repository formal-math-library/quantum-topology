import Canon.Lemmas.GarsideBaxter.Garside.Germ
import Canon.Published3.Garside.Germ

/-!
# Divisors and complements in Garside germs

The germs of the proofs, `GarsideBaxter.PreGerm`, have a ternary relation for the partial product.
Read with values in `Option` it gives an official germ, which is cancellative and bounded, and the
divisors, the complements in the top element and the greatest common divisors are the official ones.

## Main definitions and results

* `toGerm`: the official germ.
* `pre_iff_leftDvd`: left divisibility.
* `rc_eq_rightComplement`, `lc_eq_leftComplement`, `conj_eq_garsideMap`: the complements.
* `meet_eq_gcd`: the greatest common left divisors.
-/

namespace Published3.Links.GermComplement

open GarsideBaxter
open scoped Classical

variable {P : Type*} (G : PreGerm P)

/-- The partial product with values in `Option`. -/
noncomputable def partialMul (a b : P) : Option P :=
  if h : ∃ c, G.IsMul a b c then some h.choose else none

variable {G} in
/-- The products of the two germs. -/
theorem partialMul_eq_some_iff {a b c : P} : partialMul G a b = some c ↔ G.IsMul a b c := by
  unfold partialMul
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,
      fun hc => congrArg some (G.unique h.choose_spec hc)⟩
  · exact ⟨fun e => (nomatch e), fun hc => (h ⟨c, hc⟩).elim⟩

/-- The official germ of a germ. -/
noncomputable def toGerm : Germ P where
  one := G.one
  mul := partialMul G
  one_mul a := partialMul_eq_some_iff.2 (G.one_isMul a)
  mul_one a := partialMul_eq_some_iff.2 (G.isMul_one a)
  mul_assoc a b c := Option.ext fun d => by
    simp only [Option.bind_eq_some_iff, partialMul_eq_some_iff, G.assoc]

/-- Left divisibility agrees. -/
theorem pre_iff_leftDvd (a b : P) : G.Pre a b ↔ (toGerm G).LeftDvd a b :=
  exists_congr fun _ => partialMul_eq_some_iff.symm

/-- The germ is cancellative. -/
theorem isCancellative : (toGerm G).IsCancellative where
  left h h' := G.cancel_left (partialMul_eq_some_iff.1 h) (partialMul_eq_some_iff.1 h')
  right h h' := G.cancel_right (partialMul_eq_some_iff.1 h) (partialMul_eq_some_iff.1 h')

/-- The germ is bounded by the top element. -/
theorem isBounded : (toGerm G).IsBounded G.top where
  leftDvd a := (pre_iff_leftDvd G a _).1 (G.pre_top a)
  rightDvd a := (G.exists_lc a).imp fun _ h => partialMul_eq_some_iff.2 h

/-- The right complements agree. -/
theorem rc_eq_rightComplement (a : P) :
    G.rc a = Germ.rightComplement (isCancellative G) (isBounded G) a :=
  PreGerm.rc_eq (partialMul_eq_some_iff.1
    ((isCancellative G).existsUnique_mul_eq ((isBounded G).leftDvd a)).choose_spec.1)

/-- The left complements agree. -/
theorem lc_eq_leftComplement (a : P) :
    G.lc a = Germ.leftComplement (isCancellative G) (isBounded G) a :=
  PreGerm.lc_eq (partialMul_eq_some_iff.1 ((isCancellative G).opposite.existsUnique_mul_eq
    ((isBounded G).opposite.leftDvd a)).choose_spec.1)

/-- The conjugations by the top element agree. -/
theorem conj_eq_garsideMap (a : P) :
    G.conj a = Germ.garsideMap (isCancellative G) (isBounded G) a := by
  rw [PreGerm.conj, rc_eq_rightComplement, rc_eq_rightComplement, Germ.garsideMap]

/-- A germ with greatest common left divisors is an official Garside germ. -/
theorem isGarside (G : GarsideGerm P) : (toGerm G.toPreGerm).IsGarside G.top where
  toIsCancellative := isCancellative _
  toIsBounded := isBounded _
  exists_norm := ⟨G.len, fun _ => G.eq_one, fun _ _ _ h =>
    (G.len_add (partialMul_eq_some_iff.1 h)).ge⟩
  exists_gcd a b := by
    simp only [← pre_iff_leftDvd]
    exact G.exists_meet a b

/-- The greatest common left divisors agree. -/
theorem meet_eq_gcd (G : GarsideGerm P) (a b : P) : G.meet a b = (isGarside G).gcd a b := by
  have e := pre_iff_leftDvd G.toPreGerm
  obtain ⟨h1, h2, h3⟩ := ((isGarside G).exists_gcd a b).choose_spec
  exact ((e _ _).2 (h3 _ ((e _ _).1 (G.meet_left a b)) ((e _ _).1 (G.meet_right a b)))).antisymm
    (GarsideGerm.pre_meet ((e _ _).2 h1) ((e _ _).2 h2))

end Published3.Links.GermComplement
