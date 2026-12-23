/-
Graded germs with a top element as germs.
-/
import Canon.Lemmas.GarsideBaxter.Garside.Germ
import Canon.Published3.Garside.Germ

/-!
# Graded germs with a top element

The graded germs of the Garside theory of the dual braid groups are cancellative germs with a bound
and an additive length.

* `Published3.Links.Germ.toGerm`: the germ of a graded germ, with the same products.
* `Published3.Links.Germ.isGarside_toGerm`: it is a Garside germ if there are meets.
* `Published3.Links.Germ.join_eq_lcm`: the joins are the least common right multiples.
* `Published3.Links.Germ.toGerm_mirror`: the mirror image is the opposite germ.
-/

noncomputable section

namespace Published3.Links.Germ

open GarsideBaxter

variable {P : Type*}

open Classical in
/-- The product of two elements of a graded germ, if it is defined. -/
def partialMul (G : PreGerm P) (a b : P) : Option P :=
  if h : ∃ c, G.IsMul a b c then some h.choose else none

theorem partialMul_eq_some_iff {G : PreGerm P} {a b c : P} :
    partialMul G a b = some c ↔ G.IsMul a b c := by
  unfold partialMul
  split_ifs with h
  · rw [Option.some_inj]
    exact ⟨fun hc => hc ▸ h.choose_spec, G.unique h.choose_spec⟩
  · exact iff_of_false (by simp) fun hc => h ⟨c, hc⟩

/-- **The germ of a graded germ**, with the same unit and the same products. -/
def toGerm (G : PreGerm P) : Published3.Germ P where
  one := G.one
  mul := partialMul G
  one_mul a := partialMul_eq_some_iff.2 (G.one_isMul a)
  mul_one a := partialMul_eq_some_iff.2 (G.isMul_one a)
  mul_assoc a b c := Option.ext fun d => by
    simp only [Option.bind_eq_some_iff, partialMul_eq_some_iff]
    exact G.assoc

theorem toGerm_mul_eq_some_iff {G : PreGerm P} {a b c : P} :
    (toGerm G).mul a b = some c ↔ G.IsMul a b c :=
  partialMul_eq_some_iff

/-- Left divisibility is the same. -/
theorem leftDvd_toGerm_iff {G : PreGerm P} {a b : P} : (toGerm G).LeftDvd a b ↔ G.Pre a b :=
  exists_congr fun _ => toGerm_mul_eq_some_iff

/-- The germ is cancellative. -/
theorem isCancellative_toGerm (G : PreGerm P) : (toGerm G).IsCancellative where
  left h h' := G.cancel_left (toGerm_mul_eq_some_iff.1 h) (toGerm_mul_eq_some_iff.1 h')
  right h h' := G.cancel_right (toGerm_mul_eq_some_iff.1 h) (toGerm_mul_eq_some_iff.1 h')

/-- The top element bounds the germ. -/
theorem isBounded_toGerm (G : PreGerm P) : (toGerm G).IsBounded G.top where
  leftDvd a := (G.exists_rc a).imp fun _ => toGerm_mul_eq_some_iff.2
  rightDvd a := (G.exists_lc a).imp fun _ => toGerm_mul_eq_some_iff.2

/-- **A graded germ with meets is a Garside germ.** -/
theorem isGarside_toGerm (G : GarsideGerm P) : (toGerm G.toPreGerm).IsGarside G.top where
  toIsCancellative := isCancellative_toGerm _
  toIsBounded := isBounded_toGerm _
  exists_norm := ⟨G.len, fun _ => G.eq_one, fun _ _ _ h =>
    (G.len_add (toGerm_mul_eq_some_iff.1 h)).ge⟩
  exists_gcd a b := by
    simp only [leftDvd_toGerm_iff]
    exact G.exists_meet a b

/-- **The join is the least common right multiple.** -/
theorem join_eq_lcm (G : GarsideGerm P) (a b : P) :
    GarsideGerm.join G a b = Published3.Germ.IsGarside.lcm (isGarside_toGerm G) a b := by
  obtain ⟨ha, hb, h⟩ := ((isGarside_toGerm G).exists_lcm a b).choose_spec
  exact (GarsideGerm.join_pre (leftDvd_toGerm_iff.1 ha) (leftDvd_toGerm_iff.1 hb)).antisymm
    (leftDvd_toGerm_iff.1 (h _ (leftDvd_toGerm_iff.2 (G.left_pre_join a b))
      (leftDvd_toGerm_iff.2 (G.right_pre_join a b))))

/-- **The mirror image is the opposite germ.** -/
theorem toGerm_mirror (G : GarsideGerm P) :
    toGerm (GarsideGerm.mirror G).toPreGerm =
      Published3.Germ.opposite (toGerm G.toPreGerm) := rfl

end Published3.Links.Germ
