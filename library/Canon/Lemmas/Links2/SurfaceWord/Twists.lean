import Canon.Published2.SurfaceWord.Twists

/-!
# The images of the generators under the Dehn twists that fix the surface word

The images of the generators `a i` and `b i` under the twists about the curves of Lickorish, the
twists about separating curves, and the exchange of two handles.
-/

namespace Published2.SurfaceWord

open FreeGroup (of map)

variable {g : ℕ}

/-- Two mapping classes are equal if they agree on the generators. -/
theorem stabilizer_ext {φ ψ : stabilizer g} (ha : ∀ i, φ.1 (a i) = ψ.1 (a i))
    (hb : ∀ i, φ.1 (b i) = ψ.1 (b i)) : φ = ψ := by
  refine Subtype.ext (MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ ?_))
  rintro (i | i)
  · exact ha i
  · exact hb i

section OneHandle

variable (i : Fin g)

theorem twist_a (k : Fin g) : (twist i).1 (a k) = if k = i then a k * b k else a k :=
  FreeGroup.lift_apply_of (f := Sum.elim (fun k => if k = i then a k * b k else a k) b)
    (x := .inl k)

theorem twist_b (k : Fin g) : (twist i).1 (b k) = b k :=
  FreeGroup.lift_apply_of (f := Sum.elim (fun k => if k = i then a k * b k else a k) b)
    (x := .inr k)

theorem twistA_a (k : Fin g) : (twistA i).1 (a k) = a k :=
  FreeGroup.lift_apply_of (f := Sum.elim a fun k => if k = i then b k * (a k)⁻¹ else b k)
    (x := .inl k)

theorem twistA_b (k : Fin g) : (twistA i).1 (b k) = if k = i then b k * (a k)⁻¹ else b k :=
  FreeGroup.lift_apply_of (f := Sum.elim a fun k => if k = i then b k * (a k)⁻¹ else b k)
    (x := .inr k)

end OneHandle

section TwoHandles

theorem exchange_a {n : ℕ} (i : Fin n) (k : Fin (n + 1)) :
    (exchange i).1 (a k) = if k = i.castSucc then rim k * a i.succ * (rim k)⁻¹ else
      if k = i.succ then a i.castSucc else a k :=
  FreeGroup.lift_apply_of ..

theorem exchange_b {n : ℕ} (i : Fin n) (k : Fin (n + 1)) :
    (exchange i).1 (b k) = if k = i.castSucc then rim k * b i.succ * (rim k)⁻¹ else
      if k = i.succ then b i.castSucc else b k :=
  FreeGroup.lift_apply_of ..

/-- The curve `b i * (a i)⁻¹ * (b i)⁻¹ * a j` that joins the handles `i` and `j`. -/
def joiningCurve (i j : Fin g) : FreeGroup (Fin g ⊕ Fin g) :=
  b i * (a i)⁻¹ * (b i)⁻¹ * a j

variable {i j : Fin g} (h : i.1 + 2 ≤ g)

theorem twistC_fst_a : (twistC h).1 (a i) = a i :=
  subsurface_of h _ (.inl 0)

theorem twistC_of_ne (hj : j.1 = i.1 + 1) {l : Fin g} (hl : l ≠ i) (hl' : l ≠ j) :
    (twistC h).1 (a l) = a l ∧ (twistC h).1 (b l) = b l :=
  subsurface_of_outside h _ (by
    have := Fin.val_ne_of_ne hl
    have := Fin.val_ne_of_ne hl'
    omega)

variable (hj : j.1 = i.1 + 1)
include hj

theorem twistC_fst_b : (twistC h).1 (b i) = joiningCurve i j * b i := by
  obtain ⟨j, hj'⟩ := j
  subst hj
  exact subsurface_of h _ (.inr 0)

theorem twistC_snd_a : (twistC h).1 (a j) = joiningCurve i j * a j * (joiningCurve i j)⁻¹ := by
  obtain ⟨j, hj'⟩ := j
  subst hj
  exact subsurface_of h _ (.inl 1)

theorem twistC_snd_b : (twistC h).1 (b j) = b j * (joiningCurve i j)⁻¹ := by
  obtain ⟨j, hj'⟩ := j
  subst hj
  exact subsurface_of h _ (.inr 1)

end TwoHandles

section Bounding

variable {p k : ℕ} (h : p + k ≤ g)

theorem boundingTwist_of (x : Fin k ⊕ Fin k) :
    (boundingTwist h).1 (of (handles h x)) = map (handles h) (SurfaceGroup.relator k) *
      of (handles h x) * (map (handles h) (SurfaceGroup.relator k))⁻¹ := by
  refine (subsurface_of h _ x).trans ?_
  rw [MulAut.conj_apply, map_mul, map_mul, map_inv, FreeGroup.map.of]

/-- The twist round all handles is the conjugation with the surface word. -/
theorem boundingTwist_all :
    (boundingTwist (Nat.zero_add g).le).1 = MulAut.conj (SurfaceGroup.relator g) := by
  refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun x => ?_)
  have h := boundingTwist_of (Nat.zero_add g).le x
  rw [handles_self, FreeGroup.map.id] at h
  exact h

theorem boundingTwist_of_outside {i : Fin g} (hi : i.1 < p ∨ p + k ≤ i.1) :
    (boundingTwist h).1 (a i) = a i ∧ (boundingTwist h).1 (b i) = b i :=
  subsurface_of_outside h _ hi

end Bounding

end Published2.SurfaceWord
