import Canon.Lemmas.QuantumGroup.Positivity.Objects.BasicFamily
import Canon.Published3.Category.LocalIntersectionForm

/-!
# The radical of the local intersection form

The proof of positivity for Lusztig's algebra uses summands of finite sums of shifted objects, with
homomorphisms of all degrees. With the homomorphisms of degree zero these summands are the objects
of a linear category. There the homomorphisms of degree `m` from `P` to `X` are those from the
shifted summand `P⟨m⟩`, and the ones that vanish after all maps back are the radical of the local
intersection form.

## Main definitions and results

* `Published3.Links.IntersectionRadical.shift X m`: the shifted summand.
* `Published3.Links.IntersectionRadical.map_nullHoms`: the radical.
-/

noncomputable section

namespace Published3.Links.IntersectionRadical

open CategoryTheory QuantumGroup.PositivityRoute

variable {O A : Type} [Ring A] [Algebra ℝ A] {H : GradedHoms O A} {J : Type}

/-- The category of summands, with the homomorphisms of degree zero. -/
instance : Category (Summand H) where
  Hom X Y := X.corner Y 0
  id X := ⟨X.idem, X.idem_mem_corner⟩
  comp f g := ⟨g.1 * f.1, Summand.mem_corner_of_eq (Summand.mul_mem_corner f.2 g.2) (add_zero 0)⟩
  id_comp f := Subtype.ext (Summand.mul_idem f.2)
  comp_id f := Subtype.ext (Summand.idem_mul f.2)
  assoc _ _ _ := Subtype.ext (Matrix.mul_assoc _ _ _).symm

instance : Preadditive (Summand H) where
  homGroup X Y := inferInstanceAs (AddCommGroup (X.corner Y 0))
  add_comp _ _ _ _ _ _ := Subtype.ext (Matrix.mul_add _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (Matrix.add_mul _ _ _)

instance : Linear ℝ (Summand H) where
  homModule X Y := inferInstanceAs (Module ℝ (X.corner Y 0))
  smul_comp _ _ _ _ _ _ := Subtype.ext (Matrix.mul_smul _ _ _)
  comp_smul _ _ _ _ _ _ := Subtype.ext (Matrix.smul_mul _ _ _)

/-- The summand `X` shifted by `m`. -/
abbrev shift (X : Summand H) (m : ℤ) : Summand H where
  Index := X.Index
  fintype := X.fintype
  obj := X.obj
  shift j := X.shift j + m
  idem := X.idem
  idem_mem i j := H.mem_of_eq (X.idem_mem i j) (by ring)
  idem_mul_idem := X.idem_mul_idem

/-- The homomorphisms from a shifted summand are those of the degree of the shift. -/
theorem corner_shift (P X : Summand H) (m : ℤ) : (shift P m).corner X 0 = P.corner X m := by
  ext f
  refine and_congr_left fun _ => forall₂_congr fun i j => ?_
  rw [show 0 + (P.shift j + m) - X.shift i = m + P.shift j - X.shift i by ring]

/-- The homomorphisms to a shifted summand are those of the opposite degree. -/
theorem corner_shift_right (X P : Summand H) (m : ℤ) :
    X.corner (shift P m) 0 = X.corner P (-m) := by
  ext f
  refine and_congr_left fun _ => forall₂_congr fun i j => ?_
  rw [show 0 + X.shift j - (P.shift i + m) = -m + X.shift j - P.shift i by ring]

/-- **The radical of the local intersection form.** The homomorphisms of degree `m` from a member of
a family to `X` that become zero after every map back are the radical of the official form, at the
shifted member. -/
theorem map_nullHoms (P : J → Summand H) (X : Summand H) (i : J) (m : ℤ) :
    (IsBasicFamily.nullHoms P X i m).map
        (LinearEquiv.ofEq _ _ (corner_shift (P i) X m).symm).toLinearMap =
      LinearMap.ker (localIntersectionForm ℝ (shift (P i) m) X) := by
  ext f
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact LinearMap.ext fun g => Subtype.ext (ha g.1 (corner_shift_right X (P i) m ▸ g.2))
  · intro hf
    refine ⟨⟨f.1, corner_shift (P i) X m ▸ f.2⟩, fun b hb => ?_, rfl⟩
    exact congrArg Subtype.val
      (LinearMap.congr_fun hf ⟨b, (corner_shift_right X (P i) m).symm ▸ hb⟩)

end Published3.Links.IntersectionRadical

end
