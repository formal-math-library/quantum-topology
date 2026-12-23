/-
Sign assignments of both types exist on the odd Khovanov cube of a planar code.
-/
import Canon.Lemmas.Khovanov.Odd.FaceTypes

/-!
# Sign assignments of types X and Y

The signs of `KhovanovOdd.exists_edgeSigns` at the under darts of the turned arrows make the faces
of type A even and those of type C odd, and decide the faces of types X and Y by the chosen
convention.  Signs of either type make every face anticommute, with coefficients in any ring.

* `OddKhovanov.exists_isTypeXAssignment`, `exists_isTypeYAssignment`: both types of signs exist.
* `OddKhovanov.isAnticommuting_of_isTypeXAssignment_or_isTypeYAssignment`: either makes the
  faces anticommute.
* `OddKhovanov.signed_path_add_signed_path'`: the signed composites cancel over every ring.
-/

namespace OddKhovanov

open Diagram KhovanovOdd

universe u

variable {D : PD}

/-- There are signs on the edges with the prescribed product on every face. -/
theorem exists_sign_eq_squareSign (a : Arrows D) (ty : Bool) :
    ∃ ε : Edge D → ℤˣ, ∀ f : Face D,
      ((f.sign ε : ℤˣ) : ℤ) = squareSign D (underTail a) ty f.source f.fst f.snd := by
  obtain ⟨w, hw, h⟩ := exists_edgeSigns D (underTail a) (isOver_underTail a) ty
  refine ⟨fun e => ⟨w e.1.1 e.1.2, w e.1.1 e.1.2, hw _ _, hw _ _⟩, fun f => ?_⟩
  rw [← h f.source f.fst f.snd f.fst_ne_snd f.source_fst f.source_snd]
  rfl

/-- **A sign assignment of type X exists.** -/
theorem exists_isTypeXAssignment (a : Arrows D) : ∃ ε, IsTypeXAssignment a ε := by
  obtain ⟨ε, h⟩ := exists_sign_eq_squareSign a false
  refine ⟨ε, fun f => ⟨fun hf => Units.ext ?_, fun hf => Units.ext ?_⟩⟩
  · rw [h f, squareSign_eq_one_of a false f (by simpa using hf), Units.val_one]
  · rw [h f, squareSign_eq_neg_one_of a false f (by simpa using hf), Units.val_neg, Units.val_one]

/-- **A sign assignment of type Y exists.** -/
theorem exists_isTypeYAssignment (a : Arrows D) : ∃ ε, IsTypeYAssignment a ε := by
  obtain ⟨ε, h⟩ := exists_sign_eq_squareSign a true
  refine ⟨ε, fun f => ⟨fun hf => Units.ext ?_, fun hf => Units.ext ?_⟩⟩
  · rw [h f, squareSign_eq_one_of a true f (by simpa using hf), Units.val_one]
  · rw [h f, squareSign_eq_neg_one_of a true f (by simpa using hf), Units.val_neg, Units.val_one]

/-- The product of the signs of a face of an assignment of either type, away from ladybug
configurations, is the prescribed one. -/
theorem sign_eq_squareSign {a : Arrows D} {ε : Edge D → ℤˣ}
    (h : IsTypeXAssignment a ε ∨ IsTypeYAssignment a ε) (f : Face D)
    (hf : ¬ KhovanovB.IsLadybug D f.source f.fst f.snd) :
    ((f.sign ε : ℤˣ) : ℤ) = squareSign D (underTail a) false f.source f.fst f.snd := by
  have hA : IsTypeA a f → f.sign ε = 1 := fun hA =>
    h.elim (fun h => (h f).1 (Or.inl hA)) (fun h => (h f).1 (Or.inl hA))
  have hC : IsTypeC a f → f.sign ε = -1 := fun hC =>
    h.elim (fun h => (h f).2 (Or.inl hC)) (fun h => (h f).2 (Or.inl hC))
  rcases (face_type a f).1 with ht | ht | ht | ht
  · rw [hA ht, squareSign_eq_one_of a false f (Or.inl ht), Units.val_one]
  · rw [hC ht, squareSign_eq_neg_one_of a false f (Or.inl ht), Units.val_neg, Units.val_one]
  · exact absurd ht.1 hf
  · exact absurd ht.1 hf

/-- **The signed composites around every face cancel**, with coefficients in any ring, for signs
of either type. -/
theorem signed_path_add_signed_path' (R : Type u) [CommRing R] {a : Arrows D} {ε : Edge D → ℤˣ}
    (h : IsTypeXAssignment a ε ∨ IsTypeYAssignment a ε) (f : Face D) :
    (((ε f.edge₁ * ε f.edge₂ : ℤˣ) : ℤ) : R) • f.path R a +
      (((ε f.edge₃ * ε f.edge₄ : ℤˣ) : ℤ) : R) • f.path' R a = 0 := by
  rcases face_kind R a false f with ⟨hl, -, he⟩ | ⟨h0, h0', -⟩
  · have hv : ∀ u : ℤˣ, (u : ℤ) * u = 1 := fun u => by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    rw [he, ← sign_eq_squareSign h f hl, smul_smul, ← add_smul, ← Int.cast_mul, ← Int.cast_add]
    convert zero_smul R (f.path' R a)
    rw [← Int.cast_zero (R := R)]
    congr 1
    simp only [Face.sign, Units.val_mul]
    linear_combination -(((ε f.edge₃ : ℤ) * (ε f.edge₄ : ℤ)) *
      ((ε f.edge₂ : ℤ) * (ε f.edge₂ : ℤ))) * hv (ε f.edge₁) -
      ((ε f.edge₃ : ℤ) * (ε f.edge₄ : ℤ)) * hv (ε f.edge₂)
  · rw [h0, h0', smul_zero, smul_zero, add_zero]

/-- **Signs of either type make every face anticommute.** -/
theorem isAnticommuting_of_isTypeXAssignment_or_isTypeYAssignment {a : Arrows D}
    {ε : Edge D → ℤˣ} (h : IsTypeXAssignment a ε ∨ IsTypeYAssignment a ε) :
    IsAnticommuting a ε := fun f => by
  simpa only [Int.cast_id] using signed_path_add_signed_path' ℤ h f

/-- Signs of type X make every face anticommute. -/
theorem IsTypeXAssignment.isAnticommuting {a : Arrows D} {ε : Edge D → ℤˣ}
    (h : IsTypeXAssignment a ε) : IsAnticommuting a ε :=
  isAnticommuting_of_isTypeXAssignment_or_isTypeYAssignment (Or.inl h)

/-- Signs that make every face anticommute exist. -/
theorem exists_isAnticommuting (a : Arrows D) : ∃ ε, IsAnticommuting a ε :=
  (exists_isTypeXAssignment a).imp fun _ h => h.isAnticommuting

end OddKhovanov
