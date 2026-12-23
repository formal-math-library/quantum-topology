import Canon.HigherCat.GammaComplete
import Canon.Lemmas.HigherCat.ElementsSegal
import Canon.Lemmas.HigherCat.ZeroLineSquareSegal

/-!
# The 2-category of the zero space and the line is complete

In the 2-category of the unit and the object `Z` (`Canon.Lemmas.HigherCat.ZeroLineSquare`) a
1-morphism with a left inverse and a right inverse is an identity, and so is a 2-morphism: the
truth value of a composite is the conjunction of the truth values, and an identity has the
largest truth value allowed. So the nerves in both directions are complete Segal spaces, and
the functor `zeroSquareGamma` is a symmetric monoidal complete 2-fold Segal space: a symmetric
monoidal 2-category in which an object has a dual and all 1-morphisms have adjoints, while the
1-morphisms from `Z` to the unit and back are not invertible.

## Main results

* `HigherCat.isCompleteSegalSpace_comp_discrete_of_forall_δ_δ`: the nerve of a strict Segal
  simplicial set is complete when an edge with a left and a right inverse is degenerate.
* `HigherCat.isCompleteNFoldSegal_zeroSquareSpace`: the space of `m`-tuples is a complete
  2-fold Segal space.
* `HigherCat.isSymmetricMonoidalComplete_zeroSquareGamma`: `zeroSquareGamma` is a symmetric
  monoidal complete 2-fold Segal space.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat

universe u

/-- The simplicial space with discrete levels of a strict Segal simplicial set is a complete
Segal space as soon as an edge that has a left inverse and a right inverse is degenerate: if it
is the last face of a `2`-simplex and the first face of another one, and the middle faces of
both are degenerate, then it is degenerate. -/
theorem isCompleteSegalSpace_comp_discrete_of_forall_δ_δ (X : SSet.{u}) [X.IsStrictSegal]
    (h : ∀ t t' : X _⦋2⦌, (∃ v, X.σ 0 v = X.δ 1 t) → (∃ v, X.σ 0 v = X.δ 1 t') →
      X.δ 2 t = X.δ 0 t' → ∃ v, X.σ 0 v = X.δ 2 t) :
    IsCompleteSegalSpace (X ⋙ discrete) := by
  refine (isCompleteSegalSpace_comp_discrete_iff_forall_isInvertible X).2
    ⟨inferInstance, fun e => ⟨fun he => ?_, ?_⟩⟩
  · obtain ⟨⟨g, ⟨c⟩⟩, ⟨g', ⟨c'⟩⟩⟩ := (isInvertible_comp_discrete_iff_exists_compStruct X e).1 he
    obtain ⟨v, hv⟩ := h c.simplex c'.simplex ⟨_, (SSet.Edge.id_edge _).symm.trans c.d₁.symm⟩
      ⟨_, (SSet.Edge.id_edge _).symm.trans c'.d₁.symm⟩ (c.d₂.trans c'.d₀.symm)
    exact ⟨v, hv.trans c.d₂⟩
  · rintro ⟨v, rfl⟩
    exact isInvertible_degenerate (X := X ⋙ discrete) v

/-- Truth values `t` of a triangle and `s` of a second triangle, the first side of the first
being the second side of the second: if the third sides of both are identities, the common side
is an identity. -/
theorem Bool.eq_of_and_eq_of_and_eq : ∀ t00 t01 t11 t12 t02 s01 s02 s22 : Bool,
    t00 = t02 → (t01 && t12) = t02 → (t00 && t01) = t01 → (t01 && t11) = t01 →
      t11 = s22 → s22 = s02 → (s01 && t01) = s02 → t01 = t00 ∧ t11 = t00 := by
  decide

variable (m : ℕ)

/-- The nerve of the `m`-tuples of objects and 1-morphisms is a complete Segal space: a
1-morphism with a left and a right inverse is an identity. -/
theorem isCompleteSegalSpace_zeroSquareCol_zero :
    IsCompleteSegalSpace (zeroSquareCol m 0 ⋙ discrete) := by
  refine isCompleteSegalSpace_comp_discrete_of_forall_δ_δ _ fun t t' ⟨v, hv⟩ ⟨v', hv'⟩ h =>
    ⟨(zeroSquareCol m 0).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op t, ?_⟩
  apply Subtype.ext
  funext P Q
  have e00 : (v.1 P Q).val 0 0 0 0 = (t.1 P Q).val 0 0 0 0 :=
    congrArg (fun z : (zeroSquareCol m 0) _⦋1⦌ => (z.1 P Q).val 0 0 0 0) hv
  have e02 : (v.1 P Q).val 0 0 0 0 = (t.1 P Q).val 0 2 0 0 :=
    congrArg (fun z : (zeroSquareCol m 0) _⦋1⦌ => (z.1 P Q).val 0 1 0 0) hv
  have e22' : (v'.1 P Q).val 0 0 0 0 = (t'.1 P Q).val 2 2 0 0 :=
    congrArg (fun z : (zeroSquareCol m 0) _⦋1⦌ => (z.1 P Q).val 1 1 0 0) hv'
  have e02' : (v'.1 P Q).val 0 0 0 0 = (t'.1 P Q).val 0 2 0 0 :=
    congrArg (fun z : (zeroSquareCol m 0) _⦋1⦌ => (z.1 P Q).val 0 1 0 0) hv'
  have h01 : (t.1 P Q).val 0 1 0 0 = (t'.1 P Q).val 1 2 0 0 :=
    congrArg (fun z : (zeroSquareCol m 0) _⦋1⦌ => (z.1 P Q).val 0 1 0 0) h
  have h11 : (t.1 P Q).val 1 1 0 0 = (t'.1 P Q).val 2 2 0 0 :=
    congrArg (fun z : (zeroSquareCol m 0) _⦋1⦌ => (z.1 P Q).val 1 1 0 0) h
  obtain ⟨k1, k2⟩ := Bool.eq_of_and_eq_of_and_eq _ _ _ _ _ _ _ _ (e00.symm.trans e02)
    ((t.1 P Q).and₁ 0 1 2 0 0 (by decide) (by decide))
    ((t.1 P Q).and₁ 0 0 1 0 0 (by decide) (by decide))
    ((t.1 P Q).and₁ 0 1 1 0 0 (by decide) (by decide)) h11 (e22'.symm.trans e02')
    ((congrArg (fun x => (t'.1 P Q).val 0 1 0 0 && x) h01).trans
      ((t'.1 P Q).and₁ 0 1 2 0 0 (by decide) (by decide)))
  apply ZeroLineSquare.ext
  funext a b u w
  obtain rfl : u = 0 := Fin.fin_one_eq_zero u
  obtain rfl : w = 0 := Fin.fin_one_eq_zero w
  fin_cases a <;> fin_cases b
  · rfl
  · exact k1.symm
  · exact k1.symm.trans ((t.1 P Q).symm₁ 0 1 0 0)
  · exact k2.symm

/-- The nerve of the `m`-tuples of chains of 1-morphisms and the 2-morphisms between them is a
complete Segal space: a 2-morphism with a left and a right inverse is an identity. -/
theorem isCompleteSegalSpace_zeroSquareRow (i : ℕ) :
    IsCompleteSegalSpace (zeroSquareRow m i ⋙ discrete) := by
  refine isCompleteSegalSpace_comp_discrete_of_forall_δ_δ _ fun t t' ⟨v, hv⟩ ⟨v', hv'⟩ h =>
    ⟨(zeroSquareRow m i).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op t, ?_⟩
  apply Subtype.ext
  funext P Q
  apply ZeroLineSquare.ext
  funext a b u w
  have e00 : (v.1 P Q).val a b 0 0 = (t.1 P Q).val a b 0 0 :=
    congrArg (fun z : (zeroSquareRow m i) _⦋1⦌ => (z.1 P Q).val a b 0 0) hv
  have e02 : (v.1 P Q).val a b 0 0 = (t.1 P Q).val a b 0 2 :=
    congrArg (fun z : (zeroSquareRow m i) _⦋1⦌ => (z.1 P Q).val a b 0 1) hv
  have e22' : (v'.1 P Q).val a b 0 0 = (t'.1 P Q).val a b 2 2 :=
    congrArg (fun z : (zeroSquareRow m i) _⦋1⦌ => (z.1 P Q).val a b 1 1) hv'
  have e02' : (v'.1 P Q).val a b 0 0 = (t'.1 P Q).val a b 0 2 :=
    congrArg (fun z : (zeroSquareRow m i) _⦋1⦌ => (z.1 P Q).val a b 0 1) hv'
  have h01 : (t.1 P Q).val a b 0 1 = (t'.1 P Q).val a b 1 2 :=
    congrArg (fun z : (zeroSquareRow m i) _⦋1⦌ => (z.1 P Q).val a b 0 1) h
  have h11 : (t.1 P Q).val a b 1 1 = (t'.1 P Q).val a b 2 2 :=
    congrArg (fun z : (zeroSquareRow m i) _⦋1⦌ => (z.1 P Q).val a b 1 1) h
  obtain ⟨k1, k2⟩ := Bool.eq_of_and_eq_of_and_eq _ _ _ _ _ _ _ _ (e00.symm.trans e02)
    ((t.1 P Q).and₂ a b 0 1 2 (by decide) (by decide))
    ((t.1 P Q).and₂ a b 0 0 1 (by decide) (by decide))
    ((t.1 P Q).and₂ a b 0 1 1 (by decide) (by decide)) h11 (e22'.symm.trans e02')
    ((congrArg (fun x => (t'.1 P Q).val a b 0 1 && x) h01).trans
      ((t'.1 P Q).and₂ a b 0 1 2 (by decide) (by decide)))
  fin_cases u <;> fin_cases w
  · rfl
  · exact k1.symm
  · exact k1.symm.trans ((t.1 P Q).symm₂ a b 0 1)
  · exact k2.symm

open NUpleSimplicialSpace in
/-- The 2-uple simplicial space of `m`-tuples is a complete 2-fold Segal space. -/
theorem isCompleteNFoldSegal_zeroSquareSpace : IsCompleteNFoldSegal (zeroSquareSpace m) := by
  refine ⟨isNFoldSegal_zeroSquareSpace m, fun k => discrete_kanComplex _, fun i k => ?_⟩
  induction i using Fin.lastCases with
  | last => exact isCompleteSegalSpace_zeroSquareRow m (k 0).len
  | cast i =>
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact isCompleteSegalSpace_zeroSquareCol_zero m

/-- The 2-category of the unit and the object `Z`, under its product, is a symmetric monoidal
complete 2-fold Segal space. -/
theorem isSymmetricMonoidalComplete_zeroSquareGamma :
    IsSymmetricMonoidalComplete zeroSquareGamma :=
  ⟨isSymmetricMonoidal_zeroSquareGamma, isCompleteNFoldSegal_zeroSquareSpace⟩

end HigherCat
