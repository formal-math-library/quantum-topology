import Canon.Lemmas.FurtherTheory.RTDefect.UnitMultimodule

/-!
# Multimodules with a frame

A list of signed algebras that starts with a trivial algebra is left by no rotation, if the sign of
this algebra is chosen well.  Then the cyclic multimodules over the list are all modules over the
tensor product of the others.

* `FurtherTheory.RTDefect.CyclicMultimodule.isAsymmetric_cons_or`: the choice of the sign.
* `FurtherTheory.RTDefect.CyclicMultimodule.bijective_tailMod`: the comparison.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat

noncomputable section

universe u v w t

namespace FurtherTheory.RTDefect

/-- A rotation of a nonempty list as a sum. -/
theorem finRotate_pow_apply {n : ℕ} (p : ℕ) (i : Fin (n + 1)) :
    (finRotate (n + 1) ^ p) i = i + Fin.ofNat (n + 1) p :=
  Fin.ext ((val_finRotate_pow p i).trans (by simp [Fin.val_add]))

/-- Restriction along an isomorphism of algebras is bijective on modules. -/
theorem bijective_comap {C : Type*} [Category* C] [MonoidalCategory C] {A D : C} [MonObj A]
    [MonObj D] (f : A ⟶ D) [IsMonHom f] [IsIso f] :
    Function.Bijective (Mod.comap f : CategoryTheory.Mod C D ⥤ CategoryTheory.Mod C A).obj := by
  have key {A D : C} [MonObj A] [MonObj D] (f : A ⟶ D) (g : D ⟶ A) [IsMonHom f] [IsMonHom g]
      (h : f ≫ g = 𝟙 A) (M : CategoryTheory.Mod C A) :
      (Mod.comap f).obj ((Mod.comap g).obj M) = M :=
    congrArg (@CategoryTheory.Mod.mk _ _ _ _ _ _ _ _ M.X) (ModObj.ext _ _ (by
      change f ▷ M.X ≫ g ▷ M.X ≫ M.mod.smul = M.mod.smul
      rw [← comp_whiskerRight_assoc, h, id_whiskerRight, Category.id_comp]))
  exact Function.bijective_iff_has_inverse.2
    ⟨(Mod.comap (asIso f).inv).obj, key _ f (asIso f).inv_hom_id, key f _ (asIso f).hom_inv_id⟩

namespace CyclicMultimodule

/-- Of two lists that differ in the first place alone, one is asymmetric. -/
theorem isAsymmetric_cons_or {L : Type t} {n : ℕ} (a : Fin n → L × ℤˣ) {x y : L × ℤˣ} (h : x ≠ y) :
    IsAsymmetric (Fin.cons x a : Fin (n + 1) → L × ℤˣ) ∨
      IsAsymmetric (Fin.cons y a : Fin (n + 1) → L × ℤˣ) := by
  let w (x : L × ℤˣ) : Fin (n + 1) → L × ℤˣ := Fin.cons x a
  have hw {i : Fin (n + 1)} (hi : i ≠ 0) : w x i = w y i := by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
    rfl
  have key {z : L × ℤˣ} (hz : ¬IsAsymmetric (w z)) :
      ∃ p : Fin (n + 1), p ≠ 0 ∧ ∀ i, w z (i + p) = w z i := by
    unfold IsAsymmetric at hz
    push Not at hz
    obtain ⟨p, h0, hp, hi⟩ := hz
    refine ⟨⟨p, hp⟩, fun h => h0.ne' (congrArg Fin.val h), fun i => ?_⟩
    rw [← hi i, finRotate_pow_apply]
    congr 2
    exact Fin.ext (Nat.mod_eq_of_lt hp).symm
  by_contra! hc
  obtain ⟨p, hp, hp'⟩ := key hc.1
  obtain ⟨q, hq, hq'⟩ := key hc.2
  refine h ?_
  have h1 : w x 0 = w y p := by rw [← hp' 0, zero_add, hw hp]
  by_cases hpq : p + q = 0
  · exact h1.trans ((hq' p).symm.trans (congrArg (w y) hpq))
  · calc w x 0 = w y (p + q) := h1.trans (hq' p).symm
      _ = w x (q + p) := by rw [← hw hpq, add_comm]
      _ = w y q := (hp' q).trans (hw hq)
      _ = w y 0 := by rw [← hq' 0, zero_add]

variable {k : Type u} [CommRing k] {B : LinearRibbonCat.{v, w} k} {L : Type t} {alg : L → Mon B.Obj}
  {n : ℕ} {x : L × ℤˣ} {a : Fin n → L × ℤˣ}

/-- A cyclic multimodule as a module over the tensor product of all signed algebras but the
first. -/
def tailMod (M : CyclicMultimodule B alg (Fin.cons x a : Fin (n + 1) → L × ℤˣ)) :
    CategoryTheory.Mod B.Obj (tensorAlgebra fun i => signedAlgebra B alg (a i)).X :=
  (Mod.comap (inclSnd (signedAlgebra B alg x)
    (tensorAlgebra fun i => signedAlgebra B alg (a i))).hom).obj M.toMod

/-- **Multimodules with a frame.**  Over an asymmetric list that starts with a trivial algebra the
cyclic multimodules are the modules over the tensor product of the others. -/
theorem bijective_tailMod (hx : IsIso η[(alg x.1).X])
    (hl : IsAsymmetric (Fin.cons x a : Fin (n + 1) → L × ℤˣ)) :
    Function.Bijective (tailMod : CyclicMultimodule B alg (Fin.cons x a) → _) := by
  have : IsIso (inclSnd (signedAlgebra B alg x)
    (tensorAlgebra fun i => signedAlgebra B alg (a i))).hom := by
    have := isIso_one_signedAlgebra x.1 x.2 hx
    rw [inclSnd_hom]
    infer_instance
  exact (bijective_comap _).comp (bijective_toMod n.succ_ne_zero hl)

end CyclicMultimodule

end FurtherTheory.RTDefect

end
