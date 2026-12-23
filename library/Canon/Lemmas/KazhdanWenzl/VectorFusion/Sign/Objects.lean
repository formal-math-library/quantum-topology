import Canon.Lemmas.TensorCat.RepParity
import Canon.Lemmas.TensorCat.ScalarAction
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Objects with a sign

Let `C` be a linear category over a field in which `2` is invertible. An object of `C` with an
action of `ℤˣ` is the direct sum of an object with the trivial action and of an object on which `-1`
acts as minus the identity. So the simple objects of `Action C ℤˣ` are the simple objects of `C`
with a character of `ℤˣ`.

## Main results

* `TensorCat.eq_one_or_eq_signChar`: the characters are the trivial one and the sign.
* `TensorCat.exists_binaryBicone_scalarAction`: the decomposition.
* `TensorCat.simple_scalarAction_iff`, `TensorCat.exists_iso_scalarAction`: the simple objects.
* `TensorCat.isSemisimple_action`: `Action C ℤˣ` is semisimple when `C` is.
-/

open CategoryTheory CategoryTheory.Limits Module TensorCat.RepParity

universe w v u

namespace TensorCat

variable {k : Type w} [Field k]

section Characters

/-- A character of `ℤˣ` is determined by its value at `-1`. -/
theorem char_ext {χ ψ : ℤˣ →* k} (h : χ (-1) = ψ (-1)) : χ = ψ := by
  ext u
  rcases Int.units_eq_one_or u with rfl | rfl
  exacts [(map_one χ).trans (map_one ψ).symm, h]

/-- The characters of `ℤˣ` are the trivial one and the sign. -/
theorem eq_one_or_eq_signChar (χ : ℤˣ →* k) : χ = 1 ∨ χ = signChar k := by
  have h : χ (-1) * χ (-1) = 1 := by rw [← map_mul, Int.units_mul_self, map_one]
  exact (mul_self_eq_one_iff.1 h).imp (fun h => char_ext h)
    fun h => char_ext (h.trans (signChar_neg_one k).symm)

theorem signChar_ne_one [NeZero (2 : k)] : signChar k ≠ 1 := fun h => by
  have h1 := DFunLike.congr_fun h (-1)
  rw [signChar_neg_one, MonoidHom.one_apply] at h1
  exact two_ne_zero (α := k) (by linear_combination -h1)

theorem signChar_mul_signChar : signChar k * signChar k = 1 :=
  MonoidHom.ext (signChar_mul_self k)

end Characters

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

section Morphisms

/-- There is no nonzero morphism between objects with different characters. -/
theorem IsScalarAction.hom_eq_zero {χ ψ : ℤˣ →* k} {W W' : Action C ℤˣ} (hW : IsScalarAction χ W)
    (hW' : IsScalarAction ψ W') (h : χ ≠ ψ) (f : W ⟶ W') : f = 0 := by
  have hf : χ (-1) • f.hom = ψ (-1) • f.hom := by
    have := f.comm (-1)
    rwa [hW, hW', Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id] at this
  have h0 : χ (-1) - ψ (-1) ≠ 0 := sub_ne_zero.2 fun h' => h (char_ext h')
  exact Action.Hom.ext ((smul_eq_zero_iff_right h0).1 (by rw [sub_smul, hf, sub_self]))

theorem hom_scalarAction_eq_zero {χ ψ : ℤˣ →* k} (h : χ ≠ ψ) {X Y : C}
    (f : scalarAction χ X ⟶ scalarAction ψ Y) : f = 0 :=
  (isScalarAction_scalarAction χ X).hom_eq_zero (isScalarAction_scalarAction ψ Y) h f

/-- Between objects with the same character the morphisms are those of `C`. -/
theorem finrank_hom_scalarAction_self (χ : ℤˣ →* k) (X Y : C) :
    finrank k (scalarAction χ X ⟶ scalarAction χ Y) = finrank k (X ⟶ Y) :=
  (homEquivOfIsScalarAction (isScalarAction_scalarAction χ X)
    (isScalarAction_scalarAction χ Y)).finrank_eq

theorem finrank_hom_scalarAction_of_ne {χ ψ : ℤˣ →* k} (h : χ ≠ ψ) (X Y : C) :
    finrank k (scalarAction χ X ⟶ scalarAction ψ Y) = 0 :=
  have : Subsingleton (scalarAction χ X ⟶ scalarAction ψ Y) :=
    ⟨fun f g => (hom_scalarAction_eq_zero h f).trans (hom_scalarAction_eq_zero h g).symm⟩
  finrank_zero_of_subsingleton

/-- The action of `-1` decides whether `ℤˣ` acts through a character. -/
theorem isScalarAction_of_neg_one {χ : ℤˣ →* k} {W : Action C ℤˣ}
    (h : W.ρ (-1) = χ (-1) • 𝟙 W.V) : IsScalarAction χ W := fun g => by
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [map_one, map_one, one_smul]
    rfl
  · exact h

/-- An object on which `ℤˣ` acts through a character. -/
def scalarActionIso {χ : ℤˣ →* k} {W : Action C ℤˣ} (h : IsScalarAction χ W) :
    scalarAction χ W.V ≅ W :=
  Action.mkIso (Iso.refl _) fun g => by
    rw [h g]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

end Morphisms

section Sign

variable {C : Type u} [Category.{v} C]

/-- The action of `-1`, as a morphism. -/
def signHom (W : Action C ℤˣ) : W ⟶ W :=
  ⟨W.ρ (-1), fun g => ρ_comp_comm W g (-1)⟩

theorem signHom_comp_self (W : Action C ℤˣ) : signHom W ≫ signHom W = 𝟙 W :=
  Action.Hom.ext (ρ_neg_one_comp_self W)

theorem signHom_comp {W W' : Action C ℤˣ} (f : W ⟶ W') : signHom W ≫ f = f ≫ signHom W' :=
  Action.Hom.ext (f.comm (-1))

/-- A morphism that commutes with the action of `-1`. -/
def homOfNegOne {W W' : Action C ℤˣ} (f : W.V ⟶ W'.V) (h : W.ρ (-1) ≫ f = f ≫ W'.ρ (-1)) :
    W ⟶ W' :=
  ⟨f, fun g => by
    rcases Int.units_eq_one_or g with rfl | rfl
    exacts [by simp, h]⟩

end Sign

theorem isIso_hom_iff {C : Type u} [Category.{v} C] {W W' : Action C ℤˣ} (f : W ⟶ W') :
    IsIso f ↔ IsIso f.hom :=
  ⟨fun _ => inferInstanceAs (IsIso ((Action.forget C ℤˣ).map f)), fun _ => inferInstance⟩

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

theorem simple_scalarAction_iff (χ : ℤˣ →* k) (X : C) : Simple (scalarAction χ X) ↔ Simple X := by
  constructor
  · intro h
    refine ⟨fun {Y} f _ => ?_⟩
    let g : scalarAction χ Y ⟶ scalarAction χ X := (scalarActionFunctor χ).map f
    have hm : Mono g := (Action.forget C ℤˣ).mono_of_mono_map (show Mono f from ‹_›)
    exact ((isIso_hom_iff g).symm.trans (Simple.mono_isIso_iff_nonzero g)).trans
      (not_congr ⟨fun h => congrArg Action.Hom.hom h, fun h => Action.Hom.ext h⟩)
  · intro h
    refine ⟨fun {W} f _ => ?_⟩
    let g : W.V ⟶ X := f.hom
    have hm : Mono g := inferInstanceAs (Mono ((Action.forget C ℤˣ).map f))
    exact ((isIso_hom_iff f).trans (Simple.mono_isIso_iff_nonzero g)).trans
      (not_congr ⟨fun h => Action.Hom.ext h, fun h => congrArg Action.Hom.hom h⟩)

/-- Every simple object with an action of `ℤˣ` is a simple object with a character. -/
theorem exists_iso_scalarAction (k : Type w) [Field k] [Linear k C] (W : Action C ℤˣ) [Simple W] :
    ∃ (χ : ℤˣ →* k) (X : C), Simple X ∧ Nonempty (W ≅ scalarAction χ X) := by
  let t := signHom W
  have ht : t ≫ t = 𝟙 W := signHom_comp_self W
  obtain ⟨χ, hχ⟩ : ∃ χ : ℤˣ →* k, IsScalarAction χ W := by
    by_cases h : t - 𝟙 W = 0
    · refine ⟨1, isScalarAction_of_neg_one ?_⟩
      rw [MonoidHom.one_apply, one_smul]
      exact congrArg (fun f : W ⟶ W => f.hom) (sub_eq_zero.1 h)
    · have := isIso_of_hom_simple h
      have h1 : t + 𝟙 W = 0 := by
        rw [← cancel_epi (t - 𝟙 W)]
        simp [ht]
      refine ⟨signChar k, isScalarAction_of_neg_one ?_⟩
      rw [signChar_neg_one, neg_one_smul]
      exact congrArg (fun f : W ⟶ W => f.hom) (eq_neg_of_add_eq_zero_left h1)
  exact ⟨χ, W.V, (simple_scalarAction_iff χ _).1 (Simple.of_iso (scalarActionIso hχ)),
    ⟨(scalarActionIso hχ).symm⟩⟩

/-- Two simple objects with a character are isomorphic when the objects and the characters are. -/
theorem nonempty_scalarAction_iso_iff {χ ψ : ℤˣ →* k} {X Y : C} [Simple X] :
    Nonempty (scalarAction χ X ≅ scalarAction ψ Y) ↔ χ = ψ ∧ Nonempty (X ≅ Y) := by
  constructor
  · rintro ⟨e⟩
    refine ⟨by_contra fun h => ?_, ⟨(Action.forget C ℤˣ).mapIso e⟩⟩
    have := (simple_scalarAction_iff χ X).2 ‹_›
    exact id_nonzero (scalarAction χ X) (by
      rw [← e.hom_inv_id, hom_scalarAction_eq_zero h e.hom, zero_comp])
  · rintro ⟨rfl, ⟨e⟩⟩
    exact ⟨(scalarActionFunctor χ).mapIso e⟩

/-- **The two halves.** An object with an action of `ℤˣ` is the direct sum of an object with the
trivial action and one on which `-1` acts as minus the identity. -/
theorem exists_binaryBicone_scalarAction [NeZero (2 : k)] (W : Action C ℤˣ) :
    ∃ (X Y : C) (b : BinaryBicone (scalarAction (1 : ℤˣ →* k) X) (scalarAction (signChar k) Y)),
      Nonempty b.IsBilimit ∧ b.pt = W := by
  have key (ψ : ℤˣ →* k) : ∃ (X : C) (i : scalarAction ψ X ⟶ W) (p : W ⟶ scalarAction ψ X),
      i ≫ p = 𝟙 _ ∧ p ≫ i = (2 : k)⁻¹ • (𝟙 W + ψ (-1) • signHom W) := by
    set e : W ⟶ W := (2 : k)⁻¹ • (𝟙 W + ψ (-1) • signHom W) with he
    have hψ : ψ (-1) * ψ (-1) = 1 := by rw [← map_mul, Int.units_mul_self, map_one]
    have hs : signHom W ≫ e = ψ (-1) • e := by
      rw [he, Linear.comp_smul, Preadditive.comp_add, Linear.comp_smul, signHom_comp_self,
        Category.comp_id, smul_comm, smul_add (ψ (-1)), smul_smul (ψ (-1)), hψ, one_smul, add_comm]
    have hee : e ≫ e = e := by
      conv_lhs => enter [1]; rw [he]
      rw [Linear.smul_comp, Preadditive.add_comp, Linear.smul_comp, hs, smul_smul, hψ, one_smul,
        Category.id_comp, ← two_smul k, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    obtain ⟨Y, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split W e hee
    have hY : IsScalarAction ψ Y := by
      refine isScalarAction_of_neg_one ?_
      have h : signHom Y = ψ (-1) • 𝟙 Y := by
        have hi : i ≫ e = i := by rw [← hpi, reassoc_of% hip]
        have h1 : i ≫ signHom W = ψ (-1) • i := by
          conv_lhs => rw [← hi, Category.assoc, ← signHom_comp, hs, Linear.comp_smul, hi]
        rw [← Category.comp_id (signHom Y), ← hip, ← Category.assoc, signHom_comp, h1,
          Linear.smul_comp]
      exact congrArg (fun f : Y ⟶ Y => f.hom) h
    refine ⟨Y.V, (scalarActionIso hY).hom ≫ i, p ≫ (scalarActionIso hY).inv, ?_, ?_⟩
    · rw [Category.assoc, reassoc_of% hip, Iso.hom_inv_id]
    · rw [Category.assoc, Iso.inv_hom_id_assoc, hpi]
  obtain ⟨X, i, p, hip, hpi⟩ := key 1
  obtain ⟨Y, j, q, hjq, hqj⟩ := key (signChar k)
  refine ⟨X, Y, ⟨W, p, q, i, j, hip, hom_scalarAction_eq_zero signChar_ne_one.symm _,
    hom_scalarAction_eq_zero signChar_ne_one _, hjq⟩, ⟨isBinaryBilimitOfTotal _ ?_⟩, rfl⟩
  change p ≫ i + q ≫ j = 𝟙 W
  rw [hpi, hqj, ← smul_add, MonoidHom.one_apply, signChar_neg_one, one_smul, neg_one_smul,
    ← add_assoc, add_right_comm, add_neg_cancel_right, ← two_smul k, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

/-- A direct sum of simple objects remains one with a character. -/
theorem IsSemisimpleObject.scalarAction {X : C} (h : IsSemisimpleObject X) (χ : ℤˣ →* k) :
    IsSemisimpleObject (scalarAction χ X) := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h
  refine ⟨n, fun j => TensorCat.scalarAction χ (S j), (scalarActionFunctor χ).mapBicone b,
    fun j => (simple_scalarAction_iff χ _).2 (hS j), ⟨isBilimitOfTotal _ ?_⟩,
    ⟨(scalarActionFunctor χ).mapIso e⟩⟩
  have h1 := congrArg (scalarActionFunctor χ).map (IsBilimit.total hb)
  rw [Functor.map_sum, CategoryTheory.Functor.map_id] at h1
  exact (Finset.sum_congr rfl fun j _ => (Functor.map_comp _ (b.π j) (b.ι j)).symm).trans h1

variable (k) in
/-- The objects with an action of `ℤˣ` are direct sums of simple objects if those of `C` are. -/
theorem isSemisimple_action [NeZero (2 : k)] [IsSemisimple C] : IsSemisimple (Action C ℤˣ) where
  isSemisimpleObject W := by
    obtain ⟨X, Y, b, ⟨hb⟩, rfl⟩ := exists_binaryBicone_scalarAction (k := k) W
    exact .of_binaryBicone b hb ((IsSemisimple.isSemisimpleObject X).scalarAction 1)
      ((IsSemisimple.isSemisimpleObject Y).scalarAction _)

end Abelian

end TensorCat
