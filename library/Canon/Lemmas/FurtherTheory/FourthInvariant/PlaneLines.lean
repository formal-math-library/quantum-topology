/-
Two braided autoequivalences that do not commute.
-/
import Canon.Lemmas.TensorCat.Picard.InversionLift

/-!
# Braided autoequivalences of the lines of `(ℤ/3)²`

The lines of `(ℤ/3)²` are braided by `c((x, y), (x', y')) = ζ^(x x' + y y')`.  The exchange of the
coordinates and the change of sign of the first one are braided autoequivalences that do not commute.

* `FurtherTheory.FourthInvariant.PlaneLines.isEmpty_exchange_sign_iso`.
-/

noncomputable section

namespace FurtherTheory.FourthInvariant.PlaneLines

open CategoryTheory MonoidalCategory IsCategoricalGroup groupCohomology TensorCat
  Functor.LaxMonoidal

/-- The group of degrees. -/
abbrev Deg : Type := Multiplicative (ZMod 3 × ZMod 3)

/-- A primitive third root of unity. -/
def root : ℂˣ :=
  ((Complex.isPrimitiveRoot_exp 3 (by norm_num)).isUnit (by norm_num)).unit

theorem isPrimitiveRoot_root : IsPrimitiveRoot root 3 :=
  IsPrimitiveRoot.coe_units_iff.1 (Complex.isPrimitiveRoot_exp 3 (by norm_num))

/-- The character `a ↦ ζ^a` of `ℤ/3`. -/
def character : AddChar (ZMod 3) ℂˣ :=
  AddChar.zmodChar 3 isPrimitiveRoot_root.pow_eq_one

theorem character_eq_one_iff (a : ZMod 3) : character a = 1 ↔ a = 0 := by
  rw [character, AddChar.zmodChar_apply, isPrimitiveRoot_root.pow_eq_one_iff_dvd]
  revert a
  decide

/-- The scalar product of two degrees. -/
def dot (a b : Deg) : ZMod 3 := a.toAdd.1 * b.toAdd.1 + a.toAdd.2 * b.toAdd.2

/-- The braiding. -/
def cocycle : mulAbelianCocycles₃ Deg ℂˣ :=
  mulAbelianCocycles₃.ofBicharacter (fun a b => character (dot a b))
    (fun a b d => by
      rw [← AddChar.map_add_eq_mul]
      exact congrArg character (by simp only [dot, toAdd_mul, Prod.fst_add, Prod.snd_add]; ring))
    (fun a b d => by
      rw [← AddChar.map_add_eq_mul]
      exact congrArg character (by simp only [dot, toAdd_mul, Prod.fst_add, Prod.snd_add]; ring))

/-- The pairing is non-degenerate. -/
theorem cocycle_nondegenerate (g : Deg) (h : ∀ a, cocycle.1.2 g a * cocycle.1.2 a g = 1) :
    g = 1 := by
  have key (a : Deg) : dot g a + dot a g = 0 :=
    (character_eq_one_iff _).1 ((AddChar.map_add_eq_mul _ _ _).trans (h a))
  clear h
  revert key g
  decide

/-- The underlying cocycle. -/
abbrev lineCocycle : mulCocycles₃ Deg ℂˣ := mulAbelianCocycles₃.toCocycle cocycle

/-- The category of lines. -/
abbrev lines : FinTensorCat.{0, 0, 1} ℂ := FinTensorCat.vecG ℂ lineCocycle

/-- Its braiding. -/
@[implicit_reducible] def linesBraided : BraidedCategory lines.carrier :=
  inferInstanceAs (BraidedCategory (VecG ℂ (mulAbelianCocycles₃.toCocycle cocycle)))

theorem lines_isFusion : IsFusion ℂ lines.carrier :=
  VecG.isFusion

attribute [local instance] linesBraided lines_isFusion

theorem lines_hasTrivialMugerCenter : HasTrivialMugerCenter lines.carrier :=
  VecG.hasTrivialMugerCenter cocycle_nondegenerate

/-- An involution of the degrees that respects the braiding. -/
structure Flip where
  /-- The involution. -/
  hom : Deg →* Deg
  /-- It is its own inverse. -/
  hom_hom (a : Deg) : hom (hom a) = a
  /-- It respects the scalar product. -/
  dot_hom (a b : Deg) : dot (hom a) (hom b) = dot a b

/-- The exchange of the coordinates. -/
def exchange : Flip where
  hom := AddMonoidHom.toMultiplicative (AddEquiv.prodComm (M := ZMod 3) (N := ZMod 3)).toAddMonoidHom
  hom_hom := by decide
  dot_hom := by decide

/-- The change of sign of the first coordinate. -/
def sign : Flip where
  hom := AddMonoidHom.toMultiplicative (AddMonoidHom.prodMap (-AddMonoidHom.id (ZMod 3))
    (AddMonoidHom.id (ZMod 3)))
  hom_hom := by decide
  dot_hom := by decide

namespace Flip

variable (σ : Flip)

/-- The homomorphism of braided cocycles. -/
def cocycleHom : VecG.AbelianCocycleHom cocycle cocycle where
  toMonoidHom := σ.hom
  map_cocycle _ _ _ := rfl
  map_braid a b := congrArg character (σ.dot_hom a b)

/-- The functor. -/
abbrev functor : lines.carrier ⥤ lines.carrier :=
  VecG.pushforward σ.cocycleHom.toCocycleHom

/-- The braided autoequivalence. -/
def aut : BraidedAutGroupoid ℂ lines.carrier :=
  letI : σ.functor.Monoidal := VecG.pushforward_monoidal σ.cocycleHom.toCocycleHom
  ⟨⟨LaxMonoidalFunctor.of σ.functor, by
    have hs : σ.functor.EssSurj := ⟨fun X =>
      (VecG.essImage_pushforward_iff _ X).2 fun i => ⟨σ.hom (X.deg i), σ.hom_hom _⟩⟩
    have hinj : Function.Injective σ.hom := fun a b e => by
      rw [← σ.hom_hom a, e, σ.hom_hom]
    have hfaith : σ.functor.Faithful := VecG.pushforward_faithful _
    have hf : σ.functor.Full := VecG.pushforward_full _ hinj
    exact ⟨⟨inferInstanceAs (IsIso (ε σ.functor)),
        fun X Y => inferInstanceAs (IsIso (μ σ.functor X Y))⟩,
      ⟨VecG.pushforward_additive _, VecG.pushforward_linear _⟩,
      ({} : σ.functor.IsEquivalence), fun X Y => VecG.push_braided σ.cocycleHom X Y⟩⟩⟩

end Flip

/-- The two autoequivalences do not commute. -/
theorem isEmpty_exchange_sign_iso :
    IsEmpty (exchange.aut ⊗ sign.aut ≅ sign.aut ⊗ exchange.aut) := by
  refine ⟨fun e => ?_⟩
  have j := (asIso (BraidedEquivalenceGroupoid.natTrans e.hom)).app
    (VecG.single ℂ lineCocycle (Multiplicative.ofAdd (1, 0)))
  obtain ⟨i, hi⟩ := VecG.exists_deg_eq_of_iso j PUnit.unit
  have h : exchange.hom (sign.hom (Multiplicative.ofAdd (1, 0))) =
      sign.hom (exchange.hom (Multiplicative.ofAdd (1, 0))) := hi
  exact absurd h (by decide)

end FurtherTheory.FourthInvariant.PlaneLines

end
