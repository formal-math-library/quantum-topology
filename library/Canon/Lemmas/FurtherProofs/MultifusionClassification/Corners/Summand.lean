/-
Idempotents of the identity 1-morphism of an object split off a summand of the object.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Decomposition

/-!
# Summands cut out by idempotents of the identity

An idempotent `ε` of the identity 1-morphism of an object `a` of a finite semisimple 2-category has
an image `p`, a retract of `𝟙 a`. It is an idempotent separable monad, so it splits through an
object `b` by `l : a ⟶ b` and `r : b ⟶ a` with `l ≫ r ≅ p`, and the counit `r ≫ l ⟶ 𝟙 b` is
invertible: `b` is the summand of `a` cut out by `ε`.

* `FurtherProofs.Corners.exists_summand`: the statement.
-/

universe w w' v u

open CategoryTheory Bicategory

namespace FurtherProofs.Corners

/-- An idempotent `ε` of the identity 1-morphism of an object of a finite semisimple 2-category
cuts out a summand `b` of the object: `ε` splits through `l ≫ r`, and `r ≫ l` is the identity. -/
theorem exists_summand {k : Type w} [Field k] {B : Type u} [Bicategory.{w', v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]
    (hB : IsFiniteSemisimpleTwoCategory B k) {a : B} (ε : 𝟙 a ⟶ 𝟙 a) (hε : ε ≫ ε = ε) :
    ∃ (b : B) (l : a ⟶ b) (r : b ⟶ a) (s : 𝟙 a ⟶ l ≫ r) (p : l ≫ r ⟶ 𝟙 a),
      s ≫ p = ε ∧ p ≫ s = 𝟙 _ ∧ Nonempty (r ≫ l ≅ 𝟙 b) := by
  have := (hB.isFiniteSemisimple a a).1
  obtain ⟨q, i, e, hie, hei⟩ := IsIdempotentComplete.idempotents_split (𝟙 a) ε hε
  let _ := retractIdMonObj hie
  obtain ⟨b, l, r, S, hS⟩ := hB.separableMonadsSplit a q (isSeparableMonad_retractId hie)
  have : Mono (monadMul q) := mono_of_mono_fac (retractId_mul_hom_inv hie)
  have := isIso_counit_of_mono_mul S
  exact ⟨b, l, r, e ≫ S.ψ.inv, S.ψ.hom ≫ i, by simp [hei], by simp [reassoc_of% hie],
    ⟨asIso S.adj.counit⟩⟩

end FurtherProofs.Corners
