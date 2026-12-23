import Canon.Lemmas.LanglandsSatake.Window.Pairing
import Mathlib.Data.Set.Function

/-!
# Universal pairings from the images of the composites

A pairing has universal classes whose composites are universal as soon as every pair has a
universal class, the two composites with a universal class are bijections onto one set of
threefold classes, and the composite in the last factor is injective on those sets.

## Main definitions

* `LanglandsSatake.Window.Pairing.Universal.ofImages`
-/

noncomputable section

universe w v u

open CategoryTheory

namespace LanglandsSatake.Window.Pairing

variable {S : ℕ → ℕ → Type u} [∀ a b, Category.{v} (S a b)] (Q : Pairing.{w} S)
  (obj : ∀ {a b c : ℕ}, S b c → S a b → S a c)
  (cls : ∀ {a b c : ℕ} (X : S b c) (Y : S a b), Q.Two (obj X Y) X Y)
  (hcls : ∀ {a b c : ℕ} (X : S b c) (Y : S a b) (Z : S a c),
    Function.Bijective fun f : Z ⟶ obj X Y => Q.pre f (cls X Y))
  (image : ∀ {a b c d : ℕ} (Z : S a d) (A : S c d) (B : S b c) (C : S a b), Set (Q.Three Z A B C))
  (hL : ∀ {a b c d : ℕ} (A : S c d) (B : S b c) (C : S a b) (Z : S a d),
    Set.BijOn (fun y : Q.Two Z (obj A B) C => Q.compL y (cls A B)) Set.univ (image Z A B C))
  (hR : ∀ {a b c d : ℕ} (A : S c d) (B : S b c) (C : S a b) (Z : S a d),
    Set.BijOn (fun y : Q.Two Z A (obj B C) => Q.compR y (cls B C)) Set.univ (image Z A B C))
  (h₃ : ∀ {a b c d e : ℕ} (A : S d e) (B : S c d) (C : S b c) (D : S a b) (Z : S a e),
    Set.InjOn (fun y : Q.Three Z A B (obj C D) => Q.comp₃ y (cls C D)) (image Z A B (obj C D)))

include hcls hL hR h₃ in
/-- **Universality from the images of the composites.** -/
def Universal.ofImages : Q.Universal where
  obj := obj
  class' := cls
  bijective := hcls
  injective_compL A B C Z f g h := (hcls _ C Z).1 ((hL A B C Z).injOn trivial trivial
    (by simpa only [Q.compL_pre] using h))
  injective_compR A B C Z f g h := (hcls A _ Z).1 ((hR A B C Z).injOn trivial trivial
    (by simpa only [Q.compR_pre] using h))
  exists_pre₃_compR A B C := by
    obtain ⟨y, -, hy⟩ :=
      (hR A B C _).surjOn ((hL A B C _).mapsTo (Set.mem_univ (cls (obj A B) C)))
    obtain ⟨f, hf⟩ := (hcls A (obj B C) _).2 y
    refine ⟨f, ?_⟩
    rw [← Q.compR_pre]
    exact (congrArg (Q.compR · (cls B C)) hf).trans hy
  exists_pre₃_compL A B C := by
    obtain ⟨y, -, hy⟩ :=
      (hL A B C _).surjOn ((hR A B C _).mapsTo (Set.mem_univ (cls A (obj B C))))
    obtain ⟨f, hf⟩ := (hcls (obj A B) C _).2 y
    refine ⟨f, ?_⟩
    rw [← Q.compL_pre]
    exact (congrArg (Q.compL · (cls A B)) hf).trans hy
  injective_comp₃ A B C D Z f g h := by
    simp only [← Q.comp₃_pre, ← Q.compR_pre] at h
    exact (hcls A _ Z).1 ((hR A B (obj C D) Z).injOn trivial trivial
      (h₃ A B C D Z ((hR A B _ Z).mapsTo trivial) ((hR A B _ Z).mapsTo trivial) h))

end LanglandsSatake.Window.Pairing

end
