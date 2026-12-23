import Canon.Lemmas.LanglandsSatake.Window.UniversalClasses
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Universal classes from the ordered windows

At a triple of windows that is not increasing let there be one class only, and at a quadruple
that is not increasing let all composites of classes agree. Then universal classes at the
increasing triples, with bijections onto sets of maps into the threefold products at the
increasing quadruples, give universal classes everywhere: zero objects represent the others.

## Main results

* `LanglandsSatake.Window.ClassCategory.nonempty_universal_of_ordered`
-/

noncomputable section

universe v u v' u'

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace LanglandsSatake.Window.ClassCategory

variable {S : ℕ → ℕ → Type u} [∀ a b, Category.{v} (S a b)] [∀ a b, HasZeroObject (S a b)]
  {G : Type u'} [Category.{v'} G] (M : ClassCategory S G)
  (hsub : ∀ {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b),
    ¬(a ≤ b ∧ b ≤ c) ∨ IsZero X ∨ IsZero Y → (M.classes Z X Y).Subsingleton)
  (hne : ∀ {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b), (M.classes Z X Y).Nonempty)
  (huniv : ∀ {a b c : ℕ}, a ≤ b → b ≤ c → ∀ (X : S b c) (Y : S a b),
    ∃ (T : S a c) (p : {p // p ∈ M.classes T X Y}), ∀ Z : S a c,
      Function.Bijective fun f : Z ⟶ T => M.pairing.pre f p)
  (image : ∀ {a b c d : ℕ} (Z : S a d) (A : S c d) (B : S b c) (C : S a b),
    Set ((M.incl a d).obj Z ⟶ (M.prod.obj ((M.prod.obj
      ((M.incl c d).obj A)).obj ((M.incl b c).obj B))).obj ((M.incl a b).obj C)))
  (hL : ∀ {a b c d : ℕ}, a ≤ b → b ≤ c → c ≤ d → ∀ (A : S c d) (B : S b c) (C : S a b)
    (T : S b d) (p : {p // p ∈ M.classes T A B}),
    (∀ Z, Function.Bijective fun f : Z ⟶ T => M.pairing.pre f p) → ∀ Z : S a d,
      Set.BijOn (fun q => q ≫ M.wr p.1 _) (M.classes Z T C) (image Z A B C))
  (hR : ∀ {a b c d : ℕ}, a ≤ b → b ≤ c → c ≤ d → ∀ (A : S c d) (B : S b c) (C : S a b)
    (T : S a c) (p : {p // p ∈ M.classes T B C}),
    (∀ Z, Function.Bijective fun f : Z ⟶ T => M.pairing.pre f p) → ∀ Z : S a d,
      Set.BijOn (fun q => q ≫ M.wl _ p.1 ≫ M.α _ _ _) (M.classes Z A T) (image Z A B C))
  (h₃ : ∀ {a b c d e : ℕ}, a ≤ b → b ≤ c → c ≤ d → d ≤ e → ∀ (A : S d e) (B : S c d) (C : S b c)
    (D : S a b) (T : S a c) (p : {p // p ∈ M.classes T C D}),
    (∀ Z, Function.Bijective fun f : Z ⟶ T => M.pairing.pre f p) → ∀ Z : S a e,
      Set.InjOn (fun q => q ≫ M.wl _ p.1 ≫ M.α _ _ _) (image Z A B T))
  (hzero : ∀ {a c d e : ℕ} (Z : S a e) (A : S d e) (B : S c d) {T : S a c}, IsZero T →
    (image Z A B T).Subsingleton)
  (hagree : ∀ {a b c d : ℕ}, ¬(a ≤ b ∧ b ≤ c ∧ c ≤ d) →
    ∀ (Z : S a d) (A : S c d) (B : S b c) (C : S a b) (T : S b d) (T' : S a c),
      ∀ q ∈ M.classes Z T C, ∀ p ∈ M.classes T A B, ∀ q' ∈ M.classes Z A T',
        ∀ p' ∈ M.classes T' B C, q ≫ M.wr p _ = q' ≫ M.wl _ p' ≫ M.α _ _ _)

include hsub hne huniv hL hR h₃ hzero hagree in
/-- **Universal classes from the ordered windows.** -/
theorem nonempty_universal_of_ordered : Nonempty M.pairing.Universal := by
  classical
  have key : ∀ (a b c : ℕ) (X : S b c) (Y : S a b), ∃ (T : S a c)
      (p : {p // p ∈ M.classes T X Y}), (∀ Z, Function.Bijective fun f : Z ⟶ T =>
        M.pairing.pre f p) ∧ (¬(a ≤ b ∧ b ≤ c) → IsZero T) := fun a b c X Y => by
    by_cases h : a ≤ b ∧ b ≤ c
    · obtain ⟨T, p, hp⟩ := huniv h.1 h.2 X Y
      exact ⟨T, p, hp, fun h' => absurd h h'⟩
    · have hT := isZero_zero (S a c)
      exact ⟨_, ⟨_, (hne (0 : S a c) X Y).choose_spec⟩, fun Z =>
        have : Subsingleton (Z ⟶ (0 : S a c)) := ⟨hT.eq_of_tgt⟩
        have : Nonempty (Z ⟶ (0 : S a c)) := ⟨hT.from_ Z⟩
        M.bijective_pre_of_subsingleton _ (hsub Z X Y (.inl h)), fun _ => hT⟩
  choose T p hp hz using key
  let img : ∀ {a b c d : ℕ} (Z : S a d) (A : S c d) (B : S b c) (C : S a b),
      Set ((M.incl a d).obj Z ⟶ (M.prod.obj ((M.prod.obj
        ((M.incl c d).obj A)).obj ((M.incl b c).obj B))).obj ((M.incl a b).obj C)) :=
    fun {a b c d} Z A B C => if a ≤ b ∧ b ≤ c ∧ c ≤ d then image Z A B C
      else (fun q => q ≫ M.wr (p b c d A B).1 _) '' M.classes Z (T b c d A B) C
  refine ⟨M.universalOfImages (fun {a b c} => T a b c) (fun {a b c} => p a b c)
    (fun {a b c} => hp a b c) img ?_ ?_ ?_⟩
  · intro a b c d A B C Z
    by_cases h : a ≤ b ∧ b ≤ c ∧ c ≤ d
    · simpa only [img, if_pos h] using hL h.1 h.2.1 h.2.2 A B C _ _ (hp b c d A B) Z
    · simp only [img, if_neg h]
      refine ⟨Set.mapsTo_image _ _, ?_, Set.surjOn_image _ _⟩
      intro q hq q' hq' _
      refine hsub Z _ C ?_ hq hq'
      by_cases h' : b ≤ c ∧ c ≤ d
      · exact .inl fun h'' => h ⟨h''.1, h'⟩
      · exact .inr (.inl (hz b c d A B h'))
  · intro a b c d A B C Z
    by_cases h : a ≤ b ∧ b ≤ c ∧ c ≤ d
    · simpa only [img, if_pos h] using hR h.1 h.2.1 h.2.2 A B C _ _ (hp a b c B C) Z
    · simp only [img, if_neg h]
      refine ⟨fun q hq => ?_, fun q hq q' hq' _ => hsub Z A _ ?_ hq hq', ?_⟩
      · obtain ⟨q₀, hq₀⟩ := hne Z (T b c d A B) C
        exact ⟨q₀, hq₀, hagree h Z A B C _ _ q₀ hq₀ _ (p b c d A B).2 q hq _ (p a b c B C).2⟩
      · by_cases h' : a ≤ b ∧ b ≤ c
        · exact .inl fun h'' => h ⟨h'.1, h'.2, h''.2⟩
        · exact .inr (.inr (hz a b c B C h'))
      · rintro _ ⟨q, hq, rfl⟩
        obtain ⟨q₀, hq₀⟩ := hne Z A (T a b c B C)
        exact ⟨q₀, hq₀, (hagree h Z A B C _ _ q hq _ (p b c d A B).2 q₀ hq₀ _ (p a b c B C).2).symm⟩
  · intro a b c d e A B C D Z q hq q' hq' heq
    by_cases h : a ≤ c ∧ c ≤ d ∧ d ≤ e
    · simp only [img, if_pos h] at hq hq'
      by_cases h' : a ≤ b ∧ b ≤ c
      · exact h₃ h'.1 h'.2 h.2.1 h.2.2 A B C D _ _ (hp a b c C D) Z hq hq' heq
      · exact hzero Z A B (hz a b c C D h') hq hq'
    · simp only [img, if_neg h] at hq hq'
      obtain ⟨r, hr, rfl⟩ := hq
      obtain ⟨r', hr', rfl⟩ := hq'
      refine congrArg (· ≫ M.wr (p c d e A B).1 _) (hsub Z _ _ ?_ hr hr')
      by_cases h' : c ≤ d ∧ d ≤ e
      · exact .inl fun h'' => h ⟨h''.1, h'⟩
      · exact .inr (.inl (hz c d e A B h'))

end LanglandsSatake.Window.ClassCategory

end
