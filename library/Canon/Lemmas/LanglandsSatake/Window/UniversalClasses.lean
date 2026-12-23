import Canon.Lemmas.LanglandsSatake.Window.ClassPairing
import Canon.Lemmas.LanglandsSatake.Window.UniversalOfImages

/-!
# Universal classes from bijections of sets of maps

The pairing of a class category has universal classes as soon as every pair has a class which
gives bijections from the maps of the windows to the classes, following it on either side gives
bijections from the classes onto one set of maps into threefold products, and following it in the
last factor is injective on those sets. At a triple of windows where the classes and the maps
into the object are single elements nothing is to prove.

## Main definitions

* `LanglandsSatake.Window.ClassCategory.universalOfImages`

## Main results

* `LanglandsSatake.Window.ClassCategory.bijective_pre_of_subsingleton`
* `LanglandsSatake.Window.bijOn_of_subsingleton`
-/

noncomputable section

universe v u v' u'

open CategoryTheory

namespace LanglandsSatake.Window

/-- A map between sets of at most one element, the target nonempty only if the source is. -/
theorem bijOn_of_subsingleton {α β : Type*} {f : α → β} {s : Set α} {t : Set β}
    (hs : s.Subsingleton) (ht : t.Subsingleton) (hst : Set.MapsTo f s t)
    (hne : t.Nonempty → s.Nonempty) : Set.BijOn f s t :=
  ⟨hst, fun _ hx _ hy _ => hs hx hy, fun y hy =>
    let ⟨x, hx⟩ := hne ⟨y, hy⟩
    ⟨x, hx, ht (hst hx) hy⟩⟩

namespace ClassCategory

variable {S : ℕ → ℕ → Type u} [∀ a b, Category.{v} (S a b)] {G : Type u'} [Category.{v'} G]
  (M : ClassCategory S G)

theorem bijective_pre_of_subsingleton {a b c : ℕ} {T Z : S a c} {X : S b c} {Y : S a b}
    (p : {p // p ∈ M.classes T X Y}) [Subsingleton (Z ⟶ T)] [Nonempty (Z ⟶ T)]
    (h : (M.classes Z X Y).Subsingleton) :
    Function.Bijective fun f : Z ⟶ T => M.pairing.pre f p :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun q =>
    ⟨Classical.arbitrary _, Subtype.ext (h (M.comp_mem _ p.2) q.2)⟩⟩

variable
  (obj : ∀ {a b c : ℕ}, S b c → S a b → S a c)
  (cls : ∀ {a b c : ℕ} (X : S b c) (Y : S a b), {p // p ∈ M.classes (obj X Y) X Y})
  (hcls : ∀ {a b c : ℕ} (X : S b c) (Y : S a b) (Z : S a c),
    Function.Bijective fun f : Z ⟶ obj X Y => M.pairing.pre f (cls X Y))
  (image : ∀ {a b c d : ℕ} (Z : S a d) (A : S c d) (B : S b c) (C : S a b),
    Set ((M.incl a d).obj Z ⟶ (M.prod.obj ((M.prod.obj
      ((M.incl c d).obj A)).obj ((M.incl b c).obj B))).obj ((M.incl a b).obj C)))
  (hL : ∀ {a b c d : ℕ} (A : S c d) (B : S b c) (C : S a b) (Z : S a d),
    Set.BijOn (fun p => p ≫ M.wr (cls A B).1 _) (M.classes Z (obj A B) C) (image Z A B C))
  (hR : ∀ {a b c d : ℕ} (A : S c d) (B : S b c) (C : S a b) (Z : S a d),
    Set.BijOn (fun p => p ≫ M.wl _ (cls B C).1 ≫ M.α _ _ _) (M.classes Z A (obj B C))
      (image Z A B C))
  (h₃ : ∀ {a b c d e : ℕ} (A : S d e) (B : S c d) (C : S b c) (D : S a b) (Z : S a e),
    Set.InjOn (fun p => p ≫ M.wl _ (cls C D).1 ≫ M.α _ _ _) (image Z A B (obj C D)))

include hcls hL hR h₃ in
/-- **Universal classes from bijections of sets of maps.** -/
def universalOfImages : M.pairing.Universal :=
  Pairing.Universal.ofImages M.pairing obj cls hcls image
    (fun A B C Z => ⟨fun p _ => (hL A B C Z).mapsTo p.2,
      fun p _ q _ e => Subtype.ext ((hL A B C Z).injOn p.2 q.2 e), fun y hy => by
        obtain ⟨p, hp, e⟩ := (hL A B C Z).surjOn hy
        exact ⟨⟨p, hp⟩, trivial, e⟩⟩)
    (fun A B C Z => ⟨fun p _ => (hR A B C Z).mapsTo p.2,
      fun p _ q _ e => Subtype.ext ((hR A B C Z).injOn p.2 q.2 e), fun y hy => by
        obtain ⟨p, hp, e⟩ := (hR A B C Z).surjOn hy
        exact ⟨⟨p, hp⟩, trivial, e⟩⟩)
    (fun A B C D Z => h₃ A B C D Z)

end ClassCategory

end LanglandsSatake.Window

end
