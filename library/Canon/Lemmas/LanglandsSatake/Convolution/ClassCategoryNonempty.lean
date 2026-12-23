import Canon.Lemmas.LanglandsSatake.Convolution.ClassCategoryExistence

/-!
# Universal classes of lifted windows from nonempty kinds

As inverse images and lifts preserve zero maps, kinds which are stable under maps before them and
nonempty contain zero. So the criterion for universal classes of lifted windows only needs nonempty
kinds.

## Main results

* `LanglandsSatake.AssociatorSystem.nonempty_universal_classCategory_of_nonempty`
-/

noncomputable section

universe w v v' v'' u u' u''

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {Φ : PullbackSystem M} {E : ExternalSystem Φ} (N : AssociatorSystem E)
  {S : ℕ → ℕ → Type u''} [∀ a b, Category.{v''} (S a b)] (O : ℕ → ℕ → V)
  (L : ∀ a b, S a b ⥤ M (O a b))
  (μ : ∀ a b c, (E.tensor.obj (O b c)).obj (O a b) ⟶ O a c)
  (K : ∀ {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b),
    Set (∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj Z))
      (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y)) n))

namespace AssociatorSystem

open PullbackSystem PullbackSystem.Classes

omit [∀ P, EnoughInjectives (M P)] in
/-- Nonempty kinds stable under maps before them contain zero. -/
theorem zero_mem_of_nonempty [∀ a b, HasZeroMorphisms (S a b)]
    [∀ a b, (L a b).PreservesZeroMorphisms]
    (hpre : ∀ {a b c : ℕ} {Z' Z : S a c} {X : S b c} {Y : S a b} (f : Z' ⟶ Z) {x},
      x ∈ K Z X Y → gradedPre ((Φ.pull (μ a b c)).map ((L a c).map f)) x ∈ K Z' X Y)
    {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b) (h : ∃ x, x ∈ K Z X Y) : 0 ∈ K Z X Y := by
  obtain ⟨x, hx⟩ := h
  have : (Φ.pull (μ a b c)).Additive := Φ.additive _
  have e : gradedPre ((Φ.pull (μ a b c)).map ((L a c).map (0 : Z ⟶ Z))) x = 0 := funext fun n => by
    rw [Functor.map_zero, Functor.map_zero, gradedPre, Ext.mk₀_zero, Ext.zero_comp]
    rfl
  exact e ▸ hpre (0 : Z ⟶ Z) hx

/-- **Universal classes from nonempty kinds.** -/
theorem nonempty_universal_classCategory_of_nonempty
    (hpent : ∀ X Y Z T : Φ.Classes,
      E.prodHom (𝟙 X) (N.assoc Y Z T) ≫ N.assoc X (E.prodObj Y Z) T ≫
          E.prodHom (N.assoc X Y Z) (𝟙 T) =
        N.assoc X Y (E.prodObj Z T) ≫ N.assoc (E.prodObj X Y) Z T)
    (hpre : ∀ {a b c : ℕ} {Z' Z : S a c} {X : S b c} {Y : S a b} (f : Z' ⟶ Z) {x},
      x ∈ K Z X Y → gradedPre ((Φ.pull (μ a b c)).map ((L a c).map f)) x ∈ K Z' X Y)
    (hpost : ∀ {a b c : ℕ} {Z : S a c} {X X' : S b c} {Y Y' : S a b} (f : X ⟶ X') (g : Y ⟶ Y')
      {x}, x ∈ K Z X Y → gradedPost x (E.emap ((L b c).map f) ((L a b).map g)) ∈ K Z X' Y')
    [∀ a b, HasZeroObject (S a b)] [∀ a b, HasZeroMorphisms (S a b)]
    [∀ a b, (L a b).PreservesZeroMorphisms]
    (hS : ∀ a b, ¬a ≤ b → ∀ X : S a b, IsZero ((L a b).obj X))
    (hne : ∀ {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b), ∃ x, x ∈ K Z X Y)
    (heven : ∀ {a b c : ℕ}, a ≤ b → b ≤ c → ∀ (Z : S a c) (X : S b c) (Y : S a b),
      ∀ x ∈ K Z X Y, IsEven x)
    (huniv : ∀ {a b c : ℕ}, a ≤ b → b ≤ c → ∀ (X : S b c) (Y : S a b),
      ∃ T : S a c, ∃ ψ ∈ K T X Y, ∀ Z : S a c, Set.BijOn
        (fun f : Z ⟶ T => gradedPre ((Φ.pull (μ a b c)).map ((L a c).map f)) ψ) Set.univ
        (K Z X Y))
    (hμ : ∀ a b c d, N.assocV (O c d) (O b c) (O a b) ≫ E.tmap (𝟙 (O c d)) (μ a b c) ≫ μ a c d =
      E.tmap (μ b c d) (𝟙 (O a b)) ≫ μ a b d)
    (image : ∀ {a b c d : ℕ} (Z : S a d) (A : S c d) (B : S b c) (C : S a b),
      Set (((N.classCategory O L μ K hpent hpre hpost).incl a d).obj Z ⟶
        ((N.classCategory O L μ K hpent hpre hpost).prod.obj
          (((N.classCategory O L μ K hpent hpre hpost).prod.obj
            (((N.classCategory O L μ K hpent hpre hpost).incl c d).obj A)).obj
              (((N.classCategory O L μ K hpent hpre hpost).incl b c).obj B))).obj
                (((N.classCategory O L μ K hpent hpre hpost).incl a b).obj C)))
    (himage : ∀ {a b c d : ℕ} (Z : S a d) (A : S c d) (B : S b c) (C : S a b),
      ∀ q ∈ image Z A B C, Hom.base q = E.tmap (μ b c d) (𝟙 (O a b)) ≫ μ a b d)
    (hL : ∀ {a b c d : ℕ}, a ≤ b → b ≤ c → c ≤ d → ∀ (A : S c d) (B : S b c) (C : S a b)
      (T : S b d) (p : {p // p ∈ (N.classCategory O L μ K hpent hpre hpost).classes T A B}),
      (∀ Z, Function.Bijective fun f : Z ⟶ T =>
        (N.classCategory O L μ K hpent hpre hpost).pairing.pre f p) → ∀ Z : S a d,
        Set.BijOn (fun q => q ≫ (N.classCategory O L μ K hpent hpre hpost).wr p.1 _)
          ((N.classCategory O L μ K hpent hpre hpost).classes Z T C) (image Z A B C))
    (hR : ∀ {a b c d : ℕ}, a ≤ b → b ≤ c → c ≤ d → ∀ (A : S c d) (B : S b c) (C : S a b)
      (T : S a c) (p : {p // p ∈ (N.classCategory O L μ K hpent hpre hpost).classes T B C}),
      (∀ Z, Function.Bijective fun f : Z ⟶ T =>
        (N.classCategory O L μ K hpent hpre hpost).pairing.pre f p) → ∀ Z : S a d,
        Set.BijOn (fun q => q ≫ (N.classCategory O L μ K hpent hpre hpost).wl _ p.1 ≫
            (N.classCategory O L μ K hpent hpre hpost).α _ _ _)
          ((N.classCategory O L μ K hpent hpre hpost).classes Z A T) (image Z A B C))
    (h₃ : ∀ {a b c d e : ℕ}, a ≤ b → b ≤ c → c ≤ d → d ≤ e → ∀ (A : S d e) (B : S c d)
      (C : S b c) (D : S a b) (T : S a c)
      (p : {p // p ∈ (N.classCategory O L μ K hpent hpre hpost).classes T C D}),
      (∀ Z, Function.Bijective fun f : Z ⟶ T =>
        (N.classCategory O L μ K hpent hpre hpost).pairing.pre f p) → ∀ Z : S a e,
        Set.InjOn (fun q => q ≫ (N.classCategory O L μ K hpent hpre hpost).wl _ p.1 ≫
          (N.classCategory O L μ K hpent hpre hpost).α _ _ _) (image Z A B T)) :
    Nonempty (N.classCategory O L μ K hpent hpre hpost).pairing.Universal :=
  N.nonempty_universal_classCategory O L μ K hpent hpre hpost hS
    (fun Z X Y => zero_mem_of_nonempty O L μ K hpre Z X Y (hne Z X Y)) heven huniv hμ image himage
    hL hR h₃

end AssociatorSystem

end LanglandsSatake

end
