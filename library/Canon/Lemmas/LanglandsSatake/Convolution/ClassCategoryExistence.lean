import Canon.Lemmas.LanglandsSatake.Convolution.ClassCategoryUniversal
import Canon.Lemmas.LanglandsSatake.Convolution.ClassCategoryZero
import Canon.Lemmas.LanglandsSatake.Window.UniversalOrdered

/-!
# Universal classes of lifted windows

Let the objects of a window out of order lift to zero. Universal families at the increasing
triples of windows and bijections onto sets of threefold classes along the composite
multiplications give universal classes of the pairing of lifted windows.

## Main results

* `LanglandsSatake.AssociatorSystem.nonempty_universal_classCategory`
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

variable (hpent : ∀ X Y Z T : Φ.Classes,
      E.prodHom (𝟙 X) (N.assoc Y Z T) ≫ N.assoc X (E.prodObj Y Z) T ≫
          E.prodHom (N.assoc X Y Z) (𝟙 T) =
        N.assoc X Y (E.prodObj Z T) ≫ N.assoc (E.prodObj X Y) Z T)
  (hpre : ∀ {a b c : ℕ} {Z' Z : S a c} {X : S b c} {Y : S a b} (f : Z' ⟶ Z) {x},
      x ∈ K Z X Y → gradedPre ((Φ.pull (μ a b c)).map ((L a c).map f)) x ∈ K Z' X Y)
  (hpost : ∀ {a b c : ℕ} {Z : S a c} {X X' : S b c} {Y Y' : S a b} (f : X ⟶ X') (g : Y ⟶ Y')
      {x}, x ∈ K Z X Y → gradedPost x (E.emap ((L b c).map f) ((L a b).map g)) ∈ K Z X' Y')
  {a b c d : ℕ}

theorem base_of_mem_classes {Z : S a c} {X : S b c} {Y : S a b}
    {p} (hp : p ∈ (N.classCategory O L μ K hpent hpre hpost).classes Z X Y) :
    Hom.base p = μ a b c := by
  obtain ⟨x, hx, -, rfl⟩ := hp
  rfl

include hpent hpre hpost in
/-- **Universal classes from universal families at the increasing windows.** -/
theorem nonempty_universal_classCategory [∀ a b, HasZeroObject (S a b)]
    [∀ a b, HasZeroMorphisms (S a b)] [∀ a b, (L a b).PreservesZeroMorphisms]
    (hS : ∀ a b, ¬a ≤ b → ∀ X : S a b, IsZero ((L a b).obj X))
    (hK0 : ∀ {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b), 0 ∈ K Z X Y)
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
    Nonempty (N.classCategory O L μ K hpent hpre hpost).pairing.Universal := by
  have hor : ∀ {a b c : ℕ} (X : S b c) (Y : S a b),
      ¬(a ≤ b ∧ b ≤ c) ∨ IsZero X ∨ IsZero Y → IsZero ((L b c).obj X) ∨ IsZero ((L a b).obj Y) := by
    intro a b c X Y h
    rcases h with h | h | h
    · by_cases hab : a ≤ b
      · exact .inl (hS b c (fun hbc => h ⟨hab, hbc⟩) X)
      · exact .inr (hS a b hab Y)
    · exact .inl ((L b c).map_isZero h)
    · exact .inr ((L a b).map_isZero h)
  refine Window.ClassCategory.nonempty_universal_of_ordered _
    (fun {a b c} Z X Y h => N.subsingleton_classes O L μ K hpent hpre hpost Z (hor X Y h))
    (fun Z X Y => N.nonempty_classes O L μ K hpent hpre hpost (hK0 Z X Y)) ?_ image
    hL hR h₃ ?_ ?_
  · intro a b c hab hbc X Y
    obtain ⟨T, ψ, hψ, hbij⟩ := huniv hab hbc X Y
    exact ⟨T, ⟨classHom (μ a b c) ψ (heven hab hbc T X Y ψ hψ), ψ, _, hψ, rfl⟩, fun Z =>
      (N.bijective_pre_iff_bijOn O L μ K hpent hpre hpost _ hψ Z (heven hab hbc Z X Y)).2
        (hbij Z)⟩
  · intro a c d e Z A B T hT q hq q' hq'
    exact subsingleton_setOf_base_eq (E.isZero_ext_of_isZero (.inr ((L a c).map_isZero hT))) _
      (himage Z A B T q hq) (himage Z A B T q' hq')
  · intro a b c d h Z A B C T T' q hq p hp q' hq' p' hp'
    refine subsingleton_setOf_base_eq ?_ (E.tmap (μ b c d) (𝟙 (O a b)) ≫ μ a b d) ?_ ?_
    · by_cases hab : a ≤ b
      · refine E.isZero_ext_of_isZero (.inl (E.isZero_ext_of_isZero ?_))
        by_cases hbc : b ≤ c
        · exact .inl (hS c d (fun hcd => h ⟨hab, hbc, hcd⟩) A)
        · exact .inr (hS b c hbc B)
      · exact E.isZero_ext_of_isZero (.inr (hS a b hab C))
    · change E.tmap (Hom.base p) (𝟙 (O a b)) ≫ Hom.base q = _
      rw [N.base_of_mem_classes O L μ K hpent hpre hpost hp,
        N.base_of_mem_classes O L μ K hpent hpre hpost hq]
      rfl
    · change (N.assocV _ _ _ ≫ E.tmap (𝟙 (O c d)) (Hom.base p')) ≫ Hom.base q' = _
      rw [N.base_of_mem_classes O L μ K hpent hpre hpost hp',
        N.base_of_mem_classes O L μ K hpent hpre hpost hq']
      exact (Category.assoc _ _ _).trans (hμ a b c d)

end AssociatorSystem

end LanglandsSatake

end
