import Canon.Lemmas.LanglandsSatake.Convolution.GradedClassesWindows

/-!
# Universal pairings of lifted windows as universal families of classes

In the pairing data of lifted windows a class is an even family of the given kinds along the
multiplication. A class is universal exactly when its family is: following it is a bijection from
the maps of the windows to the classes exactly when `f ↦ ψ ∘ μ^* (L f)` is a bijection onto the
families of the given kinds, all these being even.

## Main results

* `LanglandsSatake.AssociatorSystem.bijective_pre_iff_bijOn`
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

/-- **A class is universal exactly when its family is.** -/
theorem bijective_pre_iff_bijOn
    (hpent : ∀ X Y Z T : Φ.Classes,
      E.prodHom (𝟙 X) (N.assoc Y Z T) ≫ N.assoc X (E.prodObj Y Z) T ≫
          E.prodHom (N.assoc X Y Z) (𝟙 T) =
        N.assoc X Y (E.prodObj Z T) ≫ N.assoc (E.prodObj X Y) Z T)
    (hpre : ∀ {a b c : ℕ} {Z' Z : S a c} {X : S b c} {Y : S a b} (f : Z' ⟶ Z) {x},
      x ∈ K Z X Y → gradedPre ((Φ.pull (μ a b c)).map ((L a c).map f)) x ∈ K Z' X Y)
    (hpost : ∀ {a b c : ℕ} {Z : S a c} {X X' : S b c} {Y Y' : S a b} (f : X ⟶ X') (g : Y ⟶ Y')
      {x}, x ∈ K Z X Y → gradedPost x (E.emap ((L b c).map f) ((L a b).map g)) ∈ K Z X' Y')
    {a b c : ℕ} {T : S a c} {X : S b c} {Y : S a b}
    {ψ : ∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj T))
      (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y)) n}
    (hψ : IsEven ψ) (hψK : ψ ∈ K T X Y) (Z : S a c) (heven : ∀ x ∈ K Z X Y, IsEven x) :
    (Function.Bijective fun f : Z ⟶ T =>
      (N.classCategory O L μ K hpent hpre hpost).pairing.pre f
        ⟨classHom (μ a b c) ψ hψ, ψ, hψ, hψK, rfl⟩) ↔
    Set.BijOn (fun f : Z ⟶ T => gradedPre ((Φ.pull (μ a b c)).map ((L a c).map f)) ψ) Set.univ
      (K Z X Y) := by
  have key : ∀ f : Z ⟶ T, (Φ.moduleMap (O a c)).map ((L a c).map f) ≫ classHom (μ a b c) ψ hψ =
      classHom (μ a b c) (gradedPre ((Φ.pull (μ a b c)).map ((L a c).map f)) ψ) (hψ.gradedPre _) :=
    fun f => moduleMap_comp_classHom _ _ hψ
  refine ⟨fun h => ⟨fun f _ => hpre f hψK, fun f _ g _ e => h.1 (Subtype.ext ?_),
    fun x hx => ?_⟩, fun h => ⟨fun f g e => h.injOn trivial trivial ?_, ?_⟩⟩
  · change (Φ.moduleMap (O a c)).map ((L a c).map f) ≫ classHom (μ a b c) ψ hψ =
      (Φ.moduleMap (O a c)).map ((L a c).map g) ≫ classHom (μ a b c) ψ hψ
    rw [key, key]
    congr 1
  · obtain ⟨f, hf⟩ := h.2 ⟨classHom (μ a b c) x (heven x hx), x, heven x hx, hx, rfl⟩
    exact ⟨f, trivial,
      eq_of_heq (Hom.mk.inj ((key f).symm.trans (congrArg Subtype.val hf))).2⟩
  · exact eq_of_heq (Hom.mk.inj ((key f).symm.trans
      ((congrArg Subtype.val e).trans (key g)))).2
  · rintro ⟨p, x, hx, hxK, rfl⟩
    obtain ⟨f, -, hf⟩ := h.surjOn hxK
    exact ⟨f, Subtype.ext ((key f).trans (Hom.ext' rfl (hf.trans (gradedPre_id _).symm)))⟩

end AssociatorSystem

end LanglandsSatake

end
