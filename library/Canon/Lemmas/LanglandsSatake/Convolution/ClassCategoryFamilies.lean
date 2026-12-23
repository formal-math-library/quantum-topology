import Canon.Lemmas.LanglandsSatake.Convolution.ClassCategoryAssociated
import Canon.Lemmas.LanglandsSatake.Convolution.ClassCategoryUniversal

/-!
# The families of classes of the pairing of lifted windows

A class of the pairing of lifted windows is its family along the multiplication. Precomposition
and postcomposition are those of families, a universal class has a universal family, and equal
composites of classes give equal products of families.

## Main definitions

* `LanglandsSatake.AssociatorSystem.classFamily`

## Main results

* `LanglandsSatake.AssociatorSystem.classFamily_pre`,
  `LanglandsSatake.AssociatorSystem.classFamily_postR_postL`,
  `LanglandsSatake.AssociatorSystem.bijOn_classFamily`,
  `LanglandsSatake.AssociatorSystem.gradedComp_classFamily_eq`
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

/-- The family of a class. -/
def classFamily {Z : S a c} {X : S b c} {Y : S a b}
    (p : (N.classCategory O L μ K hpent hpre hpost).pairing.Two Z X Y) :
    ∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj Z))
      (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y)) n :=
  p.2.choose

variable {Z Z' : S a c} {X X' : S b c} {Y Y' : S a b}
  (p : (N.classCategory O L μ K hpent hpre hpost).pairing.Two Z X Y)

theorem classFamily_mem : N.classFamily O L μ K hpent hpre hpost p ∈ K Z X Y :=
  p.2.choose_spec.choose_spec.1

theorem isEven_classFamily : IsEven (N.classFamily O L μ K hpent hpre hpost p) :=
  p.2.choose_spec.choose

/-- A class is the map of its family. -/
theorem classHom_classFamily :
    p.1 = classHom (μ a b c) (N.classFamily O L μ K hpent hpre hpost p)
      (N.isEven_classFamily O L μ K hpent hpre hpost p) :=
  p.2.choose_spec.choose_spec.2

/-- The family of a precomposed class. -/
theorem classFamily_pre (f : Z' ⟶ Z) :
    N.classFamily O L μ K hpent hpre hpost
        ((N.classCategory O L μ K hpent hpre hpost).pairing.pre f p) =
      gradedPre ((Φ.pull (μ a b c)).map ((L a c).map f))
        (N.classFamily O L μ K hpent hpre hpost p) := by
  refine classHom_inj ((N.classHom_classFamily O L μ K hpent hpre hpost _).symm.trans
    (Eq.trans ?_ (moduleMap_comp_classHom _ _ (N.isEven_classFamily O L μ K hpent hpre hpost p))))
  exact congrArg (fun z => (Φ.moduleMap (O a c)).map ((L a c).map f) ≫ z)
    (N.classHom_classFamily O L μ K hpent hpre hpost p)

/-- The family of a postcomposed class. -/
theorem classFamily_postR_postL (f : X ⟶ X') (g : Y ⟶ Y') :
    N.classFamily O L μ K hpent hpre hpost
        ((N.classCategory O L μ K hpent hpre hpost).pairing.postR g
          ((N.classCategory O L μ K hpent hpre hpost).pairing.postL f p)) =
      gradedPost (N.classFamily O L μ K hpent hpre hpost p)
        (E.emap ((L b c).map f) ((L a b).map g)) := by
  refine classHom_inj ((N.classHom_classFamily O L μ K hpent hpre hpost _).symm.trans
    (Eq.trans ?_ (classHom_comp_moduleMap _ (N.isEven_classFamily O L μ K hpent hpre hpost p) _)))
  refine Eq.trans ?_ (congrArg (fun z => classHom (μ a b c)
    (N.classFamily O L μ K hpent hpre hpost p) (N.isEven_classFamily O L μ K hpent hpre hpost p) ≫ z)
      (E.prodHom_moduleMap ((L b c).map f) ((L a b).map g)))
  refine Eq.trans ?_ (congrArg
    (fun z => z ≫ E.prodHom ((Φ.moduleMap _).map ((L b c).map f))
      ((Φ.moduleMap _).map ((L a b).map g))) (N.classHom_classFamily O L μ K hpent hpre hpost p))
  change (p.1 ≫ E.prodHom ((Φ.moduleMap _).map ((L b c).map f)) (𝟙 _)) ≫
    E.prodHom (𝟙 _) ((Φ.moduleMap _).map ((L a b).map g)) = _
  exact (Category.assoc _ _ _).trans (congrArg (fun z => p.1 ≫ z)
    ((E.prodHom_comp _ _ _ _).symm.trans (congrArg₂ E.prodHom (Category.comp_id _)
      (Category.id_comp _))))

/-- **A universal class has a universal family.** -/
theorem bijOn_classFamily (heven : ∀ x ∈ K Z' X Y, IsEven x)
    (h : Function.Bijective fun f : Z' ⟶ Z =>
      (N.classCategory O L μ K hpent hpre hpost).pairing.pre f p) :
    Set.BijOn (fun f : Z' ⟶ Z => gradedPre ((Φ.pull (μ a b c)).map ((L a c).map f))
      (N.classFamily O L μ K hpent hpre hpost p)) Set.univ (K Z' X Y) := by
  refine (N.bijective_pre_iff_bijOn O L μ K hpent hpre hpost
    (N.isEven_classFamily O L μ K hpent hpre hpost p)
    (N.classFamily_mem O L μ K hpent hpre hpost p) Z' heven).1 ?_
  convert h using 4
  exact congrArg _ (Subtype.ext (N.classHom_classFamily O L μ K hpent hpre hpost p).symm)

/-- **Equal composites of classes give equal products of families.** -/
theorem gradedComp_classFamily_eq {Z Z' : S a d} {U : S b d} {U' : S a c} {A : S c d} {B : S b c}
    {D : S a b} (hμ : N.assocV (O c d) (O b c) (O a b) ≫ E.tmap (𝟙 (O c d)) (μ a b c) ≫ μ a c d =
      E.tmap (μ b c d) (𝟙 (O a b)) ≫ μ a b d)
    (q : (N.classCategory O L μ K hpent hpre hpost).pairing.Two Z U D)
    (r : (N.classCategory O L μ K hpent hpre hpost).pairing.Two U A B)
    (q' : (N.classCategory O L μ K hpent hpre hpost).pairing.Two Z' A U')
    (r' : (N.classCategory O L μ K hpent hpre hpost).pairing.Two U' B D) (f : Z ⟶ Z')
    (h : (N.classCategory O L μ K hpent hpre hpost).pairing.compL q r =
      (N.classCategory O L μ K hpent hpre hpost).pairing.pre₃ f
        ((N.classCategory O L μ K hpent hpre hpost).pairing.compR q' r')) :
    gradedComp (gradedPre ((Φ.compMap (E.tmap (μ b c d) (𝟙 (O a b))) (μ a b d) _ rfl).app _)
        (gradedPost (gradedMap (Φ.pull (E.tmap (μ b c d) (𝟙 (O a b))))
            (N.classFamily O L μ K hpent hpre hpost q))
          ((E.thetaLeft (μ b c d) ((L a b).obj D)).app ((L b d).obj U))))
        (gradedMap ((E.ext _ (O a b)).flip.obj ((L a b).obj D))
          (N.classFamily O L μ K hpent hpre hpost r)) =
      gradedPre ((Φ.pull (E.tmap (μ b c d) (𝟙 (O a b)) ≫ μ a b d)).map ((L a d).map f) ≫
          (Φ.compMap (N.assocV (O c d) (O b c) (O a b))
            (E.tmap (𝟙 (O c d)) (μ a b c) ≫ μ a c d) _ hμ).app _)
        (gradedPost (gradedMap (Φ.pull (N.assocV (O c d) (O b c) (O a b)))
          (gradedComp (gradedPre ((Φ.compMap (E.tmap (𝟙 (O c d)) (μ a b c)) (μ a c d) _ rfl).app _)
            (gradedPost (gradedMap (Φ.pull (E.tmap (𝟙 (O c d)) (μ a b c)))
                (N.classFamily O L μ K hpent hpre hpost q'))
              ((E.thetaRight (μ a b c) ((L c d).obj A)).app ((L a c).obj U'))))
            (gradedMap ((E.ext (O c d) _).obj ((L c d).obj A))
              (N.classFamily O L μ K hpent hpre hpost r'))))
          (N.assocM ((L c d).obj A) ((L b c).obj B) ((L a b).obj D))) := by
  refine N.gradedComp_eq_of_comp_eq hμ (N.isEven_classFamily O L μ K hpent hpre hpost r)
    (N.isEven_classFamily O L μ K hpent hpre hpost q)
    (N.isEven_classFamily O L μ K hpent hpre hpost r')
    (N.isEven_classFamily O L μ K hpent hpre hpost q') _ ?_
  rw [← N.classHom_classFamily O L μ K hpent hpre hpost q,
    ← N.classHom_classFamily O L μ K hpent hpre hpost r,
    ← N.classHom_classFamily O L μ K hpent hpre hpost q',
    ← N.classHom_classFamily O L μ K hpent hpre hpost r']
  exact h

end AssociatorSystem

end LanglandsSatake

end
