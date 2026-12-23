import Canon.Lemmas.LanglandsSatake.Convolution.ClassCategoryFamilies
import Canon.Lemmas.LanglandsSatake.Window.PairingMembers

/-!
# The families of classes of the products of objects

In a closed realisation of the universal classes of lifted windows every product of two objects
has at the windows with large gaps a family of classes on the lifts. These families are natural,
universal, and the associator is the map under which those of the two bracketings agree.

## Main definitions

* `LanglandsSatake.AssociatorSystem.memberFamily`

## Main results

* `LanglandsSatake.AssociatorSystem.gradedPre_memberFamily`,
  `LanglandsSatake.AssociatorSystem.bijOn_memberFamily`,
  `LanglandsSatake.AssociatorSystem.gradedComp_memberFamily_eq`
-/

noncomputable section

universe w v v' v'' v₀ u u' u'' u₀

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

open PullbackSystem PullbackSystem.Classes Window

variable (hpent : ∀ X Y Z T : Φ.Classes,
      E.prodHom (𝟙 X) (N.assoc Y Z T) ≫ N.assoc X (E.prodObj Y Z) T ≫
          E.prodHom (N.assoc X Y Z) (𝟙 T) =
        N.assoc X Y (E.prodObj Z T) ≫ N.assoc (E.prodObj X Y) Z T)
  (hpre : ∀ {a b c : ℕ} {Z' Z : S a c} {X : S b c} {Y : S a b} (f : Z' ⟶ Z) {x},
      x ∈ K Z X Y → gradedPre ((Φ.pull (μ a b c)).map ((L a c).map f)) x ∈ K Z' X Y)
  (hpost : ∀ {a b c : ℕ} {Z : S a c} {X X' : S b c} {Y Y' : S a b} (f : X ⟶ X') (g : Y ⟶ Y')
      {x}, x ∈ K Z X Y → gradedPost x (E.emap ((L b c).map f) ((L a b).map g)) ∈ K Z X' Y')
  {U : (N.classCategory O L μ K hpent hpre hpost).pairing.Universal}
  {C : Type u₀} [Category.{v₀} C] {R : Realisation U.product C} (T : R.Closure)
  {L' : ∀ {a b : ℕ}, a ≤ b → (Below R.lev (b - a) ⥤ S a b)}
  (η : ∀ {a b : ℕ} (h : a ≤ b), R.L a b ≅ L' h)
  {A A' B B' D : C} {a b c d : ℕ}

/-- The family of classes of the product of two objects at a window. -/
def memberFamily (hB : a + R.gap B ≤ b) (hA : b + R.gap A ≤ c) :
    ∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj
        ((L' (Realisation.Closure.le_of_gap_le_gap hB hA)).obj
          ⟨T.obj A B, T.lev_obj_le_sub hB hA⟩)))
      (((E.ext _ _).obj ((L b c).obj
          ((L' (Realisation.Closure.le_of_gap_le hA)).obj ⟨A, R.lev_le_sub hA⟩))).obj
        ((L a b).obj
          ((L' (Realisation.Closure.le_of_gap_le hB)).obj ⟨B, R.lev_le_sub hB⟩))) n :=
  N.classFamily O L μ K hpent hpre hpost (T.memberClass η hB hA)

/-- **The families of the products are natural.** -/
theorem gradedPre_memberFamily (f : A ⟶ A') (g : B ⟶ B') (hB : a + R.gap B ≤ b)
    (hA : b + R.gap A ≤ c) (hB' : a + R.gap B' ≤ b) (hA' : b + R.gap A' ≤ c) :
    gradedPre ((Φ.pull (μ a b c)).map ((L a c).map
        ((L' (Realisation.Closure.le_of_gap_le_gap hB hA)).map
          (X := ⟨_, T.lev_obj_le_sub hB hA⟩) (Y := ⟨_, T.lev_obj_le_sub hB' hA'⟩)
          (ObjectProperty.homMk (T.tensorHom f g)))))
        (N.memberFamily O L μ K hpent hpre hpost T η hB' hA') =
      gradedPost (N.memberFamily O L μ K hpent hpre hpost T η hB hA)
        (E.emap
          ((L b c).map ((L' (Realisation.Closure.le_of_gap_le hA)).map
            (X := ⟨A, R.lev_le_sub hA⟩) (Y := ⟨A', R.lev_le_sub hA'⟩) (ObjectProperty.homMk f)))
          ((L a b).map ((L' (Realisation.Closure.le_of_gap_le hB)).map
            (X := ⟨B, R.lev_le_sub hB⟩) (Y := ⟨B', R.lev_le_sub hB'⟩)
            (ObjectProperty.homMk g)))) :=
  (N.classFamily_pre O L μ K hpent hpre hpost _ _).symm.trans
    ((congrArg (N.classFamily O L μ K hpent hpre hpost)
      (T.pre_map_memberClass η f g hB hA hB' hA')).trans
      (N.classFamily_postR_postL O L μ K hpent hpre hpost _ _ _))

/-- **The families of the products are universal.** -/
theorem bijOn_memberFamily (hB : a + R.gap B ≤ b) (hA : b + R.gap A ≤ c) (Y : S a c)
    (heven : ∀ x ∈ K Y ((L' (Realisation.Closure.le_of_gap_le hA)).obj ⟨A, R.lev_le_sub hA⟩)
      ((L' (Realisation.Closure.le_of_gap_le hB)).obj ⟨B, R.lev_le_sub hB⟩), IsEven x) :
    Set.BijOn
      (fun f : Y ⟶ (L' (Realisation.Closure.le_of_gap_le_gap hB hA)).obj
          ⟨T.obj A B, T.lev_obj_le_sub hB hA⟩ =>
        gradedPre ((Φ.pull (μ a b c)).map ((L a c).map f))
          (N.memberFamily O L μ K hpent hpre hpost T η hB hA)) Set.univ
      (K Y ((L' (Realisation.Closure.le_of_gap_le hA)).obj ⟨A, R.lev_le_sub hA⟩)
        ((L' (Realisation.Closure.le_of_gap_le hB)).obj ⟨B, R.lev_le_sub hB⟩)) :=
  N.bijOn_classFamily O L μ K hpent hpre hpost _ heven (T.bijective_pre_memberClass η hB hA Y)

/-- **The associator is the map under which the families of the two bracketings agree.** -/
theorem gradedComp_memberFamily_eq (hD : a + R.gap D ≤ b) (hB : b + R.gap B ≤ c)
    (hA : c + R.gap A ≤ d)
    (hμ : N.assocV (O c d) (O b c) (O a b) ≫ E.tmap (𝟙 (O c d)) (μ a b c) ≫ μ a c d =
      E.tmap (μ b c d) (𝟙 (O a b)) ≫ μ a b d) :
    gradedComp (gradedPre ((Φ.compMap (E.tmap (μ b c d) (𝟙 (O a b))) (μ a b d) _ rfl).app _)
        (gradedPost (gradedMap (Φ.pull (E.tmap (μ b c d) (𝟙 (O a b))))
            (N.memberFamily O L μ K hpent hpre hpost T η hD (T.gap_obj_le hB hA)))
          ((E.thetaLeft (μ b c d) ((L a b).obj _)).app _)))
        (gradedMap ((E.ext _ (O a b)).flip.obj ((L a b).obj _))
          (N.memberFamily O L μ K hpent hpre hpost T η hB hA)) =
      gradedPre ((Φ.pull (E.tmap (μ b c d) (𝟙 (O a b)) ≫ μ a b d)).map ((L a d).map
          ((L' (Realisation.Closure.le_of_gap_le_gap hD (T.gap_obj_le hB hA))).map
            (X := ⟨_, T.lev_obj_le_sub hD (T.gap_obj_le hB hA)⟩)
            (Y := ⟨_, T.lev_obj_le_sub (T.gap_obj_le hD hB) hA⟩)
            (ObjectProperty.homMk (T.associator A B D).hom))) ≫
          (Φ.compMap (N.assocV (O c d) (O b c) (O a b))
            (E.tmap (𝟙 (O c d)) (μ a b c) ≫ μ a c d) _ hμ).app _)
        (gradedPost (gradedMap (Φ.pull (N.assocV (O c d) (O b c) (O a b)))
          (gradedComp (gradedPre ((Φ.compMap (E.tmap (𝟙 (O c d)) (μ a b c)) (μ a c d) _ rfl).app _)
            (gradedPost (gradedMap (Φ.pull (E.tmap (𝟙 (O c d)) (μ a b c)))
                (N.memberFamily O L μ K hpent hpre hpost T η (T.gap_obj_le hD hB) hA))
              ((E.thetaRight (μ a b c) ((L c d).obj _)).app _)))
            (gradedMap ((E.ext (O c d) _).obj ((L c d).obj _))
              (N.memberFamily O L μ K hpent hpre hpost T η hD hB))))
          (N.assocM _ _ _)) :=
  N.gradedComp_classFamily_eq O L μ K hpent hpre hpost hμ _ _ _ _ _
    (T.compL_memberClass η hD hB hA)

end AssociatorSystem

end LanglandsSatake

end
