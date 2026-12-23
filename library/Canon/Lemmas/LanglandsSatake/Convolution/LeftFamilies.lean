import Canon.Lemmas.LanglandsSatake.Convolution.MemberFamilies
import Canon.Lemmas.LanglandsSatake.Fibre.PairingInterchange
import Canon.Lemmas.LanglandsSatake.Window.LeftClasses

/-!
# The families of classes of the changes of the left window

In a realisation by universal classes of lifted windows every change of the left window has an
even family of classes at all windows in order. These families compose, in the form that makes
moving classes associative, and where products are defined they are the families of the products
with the unit on the left, moved by the left unitor.

## Main definitions

* `LanglandsSatake.AssociatorSystem.leftFamily`

## Main results

* `LanglandsSatake.AssociatorSystem.gradedComp_leftFamily_eq`: they compose.
* `LanglandsSatake.AssociatorSystem.gradedPre_memberFamily_leftUnitor`: they are the families of
  the products with the unit.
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
  {C : Type u₀} [Category.{v₀} C] {R : Realisation U.product C}
  {L' : ∀ {a b : ℕ}, a ≤ b → (Below R.lev (b - a) ⥤ S a b)}
  (η : ∀ {a b : ℕ} (h : a ≤ b), R.L a b ≅ L' h)
  {A : C} {a b c d : ℕ}

/-- The family of classes of a change of the left window. -/
def leftFamily (hab : a < b) (hbc : b < c) (hA : R.lev A ≤ b - a) :
    ∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj
        ((L' (hab.trans hbc).le).obj ⟨A, Realisation.lev_le_of_lt hbc hA⟩)))
      (((E.ext _ _).obj ((L b c).obj ((L' hbc.le).obj ⟨R.one, R.lev_one_le _⟩))).obj
        ((L a b).obj ((L' hab.le).obj ⟨A, hA⟩))) n :=
  N.classFamily O L μ K hpent hpre hpost (Realisation.leftClass η hab hbc hA)

theorem isEven_leftFamily (hab : a < b) (hbc : b < c) (hA : R.lev A ≤ b - a) :
    IsEven (N.leftFamily O L μ K hpent hpre hpost η hab hbc hA) :=
  N.isEven_classFamily O L μ K hpent hpre hpost _

/-- **The families of the changes of the left window compose.** -/
theorem gradedComp_leftFamily_eq (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hA : R.lev A ≤ b - a)
    (hμ : N.assocV (O c d) (O b c) (O a b) ≫ E.tmap (𝟙 (O c d)) (μ a b c) ≫ μ a c d =
      E.tmap (μ b c d) (𝟙 (O a b)) ≫ μ a b d) :
    gradedComp (gradedPre ((Φ.compMap (E.tmap (μ b c d) (𝟙 (O a b))) (μ a b d) _ rfl).app _)
        (gradedMap (Φ.pull (E.tmap (μ b c d) (𝟙 (O a b))))
          (N.leftFamily O L μ K hpent hpre hpost η hab (hbc.trans hcd) hA)))
        (gradedPre (E.theta (μ b c d) (𝟙 (O a b)) _ _)
          (E.extClasses (N.leftFamily O L μ K hpent hpre hpost η hbc hcd (R.lev_one_le _))
            (gradedOf ((Φ.idMap (O a b)).app _)))) =
      gradedPre ((Φ.compMap (N.assocV (O c d) (O b c) (O a b))
          (E.tmap (𝟙 (O c d)) (μ a b c) ≫ μ a c d) _ hμ).app _)
        (gradedPost (gradedMap (Φ.pull (N.assocV (O c d) (O b c) (O a b)))
          (gradedComp (gradedPre ((Φ.compMap (E.tmap (𝟙 (O c d)) (μ a b c)) (μ a c d) _ rfl).app _)
            (gradedMap (Φ.pull (E.tmap (𝟙 (O c d)) (μ a b c)))
              (N.leftFamily O L μ K hpent hpre hpost η (hab.trans hbc) hcd
                (Realisation.lev_le_of_lt hbc hA))))
            (gradedPre (E.theta (𝟙 (O c d)) (μ a b c) _ _)
              (E.extClasses (gradedOf ((Φ.idMap (O c d)).app _))
                (N.leftFamily O L μ K hpent hpre hpost η hab hbc hA)))))
          (N.assocM _ _ _)) := by
  have h := N.gradedComp_classFamily_eq O L μ K hpent hpre hpost hμ
    (Realisation.leftClass η hab (hbc.trans hcd) hA)
    (Realisation.leftClass η hbc hcd (R.lev_one_le _))
    (Realisation.leftClass η (hab.trans hbc) hcd (Realisation.lev_le_of_lt hbc hA))
    (Realisation.leftClass η hab hbc hA) (𝟙 _)
    ((Realisation.compL_leftClass η hab hbc hcd hA).trans (Pairing.pre₃_id _ _).symm)
  simp only [CategoryTheory.Functor.map_id] at h
  rw [← Category.id_comp ((Φ.compMap (N.assocV (O c d) (O b c) (O a b))
          (E.tmap (𝟙 (O c d)) (μ a b c) ≫ μ a c d) _ hμ).app _),
    ← CategoryTheory.Functor.map_id (Φ.pull (E.tmap (μ b c d) (𝟙 (O a b)) ≫ μ a b d))]
  refine N.hassoc_of_components hμ _ _ _ _ _ ?_
  simp only [ExternalSystem.emap, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp, Category.comp_id]
  exact h.trans (congrArg (fun f => gradedPre f _) (Category.id_comp _))

variable (T : R.Closure)

/-- **Moved by the left unitor, the families of the products with the unit on the left are those
of the changes of the left window.** -/
theorem gradedPre_memberFamily_leftUnitor (hB : a + R.gap A ≤ b) (hA : b + R.gap R.one ≤ c) :
    gradedPre ((Φ.pull (μ a b c)).map ((L a c).map
        ((L' (Realisation.Closure.le_of_gap_le_gap hB hA)).map
          (X := ⟨A, Realisation.lev_le_of_lt (R.lt_of_gap_le hA) (R.lev_le_sub hB)⟩)
          (Y := ⟨_, T.lev_obj_le_sub hB hA⟩) (ObjectProperty.homMk (T.leftUnitor A).inv))))
        (N.memberFamily O L μ K hpent hpre hpost T η hB hA) =
      N.leftFamily O L μ K hpent hpre hpost η (R.lt_of_gap_le hB) (R.lt_of_gap_le hA)
        (R.lev_le_sub hB) :=
  (N.classFamily_pre O L μ K hpent hpre hpost _ _).symm.trans
    (congrArg (N.classFamily O L μ K hpent hpre hpost)
      (Realisation.Closure.pre_map_memberClass_leftUnitor η T hB hA))

end AssociatorSystem

end LanglandsSatake

end
