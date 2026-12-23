import Canon.Lemmas.LanglandsSatake.Window.PairingMembers
import Canon.Lemmas.LanglandsSatake.Window.Unitors

/-!
# The classes of the changes of the left window

Through universal classes the change of the left window `1 ⊗ L a b A ≅ L a c A` is a class from the
lift at `(a, c)` to the pair of lifts, at all windows `a < b < c`. These classes compose, and where
products are defined they are the classes of the products with the unit on the left, moved by the
left unitor.

## Main definitions

* `LanglandsSatake.Window.Realisation.leftClass`

## Main results

* `LanglandsSatake.Window.Realisation.compL_leftClass`: they compose.
* `LanglandsSatake.Window.Realisation.Closure.pre_map_memberClass_leftUnitor`: they are the classes
  of the products with the unit.
-/

noncomputable section

universe w v u v' u'

open CategoryTheory

namespace LanglandsSatake.Window.Realisation

variable {S : ℕ → ℕ → Type u} [∀ a b, Category.{v} (S a b)] {Q : Pairing.{w} S} {U : Q.Universal}
  {C : Type u'} [Category.{v'} C] {R : Realisation U.product C}
  {L' : ∀ {a b : ℕ}, a ≤ b → (Below R.lev (b - a) ⥤ S a b)}
  (η : ∀ {a b : ℕ} (h : a ≤ b), R.L a b ≅ L' h)
  {A : C} {a b c d : ℕ}

theorem lev_le_of_lt (hbc : b < c) (hA : R.lev A ≤ b - a) : R.lev A ≤ c - a :=
  Nat.le_trans hA (Nat.sub_le_sub_right hbc.le a)

/-- The class of a change of the left window, on isomorphic lifts. -/
def leftClass (hab : a < b) (hbc : b < c) (hA : R.lev A ≤ b - a) :
    Q.Two ((L' (hab.trans hbc).le).obj ⟨A, lev_le_of_lt hbc hA⟩)
      ((L' hbc.le).obj ⟨R.one, R.lev_one_le _⟩) ((L' hab.le).obj ⟨A, hA⟩) :=
  Q.postR ((η hab.le).hom.app _) (Q.postL ((η hbc.le).hom.app _)
    (Q.pre ((η (hab.trans hbc).le).inv.app _) (Q.pre (R.left hab hbc A hA).inv (U.class' _ _))))

/-- The classes of the changes of the left window compose. -/
theorem compL_class'_left (hab : a < b) (hbc : b < c) (hcd : c < d) (hA : R.lev A ≤ b - a) :
    Q.compL (Q.pre (R.left hab (hbc.trans hcd) A hA).inv (U.class' _ _))
        (Q.pre (R.left hbc hcd R.one (R.lev_one_le _)).inv (U.class' _ _)) =
      Q.compR (Q.pre (R.left (hab.trans hbc) hcd A (lev_le_of_lt hbc hA)).inv (U.class' _ _))
        (Q.pre (R.left hab hbc A hA).inv (U.class' _ _)) := by
  refine (Closure.compL_class'_eq (𝟙 _) _ _ _ _ ?_).trans (Q.pre₃_id _)
  change 𝟙 _ ≫ _ ≫ U.product.wl _ _ =
    _ ≫ U.product.wr _ _ ≫ (U.product.assoc a b c d _ _ _).hom
  rw [Category.id_comp,
    ← cancel_epi (U.product.wr (R.right hbc hcd R.one (R.lev_one_le _)).hom (R.obj a b A hA) ≫
      (R.left hab (hbc.trans hcd) A hA).hom), Category.assoc, Category.assoc,
    Iso.hom_inv_id_assoc, ← R.left_one hbc hcd, U.product.wr_hom_inv_assoc, R.left_one hbc hcd,
    R.left_left_assoc hab hbc hcd A hA, Iso.hom_inv_id_assoc, U.product.wl_hom_inv,
    Category.comp_id]

/-- **The classes of the changes of the left window compose**, on isomorphic lifts. -/
theorem compL_leftClass (hab : a < b) (hbc : b < c) (hcd : c < d) (hA : R.lev A ≤ b - a) :
    Q.compL (leftClass η hab (hbc.trans hcd) hA) (leftClass η hbc hcd (R.lev_one_le _)) =
      Q.compR (leftClass η (hab.trans hbc) hcd (lev_le_of_lt hbc hA)) (leftClass η hab hbc hA) := by
  simp only [leftClass, Q.compL_post₃, Q.compL_post₁, Q.compL_post₂, Q.compR_post₁,
    Q.compR_post₂, Q.compR_post₃, Q.compL_postL, Q.compR_postR]
  erw [← Q.pre_comp ((η _).hom.app _) ((η _).inv.app _),
    ← Q.pre_comp ((η _).hom.app _) ((η _).inv.app _)]
  simp only [Iso.hom_inv_id_app]
  erw [Q.pre_id, Q.pre_id, Q.compL_pre, Q.compR_pre]
  rw [compL_class'_left hab hbc hcd hA]

variable (T : R.Closure)

/-- **Moved by the left unitor, the classes of the products with the unit on the left are those of
the changes of the left window.** -/
theorem Closure.pre_map_memberClass_leftUnitor (hB : a + R.gap A ≤ b)
    (hA : b + R.gap R.one ≤ c) :
    Q.pre ((L' (Closure.le_of_gap_le_gap hB hA)).map
        (X := ⟨A, lev_le_of_lt (R.lt_of_gap_le hA) (R.lev_le_sub hB)⟩)
        (Y := ⟨_, T.lev_obj_le_sub hB hA⟩)
        (ObjectProperty.homMk (T.leftUnitor A).inv)) (T.memberClass η hB hA) =
      leftClass η (R.lt_of_gap_le hB) (R.lt_of_gap_le hA) (R.lev_le_sub hB) := by
  simp only [Closure.memberClass, leftClass, Closure.pairingClass, Q.pre_postR, Q.pre_postL,
    ← Q.pre_comp]
  refine congrArg _ (congrArg _ ((Q.pre_comp _ _ _).symm.trans
    ((congrArg (fun f => Q.pre f _) ?_).trans (Q.pre_comp _ _ _))))
  erw [(η (Closure.le_of_gap_le_gap hB hA)).inv.naturality]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  have hab := R.lt_of_gap_le hB
  have hbc := R.lt_of_gap_le hA
  have hlev := lev_le_of_lt hbc (R.lev_le_sub hB)
  rw [← cancel_mono (R.left hab hbc A (R.lev_le_sub hB)).hom, Category.assoc, Iso.inv_hom_id]
  refine (congrArg (_ ≫ ·) (T.leftUnitAt_leftUnitor hB hA).symm).trans ?_
  refine (R.map_comp (T.leftUnitor A).inv _ hlev (T.lev_obj_le_sub hB hA) hlev).symm.trans ?_
  rw [Iso.inv_hom_id, R.map_id]

end LanglandsSatake.Window.Realisation

end
