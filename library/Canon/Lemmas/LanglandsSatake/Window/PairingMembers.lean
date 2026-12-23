import Canon.Lemmas.LanglandsSatake.Window.PairingClauses

/-!
# The classes of a closed realisation on isomorphic lifts

At the windows in order let the lifts be replaced by isomorphic functors. The classes of the
products of the objects, carried to these, are again natural, universal and associative.

## Main definitions

* `LanglandsSatake.Window.Realisation.Closure.memberClass`

## Main results

* `LanglandsSatake.Window.Realisation.Closure.pre_map_memberClass`,
  `LanglandsSatake.Window.Realisation.Closure.bijective_pre_memberClass`,
  `LanglandsSatake.Window.Realisation.Closure.compL_memberClass`
-/

noncomputable section

universe w v u v' u'

open CategoryTheory

namespace LanglandsSatake.Window.Realisation.Closure

variable {S : ℕ → ℕ → Type u} [∀ a b, Category.{v} (S a b)] {Q : Pairing.{w} S} {U : Q.Universal}
  {C : Type u'} [Category.{v'} C] {R : Realisation U.product C} (T : R.Closure)
  {L' : ∀ {a b : ℕ}, a ≤ b → (Below R.lev (b - a) ⥤ S a b)}
  (η : ∀ {a b : ℕ} (h : a ≤ b), R.L a b ≅ L' h)
  {A A' B B' D : C} {a b c d : ℕ}

theorem le_of_gap_le (hA : b + R.gap A ≤ c) : b ≤ c :=
  (R.lt_of_gap_le hA).le

theorem le_of_gap_le_gap (hB : a + R.gap B ≤ b) (hA : b + R.gap A ≤ c) : a ≤ c :=
  ((R.lt_of_gap_le hB).trans (R.lt_of_gap_le hA)).le

/-- The class of the product of two objects on the isomorphic lifts. -/
def memberClass (hB : a + R.gap B ≤ b) (hA : b + R.gap A ≤ c) :
    Q.Two ((L' (le_of_gap_le_gap hB hA)).obj ⟨T.obj A B, T.lev_obj_le_sub hB hA⟩)
      ((L' (le_of_gap_le hA)).obj ⟨A, R.lev_le_sub hA⟩)
      ((L' (le_of_gap_le hB)).obj ⟨B, R.lev_le_sub hB⟩) :=
  Q.postR ((η (le_of_gap_le hB)).hom.app _) (Q.postL ((η (le_of_gap_le hA)).hom.app _)
    (Q.pre ((η (le_of_gap_le_gap hB hA)).inv.app _) (T.pairingClass hB hA)))

/-- **The classes on isomorphic lifts are natural.** -/
theorem pre_map_memberClass (f : A ⟶ A') (g : B ⟶ B') (hB : a + R.gap B ≤ b)
    (hA : b + R.gap A ≤ c) (hB' : a + R.gap B' ≤ b) (hA' : b + R.gap A' ≤ c) :
    Q.pre ((L' (le_of_gap_le_gap hB hA)).map (X := ⟨_, T.lev_obj_le_sub hB hA⟩)
          (Y := ⟨_, T.lev_obj_le_sub hB' hA'⟩) (ObjectProperty.homMk (T.tensorHom f g)))
        (T.memberClass η hB' hA') =
      Q.postR ((L' (le_of_gap_le hB)).map (X := ⟨B, R.lev_le_sub hB⟩)
          (Y := ⟨B', R.lev_le_sub hB'⟩) (ObjectProperty.homMk g))
        (Q.postL ((L' (le_of_gap_le hA)).map (X := ⟨A, R.lev_le_sub hA⟩)
          (Y := ⟨A', R.lev_le_sub hA'⟩) (ObjectProperty.homMk f)) (T.memberClass η hB hA)) := by
  simp only [memberClass, Q.pre_postR, Q.pre_postL, Q.postL_postR]
  rw [← Q.pre_comp, ← Q.postL_comp, ← Q.postR_comp]
  erw [(η (le_of_gap_le_gap hB hA)).inv.naturality, ← (η (le_of_gap_le hA)).hom.naturality,
    ← (η (le_of_gap_le hB)).hom.naturality]
  rw [Q.pre_comp, Q.postL_comp, Q.postR_comp]
  erw [T.pre_map_pairingClass f g hB hA hB' hA']
  rw [Q.pre_postR, Q.pre_postL, Q.postL_postR]

/-- **The classes on isomorphic lifts are universal.** -/
theorem bijective_pre_memberClass (hB : a + R.gap B ≤ b) (hA : b + R.gap A ≤ c) (Y : S a c) :
    Function.Bijective fun f : Y ⟶
        (L' (le_of_gap_le_gap hB hA)).obj ⟨T.obj A B, T.lev_obj_le_sub hB hA⟩ =>
      Q.pre f (T.memberClass η hB hA) := by
  let post : Q.Two Y (R.obj b c A (R.lev_le_sub hA)) (R.obj a b B (R.lev_le_sub hB)) →
      Q.Two Y ((L' (le_of_gap_le hA)).obj ⟨A, R.lev_le_sub hA⟩)
        ((L' (le_of_gap_le hB)).obj ⟨B, R.lev_le_sub hB⟩) := fun p =>
    Q.postR ((η (le_of_gap_le hB)).hom.app _) (Q.postL ((η (le_of_gap_le hA)).hom.app _) p)
  have hpost : Function.Bijective post := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun p =>
      Q.postL ((η (le_of_gap_le hA)).inv.app _) (Q.postR ((η (le_of_gap_le hB)).inv.app _) p),
      fun p => ?_, fun p => ?_⟩ <;>
    simp only [post, Q.postL_postR, ← Q.postL_comp, ← Q.postR_comp, Iso.hom_inv_id_app,
      Iso.inv_hom_id_app, Q.postL_id, Q.postR_id]
  have e : (fun f : Y ⟶ (L' (le_of_gap_le_gap hB hA)).obj
      ⟨T.obj A B, T.lev_obj_le_sub hB hA⟩ => Q.pre f (T.memberClass η hB hA)) =
        post ∘ (fun f => Q.pre f (T.pairingClass hB hA)) ∘
          fun f => f ≫ (η (le_of_gap_le_gap hB hA)).inv.app _ := funext fun f => by
    simp only [memberClass, post, Function.comp, Q.pre_postR, Q.pre_postL, ← Q.pre_comp]
  rw [e]
  exact hpost.comp ((T.bijective_pre_pairingClass hB hA Y).comp
    ((η (le_of_gap_le_gap hB hA)).app _).symm.homToEquiv.bijective)

/-- **The associator is the map under which the classes on isomorphic lifts agree.** -/
theorem compL_memberClass (hD : a + R.gap D ≤ b) (hB : b + R.gap B ≤ c)
    (hA : c + R.gap A ≤ d) :
    Q.compL (T.memberClass η hD (T.gap_obj_le hB hA)) (T.memberClass η hB hA) =
      Q.pre₃ ((L' (le_of_gap_le_gap hD (T.gap_obj_le hB hA))).map
          (X := ⟨_, T.lev_obj_le_sub hD (T.gap_obj_le hB hA)⟩)
          (Y := ⟨_, T.lev_obj_le_sub (T.gap_obj_le hD hB) hA⟩)
          (ObjectProperty.homMk (T.associator A B D).hom))
        (Q.compR (T.memberClass η (T.gap_obj_le hD hB) hA) (T.memberClass η hD hB)) := by
  simp only [memberClass, Q.compL_post₃, Q.compL_post₁, Q.compL_post₂, Q.compR_post₁,
    Q.compR_post₂, Q.compR_post₃, Q.compL_postL, Q.compR_postR, ← Q.pre_comp,
    Q.pre₃_post₁, Q.pre₃_post₂, Q.pre₃_post₃, Iso.hom_inv_id_app, Q.pre_id,
    Q.compL_pre, Q.compR_pre, ← Q.pre₃_comp]
  erw [(η (le_of_gap_le_gap hD (T.gap_obj_le hB hA))).inv.naturality]
  rw [Q.pre₃_comp]
  erw [← T.compL_pairingClass hD hB hA]

end LanglandsSatake.Window.Realisation.Closure

end
