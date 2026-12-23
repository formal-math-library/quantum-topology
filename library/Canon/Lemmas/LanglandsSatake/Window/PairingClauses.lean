import Canon.Lemmas.LanglandsSatake.Window.Associator
import Canon.Lemmas.LanglandsSatake.Window.Pairing

/-!
# The classes of a monoidal category of universal pairings

When the product along windows comes from universal pairings, the closed realisation gives at all
windows with large gaps a class from the lift of `A ⊗ B` to the pair of lifts of `A` and `B`. These
classes are natural, universal, and the associator is the map under which the classes of the two
bracketings agree.

## Main definitions

* `LanglandsSatake.Window.Realisation.Closure.pairingClass`

## Main results

* `LanglandsSatake.Window.Realisation.Closure.pre_map_pairingClass`,
  `LanglandsSatake.Window.Realisation.Closure.bijective_pre_pairingClass`,
  `LanglandsSatake.Window.Realisation.Closure.compL_pairingClass`
-/

noncomputable section

universe w v u v' u'

open CategoryTheory

namespace LanglandsSatake.Window.Realisation.Closure

variable {S : ℕ → ℕ → Type u} [∀ a b, Category.{v} (S a b)] {Q : Pairing.{w} S} {U : Q.Universal}
  {C : Type u'} [Category.{v'} C] {R : Realisation U.product C} (T : R.Closure)
  {A A' B B' D : C} {a b c d : ℕ}

theorem pre_pre_class' {Z Z' : S a c} {X X' : S b c} {Y Y' : S a b} (m : Z ⟶ Z')
    (i : Z ⟶ U.obj X Y) (i' : Z' ⟶ U.obj X' Y') (f : X ⟶ X') (g : Y ⟶ Y')
    (h : m ≫ i' = i ≫ U.mapL f Y ≫ U.mapR X' g) :
    Q.pre m (Q.pre i' (U.class' X' Y')) = Q.postR g (Q.postL f (Q.pre i (U.class' X Y))) := by
  rw [← Q.pre_comp, h, Q.pre_comp, Q.pre_comp, U.pre_lift, Q.pre_postR, U.pre_lift, Q.pre_postR,
    Q.pre_postL]

theorem compL_class'_eq {Z Z' : S a d} {V : S b d} {V' : S a c} {X : S c d} {Y : S b c}
    {W : S a b} (m : Z ⟶ Z') (i₁ : Z ⟶ U.obj V W) (i₂ : V ⟶ U.obj X Y) (j₁ : Z' ⟶ U.obj X V')
    (j₂ : V' ⟶ U.obj Y W)
    (h : m ≫ j₁ ≫ U.mapR X j₂ = i₁ ≫ U.mapL i₂ W ≫ (U.assoc X Y W).hom) :
    Q.compL (Q.pre i₁ (U.class' V W)) (Q.pre i₂ (U.class' X Y)) =
      Q.pre₃ m (Q.compR (Q.pre j₁ (U.class' X V')) (Q.pre j₂ (U.class' Y W))) := by
  rw [Q.compR_pre, ← Q.compR_postR, ← U.pre_lift (Q.postR j₂ (U.class' X V')), Q.compR_pre,
    ← Q.pre₃_comp, ← Q.pre₃_comp, Category.assoc]
  refine Eq.trans ?_ (congrArg (fun e => Q.pre₃ e (Q.compR (U.class' X (U.obj Y W))
    (U.class' Y W))) h.symm)
  rw [Q.pre₃_comp, Q.pre₃_comp, U.pre₃_assoc, ← Q.compL_pre (U.mapL _ _), U.pre_lift,
    Q.compL_postL, ← Q.compL_pre]

/-- The class of the product of two objects at a window. -/
def pairingClass (hB : a + R.gap B ≤ b) (hA : b + R.gap A ≤ c) :
    Q.Two (R.obj a c (T.obj A B) (T.lev_obj_le_sub hB hA)) (R.obj b c A (R.lev_le_sub hA))
      (R.obj a b B (R.lev_le_sub hB)) :=
  Q.pre (T.iso hB hA).hom (U.class' _ _)

/-- **The classes are natural.** -/
theorem pre_map_pairingClass (f : A ⟶ A') (g : B ⟶ B') (hB : a + R.gap B ≤ b)
    (hA : b + R.gap A ≤ c) (hB' : a + R.gap B' ≤ b) (hA' : b + R.gap A' ≤ c) :
    Q.pre (R.map a c (T.tensorHom f g) (T.lev_obj_le_sub hB hA) (T.lev_obj_le_sub hB' hA'))
        (T.pairingClass hB' hA') =
      Q.postR (R.map a b g (R.lev_le_sub hB) (R.lev_le_sub hB'))
        (Q.postL (R.map b c f (R.lev_le_sub hA) (R.lev_le_sub hA')) (T.pairingClass hB hA)) :=
  pre_pre_class' _ _ _ _ _ (T.iso_naturality f g hB hA hB' hA')

/-- **The classes are universal.** -/
theorem bijective_pre_pairingClass (hB : a + R.gap B ≤ b) (hA : b + R.gap A ≤ c) (Y : S a c) :
    Function.Bijective fun f : Y ⟶ R.obj a c (T.obj A B) (T.lev_obj_le_sub hB hA) =>
      Q.pre f (T.pairingClass hB hA) := by
  have e : (fun f : Y ⟶ R.obj a c (T.obj A B) (T.lev_obj_le_sub hB hA) =>
      Q.pre f (T.pairingClass hB hA)) =
        (fun f => Q.pre f (U.class' _ _)) ∘ fun f => f ≫ (T.iso hB hA).hom :=
    funext fun f => (Q.pre_comp f _ _).symm
  rw [e]
  exact (U.bijective _ _ Y).comp ((T.iso hB hA).homToEquiv.bijective)

/-- **The associator is the map under which the classes of the two bracketings agree.** -/
theorem compL_pairingClass (hD : a + R.gap D ≤ b) (hB : b + R.gap B ≤ c)
    (hA : c + R.gap A ≤ d) :
    Q.compL (T.pairingClass hD (T.gap_obj_le hB hA)) (T.pairingClass hB hA) =
      Q.pre₃ (R.map a d (T.associator A B D).hom (T.lev_obj_le_sub hD (T.gap_obj_le hB hA))
          (T.lev_obj_le_sub (T.gap_obj_le hD hB) hA))
        (Q.compR (T.pairingClass (T.gap_obj_le hD hB) hA) (T.pairingClass hD hB)) :=
  compL_class'_eq _ _ _ _ _ (T.iso_associator hD hB hA)

end LanglandsSatake.Window.Realisation.Closure

end
