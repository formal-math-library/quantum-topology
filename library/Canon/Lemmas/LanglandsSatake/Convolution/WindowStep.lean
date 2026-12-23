/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.StepLeftFamilies
import Canon.Lemmas.LanglandsSatake.Convolution.WindowStepRaise
import Canon.Lemmas.LanglandsSatake.Fibre.PairingWindows

/-!
# The normalised step of the transition

Let windows with universal classes have, on the bottom windows, the modules of a category filtered
by levels, pulled back from the levels, and let one natural comparison of the products with a
module `Y` on the window `(c, c + 1)` with the modules one level up normalise the universal
families on classes raised by `γ`.  Then there is a natural step of the transition such that, out
of the point, moving raised classes along the change of the left window by one step, followed by
one even class on the first factor, gives the product of one nonzero class with the classes.

## Main results

* `LanglandsSatake.AssociatorSystem.exists_windowStep`: the step.
* `LanglandsSatake.AssociatorSystem.exists_windowStep_left`: the equation for the changes of the
  left window of a realisation with that step.
-/

noncomputable section

universe w v v' v'' v₀ v₁ u u' u'' u₀ u₁ u₂

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake

section Formal

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} (E : ExternalSystem Φ)

/-- Invertible comparisons give the unit of a step. -/
theorem ExternalSystem.exists_stepUnit {pt P Q W : V} (O : M pt)
    (μ : (E.tensor.obj P).obj Q ⟶ W) (tW : W ⟶ pt) (tP : P ⟶ pt) (tQ : Q ⟶ pt)
    {t : (E.tensor.obj P).obj Q ⟶ pt} (ht : μ ≫ tW = t) [IsIso ((Φ.compMap μ tW t ht).app O)]
    (ι : (Φ.pull t).obj O ⟶ ((E.ext P Q).obj ((Φ.pull tP).obj O)).obj ((Φ.pull tQ).obj O))
    [IsIso ι] {OW : M W} {OP : M P} {OQ : M Q} (eW : (Φ.pull tW).obj O ≅ OW)
    (eP : (Φ.pull tP).obj O ≅ OP) (eQ : (Φ.pull tQ).obj O ≅ OQ) :
    ∃ u : (Φ.pull μ).obj OW ≅ ((E.ext P Q).obj OP).obj OQ,
      (Φ.compMap μ tW t ht).app O ≫ (Φ.pull μ).map eW.hom ≫ u.hom = ι ≫ E.emap eP.hom eQ.hom :=
  ⟨(Φ.pull μ).mapIso eW.symm ≪≫ (asIso ((Φ.compMap μ tW t ht).app O)).symm ≪≫ asIso ι ≪≫
      ((E.ext P Q).mapIso eP).app _ ≪≫ ((E.ext P Q).obj OP).mapIso eQ, by
    simp [ExternalSystem.emap, ← Functor.map_comp_assoc]⟩

/-- The inverse of a comparison, from an equation of isomorphisms. -/
theorem map_inv_of_comparison {A B : Type*} [Category* A] [Category* B] (L : A ⥤ B) {X Y : A}
    {Z Z' : B} (s : X ≅ Y) (ε : L.obj X ≅ Z) (p : Z ⟶ Z') (θ : Z' ⟶ L.obj Y)
    (hs : L.map s.hom = ε.hom ≫ p ≫ θ) : p ≫ θ ≫ L.map s.inv = ε.inv := by
  rw [← cancel_epi ε.hom, ← reassoc_of% hs, ← L.map_comp, s.hom_inv_id, L.map_id, ε.hom_inv_id]

/-- A nonzero class stays nonzero as a family after an isomorphism before it. -/
theorem gradedPre_gradedSingle_ne_zero {C : Type*} [Category C] [Abelian C] [HasExt.{w} C]
    {A A' B : C} (e : A ≅ A') {n : ℕ} {x : Ext.{w} A' B n} (hx : x ≠ 0) :
    gradedPre e.hom (gradedSingle x) ≠ 0 := fun h => hx <| by
  have h' := congrFun (congrArg (gradedPre e.inv) h) n
  simpa [gradedPre, gradedSingle_self, Ext.mk₀_comp_mk₀_assoc] using h'

end Formal

namespace AssociatorSystem

open PullbackSystem PullbackSystem.Classes Window

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {Φ : PullbackSystem M} {E : ExternalSystem Φ} (N : AssociatorSystem E)
  {S : ℕ → ℕ → Type u''} [∀ a b, Category.{v''} (S a b)] (O : ℕ → ℕ → V)
  (L : ∀ a b, S a b ⥤ M (O a b))
  (μ : ∀ a b c, (E.tensor.obj (O b c)).obj (O a b) ⟶ O a c)
  (K : ∀ {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b),
    Set (∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj Z))
      (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y)) n))
  (hpent : ∀ X Y Z T : Φ.Classes,
      E.prodHom (𝟙 X) (N.assoc Y Z T) ≫ N.assoc X (E.prodObj Y Z) T ≫
          E.prodHom (N.assoc X Y Z) (𝟙 T) =
        N.assoc X Y (E.prodObj Z T) ≫ N.assoc (E.prodObj X Y) Z T)
  (hpre : ∀ {a b c : ℕ} {Z' Z : S a c} {X : S b c} {Y : S a b} (f : Z' ⟶ Z) {x},
      x ∈ K Z X Y → gradedPre ((Φ.pull (μ a b c)).map ((L a c).map f)) x ∈ K Z' X Y)
  (hpost : ∀ {a b c : ℕ} {Z : S a c} {X X' : S b c} {Y Y' : S a b} (f : X ⟶ X') (g : Y ⟶ Y')
      {x}, x ∈ K Z X Y → gradedPost x (E.emap ((L b c).map f) ((L a b).map g)) ∈ K Z X' Y')
  {U : (N.classCategory O L μ K hpent hpre hpost).pairing.Universal}
  (pts : PointProducts N) [∀ P Q, IsIso (pts.iota P Q)]
  [∀ {Q P X : V} (g : Q ⟶ P) (f : P ⟶ X) (h : Q ⟶ X) (e : g ≫ f = h) (K : M X),
    IsIso ((Φ.compMap g f h e).app K)]
  {A₀ : ℕ → Type u₁} [∀ c, Category.{v₁} (A₀ c)] [∀ c, Abelian (A₀ c)]
  [∀ c, HasExt.{w} (A₀ c)] (H : ∀ c, A₀ c ⥤ A₀ (c + 1)) [∀ c, (H c).Additive]
  [∀ c, PreservesFiniteLimits (H c)] [∀ c, PreservesFiniteColimits (H c)]
  (p : ∀ c, A₀ c ⥤ M (O 0 c)) [∀ c, (p c).Additive] [∀ c, PreservesFiniteLimits (p c)]
  [∀ c, PreservesFiniteColimits (p c)] (inc : ∀ c, S 0 c ⥤ A₀ c)
  (l : ∀ c, L 0 c ≅ inc c ⋙ p c) {O₀ : ∀ c, A₀ c} {e : ℕ → ℕ}
  (γ : ∀ c, Ext.{w} (O₀ (c + 1)) ((H c).obj (O₀ c)) (e c))
  (κ₀ : ∀ c, (Φ.pull (pts.terminal.from (O 0 c))).obj pts.O ≅ (p c).obj (O₀ c))
  {OP : ∀ c, M (O c (c + 1))}
  (D : ∀ c, M (O c (c + 1)))
  {C : Type u₀} [Category.{v₀} C] {lev : C → ℕ}
  (mem : ∀ c, Below lev (c - 0) ⥤ S 0 c) (levInc : ∀ c, Below lev (c - 0) ⥤ Below lev (c + 1 - 0))
  (i : ∀ c (X : Below lev (c - 0)),
    (H c).obj ((inc c).obj ((mem c).obj X)) ⟶
      (inc (c + 1)).obj ((mem (c + 1)).obj ((levInc c).obj X)))

/-- **The normalised step**: when a comparison normalises the universal families into the
products with `Y`, and comparisons give transitions of the members, there is a natural step of the
transition which makes the moved raised classes, followed by one even class on the first factor,
the products of one nonzero class with the classes. -/
theorem exists_windowStep
    (κ₁ : ∀ c, (Φ.pull (pts.terminal.from (O c (c + 1)))).obj pts.O ≅ OP c)
    (Y : ∀ c, S c (c + 1)) {δ ω : ℕ → ℕ}
    (hδ : ∀ c, Even (δ c))
    (heven : ∀ {c} (Z : S 0 (c + 1)) (A : S 0 c) x, x ∈ K Z (Y c) A → IsEven x)
    (hat : ∀ c (T : S 0 c ⥤ S 0 (c + 1))
      (ψ : ∀ A n, Ext.{w} ((Φ.pull (μ 0 c (c + 1))).obj ((L 0 (c + 1)).obj (T.obj A)))
        (((E.ext _ _).obj ((L c (c + 1)).obj (Y c))).obj ((L 0 c).obj A)) n),
      (∀ A Z, Set.BijOn
        (fun f : Z ⟶ T.obj A =>
          gradedPre ((Φ.pull (μ 0 c (c + 1))).map ((L 0 (c + 1)).map f)) (ψ A))
        Set.univ (K Z (Y c) A)) →
      (∀ {A A' : S 0 c} (g : A ⟶ A'),
        gradedPre ((Φ.pull (μ 0 c (c + 1))).map ((L 0 (c + 1)).map (T.map g))) (ψ A') =
          gradedPost (ψ A) (((E.ext _ _).obj ((L c (c + 1)).obj (Y c))).map ((L 0 c).map g))) →
      ∀ u : (Φ.pull (μ 0 c (c + 1))).obj ((p (c + 1)).obj (O₀ (c + 1))) ≅
          ((E.ext _ _).obj (OP c)).obj ((p c).obj (O₀ c)),
      ∃ (n : ℕ) (hn : n + δ c = ω c)
        (ε : T ⋙ L 0 (c + 1) ≅ inc c ⋙ H c ⋙ p (c + 1))
        (κ : Ext.{w} ((L c (c + 1)).obj (Y c)) (D c) (δ c))
        (w : Ext.{w} (OP c) (D c) (ω c + e c)),
        w ≠ 0 ∧ (∀ A m, m ≠ n → ψ A m = 0) ∧
        ∀ (A : S 0 c) {j r q : ℕ} (z : Ext.{w} (O₀ c) ((inc c).obj A) j)
          (hr : e c + j = r) (hq : r + ω c = q),
          ((((γ c).comp (z.mapExactFunctor (H c)) hr).mapExactFunctor (p (c + 1))).mapExactFunctor
              (Φ.pull (μ 0 c (c + 1)))).comp
            ((Ext.mk₀ ((Φ.pull (μ 0 c (c + 1))).map (ε.inv.app A))).comp ((ψ A n).comp
              ((κ.mapExactFunctor ((E.ext _ _).flip.obj ((L 0 c).obj A))).comp
                (Ext.mk₀ (((E.ext _ _).obj (D c)).map ((l c).hom.app A))) (add_zero _)) hn)
                (zero_add _)) hq =
            (Ext.mk₀ u.hom).comp
              ((w.mapExactFunctor ((E.ext _ _).flip.obj ((p c).obj (O₀ c)))).comp
                ((z.mapExactFunctor (p c)).mapExactFunctor ((E.ext _ _).obj (D c))) rfl)
              (show 0 + (ω c + e c + j) = q by omega))
    (htrans : ∀ c (T : S 0 c ⥤ S 0 (c + 1)) (ε : T ⋙ L 0 (c + 1) ≅ inc c ⋙ H c ⋙ p (c + 1)),
      ∃ s : mem c ⋙ T ≅ levInc c ⋙ mem (c + 1), ∀ X : Below lev (c - 0),
        (L 0 (c + 1)).map (s.hom.app X) = ε.hom.app ((mem c).obj X) ≫ (p (c + 1)).map (i c X) ≫
          (l (c + 1)).inv.app ((mem (c + 1)).obj ((levInc c).obj X))) :
    ∃ (s : ∀ c, mem c ⋙ (U.product.tensor 0 c (c + 1)).obj (Y c) ≅ levInc c ⋙ mem (c + 1))
      (κ : ∀ c n, Ext.{w} ((L c (c + 1)).obj (Y c)) (D c) n)
      (w : ∀ c n, Ext.{w} ((Φ.pull (pts.terminal.from (O c (c + 1)))).obj pts.O) (D c) n),
      (∀ c, IsEven (κ c)) ∧ (∀ c, w c ≠ 0) ∧
      ∀ c (X : Below lev (c - 0)) (Z : ∀ j, Ext.{w} (O₀ c) ((inc c).obj ((mem c).obj X)) j),
        gradedComp (Φ.actClasses pts.O (μ 0 c (c + 1)) _ _ (pts.terminal.hom_ext _ _)
            (gradedPre ((Φ.pull (μ 0 c (c + 1))).map ((L 0 (c + 1)).map ((s c).inv.app X)))
              (N.classFamily O L μ K hpent hpre hpost (U.class' (Y c) ((mem c).obj X))))
            (gradedPre (κ₀ (c + 1)).hom (gradedPost (gradedMap (p (c + 1))
              (gradedPost (gradedComp (gradedSingle (γ c)) (gradedMap (H c) Z)) (i c X)))
              ((l (c + 1)).inv.app ((mem (c + 1)).obj ((levInc c).obj X))))))
          (E.extClasses (κ c) (gradedOf (𝟙 _))) =
        E.pointBox (pts.iota _ _) (w c)
          (gradedPre (κ₀ c).hom (gradedPost (gradedMap (p c) Z)
            ((l c).inv.app ((mem c).obj X)))) := by
  have hlevel : ∀ c, ∃ (s : mem c ⋙ (U.product.tensor 0 c (c + 1)).obj (Y c) ≅
        levInc c ⋙ mem (c + 1))
      (κ : ∀ n, Ext.{w} ((L c (c + 1)).obj (Y c)) (D c) n)
      (w : ∀ n, Ext.{w} ((Φ.pull (pts.terminal.from (O c (c + 1)))).obj pts.O) (D c) n),
      IsEven κ ∧ w ≠ 0 ∧
      ∀ (X : Below lev (c - 0)) (Z : ∀ j, Ext.{w} (O₀ c) ((inc c).obj ((mem c).obj X)) j),
        gradedComp (Φ.actClasses pts.O (μ 0 c (c + 1)) _ _ (pts.terminal.hom_ext _ _)
            (gradedPre ((Φ.pull (μ 0 c (c + 1))).map ((L 0 (c + 1)).map (s.inv.app X)))
              (N.classFamily O L μ K hpent hpre hpost (U.class' (Y c) ((mem c).obj X))))
            (gradedPre (κ₀ (c + 1)).hom (gradedPost (gradedMap (p (c + 1))
              (gradedPost (gradedComp (gradedSingle (γ c)) (gradedMap (H c) Z)) (i c X)))
              ((l (c + 1)).inv.app ((mem (c + 1)).obj ((levInc c).obj X))))))
          (E.extClasses κ (gradedOf (𝟙 _))) =
        E.pointBox (pts.iota _ _) w
          (gradedPre (κ₀ c).hom (gradedPost (gradedMap (p c) Z)
            ((l c).inv.app ((mem c).obj X)))) := by
    intro c
    obtain ⟨u, hu⟩ := E.exists_stepUnit pts.O (μ 0 c (c + 1))
      (pts.terminal.from (O 0 (c + 1))) (pts.terminal.from (O c (c + 1)))
      (pts.terminal.from (O 0 c))
      (pts.terminal.hom_ext _ (pts.terminal.from ((E.tensor.obj (O c (c + 1))).obj (O 0 c))))
      (pts.iota _ _) (κ₀ (c + 1)) (κ₁ c) (κ₀ c)
    obtain ⟨n, hn, ε, κ, w, hw, hvanish, hz⟩ := hat c ((U.product.tensor 0 c (c + 1)).obj (Y c))
      (fun A => N.classFamily O L μ K hpent hpre hpost (U.class' (Y c) A))
      (fun A Z => N.bijOn_classFamily O L μ K hpent hpre hpost _ (heven Z A)
        (U.bijective (Y c) A Z))
      (fun g => N.gradedPre_classFamily_tensor_map O L μ K hpent hpre hpost (U := U) (Y c) g) u
    obtain ⟨s, hs⟩ := htrans c _ ε
    refine ⟨s, gradedSingle κ, gradedPre (κ₁ c).hom (gradedSingle w),
      fun m hm => dif_neg fun h : δ c = m => (Nat.not_even_iff_odd.2 hm) (h ▸ hδ c),
      gradedPre_gradedSingle_ne_zero (κ₁ c) hw, fun X Z => ?_⟩
    exact E.gradedComp_actClasses_raised pts.O (μ 0 c (c + 1)) _ _ _
      (pts.terminal.hom_ext _ _) (H c) (p (c + 1)) (p c) (γ c) (i c X) (κ₀ (c + 1)).hom
      (κ₁ c).hom (κ₀ c).hom ((l (c + 1)).inv.app _)
      ((L 0 (c + 1)).map (s.inv.app X)) (ε.inv.app ((mem c).obj X))
      ((l c).inv.app _) ((l c).hom.app ((mem c).obj X)) _ u.hom
      (map_inv_of_comparison (L 0 (c + 1)) (s.app X) (ε.app ((mem c).obj X)) _ _ (hs X))
      ((l c).hom_inv_id_app _) hu _ (hvanish ((mem c).obj X)) hn (add_comm (e c) (ω c)) κ w
      (fun z hr hq => hz ((mem c).obj X) z hr hq) Z
  choose s κ w hκ hw h using hlevel
  exact ⟨s, κ, w, hκ, hw, h⟩

variable {R : Realisation U.product C}
  {L' : ∀ {a b : ℕ}, a ≤ b → (Below R.lev (b - a) ⥤ S a b)}
  (η : ∀ {a b : ℕ} (h : a ≤ b), R.L a b ≅ L' h) (obj : C → ∀ a b, M (O a b))
  (hobj : ∀ {a b : ℕ} (h : a ≤ b) (A : C) (hA : R.lev A ≤ b - a),
    (L a b).obj ((L' h).obj ⟨A, hA⟩) = obj A a b)
  (left : ∀ (A : C) (b c n : ℕ), Ext.{w} ((Φ.pull (μ 0 b c)).obj (obj A 0 c))
    (((E.ext _ _).obj (obj R.one b c)).obj (obj A 0 b)) n)
  (hleft : ∀ A b c (hb : 0 < b) (hc : b < c) (hA : R.lev A ≤ b - 0),
    left A b c ≍ N.leftFamily O L μ K hpent hpre hpost η hb hc hA)
  {X : C → Type*} (bot : ∀ (A : C) (b : ℕ), X A →
    ∀ n, Ext.{w} ((Φ.pull (pts.terminal.from (O 0 b))).obj pts.O) (obj A 0 b) n)

omit [∀ P Q, IsIso (pts.iota P Q)]
  [∀ {Q P X : V} (g : Q ⟶ P) (f : P ⟶ X) (h : Q ⟶ X) (e : g ≫ f = h) (K : M X),
    IsIso ((Φ.compMap g f h e).app K)] in
include hobj hleft in
/-- One step of the changes of the left window, read on the modules of the objects. -/
theorem exists_windowStep_left
    (κ : ∀ c n, Ext.{w} ((L c (c + 1)).obj (R.unit c (c + 1))) (D c) n) (hκ : ∀ c, IsEven (κ c))
    (w : ∀ c n, Ext.{w} ((Φ.pull (pts.terminal.from (O c (c + 1)))).obj pts.O) (D c) n)
    (s : ∀ c, L' c.zero_le ⋙ (U.product.tensor 0 c (c + 1)).obj (R.unit c (c + 1)) ≅
      ObjectProperty.ιOfLE (fun _ h => Nat.le_trans h (Nat.sub_le_sub_right (Nat.le_succ c) 0)) ⋙
        L' (c + 1).zero_le)
    (hs : ∀ c (hc : 0 < c) (A : C) (hA : R.lev A ≤ c - 0), (R.step c hc A hA).inv =
      ((η (c + 1).zero_le).hom.app ⟨A, Realisation.lev_le_of_lt c.lt_succ_self hA⟩ ≫
          (s c).inv.app ⟨A, hA⟩) ≫
        ((U.product.tensor 0 c (c + 1)).obj (R.unit c (c + 1))).map
          ((η c.zero_le).inv.app ⟨A, hA⟩))
    (hbot : ∀ A, ∃ n, ∀ c, n ≤ c → ∀ (hA : R.lev A ≤ c - 0) (x : X A),
      ∃ (y₀ : ∀ m, Ext.{w} ((Φ.pull (pts.terminal.from (O 0 c))).obj pts.O)
          ((L 0 c).obj ((L' c.zero_le).obj ⟨A, hA⟩)) m)
        (y₁ : ∀ m, Ext.{w} ((Φ.pull (pts.terminal.from (O 0 (c + 1)))).obj pts.O)
          ((L 0 (c + 1)).obj ((L' (c + 1).zero_le).obj
            ⟨A, Realisation.lev_le_of_lt c.lt_succ_self hA⟩)) m),
        bot A c x ≍ y₀ ∧ bot A (c + 1) x ≍ y₁ ∧
        gradedComp (Φ.actClasses pts.O (μ 0 c (c + 1)) _ _ (pts.terminal.hom_ext _ _)
            (gradedPre ((Φ.pull (μ 0 c (c + 1))).map ((L 0 (c + 1)).map ((s c).inv.app ⟨A, hA⟩)))
              (N.classFamily O L μ K hpent hpre hpost
                (U.class' (R.unit c (c + 1)) ((L' c.zero_le).obj ⟨A, hA⟩)))) y₁)
          (E.extClasses (κ c) (gradedOf (𝟙 _))) =
        E.pointBox (pts.iota _ _) (w c) y₀) :
    ∃ κ' : ∀ c n, Ext.{w} (obj R.one c (c + 1)) (D c) n, (∀ c, IsEven (κ' c)) ∧
      ∀ A, ∃ n, ∀ c, n ≤ c → ∀ x,
        gradedComp (Φ.actClasses pts.O (μ 0 c (c + 1)) _ _ (pts.terminal.hom_ext _ _)
            (left A c (c + 1)) (bot A (c + 1) x)) (E.extClasses (κ' c) (gradedOf (𝟙 _))) =
          E.pointBox (pts.iota _ _) (w c) (bot A c x) := by
  have hstep := fun (c : ℕ) (hc : 0 < c) =>
    N.exists_leftFamily_succ_eq O L μ K hpent hpre hpost (U := U) η (c := c) hc
      (fun A hA => (s c).app ⟨A, hA⟩) fun A hA => hs c hc A hA
  choose a ha using hstep
  refine ⟨fun c => if hc : 0 < c then
      gradedPre (eqToHom (hobj c.le_succ R.one (R.lev_one_le _)).symm)
        (gradedPre (a c hc).inv (κ c)) else 0, fun c => ?_, fun A => ?_⟩
  · dsimp only
    split
    · exact (IsEven.gradedPre _ (hκ c)).gradedPre _
    · exact fun _ _ => rfl
  · obtain ⟨n, hn⟩ := hbot A
    refine ⟨n + R.lev A + 1, fun c hc x => ?_⟩
    have hc₀ : 0 < c := by omega
    have hA : R.lev A ≤ c - 0 := by omega
    obtain ⟨y₀, y₁, h₀, h₁, h⟩ := hn c (by omega) hA x
    rw [← E.gradedComp_actClasses_gradedPost_emap pts.O (μ 0 c (c + 1)) _ _
      (pts.terminal.hom_ext _ _) _ (a c hc₀) (κ c) y₁] at h
    have ha' := ha c hc₀ A hA
    simp only [Iso.app_inv] at ha'
    rw [← ha'] at h
    have key : ∀ {P₁ : M (O c (c + 1))} {Q₁ : M (O 0 c)} {W₁ : M (O 0 (c + 1))}
        (eP : (L c (c + 1)).obj ((L' c.le_succ).obj ⟨R.one, R.lev_one_le _⟩) = P₁)
        (_ : (L 0 c).obj ((L' c.zero_le).obj ⟨A, hA⟩) = Q₁)
        (_ : (L 0 (c + 1)).obj ((L' (c + 1).zero_le).obj
          ⟨A, Realisation.lev_le_of_lt c.lt_succ_self hA⟩) = W₁)
        (f : ∀ m, Ext.{w} ((Φ.pull (μ 0 c (c + 1))).obj W₁) (((E.ext _ _).obj P₁).obj Q₁) m)
        (z₀ : ∀ m, Ext.{w} ((Φ.pull (pts.terminal.from (O 0 c))).obj pts.O) Q₁ m)
        (z₁ : ∀ m, Ext.{w} ((Φ.pull (pts.terminal.from (O 0 (c + 1)))).obj pts.O) W₁ m),
        f ≍ N.leftFamily O L μ K hpent hpre hpost η hc₀ c.lt_succ_self hA → z₀ ≍ y₀ → z₁ ≍ y₁ →
        gradedComp (Φ.actClasses pts.O (μ 0 c (c + 1)) _ _ (pts.terminal.hom_ext _ _) f z₁)
            (E.extClasses (gradedPre (eqToHom eP.symm) (gradedPre (a c hc₀).inv (κ c)))
              (gradedOf (𝟙 Q₁))) =
          E.pointBox (pts.iota _ _) (w c) z₀ := by
      intro P₁ Q₁ W₁ eP eQ eW f z₀ z₁ hf hz₀ hz₁
      subst eP eQ eW
      cases hf
      cases hz₀
      cases hz₁
      rw [eqToHom_refl, gradedPre_id]
      exact h
    simp only [dif_pos hc₀]
    exact key (hobj c.le_succ R.one (R.lev_one_le _)) (hobj c.zero_le A hA)
      (hobj (c + 1).zero_le A (Realisation.lev_le_of_lt c.lt_succ_self hA)) (left A c (c + 1))
      (bot A c x) (bot A (c + 1) x) (hleft A c (c + 1) hc₀ c.lt_succ_self hA) h₀ h₁

end AssociatorSystem

end LanglandsSatake

end
