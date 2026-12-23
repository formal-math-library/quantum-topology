import Canon.Lemmas.LanglandsSatake.Convolution.LeftFamilies

/-!
# The classes of the changes of the left window on the bottom windows

Let a category be closed under the products of windows by universal classes, let its objects and
maps lift to windows as given modules and maps, and let `ψ` be, from some gap between the levels
on, the families of the products. Then the families of the changes of the left window give classes
on the bottom windows, for all levels, which are `ψ` with the unit on the left moved by the left
unitor and compose along one raise of the top window by those of the unit.

## Main results

* `LanglandsSatake.AssociatorSystem.exists_left_classes`: the classes, composing as
  `AssociatorSystem.AreComposed`.
-/

noncomputable section

universe w v v' v'' v₀ u u' u'' u₀

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake

namespace AssociatorSystem

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {Φ : PullbackSystem M} {E : ExternalSystem Φ} (N : AssociatorSystem E)

/-- The classes `y` and `x` compose to those of `y'` and `x'` along the associativity of the
multiplications. -/
def AreComposed {P Q R U U' W : V} {μPQ : (E.tensor.obj P).obj Q ⟶ U}
    {μUR : (E.tensor.obj U).obj R ⟶ W} {μQR : (E.tensor.obj Q).obj R ⟶ U'}
    {μPU : (E.tensor.obj P).obj U' ⟶ W}
    (h : N.assocV P Q R ≫ E.tmap (𝟙 P) μQR ≫ μPU = E.tmap μPQ (𝟙 R) ≫ μUR)
    {A : M P} {B : M Q} {D : M R} {MU : M U} {MU' : M U'} {MW : M W}
    (y : ∀ n, Ext.{w} ((Φ.pull μUR).obj MW) (((E.ext U R).obj MU).obj D) n)
    (x : ∀ n, Ext.{w} ((Φ.pull μPQ).obj MU) (((E.ext P Q).obj A).obj B) n)
    (y' : ∀ n, Ext.{w} ((Φ.pull μPU).obj MW) (((E.ext P U').obj A).obj MU') n)
    (x' : ∀ n, Ext.{w} ((Φ.pull μQR).obj MU') (((E.ext Q R).obj B).obj D) n) : Prop :=
  gradedComp (gradedPre ((Φ.compMap (E.tmap μPQ (𝟙 R)) μUR _ rfl).app _)
      (gradedMap (Φ.pull (E.tmap μPQ (𝟙 R))) y))
    (gradedPre (E.theta μPQ (𝟙 R) _ _) (E.extClasses x (gradedOf ((Φ.idMap R).app D)))) =
  gradedPre ((Φ.compMap (N.assocV P Q R) (E.tmap (𝟙 P) μQR ≫ μPU) _ h).app _)
    (gradedPost (gradedMap (Φ.pull (N.assocV P Q R))
      (gradedComp (gradedPre ((Φ.compMap (E.tmap (𝟙 P) μQR) μPU _ rfl).app _)
          (gradedMap (Φ.pull (E.tmap (𝟙 P) μQR)) y'))
        (gradedPre (E.theta (𝟙 P) μQR _ _) (E.extClasses (gradedOf ((Φ.idMap P).app A)) x'))))
      (N.assocM A B D))

omit [∀ P, EnoughInjectives (M P)] in
/-- Composing classes may be written between equal modules. -/
private theorem AreComposed.congr {P Q R U U' W : V} {μPQ : (E.tensor.obj P).obj Q ⟶ U}
    {μUR : (E.tensor.obj U).obj R ⟶ W} {μQR : (E.tensor.obj Q).obj R ⟶ U'}
    {μPU : (E.tensor.obj P).obj U' ⟶ W}
    {h : N.assocV P Q R ≫ E.tmap (𝟙 P) μQR ≫ μPU = E.tmap μPQ (𝟙 R) ≫ μUR}
    {A A₁ : M P} {B B₁ : M Q} {D D₁ : M R} {MU MU₁ : M U} {MU' MU₁' : M U'} {MW MW₁ : M W}
    {y : ∀ n, Ext.{w} ((Φ.pull μUR).obj MW) (((E.ext U R).obj MU).obj D) n}
    {x : ∀ n, Ext.{w} ((Φ.pull μPQ).obj MU) (((E.ext P Q).obj A).obj B) n}
    {y' : ∀ n, Ext.{w} ((Φ.pull μPU).obj MW) (((E.ext P U').obj A).obj MU') n}
    {x' : ∀ n, Ext.{w} ((Φ.pull μQR).obj MU') (((E.ext Q R).obj B).obj D) n}
    {y₁ : ∀ n, Ext.{w} ((Φ.pull μUR).obj MW₁) (((E.ext U R).obj MU₁).obj D₁) n}
    {x₁ : ∀ n, Ext.{w} ((Φ.pull μPQ).obj MU₁) (((E.ext P Q).obj A₁).obj B₁) n}
    {y₁' : ∀ n, Ext.{w} ((Φ.pull μPU).obj MW₁) (((E.ext P U').obj A₁).obj MU₁') n}
    {x₁' : ∀ n, Ext.{w} ((Φ.pull μQR).obj MU₁') (((E.ext Q R).obj B₁).obj D₁) n}
    (eA : A = A₁) (eB : B = B₁) (eD : D = D₁) (eU : MU = MU₁) (eU' : MU' = MU₁')
    (eW : MW = MW₁) (ey : y ≍ y₁) (ex : x ≍ x₁) (ey' : y' ≍ y₁') (ex' : x' ≍ x₁')
    (hc : N.AreComposed h y x y' x') : N.AreComposed h y₁ x₁ y₁' x₁' := by
  subst eA eB eD eU eU' eW
  cases ey
  cases ex
  cases ey'
  cases ex'
  exact hc

omit [∀ P, EnoughInjectives (M P)] in
/-- Classes at the windows in order that compose extend by zero to classes at all windows that
compose from some gap between the levels on. -/
private theorem exists_total_of_areComposed {O : ℕ → ℕ → V}
    (μ : ∀ a b c, (E.tensor.obj (O b c)).obj (O a b) ⟶ O a c)
    (hμ : ∀ a b c d, N.assocV (O c d) (O b c) (O a b) ≫ E.tmap (𝟙 (O c d)) (μ a b c) ≫ μ a c d =
      E.tmap (μ b c d) (𝟙 (O a b)) ≫ μ a b d)
    {C : Type*} (lev : C → ℕ) (one : C) (hone : ∀ n, lev one ≤ n) (obj : C → ∀ a b, M (O a b))
    (fl : ∀ (A : C) {a b c : ℕ}, a < b → b < c → lev A ≤ b - a → ∀ n, Ext.{w}
      ((Φ.pull (μ a b c)).obj (obj A a c)) (((E.ext _ _).obj (obj one b c)).obj (obj A a b)) n)
    (hfl : ∀ (A : C) {a b c : ℕ} (hb : a < b) (hc : b < c) (hA : lev A ≤ b - a),
      IsEven (fl A hb hc hA))
    (hcomp : ∀ (A : C) {b c : ℕ} (hb : 0 < b) (hc : b < c) (hA : lev A ≤ b),
      N.AreComposed (hμ 0 b c (c + 1))
        (fl A hb (hc.trans (Nat.lt_succ_self c)) hA) (fl one hc (Nat.lt_succ_self c) (hone _))
        (fl A (hb.trans hc) (Nat.lt_succ_self c) (hA.trans hc.le)) (fl A hb hc hA))
    (moved : ∀ (A : C) (b c n : ℕ), Ext.{w}
      ((Φ.pull (μ 0 b c)).obj (obj A 0 c)) (((E.ext _ _).obj (obj one b c)).obj (obj A 0 b)) n)
    (hmoved : ∀ A, ∃ n, ∀ (b c : ℕ) (hb : 0 < b) (hc : b < c) (hA : lev A ≤ b), n ≤ b → b + n ≤ c →
      fl A hb hc hA = moved A b c) :
    ∃ (left : ∀ (A : C) (b c n : ℕ), Ext.{w}
        ((Φ.pull (μ 0 b c)).obj (obj A 0 c)) (((E.ext _ _).obj (obj one b c)).obj (obj A 0 b)) n)
      (q : ∀ b c n : ℕ, Ext.{w} ((Φ.pull (μ b c (c + 1))).obj (obj one b (c + 1)))
        (((E.ext _ _).obj (obj one c (c + 1))).obj (obj one b c)) n),
      (∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → left A b c = moved A b c) ∧
      (∀ A b c, IsEven (left A b c)) ∧ (∀ b c, IsEven (q b c)) ∧
      (∀ A b c (hb : 0 < b) (hc : b < c) (hA : lev A ≤ b), left A b c = fl A hb hc hA) ∧
      ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
        N.AreComposed (hμ 0 b c (c + 1)) (left A b (c + 1)) (q b c) (left A c (c + 1))
          (left A b c) := by
  classical
  refine ⟨fun A b c => if h : 0 < b ∧ b < c ∧ lev A ≤ b then fl A h.1 h.2.1 h.2.2 else 0,
    fun b c => if h : b < c then fl one h (Nat.lt_succ_self c) (hone _) else 0, fun A => ?_, fun A b
      c => ?_, fun b c => ?_,
    fun A b c hb hc hA => dif_pos ⟨hb, hc, hA⟩, fun A => ⟨lev A + 1, fun b c hb hc => ?_⟩⟩
  · obtain ⟨n, hn⟩ := hmoved A
    exact ⟨n + lev A + 1, fun b c hb hc =>
      (dif_pos ⟨by omega, by omega, by omega⟩).trans (hn b c _ _ _ (by omega) (by omega))⟩
  · by_cases h : 0 < b ∧ b < c ∧ lev A ≤ b
    · simpa only [dif_pos h] using hfl A _ _ _
    · simp only [dif_neg h]
      exact fun _ _ => rfl
  · by_cases h : b < c
    · simpa only [dif_pos h] using hfl one _ _ _
    · simp only [dif_neg h]
      exact fun _ _ => rfl
  · have hb' : 0 < b := by omega
    have hc' : b < c := by omega
    have hA : lev A ≤ b := by omega
    simp only [dif_pos (show 0 < b ∧ b < c + 1 ∧ lev A ≤ b from ⟨hb', by omega, hA⟩), dif_pos hc',
      dif_pos (show 0 < c ∧ c < c + 1 ∧ lev A ≤ c from ⟨by omega, by omega, by omega⟩),
      dif_pos (show 0 < b ∧ b < c ∧ lev A ≤ b from ⟨hb', hc', hA⟩)]
    exact hcomp A hb' hc' hA

omit [∀ P, EnoughInjectives (M P)] in
/-- Classes moved by a map may be written between equal modules. -/
private theorem heq_gradedPre_map {P Q : V} (f : P ⟶ Q) {X X₁ Y Y₁ : M Q} {T T₁ : M P}
    {g : X ⟶ Y} {g₁ : X₁ ⟶ Y₁} {x : ∀ n, Ext.{w} ((Φ.pull f).obj Y) T n}
    {x₁ : ∀ n, Ext.{w} ((Φ.pull f).obj Y₁) T₁ n} (eX : X = X₁) (eY : Y = Y₁) (eT : T = T₁)
    (eg : g ≍ g₁) (ex : x ≍ x₁) :
    gradedPre ((Φ.pull f).map g) x ≍ gradedPre ((Φ.pull f).map g₁) x₁ := by
  subst eX eY eT
  cases eg
  cases ex
  rfl

omit [∀ P, EnoughInjectives (M P)] [Category.{v'} V] in
/-- Even families may be written between equal modules. -/
private theorem isEven_of_heq {P : V} {X X₁ T T₁ : M P} {x : ∀ n, Ext.{w} X T n}
    {x₁ : ∀ n, Ext.{w} X₁ T₁ n} (eX : X = X₁) (eT : T = T₁) (ex : x ≍ x₁) (h : IsEven x) :
    IsEven x₁ := by
  subst eX eT
  cases ex
  exact h

section Left

open Window

variable {S : ℕ → ℕ → Type u''} [∀ a b, Category.{v''} (S a b)] (O : ℕ → ℕ → V)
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
  {C : Type u₀} [Category.{v₀} C] {R : Realisation U.product C}
  {L' : ∀ {a b : ℕ}, a ≤ b → (Below R.lev (b - a) ⥤ S a b)}
  (η : ∀ {a b : ℕ} (h : a ≤ b), R.L a b ≅ L' h) (T : R.Closure)
  (hμ : ∀ a b c d, N.assocV (O c d) (O b c) (O a b) ≫ E.tmap (𝟙 (O c d)) (μ a b c) ≫ μ a c d =
    E.tmap (μ b c d) (𝟙 (O a b)) ≫ μ a b d)
  (obj : C → ∀ a b, M (O a b)) (hom : ∀ {A B : C}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b)
  (hobj : ∀ {a b : ℕ} (h : a ≤ b) (A : C) (hA : R.lev A ≤ b - a),
    (L a b).obj ((L' h).obj ⟨A, hA⟩) = obj A a b)
  (hhom : ∀ {A B : C} (f : A ⟶ B), ∃ n, ∀ a b (h : a ≤ b) (hA : R.lev A ≤ b - a)
    (hB : R.lev B ≤ b - a), n ≤ b →
      (L a b).map ((L' h).map (X := ⟨A, hA⟩) (Y := ⟨B, hB⟩) (ObjectProperty.homMk f)) ≍ hom f a b)
  (ψ : ∀ (A B : C) (a b c n : ℕ), Ext.{w} ((Φ.pull (μ a b c)).obj (obj (T.obj A B) a c))
    (((E.ext _ _).obj (obj A b c)).obj (obj B a b)) n)
  (hψ : ∀ A B : C, ∃ n, ∀ a b c (hB : a + R.gap B ≤ b) (hA : b + R.gap A ≤ c),
    a + n ≤ b → b + n ≤ c →
      ψ A B a b c ≍ N.memberFamily O L μ K hpent hpre hpost T η hB hA)

include hμ hobj hhom hψ in
/-- **The classes of the changes of the left window**: they are the pairing with the unit on the
left moved by the left unitor and compose along one raise by the classes `q` of the unit. -/
theorem exists_left_classes :
    ∃ (left : ∀ (A : C) (b c n : ℕ), Ext.{w} ((Φ.pull (μ 0 b c)).obj (obj A 0 c))
        (((E.ext _ _).obj (obj R.one b c)).obj (obj A 0 b)) n)
      (q : ∀ b c n : ℕ, Ext.{w} ((Φ.pull (μ b c (c + 1))).obj (obj R.one b (c + 1)))
        (((E.ext _ _).obj (obj R.one c (c + 1))).obj (obj R.one b c)) n),
      (∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → left A b c =
        gradedPre ((Φ.pull (μ 0 b c)).map (hom (T.leftUnitor A).inv 0 c)) (ψ R.one A 0 b c)) ∧
      (∀ A b c, IsEven (left A b c)) ∧ (∀ b c, IsEven (q b c)) ∧
      (∀ A b c (hb : 0 < b) (hc : b < c) (hA : R.lev A ≤ b - 0),
        left A b c ≍ N.leftFamily O L μ K hpent hpre hpost η hb hc hA) ∧
      ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
        N.AreComposed (hμ 0 b c (c + 1)) (left A b (c + 1)) (q b c) (left A c (c + 1))
          (left A b c) := by
  have hfl : ∀ (A : C) {a b c : ℕ} (hab : a < b) (hbc : b < c) (hA : R.lev A ≤ b - a),
      ∃ f : ∀ n, Ext.{w} ((Φ.pull (μ a b c)).obj (obj A a c))
        (((E.ext _ _).obj (obj R.one b c)).obj (obj A a b)) n,
        f ≍ N.leftFamily O L μ K hpent hpre hpost η hab hbc hA := by
    intro A a b c hab hbc hA
    rw [← hobj (hab.trans hbc).le A (Realisation.lev_le_of_lt hbc hA),
      ← hobj hbc.le R.one (R.lev_one_le _), ← hobj hab.le A hA]
    exact ⟨_, HEq.rfl⟩
  choose fl hfl using hfl
  obtain ⟨left, q, hmoved, heven, hq, hleft, hcomp⟩ :=
    N.exists_total_of_areComposed μ hμ R.lev R.one R.lev_one_le obj fl
      (fun A {a b c} hb hc hA => isEven_of_heq
        (congrArg (Φ.pull (μ a b c)).obj (hobj (hb.trans hc).le A (Realisation.lev_le_of_lt hc hA)))
        (congrArg₂ (fun X Y => ((E.ext _ _).obj X).obj Y)
          (hobj hc.le R.one (R.lev_one_le _)) (hobj hb.le A hA))
        (hfl A hb hc hA).symm (N.isEven_leftFamily O L μ K hpent hpre hpost η hb hc hA))
      (fun A {b c} hb hc hA => AreComposed.congr N
        (hobj c.le_succ R.one (R.lev_one_le _)) (hobj hc.le R.one (R.lev_one_le _))
        (hobj hb.le A hA) (hobj (hc.le.trans c.le_succ) R.one (R.lev_one_le _))
        (hobj (hb.trans hc).le A (Realisation.lev_le_of_lt hc hA))
        (hobj (hb.trans (hc.trans c.lt_succ_self)).le A
          (Realisation.lev_le_of_lt (hc.trans c.lt_succ_self) hA))
        (hfl A _ _ _).symm (hfl R.one _ _ _).symm (hfl A _ _ _).symm (hfl A _ _ _).symm
        (N.gradedComp_leftFamily_eq O L μ K hpent hpre hpost η (A := A) hb hc c.lt_succ_self hA
          (hμ 0 b c (c + 1))))
      (fun A b c => gradedPre ((Φ.pull (μ 0 b c)).map (hom (T.leftUnitor A).inv 0 c))
        (ψ R.one A 0 b c))
      fun A => by
    obtain ⟨n₁, h₁⟩ := hψ R.one A
    obtain ⟨n₂, h₂⟩ := hhom (T.leftUnitor A).inv
    refine ⟨n₁ + n₂ + R.gap A + R.gap R.one, fun b c hb hc hA hb' hc' => ?_⟩
    have hB : 0 + R.gap A ≤ b := by omega
    have hA' : b + R.gap R.one ≤ c := by omega
    refine eq_of_heq ((hfl A hb hc hA).trans ((heq_of_eq
      (N.gradedPre_memberFamily_leftUnitor O L μ K hpent hpre hpost η T hB hA').symm).trans ?_))
    exact heq_gradedPre_map (μ 0 b c) (hobj _ _ _) (hobj _ _ _)
      (congrArg₂ (fun X Y => ((E.ext _ _).obj X).obj Y) (hobj _ _ _) (hobj _ _ _))
      (h₂ 0 c _ _ _ (by omega)) (h₁ 0 b c hB hA' (by omega) (by omega)).symm
  exact ⟨left, q, hmoved, heven, hq,
    fun A b c hb hc hA => (heq_of_eq (hleft A b c hb hc hA)).trans (hfl A hb hc hA), hcomp⟩

end Left

end AssociatorSystem

end LanglandsSatake

end
