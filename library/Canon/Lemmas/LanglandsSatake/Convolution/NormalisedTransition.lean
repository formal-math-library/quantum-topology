import Canon.Lemmas.LanglandsSatake.Convolution.StepLeftFamilies
import Canon.Lemmas.LanglandsSatake.Window.RealisationOfUnit

/-!
# A step of the transition, normalised on classes out of a point

In pairing data of lifted windows let, at every level, each functor between the bottom windows
with natural universal families, into the products with the lift of the distinguished object,
have comparisons with the lifts of the objects one level up which normalise the families on
chosen classes out of a point.  Then one natural step of the transition makes the families of the
changes of the left window by one step normalise those classes, followed by one even class.

## Main results

* `LanglandsSatake.AssociatorSystem.exists_normalised_transition`
-/

noncomputable section

universe w v v' v'' v₀ u u' u'' u₀ u₁

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake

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
  (U : (N.classCategory O L μ K hpent hpre hpost).pairing.Universal)
  {C : Type u₀} [Category.{v₀} C] (lev : C → ℕ) (one : C) (hone : lev one = 0)
  (Lw : ∀ a b, Below lev (b - a) ⥤ S a b)
  (hL : ∀ c, 0 < c → ∀ A B : Below lev (c - 0),
    Function.Bijective fun f : A ⟶ B => (Lw 0 c).map f)
  (J : ∀ {a b : ℕ}, a < b → (S a b ⥤ S 0 b))
  (hJ : ∀ {a b : ℕ} (h : a < b) (X Y : S a b), Function.Bijective fun f : X ⟶ Y => (J h).map f)
  (ι' : ∀ {a b : ℕ} (h : a < b), Lw a b ⋙ J h ≅
    ObjectProperty.ιOfLE (show (fun A => lev A ≤ b - a : ObjectProperty C) ≤
      (fun A => lev A ≤ b - 0 : ObjectProperty C) from
        fun _ hA => Nat.le_trans hA (Nat.sub_le_sub_left (Nat.zero_le a) b)) ⋙ Lw 0 b)
  (β : ∀ {a b : ℕ} (_ : 0 < a) (h : a < b),
    (U.product.tensor 0 a b).flip.obj ((Lw 0 a).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩) ≅ J h)
  {L' : ∀ {a b : ℕ}, a ≤ b → (Below lev (b - a) ⥤ S a b)}
  (η : ∀ {a b : ℕ} (h : a ≤ b), Lw a b ≅ L' h)
  {pt : V} (O₀ : M pt) (π : ∀ P, P ⟶ pt) (hπ : ∀ {P Q : V} (f : P ⟶ Q), f ≫ π Q = π P)
  (ι : ∀ c, (Φ.pull (π ((E.tensor.obj (O c (c + 1))).obj (O 0 c)))).obj O₀ ⟶
    ((E.ext (O c (c + 1)) (O 0 c)).obj ((Φ.pull (π (O c (c + 1)))).obj O₀)).obj
      ((Φ.pull (π (O 0 c))).obj O₀))
  (D : ∀ c, M (O c (c + 1))) {X : C → Type u₁}
  (bottom : ∀ (c : ℕ) (A : C) (h : lev A ≤ c - 0), X A → ∀ n,
    Ext ((Φ.pull (π (O 0 c))).obj O₀) ((L 0 c).obj ((L' c.zero_le).obj ⟨A, h⟩)) n)

/-- **A normalised transition.** -/
theorem exists_normalised_transition (heven : ∀ {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b),
      ∀ x ∈ K Z X Y, IsEven x)
    (hlevel : ∀ (c : ℕ) (T : S 0 c ⥤ S 0 (c + 1))
      (ψ : ∀ (A : S 0 c) (n : ℕ), Ext ((Φ.pull (μ 0 c (c + 1))).obj ((L 0 (c + 1)).obj (T.obj A)))
        (((E.ext _ _).obj ((L c (c + 1)).obj
          ((Lw c (c + 1)).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩))).obj ((L 0 c).obj A)) n),
      (∀ A Z, Set.BijOn
        (fun f : Z ⟶ T.obj A => gradedPre ((Φ.pull (μ 0 c (c + 1))).map ((L 0 (c + 1)).map f))
          (ψ A))
        Set.univ (K Z ((Lw c (c + 1)).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩) A)) →
      (∀ {A A' : S 0 c} (g : A ⟶ A'),
        gradedPre ((Φ.pull (μ 0 c (c + 1))).map ((L 0 (c + 1)).map (T.map g))) (ψ A') =
          gradedPost (ψ A) (((E.ext _ _).obj ((L c (c + 1)).obj
            ((Lw c (c + 1)).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩))).map ((L 0 c).map g))) →
      ∃ (s : L' c.zero_le ⋙ T ≅
          ObjectProperty.ιOfLE (show (fun A => lev A ≤ c - 0 : ObjectProperty C) ≤
            (fun A => lev A ≤ c + 1 - 0 : ObjectProperty C) from
              fun _ hA => Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_succ c) 0)) ⋙
            L' (c + 1).zero_le)
        (κ : ∀ n, Ext ((L c (c + 1)).obj ((Lw c (c + 1)).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩))
          (D c) n)
        (w : ∀ n, Ext ((Φ.pull (π (O c (c + 1)))).obj O₀) (D c) n),
        IsEven κ ∧ w ≠ 0 ∧ ∀ (A : C) (hA : lev A ≤ c - 0) (x : X A),
          gradedComp (Φ.actClasses O₀ (μ 0 c (c + 1)) (π _) (π _) (hπ _)
              (gradedPre ((Φ.pull (μ 0 c (c + 1))).map ((L 0 (c + 1)).map (s.inv.app ⟨A, hA⟩)))
                (ψ ((L' c.zero_le).obj ⟨A, hA⟩)))
              (bottom (c + 1) A (Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_succ c) 0)) x))
            (E.extClasses κ (gradedOf (𝟙 _))) =
          E.pointBox (ι c) w (bottom c A hA x)) :
    ∃ (step : ∀ (b : ℕ) (_ : 0 < b) (A : C) (hA : lev A ≤ b - 0),
        U.product.prod ((Lw b (b + 1)).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩)
            ((Lw 0 b).obj ⟨A, hA⟩) ≅
          (Lw 0 (b + 1)).obj ⟨A, Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_succ b) 0)⟩)
      (step_naturality : ∀ (b : ℕ) (hb : 0 < b) (A B : Below lev (b - 0)) (f : A ⟶ B),
        U.product.wl _ ((Lw 0 b).map f) ≫ (step b hb B.1 B.2).hom =
          (step b hb A.1 A.2).hom ≫ (Lw 0 (b + 1)).map (ObjectProperty.homMk f.hom))
      (κ : ∀ c n, Ext ((L c (c + 1)).obj ((L' c.le_succ).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩))
        (D c) n)
      (w : ∀ c n, Ext ((Φ.pull (π (O c (c + 1)))).obj O₀) (D c) n),
      (∀ c, IsEven (κ c)) ∧ (∀ c, w c ≠ 0) ∧
      ∀ (A : C) (c : ℕ) (hc : 0 < c) (hA : lev A ≤ c - 0) (x : X A),
        gradedComp (Φ.actClasses O₀ (μ 0 c (c + 1)) (π _) (π _) (hπ _)
            (N.leftFamily O L μ K hpent hpre hpost
              (R := Realisation.ofUnit U.product lev one hone Lw hL J hJ ι' β step step_naturality)
              η hc c.lt_succ_self hA)
            (bottom (c + 1) A (Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_succ c) 0)) x))
          (E.extClasses (κ c) (gradedOf (𝟙 _))) =
        E.pointBox (ι c) (w c) (bottom c A hA x) := by
  choose s κ₀ w hκ₀ hw hstep using fun c => hlevel c
    ((U.product.tensor 0 c (c + 1)).obj ((Lw c (c + 1)).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩))
    (fun A => N.classFamily O L μ K hpent hpre hpost (U.class' _ A))
    (fun A Z => N.bijOn_classFamily O L μ K hpent hpre hpost (U.class' _ A) (Z' := Z)
      (heven Z _ A) (U.bijective _ A Z))
    (fun g => N.gradedPre_classFamily_tensor_map O L μ K hpent hpre hpost (U := U) _ g)
  let t : ∀ c, Lw 0 c ⋙ (U.product.tensor 0 c (c + 1)).obj
        ((Lw c (c + 1)).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩) ≅
      ObjectProperty.ιOfLE (show (fun A => lev A ≤ c - 0 : ObjectProperty C) ≤
        (fun A => lev A ≤ c + 1 - 0 : ObjectProperty C) from
          fun _ hA => Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_succ c) 0)) ⋙ Lw 0 (c + 1) :=
    fun c => Functor.isoWhiskerRight (η c.zero_le) _ ≪≫ s c ≪≫
      Functor.isoWhiskerLeft _ (η (c + 1).zero_le).symm
  let st : ∀ (b : ℕ) (_ : 0 < b) (A : C) (hA : lev A ≤ b - 0),
      U.product.prod ((Lw b (b + 1)).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩)
          ((Lw 0 b).obj ⟨A, hA⟩) ≅
        (Lw 0 (b + 1)).obj ⟨A, Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_succ b) 0)⟩ :=
    fun b _ A hA => (t b).app ⟨A, hA⟩
  have hnat : ∀ (b : ℕ) (hb : 0 < b) (A B : Below lev (b - 0)) (f : A ⟶ B),
      U.product.wl _ ((Lw 0 b).map f) ≫ (st b hb B.1 B.2).hom =
        (st b hb A.1 A.2).hom ≫ (Lw 0 (b + 1)).map (ObjectProperty.homMk f.hom) :=
    fun b _ A B f => (t b).hom.naturality f
  have hleft := fun c hc => N.exists_leftFamily_succ_eq O L μ K hpent hpre hpost (U := U)
    (R := Realisation.ofUnit U.product lev one hone Lw hL J hJ ι' β
      st hnat)
    η (c := c) hc (fun A hA => (s c).app ⟨A, hA⟩) (fun A hA => rfl)
  choose a ha using hleft
  refine ⟨st, hnat,
    fun c => if hc : 0 < c then gradedPre (a c hc).inv (κ₀ c) else 0, w, fun c => ?_, hw,
    fun A c hc hA x => ?_⟩
  · dsimp only
    split
    · exact IsEven.gradedPre _ (hκ₀ c)
    · exact fun _ _ => rfl
  · simp only [dif_pos hc]
    refine (congrArg (fun φ => gradedComp (Φ.actClasses O₀ (μ 0 c (c + 1)) (π _) (π _) (hπ _) φ _) _)
      (ha c hc A hA)).trans ?_
    exact (E.gradedComp_actClasses_gradedPost_emap O₀ (μ 0 c (c + 1)) (π _) (π _) (hπ _) _
      (a c hc) (κ₀ c) _).trans (hstep c A hA x)

end AssociatorSystem

end LanglandsSatake

end
