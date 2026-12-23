import Canon.Lemmas.LanglandsSatake.Fibre.FormalAssociativity
import Canon.Lemmas.LanglandsSatake.Fibre.PairingLinear
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# The classes on windows of a convolution pairing

Let the windows `a ≤ b` have spaces with associative multiplications, every object a module on
each of them, and let `ψ` be even classes from the inverse image of the module of a product along
the multiplication to the external product of the modules, natural and associative from some gap
between the levels on.  The classes out of the unit module of a point are then classes on windows
with products and pairings `act^* z · ψ`, and meet the formal laws of `PairClasses`: the remaining
inputs of a monoidal structure on cohomology are the classes on the bottom windows, their lifts
and the decomposition of the classes of products.

## Main definitions

* `LanglandsSatake.PointProducts`: a point whose unit module multiplies along external products.
* `LanglandsSatake.PairingWindows`: the windows with their pairings.
* `LanglandsSatake.PairingWindows.pairClasses`: their classes with the formal laws.

## Main results

* `LanglandsSatake.PairingWindows.exists_lift`: lifts from their defining equation.
* `LanglandsSatake.PairingWindows.exists_monoidal`: the monoidal structure with its formula.
-/

noncomputable section

universe t w v v' v'' u u' u''

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory
open scoped TensorProduct

namespace LanglandsSatake

section Graded

variable {R : Type*} [CommRing R] {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]
  [HasExt.{w} C] {A B D : C}

variable (R A) in
/-- Following a family by a map, as a linear map. -/
def gradedPostLinear (g : B ⟶ D) : (∀ n, Ext A B n) →ₗ[R] ∀ n, Ext A D n where
  toFun x := gradedPost x g
  map_add' x y := funext fun n => by simp [gradedPost]
  map_smul' r x := funext fun n => by simp [gradedPost]

end Graded

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}

/-- A final space with a module whose inverse images multiply along the external products,
compatibly with products of maps and with the associativity. -/
structure PointProducts (N : AssociatorSystem E) where
  /-- The point. -/
  pt : V
  /-- The point is final. -/
  terminal : IsTerminal pt
  /-- Its unit module. -/
  O : M pt
  /-- The product of the unit classes. -/
  iota (P Q : V) : (Φ.pull (terminal.from ((E.tensor.obj P).obj Q))).obj O ⟶
    ((E.ext P Q).obj ((Φ.pull (terminal.from P)).obj O)).obj ((Φ.pull (terminal.from Q)).obj O)
  iota_theta {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W) :
    (Φ.compMap (E.tmap f g) (terminal.from _) (terminal.from _) (terminal.hom_ext _ _)).app O ≫
        (Φ.pull (E.tmap f g)).map (iota U W) ≫ E.theta f g _ _ =
      iota P Q ≫ E.emap
        ((Φ.compMap f (terminal.from U) (terminal.from P) (terminal.hom_ext _ _)).app O)
        ((Φ.compMap g (terminal.from W) (terminal.from Q) (terminal.hom_ext _ _)).app O)
  iota_assoc (P Q R : V) :
    (Φ.compMap (N.assocV P Q R) (terminal.from _) (terminal.from _) (terminal.hom_ext _ _)).app O ≫
        (Φ.pull (N.assocV P Q R)).map (iota P _ ≫ E.emap (𝟙 _) (iota Q R)) ≫ N.assocM _ _ _ =
      iota _ R ≫ E.emap (iota P Q) (𝟙 _)

variable [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]

/-- Spaces of windows with multiplications, the modules of objects on them and the pairings. -/
structure PairingWindows {N : AssociatorSystem E} (U : PointProducts N) (C : Type u'')
    [Category.{v''} C] [MonoidalCategory C] where
  /-- The space of a window. -/
  space : ℕ → ℕ → V
  /-- The multiplication of two consecutive windows. -/
  mult (a b c : ℕ) : (E.tensor.obj (space b c)).obj (space a b) ⟶ space a c
  mult_assoc (a b c e : ℕ) :
    N.assocV (space c e) (space b c) (space a b) ≫ E.tmap (𝟙 _) (mult a b c) ≫ mult a c e =
      E.tmap (mult b c e) (𝟙 _) ≫ mult a b e
  /-- The module of an object on a window. -/
  obj : C → ∀ a b, M (space a b)
  /-- A representative of a map on each window. -/
  hom {A B : C} (f : A ⟶ B) (a b : ℕ) : obj A a b ⟶ obj B a b
  /-- The pairing. -/
  psi (A B : C) (a b c : ℕ) (n : ℕ) : Ext.{w} ((Φ.pull (mult a b c)).obj (obj (A ⊗ B) a c))
    (((E.ext _ _).obj (obj A b c)).obj (obj B a b)) n
  psi_even (A B : C) (a b c : ℕ) : IsEven (psi A B a b c)
  psi_natural {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c →
      gradedPre ((Φ.pull (mult a b c)).map (hom (f ⊗ₘ g) a c)) (psi A' B' a b c) =
        gradedPost (psi A B a b c) (E.emap (hom f b c) (hom g a b))
  psi_assoc (A B D : C) : ∃ n, ∀ a b c e, a + n ≤ b → b + n ≤ c → c + n ≤ e →
    gradedComp (gradedPre
        ((Φ.compMap (E.tmap (mult b c e) (𝟙 (space a b))) (mult a b e) _ rfl).app _)
        (gradedMap (Φ.pull (E.tmap (mult b c e) (𝟙 (space a b)))) (psi (A ⊗ B) D a b e)))
      (gradedPre (E.theta (mult b c e) (𝟙 (space a b)) (obj (A ⊗ B) b e) (obj D a b))
        (E.extClasses (psi A B b c e) (gradedOf ((Φ.idMap _).app (obj D a b))))) =
    gradedPre ((Φ.pull (E.tmap (mult b c e) (𝟙 (space a b)) ≫ mult a b e)).map
          (hom (α_ A B D).hom a e) ≫
        (Φ.compMap (N.assocV _ _ _) (E.tmap (𝟙 (space c e)) (mult a b c) ≫ mult a c e) _
          (mult_assoc a b c e)).app _)
      (gradedPost (gradedMap (Φ.pull (N.assocV _ _ _))
        (gradedComp (gradedPre
            ((Φ.compMap (E.tmap (𝟙 (space c e)) (mult a b c)) (mult a c e) _ rfl).app _)
            (gradedMap (Φ.pull (E.tmap (𝟙 (space c e)) (mult a b c)))
              (psi A (B ⊗ D) a c e)))
          (gradedPre (E.theta (𝟙 (space c e)) (mult a b c) (obj A c e) (obj (B ⊗ D) a c))
            (E.extClasses (gradedOf ((Φ.idMap _).app (obj A c e))) (psi B D a b c)))))
        (N.assocM _ _ _))

namespace PairingWindows

variable {N : AssociatorSystem E} {U : PointProducts N} {C : Type u''} [Category.{v''} C]
  [MonoidalCategory C] (W : PairingWindows U C) {k : Type t} [CommRing k] [∀ P, Linear k (M P)]
  [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)]
  [∀ {P Q : V} (A : M P), Functor.Linear k ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear k ((E.ext P Q).flip.obj B)]

variable (k) in
/-- The classes of an object on a window. -/
abbrev cl (A : C) (a b : ℕ) : ModuleCat.{w} k :=
  ModuleCat.of k (∀ n, Ext.{w} ((Φ.pull (U.terminal.from _)).obj U.O) (W.obj A a b) n)

variable (k) in
/-- The classes of a pair on two consecutive windows. -/
abbrev cl₂ (A B : C) (a b c : ℕ) : ModuleCat.{w} k :=
  ModuleCat.of k (∀ n, Ext.{w} ((Φ.pull (U.terminal.from _)).obj U.O)
    (((E.ext _ _).obj (W.obj A b c)).obj (W.obj B a b)) n)

variable (k) in
/-- The classes of a triple on three consecutive windows. -/
abbrev cl₃ (A B D : C) (a b c e : ℕ) : ModuleCat.{w} k :=
  ModuleCat.of k (∀ n, Ext.{w} ((Φ.pull (U.terminal.from _)).obj U.O)
    (((E.ext _ _).obj (((E.ext _ _).obj (W.obj A c e)).obj (W.obj B b c))).obj (W.obj D a b)) n)

variable (k) in
/-- The product of classes on two consecutive windows. -/
def box (A B : C) (a b c : ℕ) : W.cl k A b c →ₗ[k] W.cl k B a b →ₗ[k] W.cl₂ k A B a b c :=
  E.pointBoxLinear k (U.iota _ _) (W.obj A b c) (W.obj B a b)

variable (k) in
/-- The product of the classes of a pair with those of a third object below. -/
def boxL (A B D : C) (a b c e : ℕ) :
    W.cl₂ k A B b c e →ₗ[k] W.cl k D a b →ₗ[k] W.cl₃ k A B D a b c e :=
  E.pointBoxLinear k (U.iota _ _) _ (W.obj D a b)

variable (k) in
/-- The product of classes with those of a pair below, along the associativity. -/
def boxR (A B D : C) (a b c e : ℕ) :
    W.cl k A c e →ₗ[k] W.cl₂ k B D a b c →ₗ[k] W.cl₃ k A B D a b c e :=
  (E.pointBoxLinear k (U.iota _ _) (W.obj A c e)
      (((E.ext _ _).obj (W.obj B b c)).obj (W.obj D a b))).compr₂
    (Φ.actClassesLinear k U.O (N.assocV _ _ _) _ _ (U.terminal.hom_ext _ _)
      (gradedOf (N.assocM _ _ _)))

theorem box_assoc (A B D : C) (a b c e : ℕ) (x : W.cl k A c e) (y : W.cl k B b c)
    (z : W.cl k D a b) :
    W.boxR k A B D a b c e x (W.box k B D a b c y z) =
      W.boxL k A B D a b c e (W.box k A B b c e x y) z :=
  N.actClasses_assocM_pointBox (U.terminal.hom_ext _ _) _ _ _ _ (U.iota_assoc _ _ _) x y z

variable (k) in
/-- The pairing. -/
def pair (A B : C) (a b c : ℕ) : W.cl k (A ⊗ B) a c →ₗ[k] W.cl₂ k A B a b c :=
  Φ.actClassesLinear k U.O (W.mult a b c) _ _ (U.terminal.hom_ext _ _) (W.psi A B a b c)

variable (k) in
/-- The pairing in the upper factor. -/
def pairL (A B D : C) (a b c e : ℕ) :
    W.cl₂ k (A ⊗ B) D a b e →ₗ[k] W.cl₃ k A B D a b c e :=
  Φ.actClassesLinear k U.O (E.tmap (W.mult b c e) (𝟙 _)) _ _ (U.terminal.hom_ext _ _)
    (gradedPre (E.theta (W.mult b c e) (𝟙 _) _ _)
      (E.extClasses (W.psi A B b c e) (gradedOf ((Φ.idMap _).app (W.obj D a b)))))

variable (k) in
/-- The pairing in the lower factor, along the associativity. -/
def pairR (A B D : C) (a b c e : ℕ) :
    W.cl₂ k A (B ⊗ D) a c e →ₗ[k] W.cl₃ k A B D a b c e :=
  Φ.actClassesLinear k U.O (N.assocV _ _ _) _ _ (U.terminal.hom_ext _ _)
      (gradedOf (N.assocM _ _ _)) ∘ₗ
    Φ.actClassesLinear k U.O (E.tmap (𝟙 (W.space c e)) (W.mult a b c)) (U.terminal.from _)
      (U.terminal.from _) (U.terminal.hom_ext _ _)
      (gradedPre (E.theta (𝟙 _) (W.mult a b c) _ _)
        (E.extClasses (gradedOf ((Φ.idMap _).app (W.obj A c e))) (W.psi B D a b c)))

theorem pairL_box (A B D : C) (a b c e : ℕ) (x : W.cl k (A ⊗ B) b e) (z : W.cl k D a b) :
    W.pairL k A B D a b c e (W.box k (A ⊗ B) D a b e x z) =
      W.boxL k A B D a b c e (W.pair k A B b c e x) z :=
  E.actClasses_pointBox_left (U.terminal.hom_ext _ _) (U.terminal.hom_ext _ _) _ _
    (U.iota_theta _ _) (W.psi_even A B b c e) x z

theorem pairR_box (A B D : C) (a b c e : ℕ) (x : W.cl k A c e) (z : W.cl k (B ⊗ D) a c) :
    W.pairR k A B D a b c e (W.box k A (B ⊗ D) a c e x z) =
      W.boxR k A B D a b c e x (W.pair k B D a b c z) :=
  congrArg (Φ.actClassesLinear k U.O (N.assocV (W.space c e) (W.space b c) (W.space a b))
      (U.terminal.from _) (U.terminal.from _) (U.terminal.hom_ext _ _)
      (gradedOf (N.assocM (W.obj A c e) (W.obj B b c) (W.obj D a b))))
    (E.actClasses_pointBox_right (U.terminal.hom_ext (W.mult a b c ≫ U.terminal.from _) _)
      (U.terminal.hom_ext (E.tmap (𝟙 (W.space c e)) (W.mult a b c) ≫ U.terminal.from _) _)
      (U.iota _ _) (U.iota _ _) (U.iota_theta _ _) (W.psi B D a b c) x z)

variable (k) in
/-- The action of a map on classes. -/
def map {A B : C} (f : A ⟶ B) (a b : ℕ) : W.cl k A a b →ₗ[k] W.cl k B a b :=
  gradedPostLinear k _ (W.hom f a b)

variable (k) in
/-- The action of two maps on the classes of a pair. -/
def map₂ {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') (a b c : ℕ) :
    W.cl₂ k A B a b c →ₗ[k] W.cl₂ k A' B' a b c :=
  gradedPostLinear k _ (E.emap (W.hom f b c) (W.hom g a b))

omit [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)] in
theorem map₂_box {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') (a b c : ℕ) (x : W.cl k A b c)
    (y : W.cl k B a b) :
    W.map₂ k f g a b c (W.box k A B a b c x y) =
      W.box k A' B' a b c (W.map k f b c x) (W.map k g a b y) := by
  change gradedPost (gradedPre _ (E.extClasses x y)) (E.emap _ _) =
    gradedPre _ (E.extClasses (gradedPost x _) (gradedPost y _))
  rw [← gradedComp_gradedOf, ← gradedComp_gradedOf x, ← gradedComp_gradedOf y,
    E.extClasses_gradedComp_of_isEven x y _ (isEven_gradedOf _), E.extClasses_gradedOf,
    gradedPre_gradedComp]

omit [∀ P, EnoughInjectives (M P)] [∀ {P Q : V} (A : M P), Functor.Linear k ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear k ((E.ext P Q).flip.obj B)] in
theorem pair_natural {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ z,
      W.pair k A' B' 0 b c (W.map k (f ⊗ₘ g) 0 c z) =
        W.map₂ k f g 0 b c (W.pair k A B 0 b c z) := by
  obtain ⟨n, hn⟩ := W.psi_natural f g
  refine ⟨n, fun b c hb hc z => ?_⟩
  change Φ.actClasses _ _ _ _ _ (W.psi A' B' 0 b c) (gradedPost z _) =
    gradedPost (gradedComp (gradedPre _ (gradedMap _ z)) (W.psi A B 0 b c)) _
  rw [Φ.actClasses_gradedPost, hn 0 b c (by omega) hc]
  exact gradedComp_gradedPost _ _ _

omit [∀ {P Q : V} (A : M P), Functor.Linear k ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear k ((E.ext P Q).flip.obj B)] in
theorem pair_assoc (A B D : C) : ∃ n, ∀ b c e, n ≤ b → b + n ≤ c → c + n ≤ e → ∀ z,
    W.pairL k A B D 0 b c e (W.pair k (A ⊗ B) D 0 b e z) =
      W.pairR k A B D 0 b c e
        (W.pair k A (B ⊗ D) 0 c e (W.map k (α_ A B D).hom 0 e z)) := by
  obtain ⟨n, hn⟩ := W.psi_assoc A B D
  exact ⟨n, fun b c e hb hc he z =>
    N.actClasses_eq_of_associated (U.terminal.hom_ext _ _) (U.terminal.hom_ext _ _)
      (U.terminal.hom_ext _ _) (U.terminal.hom_ext _ _) (U.terminal.hom_ext _ _)
      (W.mult_assoc 0 b c e) _ _ _ _ _ _ (hn 0 b c e (by omega) hc he) z⟩

omit [∀ P, EnoughInjectives (M P)] in
/-- Linear lifts from their defining equation, where the product with the unit class cancels. -/
theorem exists_lift {F : C ⥤ ModuleCat.{t} k} (bottom : ∀ A b, F.obj A →ₗ[k] W.cl k A 0 b)
    (unit : F.obj (𝟙_ C))
    (cancel : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective fun x => W.box k A (𝟙_ C) 0 b c x (bottom (𝟙_ C) b unit))
    (exists_preimage : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x, ∃ l,
      W.pair k A (𝟙_ C) 0 b c (bottom (A ⊗ 𝟙_ C) c ((F.map (ρ_ A).inv).hom x)) =
        W.box k A (𝟙_ C) 0 b c l (bottom (𝟙_ C) b unit)) :
    ∃ lift : ∀ A b c, F.obj A →ₗ[k] W.cl k A b c, ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
      W.pair k A (𝟙_ C) 0 b c (bottom (A ⊗ 𝟙_ C) c ((F.map (ρ_ A).inv).hom x)) =
        W.box k A (𝟙_ C) 0 b c (lift A b c x) (bottom (𝟙_ C) b unit) := by
  classical
  let r A b c := (W.box k A (𝟙_ C) 0 b c).flip (bottom (𝟙_ C) b unit)
  let p A b c : F.obj A →ₗ[k] W.cl₂ k A (𝟙_ C) 0 b c :=
    W.pair k A (𝟙_ C) 0 b c ∘ₗ bottom (A ⊗ 𝟙_ C) c ∘ₗ (F.map (ρ_ A).inv).hom
  refine ⟨fun A b c =>
    if h : Function.Injective (r A b c) ∧ ∀ x, p A b c x ∈ LinearMap.range (r A b c) then
      (LinearEquiv.ofInjective _ h.1).symm.toLinearMap ∘ₗ (p A b c).codRestrict _ h.2
    else 0, fun A => ?_⟩
  obtain ⟨n₁, h₁⟩ := cancel A
  obtain ⟨n₂, h₂⟩ := exists_preimage A
  refine ⟨n₁ + n₂, fun b c hb hc x => ?_⟩
  have h : Function.Injective (r A b c) ∧ ∀ x, p A b c x ∈ LinearMap.range (r A b c) :=
    ⟨h₁ b c (by omega) (by omega), fun x =>
      (h₂ b c (by omega) (by omega) x).imp fun l hl => hl.symm⟩
  beta_reduce
  rw [dif_pos h]
  exact (LinearEquiv.ofInjective_symm_apply (r A b c) (h := h.1)
    ((p A b c).codRestrict _ h.2 x)).symm

variable (k) in
/-- The classes of the windows with their formal laws, from bottom classes and lifts meeting the
unit and decomposition conditions. -/
def pairClasses {F : C ⥤ ModuleCat.{t} k} (bottom : ∀ A b, F.obj A →ₗ[k] W.cl k A 0 b)
    (bottom_natural : ∀ {A B : C} (f : A ⟶ B), ∃ n, ∀ b, n ≤ b → ∀ x,
      W.map k f 0 b (bottom A b x) = bottom B b ((F.map f).hom x))
    (unit : F.obj (𝟙_ C)) (unit_bijective : Function.Bijective fun r : k => r • unit)
    (lift : ∀ A b c, F.obj A →ₗ[k] W.cl k A b c)
    (lift_spec : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
      W.pair k A (𝟙_ C) 0 b c (bottom (A ⊗ 𝟙_ C) c ((F.map (ρ_ A).inv).hom x)) =
        W.box k A (𝟙_ C) 0 b c (lift A b c x) (bottom (𝟙_ C) b unit))
    (cancel_box : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective fun x => W.box k A (𝟙_ C) 0 b c x (bottom (𝟙_ C) b unit))
    (cancel_boxL : ∀ A B, ∃ n, ∀ b c e, n ≤ b → b + n ≤ c → c + n ≤ e →
      Function.Injective fun x => W.boxL k A B (𝟙_ C) 0 b c e x (bottom (𝟙_ C) b unit))
    (decomposition : ∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective (W.pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c) ∧
        Function.Injective
            (TensorProduct.lift ((W.box k A B 0 b c).compl₁₂ (lift A b c) (bottom B b))) ∧
          LinearMap.range
              (TensorProduct.lift ((W.box k A B 0 b c).compl₁₂ (lift A b c) (bottom B b))) =
            LinearMap.range (W.pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c))
    (triple_injective : ∀ A B D, ∃ n, ∀ b c e, n ≤ b → b + n ≤ c → c + n ≤ e →
      Function.Injective (TensorProduct.lift ((W.boxR k A B D 0 b c e).compl₁₂ (lift A c e)
        (TensorProduct.lift ((W.box k B D 0 b c).compl₁₂ (lift B b c) (bottom D b)))))) :
    PairClasses.{t, w} F :=
  { cl := W.cl k
    cl₂ := W.cl₂ k
    cl₃ := W.cl₃ k
    box := W.box k
    boxL := W.boxL k
    boxR := W.boxR k
    box_assoc := W.box_assoc
    pair := W.pair k
    pairL := W.pairL k
    pairR := W.pairR k
    pairL_box := W.pairL_box
    pairR_box := W.pairR_box
    map := fun f a b => W.map k f a b
    map₂ := fun f g a b c => W.map₂ k f g a b c
    map₂_box := fun f g => W.map₂_box f g
    bottom := bottom
    unit := unit
    unit_bijective := unit_bijective
    lift := lift
    bottom_natural := fun f => bottom_natural f
    pair_natural := fun f g => W.pair_natural f g
    pair_assoc := W.pair_assoc
    lift_spec := lift_spec
    cancel_box := cancel_box
    cancel_boxL := cancel_boxL
    decomposition := decomposition
    triple_injective := triple_injective }

/-- **The monoidal structure on cohomology**: from bottom classes and lifts meeting the unit and
decomposition conditions. -/
theorem exists_monoidal {F : C ⥤ ModuleCat.{t} k} (bottom : ∀ A b, F.obj A →ₗ[k] W.cl k A 0 b)
    (bottom_natural : ∀ {A B : C} (f : A ⟶ B), ∃ n, ∀ b, n ≤ b → ∀ x,
      W.map k f 0 b (bottom A b x) = bottom B b ((F.map f).hom x))
    (unit : F.obj (𝟙_ C)) (unit_bijective : Function.Bijective fun r : k => r • unit)
    (lift : ∀ A b c, F.obj A →ₗ[k] W.cl k A b c)
    (lift_spec : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
      W.pair k A (𝟙_ C) 0 b c (bottom (A ⊗ 𝟙_ C) c ((F.map (ρ_ A).inv).hom x)) =
        W.box k A (𝟙_ C) 0 b c (lift A b c x) (bottom (𝟙_ C) b unit))
    (left_normalised : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
      W.pair k (𝟙_ C) A 0 b c (bottom (𝟙_ C ⊗ A) c ((F.map (λ_ A).inv).hom x)) =
        W.box k (𝟙_ C) A 0 b c (lift (𝟙_ C) b c unit) (bottom A b x))
    (cancel_box : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective fun x => W.box k A (𝟙_ C) 0 b c x (bottom (𝟙_ C) b unit))
    (cancel_boxL : ∀ A B, ∃ n, ∀ b c e, n ≤ b → b + n ≤ c → c + n ≤ e →
      Function.Injective fun x => W.boxL k A B (𝟙_ C) 0 b c e x (bottom (𝟙_ C) b unit))
    (decomposition : ∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective (W.pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c) ∧
        Function.Injective
            (TensorProduct.lift ((W.box k A B 0 b c).compl₁₂ (lift A b c) (bottom B b))) ∧
          LinearMap.range
              (TensorProduct.lift ((W.box k A B 0 b c).compl₁₂ (lift A b c) (bottom B b))) =
            LinearMap.range (W.pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c))
    (triple_injective : ∀ A B D, ∃ n, ∀ b c e, n ≤ b → b + n ≤ c → c + n ≤ e →
      Function.Injective (TensorProduct.lift ((W.boxR k A B D 0 b c e).compl₁₂ (lift A c e)
        (TensorProduct.lift ((W.box k B D 0 b c).compl₁₂ (lift B b c) (bottom D b)))))) :
    ∃ μ : F.Monoidal, μ.toLaxMonoidal.ε.hom (1 : k) = unit ∧
      ∀ A B : C, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ (x : F.obj A) (y : F.obj B),
        W.pair k A B 0 b c (bottom (A ⊗ B) c ((μ.toLaxMonoidal.μ A B).hom (x ⊗ₜ y))) =
          W.box k A B 0 b c (lift A b c x) (bottom B b y) :=
  PairClasses.exists_monoidal
    (W.pairClasses k bottom bottom_natural unit unit_bijective lift lift_spec cancel_box cancel_boxL
      decomposition triple_injective) left_normalised

end PairingWindows

end LanglandsSatake
