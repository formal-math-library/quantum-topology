import Canon.Lemmas.LanglandsSatake.Fibre.PairingWindows
import Canon.Lemmas.LanglandsSatake.Fibre.UnitRaise

/-!
# Normalisation on the windows of a pairing

Let the classes `psi` with the unit on the left, moved by the left unitor, extend to classes
`left A b c` which compose along the windows by even classes `q` of the unit.  If the class of one
raise of the top window moves the bottom class of `x`, followed by an even class `κ` on the first
factor, to the product of one class and the bottom class of `x`, then on the bottom
windows the pairing with the unit on the left is the product with its lift.

## Main results

* `LanglandsSatake.PairingWindows.left_normalised_of_raise`
-/

noncomputable section

universe t w v v' v'' u u' u''

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory
open scoped TensorProduct

namespace LanglandsSatake

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]

/-- Moving along `1 × g` with `1 ⊠ d` commutes with following the first factor by a class. -/
theorem ExternalSystem.isCutSquare_tmap_id {U W Q : V} (g : Q ⟶ W) {A A' : M U} {B : M W}
    {B' : M Q} (κ : ∀ n, Ext.{w} A A' n) {d : ∀ n, Ext.{w} ((Φ.pull g).obj B) B' n}
    (hd : IsEven d) :
    Φ.IsCutSquare (E.tmap (𝟙 U) g)
      (gradedPre (E.theta (𝟙 U) g A B) (E.extClasses (gradedOf ((Φ.idMap U).app A)) d))
      (gradedPre (E.theta (𝟙 U) g A' B) (E.extClasses (gradedOf ((Φ.idMap U).app A')) d))
      (E.extClasses κ (gradedOf (𝟙 B))) (E.extClasses κ (gradedOf (𝟙 B'))) := by
  change gradedComp (gradedMap _ (E.extClasses κ (gradedOf (𝟙 B)))) (gradedPre _ _) =
    gradedComp (gradedPre _ _) _
  rw [← gradedPost_gradedComp, E.theta_extClasses, gradedPre_gradedComp, gradedPre_gradedComp,
    ← E.extClasses_gradedComp _ ((isEven_gradedOf _).gradedMap _),
    ← E.extClasses_gradedComp _ hd]
  refine congrArg (gradedPre _) (congrArg₂ (fun a b => E.extClasses a b) ?_ ?_)
  · rw [gradedComp_gradedOf, gradedMap_naturality (Φ.idMap U) κ, gradedMap_id, gradedOf_gradedComp]
  · rw [gradedMap_gradedOf, gradedOf_gradedComp, gradedComp_gradedOf, gradedPost_id,
      CategoryTheory.Functor.map_id, gradedPre_id]

/-- Moving along the associativity commutes with following the first factor by a class. -/
theorem AssociatorSystem.isCutSquare_assocV (N : AssociatorSystem E) {P Q R : V} {A A' : M P}
    (B : M Q) (C : M R) (κ : ∀ n, Ext.{w} A A' n) :
    Φ.IsCutSquare (N.assocV P Q R) (gradedOf (N.assocM A B C)) (gradedOf (N.assocM A' B C))
      (E.extClasses κ (gradedOf (𝟙 _)))
      (E.extClasses (E.extClasses κ (gradedOf (𝟙 B))) (gradedOf (𝟙 C))) := by
  change gradedComp _ (gradedOf _) = gradedComp (gradedOf _) _
  rw [gradedComp_gradedOf, gradedOf_gradedComp]
  refine Eq.trans ?_ (N.assocM_extClasses κ (gradedOf (𝟙 B)) (gradedOf (𝟙 C)))
  rw [E.extClasses_gradedOf]
  simp [ExternalSystem.emap]

/-- The product of classes followed by an even class on the first factor. -/
theorem ExternalSystem.gradedComp_pointBox_left {pt P Q : V} {O : M pt} {p : P ⟶ pt} {q : Q ⟶ pt}
    {r : (E.tensor.obj P).obj Q ⟶ pt}
    (ι : (Φ.pull r).obj O ⟶ ((E.ext P Q).obj ((Φ.pull p).obj O)).obj ((Φ.pull q).obj O))
    {A A' : M P} {B : M Q} (x : ∀ n, Ext.{w} ((Φ.pull p).obj O) A n)
    (y : ∀ n, Ext.{w} ((Φ.pull q).obj O) B n) {κ : ∀ n, Ext.{w} A A' n} (hκ : IsEven κ) :
    gradedComp (E.pointBox ι x y) (E.extClasses κ (gradedOf (𝟙 B))) =
      E.pointBox ι (gradedComp x κ) y := by
  change gradedComp (gradedPre ι _) _ = gradedPre ι _
  rw [gradedPre_gradedComp, ← E.extClasses_gradedComp_of_isEven _ _ _ hκ, gradedComp_gradedOf,
    gradedPost_id]

section Linear

variable {R : Type*} [CommRing R] [∀ P, Linear R (M P)]

variable (R) in
/-- Following families by a class, as a linear map. -/
def gradedFollowLinear {P : V} {A B D : M P} (y : ∀ i, Ext.{w} B D i) :
    (∀ n, Ext.{w} A B n) →ₗ[R] ∀ n, Ext.{w} A D n where
  toFun x := gradedComp x y
  map_add' x x' := add_gradedComp x x' y
  map_smul' r x := smul_gradedComp r x y

end Linear

end LanglandsSatake

namespace LanglandsSatake.PairingWindows

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)] {N : AssociatorSystem E}
  {U : PointProducts N} {C : Type u''} [Category.{v''} C] [MonoidalCategory C]
  (W : PairingWindows U C) {k : Type t} [CommRing k] [∀ P, Linear k (M P)]
  [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)]
  [∀ {P Q : V} (A : M P), Functor.Linear k ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear k ((E.ext P Q).flip.obj B)]

omit [∀ P, EnoughInjectives (M P)] [∀ {P Q : V} (A : M P), Functor.Linear k ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear k ((E.ext P Q).flip.obj B)] in
/-- The pairing with the unit on the left of a moved class is moved by the moved pairing. -/
theorem pair_map_leftUnitor (A : C) (b c : ℕ) (z : W.cl k A 0 c) :
    W.pair k (𝟙_ C) A 0 b c (W.map k (λ_ A).inv 0 c z) =
      Φ.actClasses U.O (W.mult 0 b c) _ _ (U.terminal.hom_ext _ _)
        (gradedPre ((Φ.pull (W.mult 0 b c)).map (W.hom (λ_ A).inv 0 c))
          (W.psi (𝟙_ C) A 0 b c)) z :=
  Φ.actClasses_gradedPost _ _ _ _ _ _ _ _

variable {F : C ⥤ ModuleCat.{t} k} (bottom : ∀ A b, F.obj A →ₗ[k] W.cl k A 0 b)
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
      (TensorProduct.lift ((W.box k B D 0 b c).compl₁₂ (lift B b c) (bottom D b))))))

include bottom_natural unit_bijective lift_spec cancel_box cancel_boxL decomposition
  triple_injective in
/-- **Normalisation on the windows of a pairing**: the hypothesis `left_normalised` of
`exists_monoidal`. -/
theorem left_normalised_of_raise
    (left : ∀ (A : C) (b c n : ℕ), Ext.{w} ((Φ.pull (W.mult 0 b c)).obj (W.obj A 0 c))
      (((E.ext _ _).obj (W.obj (𝟙_ C) b c)).obj (W.obj A 0 b)) n)
    (hleft : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → left A b c =
      gradedPre ((Φ.pull (W.mult 0 b c)).map (W.hom (λ_ A).inv 0 c)) (W.psi (𝟙_ C) A 0 b c))
    (hleft_even : ∀ A b c, IsEven (left A b c))
    (q : ∀ b c n : ℕ, Ext.{w} ((Φ.pull (W.mult b c (c + 1))).obj (W.obj (𝟙_ C) b (c + 1)))
      (((E.ext _ _).obj (W.obj (𝟙_ C) c (c + 1))).obj (W.obj (𝟙_ C) b c)) n)
    (hq : ∀ b c, IsEven (q b c))
    (hassoc : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      gradedComp (gradedPre ((Φ.compMap (E.tmap (W.mult b c (c + 1)) (𝟙 (W.space 0 b)))
          (W.mult 0 b (c + 1)) _ rfl).app _)
          (gradedMap (Φ.pull (E.tmap (W.mult b c (c + 1)) (𝟙 (W.space 0 b))))
            (left A b (c + 1))))
        (gradedPre (E.theta (W.mult b c (c + 1)) (𝟙 (W.space 0 b)) _ _)
          (E.extClasses (q b c) (gradedOf ((Φ.idMap _).app _)))) =
      gradedPre ((Φ.compMap (N.assocV _ _ _)
          (E.tmap (𝟙 (W.space c (c + 1))) (W.mult 0 b c) ≫ W.mult 0 c (c + 1)) _
          (W.mult_assoc 0 b c (c + 1))).app _)
        (gradedPost (gradedMap (Φ.pull (N.assocV _ _ _))
          (gradedComp (gradedPre ((Φ.compMap (E.tmap (𝟙 (W.space c (c + 1))) (W.mult 0 b c))
              (W.mult 0 c (c + 1)) _ rfl).app _)
            (gradedMap (Φ.pull (E.tmap (𝟙 (W.space c (c + 1))) (W.mult 0 b c)))
              (left A c (c + 1))))
            (gradedPre (E.theta (𝟙 (W.space c (c + 1))) (W.mult 0 b c) _ _)
              (E.extClasses (gradedOf ((Φ.idMap _).app _)) (left A b c)))))
          (N.assocM _ _ _)))
    (D : ∀ c, M (W.space c (c + 1))) (κ : ∀ c n, Ext.{w} (W.obj (𝟙_ C) c (c + 1)) (D c) n)
    (hκ : ∀ c, IsEven (κ c))
    (w : ∀ c n, Ext.{w} ((Φ.pull (U.terminal.from (W.space c (c + 1)))).obj U.O) (D c) n)
    (hstep : ∀ A, ∃ n, ∀ c, n ≤ c → ∀ x,
      gradedComp (Φ.actClasses U.O (W.mult 0 c (c + 1)) _ _ (U.terminal.hom_ext _ _)
          (left A c (c + 1)) (bottom A (c + 1) x)) (E.extClasses (κ c) (gradedOf (𝟙 _))) =
        E.pointBox (U.iota _ _) (w c) (bottom A c x))
    (hinj : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective fun z : W.cl₂ k (𝟙_ C) A 0 b c =>
      Φ.actClasses U.O (N.assocV _ _ _) (U.terminal.from _) (U.terminal.from _)
        (U.terminal.hom_ext _ _) (gradedOf (N.assocM _ _ _))
        (E.pointBox (U.iota _ _) (w c) z))
    (hcancel : ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective fun t : ∀ n, Ext.{w} ((Φ.pull (U.terminal.from _)).obj U.O)
          (((E.ext _ _).obj (D c)).obj (W.obj (𝟙_ C) b c)) n =>
        E.pointBox (U.iota _ _) t (bottom (𝟙_ C) b unit)) :
    ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
      W.pair k (𝟙_ C) A 0 b c (bottom (𝟙_ C ⊗ A) c ((F.map (λ_ A).inv).hom x)) =
        W.box k (𝟙_ C) A 0 b c (lift (𝟙_ C) b c unit) (bottom A b x) := by
  refine PairClasses.isLeftNormalised_of_raise
    (W.pairClasses k bottom bottom_natural unit unit_bijective lift lift_spec cancel_box
      cancel_boxL decomposition triple_injective)
    (N := fun b c => ∀ n, Ext.{w} ((Φ.pull (U.terminal.from _)).obj U.O)
      (((E.ext _ _).obj (D c)).obj (W.obj (𝟙_ C) b c)) n)
    (M := fun A b c => ∀ n, Ext.{w} ((Φ.pull (U.terminal.from _)).obj U.O)
      (((E.ext _ _).obj (((E.ext _ _).obj (D c)).obj (W.obj (𝟙_ C) b c))).obj (W.obj A 0 b)) n)
    (fun b c => gradedFollowLinear k (E.extClasses (κ c) (gradedOf (𝟙 _))) ∘ₗ
      Φ.actClassesLinear k U.O (W.mult b c (c + 1)) _ _ (U.terminal.hom_ext _ _) (q b c))
    (fun b c => E.pointBoxLinear k (U.iota _ _) (D c) (W.obj (𝟙_ C) b c) (w c))
    (fun A b c => E.pointBoxLinear k (U.iota _ _) _ (W.obj A 0 b))
    (fun A b c => Φ.actClassesLinear k U.O (N.assocV _ _ _) (U.terminal.from _) (U.terminal.from _)
        (U.terminal.hom_ext _ _) (gradedOf (N.assocM _ _ _)) ∘ₗ
      E.pointBoxLinear k (U.iota _ _) (D c)
        (((E.ext _ _).obj (W.obj (𝟙_ C) b c)).obj (W.obj A 0 b)) (w c))
    (fun A b c x z => N.actClasses_assocM_pointBox (U.terminal.hom_ext _ _) _ _ _ _
      (U.iota_assoc _ _ _) (w c) x z)
    (fun A => ?_) hinj hcancel
  obtain ⟨n₁, h₁⟩ := bottom_natural (λ_ A).inv
  obtain ⟨n₂, h₂⟩ := hleft A
  obtain ⟨n₃, h₃⟩ := hassoc A
  obtain ⟨n₄, h₄⟩ := hstep A
  refine ⟨n₁ + n₂ + n₃ + n₄, fun b c hb hc => ?_⟩
  refine ⟨gradedFollowLinear k (E.extClasses (E.extClasses (κ c) (gradedOf (𝟙 _)))
        (gradedOf (𝟙 _))) ∘ₗ
      Φ.actClassesLinear k U.O (E.tmap (W.mult b c (c + 1)) (𝟙 _)) _ _
      (U.terminal.hom_ext _ _)
      (gradedPre (E.theta (W.mult b c (c + 1)) (𝟙 _) _ _)
        (E.extClasses (q b c) (gradedOf ((Φ.idMap _).app _)))),
    fun x z => (congrArg (fun u => gradedComp u _)
      (E.actClasses_pointBox_left (U.terminal.hom_ext _ _) (U.terminal.hom_ext _ _) _ _
        (U.iota_theta _ _) (hq b c) x z)).trans (E.gradedComp_pointBox_left _ _ _
          (E.isEven_extClasses (hκ c) (isEven_gradedOf _))), fun x => ?_⟩
  have e : ∀ d, n₁ + n₂ ≤ d → b + n₂ ≤ d →
      W.pair k (𝟙_ C) A 0 b d (bottom (𝟙_ C ⊗ A) d ((F.map (λ_ A).inv).hom x)) =
        Φ.actClasses U.O (W.mult 0 b d) _ _ (U.terminal.hom_ext _ _) (left A b d)
          (bottom A d x) := fun d hd hd' => by
    rw [← h₁ d (by omega), pair_map_leftUnitor, h₂ b d (by omega) (by omega)]
  have key := N.actClasses_eq_of_associated (pW := U.terminal.from (W.space 0 (c + 1)))
    (pU := U.terminal.from _) (pl := U.terminal.from _) (pr := U.terminal.from _)
    (pW₀ := U.terminal.from _) (U.terminal.hom_ext _ _) (U.terminal.hom_ext _ _)
    (U.terminal.hom_ext _ _) (U.terminal.hom_ext _ _) (U.terminal.hom_ext _ _)
    (W.mult_assoc 0 b c (c + 1)) (𝟙 _) (left A b (c + 1))
    (gradedPre (E.theta (W.mult b c (c + 1)) (𝟙 _) _ _)
      (E.extClasses (q b c) (gradedOf ((Φ.idMap _).app _))))
    (left A c (c + 1))
    (gradedPre (E.theta (𝟙 (W.space c (c + 1))) (W.mult 0 b c) _ _)
      (E.extClasses (gradedOf ((Φ.idMap _).app _)) (left A b c)))
    (N.assocM _ _ _)
    (by rw [CategoryTheory.Functor.map_id, Category.id_comp]; exact h₃ b c (by omega) (by omega))
    (bottom A (c + 1) x)
  rw [gradedPost_id] at key
  refine (congrArg _ (e (c + 1) (by omega) (by omega))).trans ?_
  refine (congrArg (fun u => gradedComp u _) key).trans ?_
  refine ((N.isCutSquare_assocV (W.obj (𝟙_ C) b c) (W.obj A 0 b) (κ c)).act U.O
    (U.terminal.from _) (U.terminal.from _) (U.terminal.hom_ext _ _) _).symm.trans ?_
  refine congrArg (Φ.actClasses U.O (N.assocV _ _ _) (U.terminal.from _) (U.terminal.from _)
      (U.terminal.hom_ext _ _) (gradedOf (N.assocM _ _ _))) ?_
  refine ((E.isCutSquare_tmap_id (W.mult 0 b c) (κ c) (hleft_even A b c)).act U.O
    (U.terminal.from _) (U.terminal.from _) (U.terminal.hom_ext _ _) _).symm.trans ?_
  rw [h₄ c (by omega) x]
  refine (E.actClasses_pointBox_right
    (U.terminal.hom_ext (W.mult 0 b c ≫ U.terminal.from _) _)
    (U.terminal.hom_ext (E.tmap (𝟙 (W.space c (c + 1))) (W.mult 0 b c) ≫ U.terminal.from _) _)
    (U.iota _ _) (U.iota _ _) (U.iota_theta _ _) (left A b c) (w c) (bottom A c x)).trans ?_
  exact congrArg _ (e c (by omega) (by omega)).symm

end LanglandsSatake.PairingWindows

end
