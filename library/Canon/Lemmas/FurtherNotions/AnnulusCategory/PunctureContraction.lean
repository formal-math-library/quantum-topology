/-
Discs that loop round a puncture, contracted with their duals.
-/
import Canon.CategoryTheory.Monoidal.AlgebraObject.QuantumMomentMap
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Contracted loops round a puncture

A braided category `A` acts on `M` from the right, and the automorphism `Γ m a` of `m ⊙ᵣ a` carries
the disc `a` once round a puncture.  The object `V*` acts, `V` loops round it, and the pair is
contracted: these maps `P ⊙ᵣ (V* ⊗ V) ⟶ P` are natural in `P`, dinatural in `V`, and multiply as the
pairs in the coend algebra do.

* `FurtherNotions.AnnulusCategory.contractedLoop`: the loop, contracted by any pairing.
* `FurtherNotions.AnnulusCategory.punctureContraction`: the one for the pair of `V*` and `V`.
* `punctureContraction_naturality`, `punctureContraction_dinatural`, `punctureContraction_unit` and
  `punctureContraction_mul`: its laws.
* `FurtherNotions.AnnulusCategory.punctureContraction_act`: the contraction on an object on which
  another one has acted.
* `FurtherNotions.AnnulusCategory.coevaluation_punctureContraction`: it gives the loop back.
-/

open CategoryTheory MonoidalCategory MonoidalRightAction BraidedCategory ExactPairing

namespace FurtherNotions.AnnulusCategory

variable {A M : Type*} [Category* A] [MonoidalCategory A] [Category* M] [MonoidalRightAction A M]

section Beside

/-- A map between actions on `P ⊙ᵣ X`, as one between actions of tensor products on `P`. -/
def beside (P : M) (X : A) {Z Z' : A} (f : (P ⊙ᵣ X) ⊙ᵣ Z ⟶ (P ⊙ᵣ X) ⊙ᵣ Z') :
    P ⊙ᵣ (X ⊗ Z) ⟶ P ⊙ᵣ (X ⊗ Z') :=
  (αᵣ P X Z).hom ≫ f ≫ (αᵣ P X Z').inv

/-- A map between two actions on `P`, with `b` acting afterwards. -/
def followed (P : M) {Y Z : A} (b : A) (f : P ⊙ᵣ Y ⟶ P ⊙ᵣ Z) : P ⊙ᵣ (Y ⊗ b) ⟶ P ⊙ᵣ (Z ⊗ b) :=
  (αᵣ P Y b).hom ≫ f ⊵ᵣ b ≫ (αᵣ P Z b).inv

theorem beside_map (P : M) (X : A) {Z Z' : A} (g : Z ⟶ Z') :
    beside P X ((P ⊙ᵣ X) ⊴ᵣ g) = P ⊴ᵣ (X ◁ g) := by
  simp [beside]

theorem beside_comp (P : M) (X : A) {Z Z' Z'' : A} (f : (P ⊙ᵣ X) ⊙ᵣ Z ⟶ (P ⊙ᵣ X) ⊙ᵣ Z')
    (g : (P ⊙ᵣ X) ⊙ᵣ Z' ⟶ (P ⊙ᵣ X) ⊙ᵣ Z'') :
    beside P X (f ≫ g) = beside P X f ≫ beside P X g := by
  simp [beside]

theorem beside_followed (P : M) (X b : A) {Y Z : A} (f : (P ⊙ᵣ X) ⊙ᵣ Y ⟶ (P ⊙ᵣ X) ⊙ᵣ Z) :
    beside P X (followed (P ⊙ᵣ X) b f) =
      P ⊴ᵣ (α_ X Y b).inv ≫ followed P b (beside P X f) ≫ P ⊴ᵣ (α_ X Z b).hom := by
  have h (W : A) : (αᵣ P (X ⊗ W) b).hom ≫ (αᵣ P X W).hom ⊵ᵣ b =
      P ⊴ᵣ (α_ X W b).hom ≫ (αᵣ P X (W ⊗ b)).hom ≫ (αᵣ (P ⊙ᵣ X) W b).hom :=
    (actionHom_associator X W b P).symm
  have h' : (αᵣ P X Z).inv ⊵ᵣ b ≫ (αᵣ P (X ⊗ Z) b).inv ≫ P ⊴ᵣ (α_ X Z b).hom =
      (αᵣ (P ⊙ᵣ X) Z b).inv ≫ (αᵣ P X (Z ⊗ b)).inv := by
    rw [← cancel_epi ((αᵣ P X Z).hom ⊵ᵣ b), ← cancel_epi (αᵣ P (X ⊗ Z) b).hom,
      hom_inv_actionHomLeft_assoc, Iso.hom_inv_id_assoc, reassoc_of% h Z]
    simp
  simp only [beside, followed, comp_actionHomLeft, Category.assoc]
  rw [reassoc_of% h Y, h', actionHomRight_inv_hom_assoc]

end Beside

variable [BraidedCategory A] {Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a}
  (hΓ : ∀ {m m' : M} {a a' : A} (f : m ⟶ m') (g : a ⟶ a'),
    (f ⊙ᵣₘ g) ≫ (Γ m' a').hom = (Γ m a).hom ≫ (f ⊙ᵣₘ g))
  (h₁ : ∀ (m : M) (a b : A), (Γ (m ⊙ᵣ a) b).hom =
    (αᵣ m a b).inv ≫ m ⊴ᵣ (β_ b a).inv ≫ (αᵣ m b a).hom ≫ (Γ m b).hom ⊵ᵣ a ≫
      (αᵣ m b a).inv ≫ m ⊴ᵣ (β_ a b).inv ≫ (αᵣ m a b).hom)
  (h₂ : ∀ (m : M) (a b : A), (Γ m (a ⊗ b)).hom =
    m ⊴ᵣ (β_ b a).inv ≫ m ⊴ᵣ (β_ a b).inv ≫ (αᵣ m a b).hom ≫ (Γ (m ⊙ᵣ a) b).hom ≫
      (Γ m a).hom ⊵ᵣ b ≫ (αᵣ m a b).inv)

section Loop

/-- The loop of `V`, with `X` having acted before it. -/
def whiskeredLoop (Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a) (P : M) (X V : A) :
    P ⊙ᵣ (X ⊗ V) ⟶ P ⊙ᵣ (X ⊗ V) :=
  beside P X (Γ (P ⊙ᵣ X) V).hom

include hΓ in
omit [BraidedCategory A] in
theorem whiskeredLoop_natural (P : M) {X X' V V' : A} (f : X ⟶ X') (g : V ⟶ V') :
    P ⊴ᵣ (f ⊗ₘ g) ≫ whiskeredLoop Γ P X' V' = whiskeredLoop Γ P X V ≫ P ⊴ᵣ (f ⊗ₘ g) := by
  have h := hΓ (P ⊴ᵣ f) g
  have hα : (αᵣ P X V).hom ≫ ((P ⊴ᵣ f) ⊙ᵣₘ g) = P ⊴ᵣ (f ⊗ₘ g) ≫ (αᵣ P X' V').hom := by
    have := actionAssocIso_hom_naturality (𝟙 P) f g
    simpa only [id_actionHom] using this.symm
  rw [whiskeredLoop, whiskeredLoop, beside, beside, ← reassoc_of% hα, reassoc_of% h,
    Category.assoc, Category.assoc, ← cancel_mono (αᵣ P X' V').hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← hα, Iso.inv_hom_id_assoc]

include hΓ in
omit [BraidedCategory A] in
theorem whiskeredLoop_natural_left (P : M) {X X' : A} (f : X ⟶ X') (V : A) :
    P ⊴ᵣ (f ▷ V) ≫ whiskeredLoop Γ P X' V = whiskeredLoop Γ P X V ≫ P ⊴ᵣ (f ▷ V) := by
  simpa only [tensorHom_id] using whiskeredLoop_natural hΓ P f (𝟙 V)

include hΓ in
omit [BraidedCategory A] in
theorem whiskeredLoop_natural_right (P : M) (X : A) {V V' : A} (g : V ⟶ V') :
    P ⊴ᵣ (X ◁ g) ≫ whiskeredLoop Γ P X V' = whiskeredLoop Γ P X V ≫ P ⊴ᵣ (X ◁ g) := by
  simpa only [id_tensorHom] using whiskeredLoop_natural hΓ P (𝟙 X) g

include h₁ in
/-- The loop beside an object is the loop on it between two inverse braidings. -/
theorem whiskeredLoop_eq (P : M) (c a : A) : whiskeredLoop Γ P c a =
    P ⊴ᵣ (β_ a c).inv ≫ followed P c (Γ P a).hom ≫ P ⊴ᵣ (β_ c a).inv := by
  simp [whiskeredLoop, beside, followed, h₁]

include hΓ in
omit [BraidedCategory A] in
/-- The loop beside a tensor product, seen from the object acted on by its first factor. -/
theorem whiskeredLoop_tensor (P : M) (X c a : A) : whiskeredLoop Γ P (X ⊗ c) a =
    P ⊴ᵣ (α_ X c a).hom ≫ beside P X (whiskeredLoop Γ (P ⊙ᵣ X) c a) ≫ P ⊴ᵣ (α_ X c a).inv := by
  have h := hΓ (αᵣ P X c).hom (𝟙 a)
  rw [actionHom_id] at h
  have hα := actionHom_associator X c a P
  have hβ : (αᵣ P X c).hom ⊵ᵣ a ≫ (αᵣ (P ⊙ᵣ X) c a).inv ≫ (αᵣ P X (c ⊗ a)).inv ≫
      P ⊴ᵣ (α_ X c a).inv = (αᵣ P (X ⊗ c) a).inv := by
    rw [← cancel_epi (αᵣ P (X ⊗ c) a).hom, ← reassoc_of% hα]
    simp
  simp only [whiskeredLoop, beside, Category.assoc]
  rw [reassoc_of% hα, reassoc_of% h, hβ]

include hΓ h₁ h₂ in
/-- The loop of a tensor product is made of the two loops and a braiding undone afterwards. -/
theorem loop_tensor_eq (P : M) (a b : A) : (Γ P (a ⊗ b)).hom =
    whiskeredLoop Γ P a b ≫ P ⊴ᵣ (β_ a b).hom ≫ whiskeredLoop Γ P b a ≫ P ⊴ᵣ (β_ a b).inv := by
  have hn := hΓ (𝟙 P) ((β_ a b).hom ≫ (β_ b a).hom)
  rw [id_actionHom] at hn
  conv_lhs at hn => rw [h₂]
  have hn' : P ⊴ᵣ ((β_ a b).hom ≫ (β_ b a).hom) ≫ P ⊴ᵣ (β_ b a).inv ≫ P ⊴ᵣ (β_ a b).inv =
      𝟙 (P ⊙ᵣ (a ⊗ b)) := by
    simp only [← actionHomRight_comp]
    simp
  rw [reassoc_of% hn'] at hn
  rw [whiskeredLoop_eq h₁ P b a, ← cancel_mono (P ⊴ᵣ ((β_ a b).hom ≫ (β_ b a).hom)), ← hn]
  simp [whiskeredLoop, beside, followed]

include hΓ h₁ h₂ in
/-- The loop of a tensor product with `X` having acted before. -/
theorem whiskeredLoop_tensor_right (P : M) (X V W : A) : whiskeredLoop Γ P X (V ⊗ W) =
    P ⊴ᵣ (α_ X V W).inv ≫ whiskeredLoop Γ P (X ⊗ V) W ≫
      P ⊴ᵣ ((α_ X V W).hom ≫ X ◁ (β_ V W).hom ≫ (α_ X W V).inv) ≫
      whiskeredLoop Γ P (X ⊗ W) V ≫ P ⊴ᵣ ((α_ X W V).hom ≫ X ◁ (β_ V W).inv) := by
  conv_lhs => rw [whiskeredLoop, loop_tensor_eq hΓ h₁ h₂]
  simp only [beside_comp, beside_map, whiskeredLoop_tensor hΓ, actionHomRight_comp, Category.assoc]
  simp

include hΓ h₂ in
/-- The loop of the unit object is trivial. -/
theorem loop_unit (P : M) : (Γ P (𝟙_ A)).hom = 𝟙 _ := by
  have hb : P ⊴ᵣ (β_ (𝟙_ A) (𝟙_ A)).inv = 𝟙 _ := by
    rw [braiding_inv_tensorUnit_right, unitors_equal, Iso.hom_inv_id, actionHomRight_id]
  have hn := hΓ (𝟙 P) (ρ_ (𝟙_ A)).hom
  rw [id_actionHom, h₂, hb, Category.id_comp, Category.id_comp, actionHom_rightUnitor] at hn
  have hu : (Γ P (𝟙_ A)).hom ⊵ᵣ 𝟙_ A ≫ (ρᵣ (P ⊙ᵣ 𝟙_ A)).hom =
      (ρᵣ (P ⊙ᵣ 𝟙_ A)).hom ≫ (Γ P (𝟙_ A)).hom := (actionUnitIso_hom_naturality _).symm
  simp only [Category.assoc, Iso.inv_hom_id_assoc, hu] at hn
  have h : (Γ (P ⊙ᵣ 𝟙_ A) (𝟙_ A)).hom = 𝟙 _ := by
    rw [← cancel_mono ((ρᵣ (P ⊙ᵣ 𝟙_ A)).hom ≫ (Γ P (𝟙_ A)).hom), Category.id_comp]
    exact ((cancel_epi _).1 hn).symm
  have hP := hΓ (ρᵣ[A] P).hom (𝟙 (𝟙_ A))
  rw [actionHom_id, h, Category.id_comp] at hP
  exact (cancel_epi ((ρᵣ[A] P).hom ⊵ᵣ 𝟙_ A)).1 (hP.trans (Category.comp_id _).symm)

end Loop

section Pairing

variable {D V D' W : A}

omit [BraidedCategory A] in
/-- `D` and then `V` act, `V` loops round the puncture, and `e` contracts the two. -/
def contractedLoop (Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a) (P : M) (e : D ⊗ V ⟶ 𝟙_ A) :
    P ⊙ᵣ (D ⊗ V) ⟶ P :=
  (αᵣ P D V).hom ≫ (Γ (P ⊙ᵣ D) V).hom ≫ (αᵣ P D V).inv ≫ P ⊴ᵣ e ≫ (ρᵣ P).hom

omit [BraidedCategory A] in
/-- It is the loop beside `D`, contracted. -/
theorem contractedLoop_eq (P : M) (e : D ⊗ V ⟶ 𝟙_ A) :
    contractedLoop Γ P e = whiskeredLoop Γ P D V ≫ P ⊴ᵣ e ≫ (ρᵣ P).hom := by
  simp [contractedLoop, whiskeredLoop, beside]

include hΓ in
omit [BraidedCategory A] in
/-- It is natural in the object. -/
theorem contractedLoop_naturality {P Q : M} (f : P ⟶ Q) (e : D ⊗ V ⟶ 𝟙_ A) :
    f ⊵ᵣ (D ⊗ V) ≫ contractedLoop Γ Q e = contractedLoop Γ P e ≫ f := by
  have h := hΓ (f ⊵ᵣ D) (𝟙 V)
  rw [actionHom_id] at h
  have h' : (f ⊵ᵣ D) ⊵ᵣ V ≫ (αᵣ Q D V).inv = (αᵣ P D V).inv ≫ f ⊵ᵣ (D ⊗ V) := by simp
  simp only [contractedLoop, actionHomLeft_tensor, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h, reassoc_of% h', ← action_exchange_assoc, actionUnitIso_hom_naturality]

include hΓ h₂ in
/-- The unit object loops trivially. -/
theorem contractedLoop_unit (P : M) (e : D ⊗ 𝟙_ A ⟶ 𝟙_ A) :
    contractedLoop Γ P e = P ⊴ᵣ e ≫ (ρᵣ P).hom := by
  simp [contractedLoop, loop_unit hΓ h₂]

include hΓ in
omit [BraidedCategory A] in
/-- After `c` has acted, it is the loop beside `c ⊗ D`, contracted. -/
theorem contractedLoop_act_eq (P : M) (c : A) (e : D ⊗ V ⟶ 𝟙_ A) :
    (αᵣ P c (D ⊗ V)).hom ≫ contractedLoop Γ (P ⊙ᵣ c) e =
      P ⊴ᵣ (α_ c D V).inv ≫ whiskeredLoop Γ P (c ⊗ D) V ≫
        P ⊴ᵣ ((α_ c D V).hom ≫ c ◁ e ≫ (ρ_ c).hom) := by
  rw [contractedLoop_eq, whiskeredLoop_tensor hΓ]
  simp [beside, actionHom_rightUnitor]

/-- A pair in front of which `c` passes is contracted as before. -/
theorem braiding_inv_contract (c : A) (e : D ⊗ V ⟶ 𝟙_ A) :
    (β_ c (D ⊗ V)).inv ≫ c ◁ e ≫ (ρ_ c).hom = e ▷ c ≫ (λ_ c).hom := by
  rw [← braiding_inv_naturality_left_assoc, braiding_inv_tensorUnit_right]
  simp

include hΓ h₁ in
/-- After `c` has acted, it is the one on the object, once `c` has linked with the pair. -/
theorem contractedLoop_act (P : M) (c : A) (e : D ⊗ V ⟶ 𝟙_ A) :
    (αᵣ P c (D ⊗ V)).hom ≫ contractedLoop Γ (P ⊙ᵣ c) e =
      P ⊴ᵣ ((α_ c D V).inv ≫ (β_ c D).hom ▷ V ≫ (α_ D c V).hom ≫ D ◁ (β_ V c).inv ≫
        (α_ D V c).inv) ≫ (αᵣ P (D ⊗ V) c).hom ≫ contractedLoop Γ P e ⊵ᵣ c := by
  have hn : whiskeredLoop Γ P (c ⊗ D) V =
      P ⊴ᵣ ((β_ c D).hom ▷ V) ≫ whiskeredLoop Γ P (D ⊗ c) V ≫ P ⊴ᵣ ((β_ c D).inv ▷ V) := by
    rw [reassoc_of% whiskeredLoop_natural_left hΓ, ← actionHomRight_comp, hom_inv_whiskerRight]
    simp
  have hc := congrArg (P ⊴ᵣ ·) (braiding_inv_contract c e)
  simp only [braiding_tensor_right_inv, actionHomRight_comp, Category.assoc] at hc
  rw [contractedLoop_act_eq hΓ, hn, whiskeredLoop_tensor hΓ, whiskeredLoop_eq h₁]
  simp only [beside_comp, beside_map, beside_followed, actionHomRight_comp, Category.assoc]
  rw [hc]
  simp [followed, contractedLoop_eq, whiskeredLoop, actionHom_leftUnitor]

/-- The object `W` goes past `D` to `D'`, and `e` contracts the two. -/
def contractPast (e : D' ⊗ W ⟶ 𝟙_ A) (D : A) : (D' ⊗ D) ⊗ W ⟶ D :=
  𝟙 _ ⊗≫ D' ◁ (β_ D W).hom ⊗≫ e ▷ D ⊗≫ 𝟙 _

/-- A pair that goes past `D ⊗ V`, first `D'` and then `W`, is contracted as before. -/
theorem braiding_contractPast (D V : A) (e : D' ⊗ W ⟶ 𝟙_ A) :
    ((β_ (D ⊗ V) D').hom ≫ (α_ D' D V).inv) ▷ W ≫ (α_ _ V W).hom ≫ _ ◁ (β_ V W).hom ≫
      (α_ _ W V).inv ≫ contractPast e D ▷ V = (α_ _ D' W).hom ≫ _ ◁ e ≫ (ρ_ _).hom := by
  calc _ = 𝟙 _ ⊗≫ ((β_ (D ⊗ V) (D' ⊗ W)).hom ≫ e ▷ (D ⊗ V)) ⊗≫ 𝟙 _ := by
        rw [contractPast, braiding_tensor_right_hom, braiding_tensor_left_hom D V W]
        monoidal
    _ = _ := by
        rw [← braiding_naturality_right, braiding_tensorUnit_right]
        monoidal

/-- Two pairs, one within the other, are contracted one after the other in either order. -/
theorem contractPast_comp (e : D ⊗ V ⟶ 𝟙_ A) (e' : D' ⊗ W ⟶ 𝟙_ A) :
    (D' ⊗ D) ◁ (β_ V W).hom ≫ (α_ _ W V).inv ≫ contractPast e' D ▷ V ≫ e =
      𝟙 _ ⊗≫ D' ◁ (e ▷ W) ⊗≫ e' := by
  calc _ = 𝟙 _ ⊗≫ D' ◁ (β_ (D ⊗ V) W).hom ⊗≫ (e' ▷ (D ⊗ V) ≫ 𝟙_ A ◁ e) ⊗≫ 𝟙 _ := by
        rw [contractPast, braiding_tensor_left_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ D' ◁ ((β_ (D ⊗ V) W).hom ≫ W ◁ e) ⊗≫ e' := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [← braiding_naturality_left, braiding_tensorUnit_left]
        monoidal

include hΓ h₁ h₂ in
/-- Two pairs, one within the other, loop together as they do one after the other. -/
theorem contractedLoop_mul (P : M) (e : D ⊗ V ⟶ 𝟙_ A) (e' : D' ⊗ W ⟶ 𝟙_ A) :
    P ⊴ᵣ coendBraid D V D' W ≫ contractedLoop Γ P (𝟙 _ ⊗≫ D' ◁ (e ▷ W) ⊗≫ e') =
      (αᵣ P (D ⊗ V) (D' ⊗ W)).hom ≫ contractedLoop Γ P e ⊵ᵣ (D' ⊗ W) ≫
        contractedLoop Γ P e' := by
  let k := (β_ (D ⊗ V) D').hom ≫ (α_ D' D V).inv
  have hk : coendBraid D V D' W = (α_ (D ⊗ V) D' W).inv ≫ k ▷ W ≫ (α_ (D' ⊗ D) V W).hom := by
    rw [coendBraid]
    monoidal
  have he : (α_ (D' ⊗ D) W V).hom ≫ (D' ⊗ D) ◁ (β_ V W).inv ≫ (𝟙 _ ⊗≫ D' ◁ (e ▷ W) ⊗≫ e') =
      contractPast e' D ▷ V ≫ e := by
    rw [← contractPast_comp]
    simp
  rw [contractedLoop_naturality hΓ, reassoc_of% contractedLoop_act_eq hΓ, contractedLoop_eq,
    contractedLoop_eq, whiskeredLoop_tensor_right hΓ h₁ h₂, ← braiding_contractPast, hk]
  have he' := congrArg (P ⊴ᵣ ·) he
  simp only [actionHomRight_comp, Category.assoc, actionHomRight_hom_inv_assoc] at he' ⊢
  rw [reassoc_of% he', reassoc_of% whiskeredLoop_natural_left hΓ P k W,
    reassoc_of% whiskeredLoop_natural_left hΓ P (contractPast e' D) V]

end Pairing

omit [BraidedCategory A] in
/-- The dual of `V` and then `V` act, `V` loops, and the pair is contracted. -/
def punctureContraction (Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a) (P : M) (V : A) [HasRightDual V] :
    P ⊙ᵣ ((Vᘁ : A) ⊗ V) ⟶ P :=
  contractedLoop Γ P (ε_ V (Vᘁ : A))

include hΓ in
omit [BraidedCategory A] in
/-- The contraction is natural in the object. -/
theorem punctureContraction_naturality {P Q : M} (f : P ⟶ Q) (V : A) [HasRightDual V] :
    f ⊵ᵣ ((Vᘁ : A) ⊗ V) ≫ punctureContraction Γ Q V = punctureContraction Γ P V ≫ f :=
  contractedLoop_naturality hΓ f _

include hΓ in
omit [BraidedCategory A] in
/-- The contraction is dinatural in the pair. -/
theorem punctureContraction_dinatural (P : M) {V W : A} [HasRightDual V] [HasRightDual W]
    (g : V ⟶ W) : P ⊴ᵣ (rightAdjointMate g ▷ V) ≫ punctureContraction Γ P V =
      P ⊴ᵣ ((Wᘁ : A) ◁ g) ≫ punctureContraction Γ P W := by
  rw [punctureContraction, punctureContraction, contractedLoop_eq, contractedLoop_eq,
    reassoc_of% whiskeredLoop_natural_right hΓ, reassoc_of% whiskeredLoop_natural_left hΓ,
    ← actionHomRight_comp_assoc, ← actionHomRight_comp_assoc, rightAdjointMate_comp_evaluation]

include hΓ h₂ in
/-- The contraction of the unit object is trivial. -/
theorem punctureContraction_unit (P : M) :
    P ⊴ᵣ (λ_ (𝟙_ A)).inv ≫ punctureContraction Γ P (𝟙_ A) = (ρᵣ P).hom := by
  refine (congrArg (_ ≫ ·) (contractedLoop_unit hΓ h₂ P _)).trans ?_
  rw [← actionHomRight_comp_assoc, unitors_inv_equal]
  exact (congrArg (P ⊴ᵣ · ≫ _) (Iso.inv_hom_id (ρ_ (𝟙_ A)))).trans (by simp)

include hΓ h₁ in
/-- The contraction on an object acted on by `c` is the one on the object, once `c` has linked
with the pair. -/
theorem punctureContraction_act (P : M) (c V : A) [HasRightDual V] :
    (αᵣ P c ((Vᘁ : A) ⊗ V)).hom ≫ punctureContraction Γ (P ⊙ᵣ c) V =
      P ⊴ᵣ fieldGoal c V ≫ (αᵣ P ((Vᘁ : A) ⊗ V) c).hom ≫ punctureContraction Γ P V ⊵ᵣ c :=
  contractedLoop_act hΓ h₁ P c _

include hΓ h₁ h₂ in
/-- **The contractions are multiplicative**, as the pairs in the coend algebra are. -/
theorem punctureContraction_mul (P : M) (V W : A) [HasRightDual V] [HasRightDual W] :
    P ⊴ᵣ coendBraid (Vᘁ : A) V (Wᘁ : A) W ≫
        @punctureContraction A M _ _ _ _ Γ P (V ⊗ W) hasRightDualTensor =
      (αᵣ P ((Vᘁ : A) ⊗ V) ((Wᘁ : A) ⊗ W)).hom ≫
        punctureContraction Γ P V ⊵ᵣ ((Wᘁ : A) ⊗ W) ≫ punctureContraction Γ P W :=
  contractedLoop_mul hΓ h₁ h₂ P _ _

include hΓ h₂ in
/-- On the linked pair of a coevaluation the loop of `V` is the inverse of the loop of `V*`. -/
theorem coevaluation_loop (P : M) (V : A) [HasRightDual V] :
    P ⊴ᵣ (η_ V (Vᘁ : A) ≫ (β_ (Vᘁ : A) V).inv ≫ (β_ V (Vᘁ : A)).inv) ≫ (αᵣ P V (Vᘁ : A)).hom ≫
      (Γ P V).hom ⊵ᵣ (Vᘁ : A) =
    P ⊴ᵣ η_ V (Vᘁ : A) ≫ (αᵣ P V (Vᘁ : A)).hom ≫ (Γ (P ⊙ᵣ V) (Vᘁ : A)).inv := by
  have hn := hΓ (𝟙 P) (η_ V (Vᘁ : A))
  rw [id_actionHom, loop_unit hΓ h₂, Category.id_comp, h₂] at hn
  have hc := hΓ (Γ P V).hom (𝟙 (Vᘁ : A))
  rw [actionHom_id] at hc
  rw [← cancel_mono (Γ (P ⊙ᵣ V) (Vᘁ : A)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hc]
  rw [← cancel_mono (αᵣ P V (Vᘁ : A)).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, actionHomRight_comp]
  exact hn

include hΓ h₂ in
/-- The contraction of the linked pair of a coevaluation is the inverse of the loop of the dual. -/
theorem coevaluation_punctureContraction (P : M) (V : A) [HasRightDual V] :
    P ⊴ᵣ ((ρ_ (Vᘁ : A)).inv ≫ (Vᘁ : A) ◁ (η_ V (Vᘁ : A) ≫ (β_ (Vᘁ : A) V).inv ≫
      (β_ V (Vᘁ : A)).inv) ≫ (α_ (Vᘁ : A) V (Vᘁ : A)).inv) ≫ (αᵣ P ((Vᘁ : A) ⊗ V) (Vᘁ : A)).hom ≫
        punctureContraction Γ P V ⊵ᵣ (Vᘁ : A) = (Γ P (Vᘁ : A)).inv := by
  let X : A := (Vᘁ : A)
  let e : (P ⊙ᵣ X) ⊙ᵣ V ⟶ P := (αᵣ P X V).inv ≫ P ⊴ᵣ ε_ V X ≫ (ρᵣ P).hom
  have hα : P ⊴ᵣ (α_ X V X).inv ≫ (αᵣ P (X ⊗ V) X).hom ≫ (αᵣ P X V).hom ⊵ᵣ X =
      (αᵣ P X (V ⊗ X)).hom ≫ (αᵣ (P ⊙ᵣ X) V X).hom := by
    rw [← actionHom_associator, actionHomRight_inv_hom_assoc]
  have hw {Z : A} (g : 𝟙_ A ⟶ Z) : P ⊴ᵣ (X ◁ g) ≫ (αᵣ P X Z).hom =
      (αᵣ P X (𝟙_ A)).hom ≫ (P ⊙ᵣ X) ⊴ᵣ g := by simp
  have hn : (Γ ((P ⊙ᵣ X) ⊙ᵣ V) X).inv ≫ e ⊵ᵣ X = e ⊵ᵣ X ≫ (Γ P X).inv := by
    have := hΓ e (𝟙 X)
    rw [actionHom_id] at this
    rw [← cancel_epi (Γ ((P ⊙ᵣ X) ⊙ᵣ V) X).hom, Iso.hom_inv_id_assoc, ← reassoc_of% this]
    simp
  have hz : P ⊴ᵣ (ρ_ X).inv ≫ (αᵣ P X (𝟙_ A)).hom ≫ (P ⊙ᵣ X) ⊴ᵣ η_ V X ≫
      (αᵣ (P ⊙ᵣ X) V X).hom ≫ e ⊵ᵣ X = 𝟙 _ := by
    have h := congrArg (fun f => P ⊴ᵣ ((ρ_ X).inv ≫ f ≫ (λ_ X).hom))
      (ExactPairing.coevaluation_evaluation V X)
    have he : (αᵣ P (X ⊗ V) X).hom ≫ (αᵣ P X V).hom ⊵ᵣ X ≫ e ⊵ᵣ X =
        P ⊴ᵣ (ε_ V X ▷ X) ≫ P ⊴ᵣ (λ_ X).hom := by
      simp [e, actionHom_leftUnitor]
    rw [← reassoc_of% hw, ← reassoc_of% hα, he]
    simpa only [actionHomRight_comp, Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc,
      actionHomRight_id] using h
  have hp : punctureContraction Γ P V ⊵ᵣ X =
      (αᵣ P X V).hom ⊵ᵣ X ≫ (Γ (P ⊙ᵣ X) V).hom ⊵ᵣ X ≫ e ⊵ᵣ X := by
    rw [punctureContraction, contractedLoop, comp_actionHomLeft, comp_actionHomLeft]
  change P ⊴ᵣ ((ρ_ X).inv ≫ X ◁ (η_ V X ≫ (β_ X V).inv ≫ (β_ V X).inv) ≫ (α_ X V X).inv) ≫ _ = _
  rw [hp, actionHomRight_comp, actionHomRight_comp, Category.assoc, Category.assoc, reassoc_of% hα,
    reassoc_of% hw, reassoc_of% coevaluation_loop hΓ h₂ (P ⊙ᵣ X) V, hn, reassoc_of% hz]

end FurtherNotions.AnnulusCategory
