/-
Module transformations cut out by pointwise splittings.
-/
import Canon.HigherFusion.FusionTwo.LinearEnd
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ModificationSquares
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SplitTransformation

/-!
# Module transformations cut out by pointwise splittings

A pointwise splitting of a matrix of module modifications makes its 1-morphisms a module
transformation, with the maps into and out of the components module modifications.

* `CategoryTheory.Bicategory.core_prism_transfer`: the two sides of a prism agree after a map to a
  prism.
* `HigherFusion.Reduction.SplitData.transformation`: the module transformation.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- Two sides of a prism agree after a map of all its edges to a prism whose sides agree. -/
theorem core_prism_transfer {P₁ Q₁ R₁ S₁ T₁ P₂ Q₂ R₂ S₂ T₂ : B}
    {a₁ : P₁ ⟶ Q₁} {c₁ : Q₁ ⟶ R₁} {d₁ : R₁ ⟶ T₁} {e₁ : P₁ ⟶ S₁} {h₁ : S₁ ⟶ T₁}
    {a₂ : P₂ ⟶ Q₂} {c₂ : Q₂ ⟶ R₂} {d₂ : R₂ ⟶ T₂} {e₂ : P₂ ⟶ S₂} {h₂ : S₂ ⟶ T₂}
    {p p' : P₁ ⟶ P₂} {q q' : Q₁ ⟶ Q₂} {r r' : R₁ ⟶ R₂} {s s' : S₁ ⟶ S₂} {t t' : T₁ ⟶ T₂}
    (ω : e₁ ≫ h₁ ≅ a₁ ≫ c₁ ≫ d₁) (ω' : e₂ ≫ h₂ ≅ a₂ ≫ c₂ ≫ d₂)
    (N : h₁ ≫ t ≅ s ≫ h₂) (Se : e₁ ≫ s ≅ p ≫ e₂) (Sd : d₁ ≫ t ≅ r ≫ d₂)
    (Sc : c₁ ≫ r ≅ q ≫ c₂) (Sa : p ≫ a₂ ≅ a₁ ≫ q)
    (N' : h₁ ≫ t' ≅ s' ≫ h₂) (Se' : e₁ ≫ s' ≅ p' ≫ e₂) (Sd' : d₁ ≫ t' ≅ r' ≫ d₂)
    (Sc' : c₁ ≫ r' ≅ q' ≫ c₂) (Sa' : p' ≫ a₂ ≅ a₁ ≫ q')
    (hφ : e₁ ◁ N'.inv ⊗≫ ω.hom ▷ t' ⊗≫ (a₁ ≫ c₁) ◁ Sd'.hom ⊗≫ a₁ ◁ Sc'.hom ▷ d₂ =
      𝟙 _ ⊗≫ Se'.hom ▷ h₂ ⊗≫ p' ◁ ω'.hom ⊗≫ Sa'.hom ▷ (c₂ ≫ d₂) ⊗≫ 𝟙 _)
    {gp : p ⟶ p'} {gq : q ⟶ q'} {gr : r ⟶ r'} {gs : s ⟶ s'} {gt : t ⟶ t'}
    (hN : SquareComm N N' gs gt) (hSe : SquareComm Se Se' gp gs) (hSd : SquareComm Sd Sd' gr gt)
    (hSc : SquareComm Sc Sc' gq gr) (hSa : LegsComm Sa Sa' gp gq) :
    (e₁ ◁ N.inv ⊗≫ ω.hom ▷ t ⊗≫ (a₁ ≫ c₁) ◁ Sd.hom ⊗≫ a₁ ◁ Sc.hom ▷ d₂) ≫
        a₁ ◁ gq ▷ c₂ ▷ d₂ =
      (𝟙 _ ⊗≫ Se.hom ▷ h₂ ⊗≫ p ◁ ω'.hom ⊗≫ Sa.hom ▷ (c₂ ≫ d₂) ⊗≫
        𝟙 (a₁ ≫ (q ≫ c₂) ≫ d₂)) ≫ a₁ ◁ gq ▷ c₂ ▷ d₂ := by
  have hN' : gs ▷ h₂ ≫ N'.inv = N.inv ≫ h₁ ◁ gt := by
    rw [Iso.comp_inv_eq, Category.assoc, hN]
    simp
  unfold SquareComm at hSe hSc hSd
  unfold LegsComm at hSa
  calc
    _ = e₁ ◁ N.inv ⊗≫ ω.hom ▷ t ⊗≫ (a₁ ≫ c₁) ◁ Sd.hom ⊗≫
          a₁ ◁ (Sc.hom ≫ gq ▷ c₂) ▷ d₂ := by bicategory
    _ = e₁ ◁ N.inv ⊗≫ ω.hom ▷ t ⊗≫ (a₁ ≫ c₁) ◁ (Sd.hom ≫ gr ▷ d₂) ⊗≫
          a₁ ◁ Sc'.hom ▷ d₂ := by rw [← hSc]; bicategory
    _ = e₁ ◁ N.inv ⊗≫ (ω.hom ▷ t ≫ (a₁ ≫ c₁ ≫ d₁) ◁ gt) ⊗≫ (a₁ ≫ c₁) ◁ Sd'.hom ⊗≫
          a₁ ◁ Sc'.hom ▷ d₂ := by rw [← hSd]; bicategory
    _ = 𝟙 _ ⊗≫ e₁ ◁ (N.inv ≫ h₁ ◁ gt) ⊗≫ ω.hom ▷ t' ⊗≫ (a₁ ≫ c₁) ◁ Sd'.hom ⊗≫
          a₁ ◁ Sc'.hom ▷ d₂ := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ e₁ ◁ gs ▷ h₂ ⊗≫ (e₁ ◁ N'.inv ⊗≫ ω.hom ▷ t' ⊗≫ (a₁ ≫ c₁) ◁ Sd'.hom ⊗≫
          a₁ ◁ Sc'.hom ▷ d₂) := by rw [← hN']; bicategory
    _ = 𝟙 _ ⊗≫ (e₁ ◁ gs ≫ Se'.hom) ▷ h₂ ⊗≫ p' ◁ ω'.hom ⊗≫
          Sa'.hom ▷ (c₂ ≫ d₂) ⊗≫ 𝟙 _ := by rw [hφ]; bicategory
    _ = 𝟙 _ ⊗≫ Se.hom ▷ h₂ ⊗≫ (gp ▷ (e₂ ≫ h₂) ≫ p' ◁ ω'.hom) ⊗≫
          Sa'.hom ▷ (c₂ ≫ d₂) ⊗≫ 𝟙 _ := by rw [hSe]; bicategory
    _ = 𝟙 _ ⊗≫ Se.hom ▷ h₂ ⊗≫ p ◁ ω'.hom ⊗≫
          (gp ▷ a₂ ≫ Sa'.hom) ▷ (c₂ ≫ d₂) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = _ := by rw [hSa]; bicategory

end CategoryTheory.Bicategory

namespace HigherFusion.Reduction.SplitData

open ModuleTwoFunctor ModuleTwoFunctorData ActionData

variable (k : Type w) [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  [∀ a b : N, Preadditive (a ⟶ b)] [∀ a b : N, Linear k (a ⟶ b)] [LocallyLinear k N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} [B.IsLinear k]
  {F G : ModuleTwoFunctor A B} {ι : Type*} [Fintype ι] {θ : ι → (F ⟶ G)}
  (S : SplitData fun j => (θ j).trans)

/-- The image of a 2-morphism under the action of an identity. -/
abbrev act₁ (c : C) {m m' : N} {x y : m ⟶ m'} (g : x ⟶ y) :
    B.actHom (𝟙 c) x ⟶ B.actHom (𝟙 c) y :=
  B.act.map₂ (f := 𝟙 c ×ₘ x) (g := 𝟙 c ×ₘ y) (𝟙 (𝟙 c) ×ₘ g)

omit [Fintype ι] [∀ a b : N, Preadditive (a ⟶ b)] [∀ a b : C, Preadditive (a ⟶ b)] in
/-- The action of an identity preserves composites. -/
theorem act₁_comp (c : C) {m m' : N} {x y z : m ⟶ m'} (g : x ⟶ y) (h : y ⟶ z) :
    act₁ (B := B) c (g ≫ h) = act₁ c g ≫ act₁ c h :=
  (congrArg (fun t : (𝟙 c : c ⟶ c) ⟶ 𝟙 c => B.act.map₂ (f := 𝟙 c ×ₘ x) (g := 𝟙 c ×ₘ z)
    (t ×ₘ (g ≫ h))) (Category.comp_id (𝟙 (𝟙 c))).symm).trans
    (B.act.map₂_comp (f := 𝟙 c ×ₘ x) (g := 𝟙 c ×ₘ y) (h := 𝟙 c ×ₘ z) (𝟙 (𝟙 c) ×ₘ g)
      (𝟙 (𝟙 c) ×ₘ h))

omit [Fintype ι] [∀ a b : N, Preadditive (a ⟶ b)] [∀ a b : C, Preadditive (a ⟶ b)] in
/-- The action of an identity preserves identities. -/
theorem act₁_id (c : C) {m m' : N} (x : m ⟶ m') :
    act₁ (B := B) c (𝟙 x) = 𝟙 (B.actHom (𝟙 c) x) :=
  B.act.map₂_id (𝟙 c ×ₘ x)

include k in
omit [LocallyLinear k N] [Fintype ι] in
/-- The action of an identity preserves finite sums. -/
theorem act₁_sum (c : C) {m m' : N} {x y : m ⟶ m'} (s : Finset ι) (g : ι → (x ⟶ y)) :
    act₁ (B := B) c (∑ j ∈ s, g j) = ∑ j ∈ s, act₁ (B := B) c (g j) :=
  map_sum (AddMonoidHom.mk' (fun t => B.actHom₂ (𝟙 (𝟙 c)) t)
    (actHom₂_add k B (𝟙 (𝟙 c)))) g s

include k in
omit [LocallyLinear k N] in
/-- The images present the image of the summand as a summand. -/
theorem act₁_sum_eq (c : C) (m : M) :
    ∑ j, act₁ (B := B) c (S.i j m) ≫ act₁ c (S.p j m) = 𝟙 (B.actHom (𝟙 c) (S.q m)) := by
  simp only [← act₁_comp, ← act₁_sum k, S.sum_eq, act₁_id]

include k in
/-- 2-morphisms into `(1 ▷ q) ≫ g` agree if they agree in all the components. -/
theorem act_hom_ext (c : C) (m : M) {y : N} (g : B.actObj c (G.obj m) ⟶ y)
    {z : B.actObj c (F.obj m) ⟶ y} {u v : z ⟶ B.actHom (𝟙 c) (S.q m) ≫ g}
    (h : ∀ j, u ≫ act₁ c (S.i j m) ▷ g = v ≫ act₁ c (S.i j m) ▷ g) : u = v := by
  have e : 𝟙 (B.actHom (𝟙 c) (S.q m) ≫ g) =
      ∑ j, act₁ c (S.i j m) ▷ g ≫ act₁ c (S.p j m) ▷ g := by
    simp only [← comp_whiskerRight, ← finset_sum_whiskerRight k, S.act₁_sum_eq k, id_whiskerRight]
  rw [← Category.comp_id u, ← Category.comp_id v, e, Preadditive.comp_sum, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [reassoc_of% (h j)]

include k in
/-- 2-morphisms into `((1 ▷ q) ≫ g) ≫ g'` agree if they agree in all the components. -/
theorem act_hom_ext₂ (c : C) (m : M) {y y' : N} (g : B.actObj c (G.obj m) ⟶ y) (g' : y ⟶ y')
    {z : B.actObj c (F.obj m) ⟶ y'} {u v : z ⟶ (B.actHom (𝟙 c) (S.q m) ≫ g) ≫ g'}
    (h : ∀ j, u ≫ act₁ c (S.i j m) ▷ g ▷ g' = v ≫ act₁ c (S.i j m) ▷ g ▷ g') : u = v := by
  rw [← cancel_mono (α_ _ g g').hom]
  refine S.act_hom_ext k c m (g ≫ g') fun j => ?_
  simp only [Category.assoc, ← associator_naturality_left, reassoc_of% (h j)]

variable (he : ∀ j l, Transformation.IsModuleModification (S.e j l))

/-- The comparison of the cut transformation. -/
def compHom (c : C) (m : M) :
    F.χApp c m ≫ S.q (A.actObj c m) ⟶ B.actHom (𝟙 c) (S.q m) ≫ G.χApp c m :=
  ∑ j, F.χApp c m ◁ S.i j (A.actObj c m) ≫ ((θ j).comparison c m).hom ≫
    act₁ c (S.p j m) ▷ G.χApp c m

/-- Its inverse. -/
def compInv (c : C) (m : M) :
    B.actHom (𝟙 c) (S.q m) ≫ G.χApp c m ⟶ F.χApp c m ≫ S.q (A.actObj c m) :=
  ∑ j, act₁ c (S.i j m) ▷ G.χApp c m ≫ ((θ j).comparison c m).inv ≫
    F.χApp c m ◁ S.p j (A.actObj c m)

include he

omit [LocallyLinear k N] [∀ a b : C, Preadditive (a ⟶ b)] in
/-- The matrix commutes with the comparisons. -/
theorem comparison_e (c : C) (m : M) (j l : ι) :
    F.χApp c m ◁ S.p j (A.actObj c m) ≫ F.χApp c m ◁ S.i l (A.actObj c m) ≫
        ((θ l).comparison c m).hom =
      ((θ j).comparison c m).hom ≫ act₁ c (S.p j m) ▷ G.χApp c m ≫
        act₁ c (S.i l m) ▷ G.χApp c m := by
  have := he j l c m
  simp only [S.e_app] at this
  simpa only [Bicategory.whiskerLeft_comp_assoc, ← comp_whiskerRight, ← act₁_comp] using this

include k in
omit [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [B.IsLinear k] in
/-- The comparison commutes with the maps into the components. -/
theorem compHom_i (c : C) (m : M) (l : ι) :
    S.compHom c m ≫ act₁ c (S.i l m) ▷ G.χApp c m =
      F.χApp c m ◁ S.i l (A.actObj c m) ≫ ((θ l).comparison c m).hom := by
  have h (j : ι) : (F.χApp c m ◁ S.i j (A.actObj c m) ≫ ((θ j).comparison c m).hom ≫
      act₁ c (S.p j m) ▷ G.χApp c m) ≫ act₁ c (S.i l m) ▷ G.χApp c m =
      F.χApp c m ◁ (S.i j (A.actObj c m) ≫ S.p j (A.actObj c m)) ≫
        F.χApp c m ◁ S.i l (A.actObj c m) ≫ ((θ l).comparison c m).hom := by
    simp only [Category.assoc, ← S.comparison_e he c m j l, Bicategory.whiskerLeft_comp_assoc]
  simp only [compHom, Preadditive.sum_comp, h]
  rw [← Preadditive.sum_comp, ← whiskerLeft_finset_sum k, S.sum_eq]
  simp

include k in
/-- The inverse comparison commutes with the maps into the components. -/
theorem compInv_i (c : C) (m : M) (l : ι) :
    S.compInv c m ≫ F.χApp c m ◁ S.i l (A.actObj c m) =
      act₁ c (S.i l m) ▷ G.χApp c m ≫ ((θ l).comparison c m).inv := by
  have h (j : ι) : (act₁ c (S.i j m) ▷ G.χApp c m ≫ ((θ j).comparison c m).inv ≫
      F.χApp c m ◁ S.p j (A.actObj c m)) ≫ F.χApp c m ◁ S.i l (A.actObj c m) =
      (act₁ c (S.i j m) ≫ act₁ c (S.p j m)) ▷ G.χApp c m ≫
        act₁ c (S.i l m) ▷ G.χApp c m ≫ ((θ l).comparison c m).inv := by
    rw [← cancel_mono ((θ l).comparison c m).hom]
    simp [S.comparison_e he c m j l]
  simp only [compInv, Preadditive.sum_comp, h]
  rw [← Preadditive.sum_comp, ← finset_sum_whiskerRight k, S.act₁_sum_eq k]
  simp

/-- The invertible comparison of the cut transformation. -/
def compIso (c : C) (m : M) :
    F.χApp c m ≫ S.q (A.actObj c m) ≅ B.actHom (𝟙 c) (S.q m) ≫ G.χApp c m where
  hom := S.compHom c m
  inv := S.compInv c m
  hom_inv_id := S.hom_ext'' k (F.χApp c m) fun l => by
    rw [Category.assoc, S.compInv_i k he, reassoc_of% (S.compHom_i k he c m l)]
    simp
  inv_hom_id := S.act_hom_ext k c m (G.χApp c m) fun l => by
    rw [Category.assoc, S.compHom_i k he, reassoc_of% (S.compInv_i k he c m l)]
    simp

/-- **The module transformation cut out by the data.** -/
def transformation : F ⟶ G where
  trans := S.trans k
  comparison c m := S.compIso k he c m
  comparison_naturality {c c' m m'} f x := S.act_hom_ext₂ k c m _ _ fun l => by
    have hi (a b : M) (z : a ⟶ b) : SquareComm (S.natIso k z) ((θ l).trans.naturality z)
        (S.i l a) (S.i l b) := (S.natHom_i k z l).symm
    have hq : SquareComm (B.actNat (idNat f) (S.natIso k x))
        (B.actNat (idNat f) ((θ l).trans.naturality x)) (act₁ c (S.i l m)) (act₁ c' (S.i l m')) :=
      B.actNat_squareComm₂ (idNat f) (hi _ _ x)
    have e₁ := ((hi _ _ (A.actHom f x)).whiskerLeft (F.χNat f x)).comp
      ((θ l).comparison_naturality f x)
    have e₂ : SquareComm _ _ (act₁ c (S.i l m) ▷ G.χApp c m) (act₁ c' (S.i l m') ▷ G.χApp c' m') :=
      hq.whiskerRight (G.χNat f x)
    unfold SquareComm at e₁ e₂
    rw [← S.compHom_i k he, ← S.compHom_i k he, Bicategory.whiskerLeft_comp_assoc, e₂,
      comp_whiskerRight] at e₁
    exact (Category.assoc _ _ _).trans (e₁.trans (Category.assoc _ _ _).symm)
  assoc_axiom a b m := by
    let ι' := Iso.refl (𝟙 a ≫ 𝟙 a)
    have e : 𝟙 (B.assocApp a b (F.obj m) ≫
        (B.actHom (𝟙 a) (B.actHom (𝟙 b) (S.q m)) ≫ B.actHom (𝟙 a) (G.χApp b m)) ≫
          G.χApp a (A.actObj b m)) =
        ∑ l, B.assocApp a b (F.obj m) ◁ act₁ a (act₁ b (S.i l m)) ▷
            B.actHom (𝟙 a) (G.χApp b m) ▷ G.χApp a (A.actObj b m) ≫
          B.assocApp a b (F.obj m) ◁ act₁ a (act₁ b (S.p l m)) ▷
            B.actHom (𝟙 a) (G.χApp b m) ▷ G.χApp a (A.actObj b m) := by
      simp only [← Bicategory.whiskerLeft_comp, ← comp_whiskerRight, ← act₁_comp,
        ← whiskerLeft_finset_sum k, ← finset_sum_whiskerRight k, ← act₁_sum k, S.sum_eq, act₁_id,
        id_whiskerRight, whiskerLeft_id]
    have key {z : _ ⟶ _} (u v : z ⟶ B.assocApp a b (F.obj m) ≫
        (B.actHom (𝟙 a) (B.actHom (𝟙 b) (S.q m)) ≫ B.actHom (𝟙 a) (G.χApp b m)) ≫
          G.χApp a (A.actObj b m))
        (h : ∀ l, u ≫ B.assocApp a b (F.obj m) ◁ act₁ a (act₁ b (S.i l m)) ▷
            B.actHom (𝟙 a) (G.χApp b m) ▷ G.χApp a (A.actObj b m) =
          v ≫ B.assocApp a b (F.obj m) ◁ act₁ a (act₁ b (S.i l m)) ▷
            B.actHom (𝟙 a) (G.χApp b m) ▷ G.χApp a (A.actObj b m)) : u = v := by
      rw [← Category.comp_id u, ← Category.comp_id v, e, Preadditive.comp_sum,
        Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [reassoc_of% (h l)]
    refine key _ _ fun l => ?_
    exact core_prism_transfer (F.ω a b m) (G.ω a b m)
      (S.natIso k (A.assocApp a b m)) (S.compIso k he (MC.tensorObj a b) m)
      (S.compIso k he a (A.actObj b m)) (B.actNat ι' (S.compIso k he b m))
      (B.assocIdNat a b (S.q m))
      ((θ l).trans.naturality (A.assocApp a b m)) ((θ l).comparison (MC.tensorObj a b) m)
      ((θ l).comparison a (A.actObj b m)) (B.actNat ι' ((θ l).comparison b m))
      (B.assocIdNat a b ((θ l).trans.app m)) ((θ l).assoc_axiom a b m)
      (S.natHom_i k _ l).symm (S.compHom_i k he _ m l).symm (S.compHom_i k he a _ l).symm
      (B.actNat_squareComm₂ ι' (S.compHom_i k he b m l).symm)
      (B.assocIdNat_legsComm a b (S.i l m))
  unit_axiom m := S.act_hom_ext₂ k _ m _ _ fun l => by
    let U := MC.tensorUnit.unit
    have hu : act₁ (B := B) U (S.i l m) ▷ B.unitApp (G.obj m) ≫
        (B.unitNat ((θ l).trans.app m)).hom =
        (B.unitNat (S.q m)).hom ≫ B.unitApp (F.obj m) ◁ S.i l m :=
      B.unit.hom.naturality_naturality (S.i l m)
    have hu' : (B.unitNat (S.q m)).inv ≫ act₁ (B := B) U (S.i l m) ▷ B.unitApp (G.obj m) =
        B.unitApp (F.obj m) ◁ S.i l m ≫ (B.unitNat ((θ l).trans.app m)).inv := by
      rw [Iso.inv_comp_eq, ← reassoc_of% hu, Iso.hom_inv_id, Category.comp_id]
    have aθ := (θ l).unit_axiom m
    calc
      _ = (F.γ m).hom ▷ S.q m ⊗≫ F.χApp U m ◁ (S.natIso k (A.unitApp m)).hom ⊗≫
          ((S.compHom U m) ≫ act₁ U (S.i l m) ▷ G.χApp U m) ▷ G.map (A.unitApp m) := by
        change ((F.γ m).hom ▷ S.q m ⊗≫ F.χApp U m ◁ (S.natIso k (A.unitApp m)).hom ⊗≫
          S.compHom U m ▷ G.map (A.unitApp m)) ≫ _ = _
        bicategory
      _ = (F.γ m).hom ▷ S.q m ⊗≫
          F.χApp U m ◁ (S.natHom (A.unitApp m) ≫ S.i l (A.actObj U m) ▷ G.map (A.unitApp m)) ⊗≫
          ((θ l).comparison U m).hom ▷ G.map (A.unitApp m) := by
        rw [S.compHom_i k he]
        change (F.γ m).hom ▷ S.q m ⊗≫ F.χApp U m ◁ S.natHom (A.unitApp m) ⊗≫ _ = _
        bicategory
      _ = 𝟙 _ ⊗≫ ((F.γ m).hom ▷ S.q m ≫
          (F.χApp U m ≫ F.map (A.unitApp m)) ◁ S.i l m) ⊗≫
          F.χApp U m ◁ ((θ l).trans.naturality (A.unitApp m)).hom ⊗≫
          ((θ l).comparison U m).hom ▷ G.map (A.unitApp m) := by
        rw [S.natHom_i k]; bicategory
      _ = 𝟙 _ ⊗≫ B.unitApp (F.obj m) ◁ S.i l m ⊗≫ ((F.γ m).hom ▷ (θ l).trans.app m ⊗≫
          F.χApp U m ◁ ((θ l).trans.naturality (A.unitApp m)).hom ⊗≫
          ((θ l).comparison U m).hom ▷ G.map (A.unitApp m)) := by
        rw [← whisker_exchange]; bicategory
      _ = (B.unitApp (F.obj m) ◁ S.i l m ≫ (B.unitNat ((θ l).trans.app m)).inv) ⊗≫
          B.actHom (𝟙 U) ((θ l).trans.app m) ◁ (G.γ m).hom ⊗≫ 𝟙 _ := by
        rw [aθ]; bicategory
      _ = (B.unitNat (S.q m)).inv ⊗≫ (act₁ (B := B) U (S.i l m) ▷ B.unitApp (G.obj m) ≫
          B.actHom (𝟙 U) ((θ l).trans.app m) ◁ (G.γ m).hom) ⊗≫ 𝟙 _ := by
        rw [← hu']; bicategory
      _ = _ := by
        rw [← whisker_exchange]
        change _ = ((B.unitNat (S.q m)).inv ⊗≫
          B.actHom (𝟙 U) (S.q m) ◁ (G.γ m).hom ⊗≫ 𝟙 _) ≫ _
        bicategory

/-- The module modification into a component. -/
def inclusion (j : ι) : S.transformation k he ⟶ θ j :=
  ⟨S.incl k j, fun c m => (S.compHom_i k he c m j).symm⟩

/-- The module modification out of a component. -/
def projection (j : ι) : θ j ⟶ S.transformation k he :=
  ⟨S.proj k j, fun c m => S.act_hom_ext k c m (G.χApp c m) fun l => by
    change (F.χApp c m ◁ S.p j (A.actObj c m) ≫ S.compHom c m) ≫ _ = _
    rw [Category.assoc, S.compHom_i k he, S.comparison_e he]
    exact (Category.assoc _ _ _).symm⟩

end HigherFusion.Reduction.SplitData
