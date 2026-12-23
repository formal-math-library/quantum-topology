import Canon.Lemmas.Links3.Proofs.Category.LocalModules
import Canon.Lemmas.TensorCat.LocalBridge.Pull
import Canon.TensorCat.LocalModule.Braided
import Canon.TensorCat.RightModule

/-!
# The braiding of local modules

Let `A` be a commutative algebra of a braided category `Q` in which idempotents split. In some
proofs the modules over `A` are direct summands of free modules, given by idempotents, and such a
summand is local when its idempotent absorbs the double braiding with `A`. This is the case exactly
when the underlying right module is local in the official sense (`isLocalModule_iff`).

When `Q` has coequalizers and the tensor product preserves them, the functor from the local modules
of the proofs to the official braided monoidal category of local modules is braided monoidal
(`map_braiding`). It is fully faithful, and over a separable algebra it is an equivalence
(`isEquivalence`). A map out of a summand `P` of the free module on `X` is determined by its values
on the generator `X`, and the comparison of the tensor products takes generators to generators.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj CategoryTheory.Idempotents CategoryTheory.Limits
open Canon Canon.CentralAlgebra Canon.ModuleCompletion TensorCat Published3.Links.LocalModules

noncomputable section

namespace Published3.Links.LocalModuleBraiding

variable {Q : Type u} [Category.{v} Q] [MonoidalCategory Q] [BraidedCategory Q] {A : Q} [MonObj A]

/-! ### Products of elements of free modules -/

variable (A) in
/-- The product of two free modules: the algebra of the first moves past the generator of the second
and is multiplied with the algebra of the second. -/
def mulFree (X Y : Q) : (X ⊗ A) ⊗ (Y ⊗ A) ⟶ (X ⊗ Y) ⊗ A :=
  (α_ (X ⊗ A) Y A).inv ≫ FreeMod.slide A X Y ▷ A ≫ FreeMod.act A (X ⊗ Y)

/-- The product of the generators is the generator. -/
theorem unit_mulFree (X Y : Q) :
    (FreeMod.unit A X ⊗ₘ FreeMod.unit A Y) ≫ mulFree A X Y = FreeMod.unit A (X ⊗ Y) := by
  have h : X ◁ FreeMod.unit A Y ≫ (α_ X Y A).inv = FreeMod.unit A (X ⊗ Y) := by
    simp only [FreeMod.unit]
    monoidal
  rw [mulFree, MonoidalCategory.tensorHom_def', Category.assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    FreeMod.unit_whiskerRight_slide, FreeMod.unit_whiskerRight_act, Category.comp_id, h]

/-- The product of free modules is linear in the second factor. -/
theorem mulFree_act (X Y : Q) :
    mulFree A X Y ▷ A ≫ FreeMod.act A (X ⊗ Y) =
      (α_ (X ⊗ A) (Y ⊗ A) A).hom ≫ (X ⊗ A) ◁ FreeMod.act A Y ≫ mulFree A X Y := by
  rw [mulFree, reassoc_of% FreeMod.whiskerLeft_act (A := A) (X ⊗ A) Y, Iso.hom_inv_id_assoc,
    comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    FreeMod.act_whiskerRight_act, FreeMod.act_naturality_assoc]

section Comm

variable [IsCommMonObj A]

/-- The algebra of the first factor may also be moved past the whole second factor. -/
theorem mulFree_eq (X Y : Q) :
    mulFree A X Y =
      FreeMod.slide A X (Y ⊗ A) ≫ (α_ X Y A).inv ▷ A ≫ FreeMod.act A (X ⊗ Y) :=
  (FreeMod.slide_tensor_self_act X Y).symm

/-- Acting on the first factor is moving the algebra past the second factor and acting there. -/
theorem mulFree_balanced (X Y : Q) :
    FreeMod.act A X ▷ (Y ⊗ A) ≫ mulFree A X Y =
      (α_ (X ⊗ A) A (Y ⊗ A)).hom ≫
        (X ⊗ A) ◁ ((β_ (Y ⊗ A) A).inv ≫ FreeMod.act A Y) ≫ mulFree A X Y := by
  have h : (α_ (X ⊗ A) A (Y ⊗ A)).hom ≫ (X ⊗ A) ◁ (β_ (Y ⊗ A) A).inv =
      FreeMod.slide A (X ⊗ A) (Y ⊗ A) ≫ (α_ (X ⊗ A) (Y ⊗ A) A).hom := by
    simp [FreeMod.slide]
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% h, ← mulFree_act, mulFree_eq,
    reassoc_of% FreeMod.act_whiskerRight_slide (A := A) X (Y ⊗ A), comp_whiskerRight,
    comp_whiskerRight, Category.assoc, Category.assoc, FreeMod.act_whiskerRight_act,
    FreeMod.act_naturality_assoc]

/-- The product of free modules is natural for module maps. -/
theorem mulFree_naturality {X X' Y Y' : FreeModule (centralOf A)} (f : X ⟶ X') (g : Y ⟶ Y') :
    (under f ⊗ₘ under g) ≫ mulFree A X'.of Y'.of = mulFree A X.of Y.of ≫ under (f ⊗ₘ g) := by
  have h1 : under f ▷ (Y.of ⊗ A) ≫ mulFree A X'.of Y.of =
      mulFree A X.of Y.of ≫ under (f ▷ Y) := by
    have h : FreeMod.slide A X.of Y.of ≫ under (f ▷ Y) =
        under f ▷ Y.of ≫ FreeMod.slide A X'.of Y.of := by
      change _ ≫ (FreeModule.swap (centralOf A) X.of Y.of).hom ≫ f.map ▷ Y.of ≫
        (FreeModule.swap (centralOf A) X'.of Y.of).inv = f.map ▷ Y.of ≫ _
      simp [FreeMod.slide, FreeModule.swap]
    have h' : under (f ▷ Y) ▷ A ≫ FreeMod.act A (X'.of ⊗ Y.of) =
        FreeMod.act A (X.of ⊗ Y.of) ≫ under (f ▷ Y) := map_act (f ▷ Y)
    rw [mulFree, mulFree, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, ← h,
      comp_whiskerRight_assoc, h', Category.assoc, Category.assoc]
  have h2 : (X'.of ⊗ A) ◁ under g ≫ mulFree A X'.of Y'.of =
      mulFree A X'.of Y.of ≫ under (X' ◁ g) := by
    have h : (α_ X'.of Y.of A).inv ≫ under (X' ◁ g) = X'.of ◁ under g ≫ (α_ X'.of Y'.of A).inv := by
      change _ ≫ (α_ X'.of Y.of A).hom ≫ X'.of ◁ g.map ≫ (α_ X'.of Y'.of A).inv = _
      simp [under]
    have h' : under (X' ◁ g) ▷ A ≫ FreeMod.act A (X'.of ⊗ Y'.of) =
        FreeMod.act A (X'.of ⊗ Y.of) ≫ under (X' ◁ g) := map_act (X' ◁ g)
    rw [mulFree_eq, mulFree_eq, FreeMod.whiskerLeft_slide_assoc, ← comp_whiskerRight_assoc, ← h,
      comp_whiskerRight_assoc, h', Category.assoc, Category.assoc]
  have h3 : under (f ⊗ₘ g) = under (f ▷ Y) ≫ under (X' ◁ g) := by
    rw [MonoidalCategory.tensorHom_def]
    rfl
  rw [MonoidalCategory.tensorHom_def, Category.assoc, h2, reassoc_of% h1, h3]

end Comm

/-! ### Summands of free modules -/

variable [IsIdempotentComplete Q]

/-- The underlying right module of a direct summand of a free module. -/
def rightModule (P : ModuleCompletion (centralOf A)) : TensorCat.RightMod A where
  X := underlying P
  act := act P
  act_one := act_one P
  act_mul := act_mul P

/-- The map from the generator of a free module to a direct summand. -/
def gen (P : ModuleCompletion (centralOf A)) : P.X.of ⟶ underlying P :=
  FreeMod.unit A P.X.of ≫ π P

/-- The generator generates. -/
@[reassoc]
theorem gen_act (P : ModuleCompletion (centralOf A)) : gen P ▷ A ≫ act P = π P := by
  rw [gen, comp_whiskerRight, Category.assoc, ← act_π, FreeMod.unit_whiskerRight_act_assoc]

/-- A map of direct summands on the generator. -/
theorem gen_mapHom {P R : ModuleCompletion (centralOf A)} (f : P ⟶ R) :
    gen P ≫ mapHom f = FreeMod.unit A P.X.of ≫ under f.f ≫ π R := by
  rw [gen, Category.assoc, π_mapHom]

/-- A map out of a direct summand is determined by the generator. -/
theorem π_comp {P : ModuleCompletion (centralOf A)} {K : TensorCat.LocalMod A}
    {f : underlying P ⟶ K.X} (hf : act P ≫ f = f ▷ A ≫ K.act) :
    π P ≫ f = (gen P ≫ f) ▷ A ≫ K.act := by
  rw [← gen_act, comp_whiskerRight, Category.assoc, Category.assoc, hf]

/-- A map from the generator extends to a module map. -/
theorem act_extend (P : ModuleCompletion (centralOf A)) {K : TensorCat.LocalMod A}
    (g : P.X.of ⟶ K.X) :
    act P ≫ ι P ≫ g ▷ A ≫ K.act = (ι P ≫ g ▷ A ≫ K.act) ▷ A ≫ K.act := by
  have h : FreeMod.act A P.X.of ≫ g ▷ A ≫ K.act = (g ▷ A ≫ K.act) ▷ A ≫ K.act := by
    rw [← FreeMod.act_naturality_assoc, comp_whiskerRight, Category.assoc]
    congr 1
    rw [FreeMod.act, Category.assoc, K.act_mul, Iso.hom_inv_id_assoc]
  rw [act_ι_assoc, h, comp_whiskerRight (ι P), Category.assoc]

variable [IsCommMonObj A]

/-- A direct summand of a free module is a local module of the proofs exactly when its underlying
right module is local. -/
theorem isLocalModule_iff (P : ModuleCompletion (centralOf A)) :
    Canon.isLocalModule A P ↔ TensorCat.RightMod.isLocal A (rightModule P) := by
  refine (absorbsMonodromy_iff P).trans ?_
  rw [monodromy, Category.assoc]
  rfl

/-- The underlying local module of a local summand of a free module. -/
abbrev toLocal (P : Canon.LocalModules A) : TensorCat.LocalMod A where
  X := underlying P.obj
  act := act P.obj
  act_one := act_one P.obj
  act_mul := act_mul P.obj
  act_local := (isLocalModule_iff P.obj).1 P.property

/-- Maps out of a direct summand that agree on the generator are equal. -/
theorem gen_hom_ext {P : Canon.LocalModules A} {K : TensorCat.LocalMod A}
    {f g : toLocal P ⟶ K} (h : gen P.obj ≫ f.1 = gen P.obj ≫ g.1) : f = g := by
  have h' : π P.obj ≫ f.1 = π P.obj ≫ g.1 :=
    (π_comp f.2).trans ((congrArg (· ▷ A ≫ K.act) h).trans (π_comp g.2).symm)
  have : Epi (π P.obj) := (SplitEpi.mk (ι P.obj) (ι_π P.obj)).epi
  exact LocalMod.hom_ext ((cancel_epi (π P.obj)).1 h')

/-- The product of two direct summands. -/
def mul (P R : ModuleCompletion (centralOf A)) :
    underlying P ⊗ underlying R ⟶ underlying (P ⊗ R) :=
  (ι P ⊗ₘ ι R) ≫ mulFree A P.X.of R.X.of ≫ π (P ⊗ R)

/-- The product of two direct summands and the projections. -/
@[reassoc]
theorem π_mul (P R : ModuleCompletion (centralOf A)) :
    (π P ⊗ₘ π R) ≫ mul P R = mulFree A P.X.of R.X.of ≫ π (P ⊗ R) := by
  have h : under (P.p ⊗ₘ R.p) ≫ π (P ⊗ R) = π (P ⊗ R) := by
    have h' : π (P ⊗ R) ≫ ι (P ⊗ R) = under (P.p ⊗ₘ R.p) := π_ι (P ⊗ R)
    rw [← h', Category.assoc, ι_π, Category.comp_id]
  rw [mul, tensorHom_comp_tensorHom_assoc, π_ι, π_ι, ← Category.assoc, mulFree_naturality,
    Category.assoc, h]

/-- The product of the generators is the generator. -/
@[reassoc]
theorem gen_mul (P R : ModuleCompletion (centralOf A)) :
    (gen P ⊗ₘ gen R) ≫ mul P R = gen (P ⊗ R) := by
  rw [gen, gen, ← tensorHom_comp_tensorHom, Category.assoc, π_mul, ← Category.assoc, unit_mulFree]
  rfl

/-- The product is linear in the second factor. -/
theorem mul_act (P R : ModuleCompletion (centralOf A)) :
    mul P R ▷ A ≫ act (P ⊗ R) =
      (α_ (underlying P) (underlying R) A).hom ≫ underlying P ◁ act R ≫ mul P R := by
  have h : FreeMod.act A (P.X.of ⊗ R.X.of) ≫ π (P ⊗ R) = π (P ⊗ R) ▷ A ≫ act (P ⊗ R) :=
    act_π (P ⊗ R)
  have h1 : (ι P ⊗ₘ ι R) ▷ A ≫ (α_ (P.X.of ⊗ A) (R.X.of ⊗ A) A).hom =
      (α_ (underlying P) (underlying R) A).hom ≫ (ι P ⊗ₘ (ι R ▷ A)) := by
    rw [← tensorHom_id, associator_naturality, tensorHom_id]
  have h2 : underlying P ◁ act R ≫ (ι P ⊗ₘ ι R) =
      (ι P ⊗ₘ (ι R ▷ A)) ≫ (P.X.of ⊗ A) ◁ FreeMod.act A R.X.of := by
    rw [whiskerLeft_comp_tensorHom, tensorHom_comp_whiskerLeft, act_ι]
  rw [mul, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, ← h,
    reassoc_of% mulFree_act (A := A) P.X.of R.X.of, reassoc_of% h1, reassoc_of% h2]

/-- The product does not see on which of its factors the algebra acts. -/
theorem mul_balanced (P R : Canon.LocalModules A) : act P.obj ▷ underlying R.obj ≫ mul P.obj R.obj =
    (α_ (underlying P.obj) A (underlying R.obj)).hom ≫
      underlying P.obj ◁ ((β_ A (underlying R.obj)).hom ≫ act R.obj) ≫ mul P.obj R.obj := by
  have h : (β_ A (underlying R.obj)).hom ≫ act R.obj =
      (β_ (underlying R.obj) A).inv ≫ act R.obj :=
    LocalMod.lact_eq_inv (toLocal R)
  have h1 : act P.obj ▷ underlying R.obj ≫ (ι P.obj ⊗ₘ ι R.obj) =
      ((ι P.obj ▷ A) ⊗ₘ ι R.obj) ≫ FreeMod.act A P.obj.X.of ▷ (R.obj.X.of ⊗ A) := by
    rw [whiskerRight_comp_tensorHom, tensorHom_comp_whiskerRight, act_ι]
  have h2 : underlying P.obj ◁ ((β_ (underlying R.obj) A).inv ≫ act R.obj) ≫
      (ι P.obj ⊗ₘ ι R.obj) = (ι P.obj ⊗ₘ (A ◁ ι R.obj)) ≫
        (P.obj.X.of ⊗ A) ◁ ((β_ (R.obj.X.of ⊗ A) A).inv ≫ FreeMod.act A R.obj.X.of) := by
    rw [whiskerLeft_comp_tensorHom, tensorHom_comp_whiskerLeft, Category.assoc, act_ι,
      BraidedCategory.braiding_inv_naturality_right_assoc]
  have h3 : ((ι P.obj ▷ A) ⊗ₘ ι R.obj) ≫ (α_ (P.obj.X.of ⊗ A) A (R.obj.X.of ⊗ A)).hom =
      (α_ (underlying P.obj) A (underlying R.obj)).hom ≫ (ι P.obj ⊗ₘ (A ◁ ι R.obj)) := by
    rw [← tensorHom_id, associator_naturality, id_tensorHom]
  rw [h, mul, reassoc_of% h1, reassoc_of% mulFree_balanced (A := A) P.obj.X.of R.obj.X.of,
    reassoc_of% h2, reassoc_of% h3]

variable (A) in
/-- The unit of the tensor product of the proofs. -/
abbrev one : ModuleCompletion (centralOf A) :=
  𝟙_ (ModuleCompletion (centralOf A))

variable (A) in
/-- The projection to the unit of the tensor product of the proofs. -/
def oneπ : 𝟙_ Q ⊗ A ⟶ underlying (one A) := π (one A)

variable (A) in
/-- The inclusion of the unit of the tensor product of the proofs. -/
def oneι : underlying (one A) ⟶ 𝟙_ Q ⊗ A := ι (one A)

/-- The unit is a summand with the identity as idempotent. -/
@[reassoc (attr := simp)]
theorem oneπ_ι : oneπ A ≫ oneι A = 𝟙 (𝟙_ Q ⊗ A) := π_ι (one A)

/-- The unit is a summand with the identity as idempotent. -/
@[reassoc (attr := simp)]
theorem oneι_π : oneι A ≫ oneπ A = 𝟙 (underlying (one A)) := ι_π (one A)

variable (A) in
/-- The object underlying the unit of the tensor product of the proofs is the algebra. -/
def unitObjIso : A ≅ underlying (one A) where
  hom := (λ_ A).inv ≫ oneπ A
  inv := oneι A ≫ (λ_ A).hom

/-- It is a module map. -/
theorem mul_unitObjIso : μ[A] ≫ (unitObjIso A).hom = (unitObjIso A).hom ▷ A ≫ act (one A) := by
  have h : FreeMod.act A (𝟙_ Q) ≫ oneπ A = oneπ A ▷ A ≫ act (one A) := act_π (one A)
  rw [unitObjIso, comp_whiskerRight, Category.assoc, ← h, FreeMod.act]
  simp

/-- The unit of the algebra is the generator. -/
theorem one_unitObjIso : η[A] ≫ (unitObjIso A).hom = gen (one A) := by
  change η[A] ≫ (λ_ A).inv ≫ oneπ A = ((ρ_ (𝟙_ Q)).inv ≫ 𝟙_ Q ◁ η[A]) ≫ oneπ A
  rw [leftUnitor_inv_naturality_assoc, unitors_inv_equal, Category.assoc]

/-- The product of direct summands is natural. -/
theorem mul_naturality {P P' R R' : ModuleCompletion (centralOf A)} (f : P ⟶ P') (g : R ⟶ R') :
    (mapHom f ⊗ₘ mapHom g) ≫ mul P' R' = mul P R ≫ mapHom (f ⊗ₘ g) := by
  have h1 : (π P ⊗ₘ π R) ≫ (mapHom f ⊗ₘ mapHom g) ≫ mul P' R' =
      (π P ⊗ₘ π R) ≫ mul P R ≫ mapHom (f ⊗ₘ g) := by
    have h : π (P ⊗ R) ≫ mapHom (f ⊗ₘ g) = under (f.f ⊗ₘ g.f) ≫ π (P' ⊗ R') := π_mapHom (f ⊗ₘ g)
    rw [tensorHom_comp_tensorHom_assoc, π_mapHom, π_mapHom, ← tensorHom_comp_tensorHom_assoc, π_mul,
      π_mul_assoc, h, ← Category.assoc, mulFree_naturality, Category.assoc]
  have h2 : (ι P ⊗ₘ ι R) ≫ (π P ⊗ₘ π R) = 𝟙 _ := by simp
  have h3 := congrArg ((ι P ⊗ₘ ι R) ≫ ·) h1
  simpa only [reassoc_of% h2] using h3

/-- A map of local modules of the proofs, as a map of the underlying local modules. -/
def toLocalMap {P R : Canon.LocalModules A} (f : P ⟶ R) : toLocal P ⟶ toLocal R :=
  ⟨mapHom f.hom, act_mapHom f.hom⟩

/-- The map of an identity. -/
theorem toLocalMap_id (P : Canon.LocalModules A) : toLocalMap (𝟙 P) = 𝟙 (toLocal P) :=
  LocalMod.hom_ext mapHom_id

/-- A map of local modules on the generator. -/
theorem gen_map {P R : Canon.LocalModules A} (f : P ⟶ R) (a : P.obj.X.of ⟶ R.obj.X.of)
    (h : under f.hom.f = a ▷ A ≫ under R.obj.p) :
    gen P.obj ≫ (toLocalMap f).1 = a ≫ gen R.obj := by
  change gen P.obj ≫ mapHom f.hom = a ≫ gen R.obj
  rw [gen_mapHom, h, ← π_ι, Category.assoc, Category.assoc, ι_π, Category.comp_id, gen,
    ← FreeMod.unit_naturality_assoc]

variable (A) in
/-- The underlying local module of a local summand of a free module, as a functor to the official
category of local modules. -/
def functor : Canon.LocalModules A ⥤ TensorCat.LocalMod A where
  obj := toLocal
  map := toLocalMap
  map_id := toLocalMap_id
  map_comp f g := LocalMod.hom_ext (mapHom_comp f.hom g.hom)

variable (A) in
/-- The functor is fully faithful. -/
def fullyFaithful : (functor A).FullyFaithful where
  preimage {P R} f := ObjectProperty.homMk (ofMapHom (P := P.obj) (R := R.obj) f.1 f.2)
  map_preimage {P R} f := LocalMod.hom_ext (mapHom_ofMapHom (P := P.obj) (R := R.obj) f.1 f.2)
  preimage_map {P R} f := by
    ext
    exact π_mapHom_ι f.hom

/-- Over a separable algebra every local module comes from a summand of a free module. -/
theorem essSurj (hA : IsSeparableAlgebra A) : (functor A).EssSurj where
  mem_essImage M := by
    let N : CategoryTheory.LocalMod A := ⟨ofRight M.act M.act_one M.act_mul,
      (localModules_iff _).2 <| by
        rw [rightAct_ofRight]
        exact (Category.assoc _ _ _).trans M.act_local⟩
    obtain ⟨P, ⟨e⟩⟩ := (LocalModules.essSurj hA).mem_essImage N
    have h : act P.obj ≫ e.hom.hom.hom = e.hom.hom.hom ▷ A ≫ M.act := by
      have h := rightAct_hom (M := toMod P.obj) (N := N.obj) e.hom.hom
      rwa [rightAct_toMod, rightAct_ofRight] at h
    exact ⟨P, ⟨LocalMod.isoMk (M := toLocal P) (N := M)
      { hom := e.hom.hom.hom
        inv := e.inv.hom.hom
        hom_inv_id := congrArg (fun f => f.hom.hom) e.hom_inv_id
        inv_hom_id := congrArg (fun f => f.hom.hom) e.inv_hom_id } h⟩⟩

/-- **Local modules.** Over a separable algebra the local modules of the proofs are the official
ones. -/
theorem isEquivalence (hA : IsSeparableAlgebra A) : (functor A).IsEquivalence where
  full := (fullyFaithful A).full
  faithful := (fullyFaithful A).faithful
  essSurj := essSurj hA

/-! ### Tensor products -/

variable [HasCoequalizers Q] [∀ X : Q, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Q, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The projection to the official tensor product of two direct summands. -/
def proj (P R : Canon.LocalModules A) : underlying P.obj ⊗ underlying R.obj ⟶
    (toLocal P ⊗ toLocal R).X :=
  LocalMod.tensorπ (toLocal P) (toLocal R)

/-- The official tensor product of two direct summands is generated by the two generators. -/
theorem π_proj (P R : Canon.LocalModules A) :
    (π P.obj ⊗ₘ π R.obj) ≫ proj P R = mulFree A P.obj.X.of R.obj.X.of ≫
      ((gen P.obj ⊗ₘ gen R.obj) ≫ proj P R) ▷ A ≫
        (toLocal P ⊗ toLocal R).act := by
  have h := LocalMod.pull_tensorHom (toLocal P) (toLocal R)
    (FreeMod.counit A P.obj.X.of) (FreeMod.counit A R.obj.X.of) (gen P.obj) (gen R.obj)
  have h1 (S : Canon.LocalModules A) : LocalMod.pull (toLocal S)
      (FreeMod.counit A S.obj.X.of) (gen S.obj) = π S.obj :=
    (Category.id_comp _).trans (gen_act S.obj)
  have h2 : (FreeMod.counit A P.obj.X.of ⊗ₘ FreeMod.counit A R.obj.X.of).hom =
      mulFree A P.obj.X.of R.obj.X.of := by
    rw [mulFree_eq]
    change (𝟙 (P.obj.X.of ⊗ A) ▷ (R.obj.X.of ⊗ A) ≫ FreeMod.slide A P.obj.X.of _) ≫
      (P.obj.X.of ◁ 𝟙 (R.obj.X.of ⊗ A) ≫ (α_ P.obj.X.of R.obj.X.of A).inv) ▷ A ≫
        FreeMod.act A (P.obj.X.of ⊗ R.obj.X.of) = _
    simp
  rw [h1, h1, LocalMod.pull_def, h2] at h
  exact h.symm

/-- Maps out of the official tensor product of two direct summands that agree on the generators are
equal. -/
theorem tensor_hom_ext {P R : Canon.LocalModules A} {K : TensorCat.LocalMod A}
    {f g : toLocal P ⊗ toLocal R ⟶ K}
    (h : (gen P.obj ⊗ₘ gen R.obj) ≫ proj P R ≫ f.1 = (gen P.obj ⊗ₘ gen R.obj) ≫ proj P R ≫ g.1) :
    f = g := by
  have key (f : toLocal P ⊗ toLocal R ⟶ K) :
      (π P.obj ⊗ₘ π R.obj) ≫ proj P R ≫ f.1 = mulFree A P.obj.X.of R.obj.X.of ≫
        ((gen P.obj ⊗ₘ gen R.obj) ≫ proj P R ≫ f.1) ▷ A ≫ K.act := by
    have hf := f.2
    rw [← Category.assoc, π_proj, ← Category.assoc (gen P.obj ⊗ₘ gen R.obj), comp_whiskerRight,
      Category.assoc, Category.assoc, Category.assoc, hf]
    simp
  have h1 : (π P.obj ⊗ₘ π R.obj) ≫ proj P R ≫ f.1 = (π P.obj ⊗ₘ π R.obj) ≫ proj P R ≫ g.1 := by
    rw [key, key, h]
  have h2 : (ι P.obj ⊗ₘ ι R.obj) ≫ (π P.obj ⊗ₘ π R.obj) = 𝟙 _ := by simp
  have h3 := congrArg ((ι P.obj ⊗ₘ ι R.obj) ≫ ·) h1
  simp only [reassoc_of% h2] at h3
  exact LocalMod.hom_ext ((cancel_epi (LocalMod.tensorπ _ _)).1 h3)

/-- The map out of the official tensor product of two direct summands given by their product. -/
def desc (P R : Canon.LocalModules A) :
    (toLocal P ⊗ toLocal R).X ⟶ underlying (P.obj ⊗ R.obj) :=
  LocalMod.tensorDesc (M := toLocal P) (N := toLocal R) (mul P.obj R.obj)
    (mul_balanced P R)

/-- It is the product on products. -/
@[reassoc]
theorem proj_desc (P R : Canon.LocalModules A) : proj P R ≫ desc P R = mul P.obj R.obj :=
  LocalMod.tensorπ_desc (M := toLocal P) (N := toLocal R) (mul P.obj R.obj)
    (mul_balanced P R)

/-- It is a module map. -/
theorem act_desc (P R : Canon.LocalModules A) :
    (toLocal P ⊗ toLocal R).act ≫ desc P R =
      desc P R ▷ A ≫ act (P.obj ⊗ R.obj) := by
  have h : proj P R ▷ A ≫ (toLocal P ⊗ toLocal R).act =
      (α_ _ _ A).hom ≫ underlying P.obj ◁ act R.obj ≫ proj P R := LocalMod.tensorπ_act _ _
  have : Epi (proj P R ▷ A) := LocalMod.epi_tensorπ_whiskerRight _ _ A
  rw [← cancel_epi (proj P R ▷ A), reassoc_of% h, proj_desc, ← comp_whiskerRight_assoc, proj_desc,
    mul_act]

/-- The comparison of the official tensor product with that of the proofs. -/
def tensorComparison (P R : Canon.LocalModules A) :
    toLocal P ⊗ toLocal R ⟶ toLocal (P ⊗ R) :=
  ⟨desc P R, act_desc P R⟩

/-- The comparison on generators. -/
theorem gen_tensorComparison (P R : Canon.LocalModules A) :
    (gen P.obj ⊗ₘ gen R.obj) ≫ proj P R ≫ (tensorComparison P R).1 = gen (P.obj ⊗ R.obj) :=
  (congrArg ((gen P.obj ⊗ₘ gen R.obj) ≫ ·) (proj_desc P R)).trans (gen_mul P.obj R.obj)

/-- The inverse of the comparison. -/
def tensorComparisonInv (P R : Canon.LocalModules A) :
    toLocal (P ⊗ R) ⟶ toLocal P ⊗ toLocal R :=
  ⟨ι (P.obj ⊗ R.obj) ≫ ((gen P.obj ⊗ₘ gen R.obj) ≫ proj P R) ▷ A ≫
      (toLocal P ⊗ toLocal R).act,
    act_extend (P.obj ⊗ R.obj) ((gen P.obj ⊗ₘ gen R.obj) ≫ proj P R)⟩

/-- The inverse on the generator. -/
theorem gen_tensorComparisonInv (P R : Canon.LocalModules A) :
    gen (P.obj ⊗ R.obj) ≫ (tensorComparisonInv P R).1 = (gen P.obj ⊗ₘ gen R.obj) ≫ proj P R := by
  change gen (P.obj ⊗ R.obj) ≫ ι (P.obj ⊗ R.obj) ≫ ((gen P.obj ⊗ₘ gen R.obj) ≫ proj P R) ▷ A ≫
    (toLocal P ⊗ toLocal R).act = _
  have h1 : π (P.obj ⊗ R.obj) ≫ ι (P.obj ⊗ R.obj) = under (P.obj.p ⊗ₘ R.obj.p) :=
    π_ι (P.obj ⊗ R.obj)
  have h2 := π_proj P R
  have h3 : FreeMod.unit A (P.obj ⊗ R.obj).X.of =
      (FreeMod.unit A P.obj.X.of ⊗ₘ FreeMod.unit A R.obj.X.of) ≫ mulFree A _ _ :=
    (unit_mulFree _ _).symm
  rw [gen, Category.assoc, reassoc_of% h1, h3, Category.assoc,
    ← reassoc_of% mulFree_naturality P.obj.p R.obj.p, ← h2, ← π_ι, ← π_ι]
  simp [gen]

/-- The comparison is an isomorphism. -/
def tensorIso (P R : Canon.LocalModules A) :
    toLocal P ⊗ toLocal R ≅ toLocal (P ⊗ R) where
  hom := tensorComparison P R
  inv := tensorComparisonInv P R
  hom_inv_id := tensor_hom_ext <| by
    have h := gen_tensorComparison P R
    have h' := gen_tensorComparisonInv P R
    change (gen P.obj ⊗ₘ gen R.obj) ≫ proj P R ≫ (tensorComparison P R).1 ≫
      (tensorComparisonInv P R).1 = (gen P.obj ⊗ₘ gen R.obj) ≫ proj P R ≫ 𝟙 _
    rw [reassoc_of% h, h', Category.comp_id]
  inv_hom_id := gen_hom_ext <| by
    have h := gen_tensorComparison P R
    have h' := gen_tensorComparisonInv P R
    change gen (P.obj ⊗ R.obj) ≫ (tensorComparisonInv P R).1 ≫ (tensorComparison P R).1 =
      gen (P.obj ⊗ R.obj) ≫ 𝟙 _
    rw [reassoc_of% h', h, Category.comp_id]

/-- The algebra is the unit of the tensor product of the proofs. -/
def unitIso : 𝟙_ (TensorCat.LocalMod A) ≅ toLocal (𝟙_ (Canon.LocalModules A)) :=
  LocalMod.isoMk (M := LocalMod.unit A) (N := toLocal (𝟙_ (Canon.LocalModules A))) (unitObjIso A)
    (mul_unitObjIso (A := A))

/-- The comparison is natural. -/
theorem tensorComparison_naturality {P P' R R' : Canon.LocalModules A} (f : P ⟶ P') (g : R ⟶ R') :
    (toLocalMap f ⊗ₘ toLocalMap g) ≫ tensorComparison P' R' =
      tensorComparison P R ≫ toLocalMap (f ⊗ₘ g) := by
  have h : proj P R ≫ (toLocalMap f ⊗ₘ toLocalMap g).1 =
      (mapHom f.hom ⊗ₘ mapHom g.hom) ≫ proj P' R' := LocalMod.tensorπ_tensorHom _ _
  have h' : (mapHom f.hom ⊗ₘ mapHom g.hom) ≫ mul P'.obj R'.obj =
      mul P.obj R.obj ≫ mapHom (f ⊗ₘ g).hom := mul_naturality f.hom g.hom
  have : Epi (proj P R) := LocalMod.epi_tensorπ _ _
  refine LocalMod.hom_ext ((cancel_epi (proj P R)).1 ?_)
  change proj P R ≫ (toLocalMap f ⊗ₘ toLocalMap g).1 ≫ desc P' R' =
    proj P R ≫ desc P R ≫ mapHom (f ⊗ₘ g).hom
  rw [reassoc_of% h, proj_desc, h', proj_desc_assoc]

/-- Maps out of the official tensor product of three direct summands that agree on the generators
are equal. -/
theorem triple_hom_ext {P R S : Canon.LocalModules A} {K : TensorCat.LocalMod A}
    {f g : (toLocal P ⊗ toLocal R) ⊗ toLocal S ⟶ K}
    (h : (((gen P.obj ⊗ₘ gen R.obj) ≫ proj P R) ⊗ₘ gen S.obj) ≫
        LocalMod.tensorπ (toLocal P ⊗ toLocal R) (toLocal S) ≫ f.1 =
      (((gen P.obj ⊗ₘ gen R.obj) ≫ proj P R) ⊗ₘ gen S.obj) ≫
        LocalMod.tensorπ (toLocal P ⊗ toLocal R) (toLocal S) ≫ g.1) : f = g := by
  have key (f : (toLocal P ⊗ toLocal R) ⊗ toLocal S ⟶ K) :
      (gen (P ⊗ R).obj ⊗ₘ gen S.obj) ≫ proj (P ⊗ R) S ≫ ((tensorIso P R).inv ▷ toLocal S ≫ f).1 =
        (((gen P.obj ⊗ₘ gen R.obj) ≫ proj P R) ⊗ₘ gen S.obj) ≫
          LocalMod.tensorπ (toLocal P ⊗ toLocal R) (toLocal S) ≫ f.1 := by
    have h1 : proj (P ⊗ R) S ≫ ((tensorIso P R).inv ▷ toLocal S).1 =
        (tensorComparisonInv P R).1 ▷ underlying S.obj ≫
          LocalMod.tensorπ (toLocal P ⊗ toLocal R) (toLocal S) := LocalMod.tensorπ_whiskerRight _ _
    have h2 : gen (P ⊗ R).obj ≫ (tensorComparisonInv P R).1 =
        (gen P.obj ⊗ₘ gen R.obj) ≫ proj P R := gen_tensorComparisonInv P R
    rw [LocalMod.comp_val, reassoc_of% h1, tensorHom_comp_whiskerRight_assoc, h2]
  rw [← cancel_epi ((tensorIso P R).inv ▷ toLocal S)]
  exact tensor_hom_ext ((key f).trans (h.trans (key g).symm))

/-- The comparison is compatible with the associators. -/
theorem tensorComparison_assoc (P R S : Canon.LocalModules A) :
    tensorComparison P R ▷ toLocal S ≫ tensorComparison (P ⊗ R) S ≫ toLocalMap (α_ P R S).hom =
      (α_ (toLocal P) (toLocal R) (toLocal S)).hom ≫
        toLocal P ◁ tensorComparison R S ≫ tensorComparison P (R ⊗ S) := by
  refine triple_hom_ext ?_
  have hα : gen ((P ⊗ R) ⊗ S).obj ≫ (toLocalMap (α_ P R S).hom).1 =
      (α_ P.obj.X.of R.obj.X.of S.obj.X.of).hom ≫ gen (P ⊗ R ⊗ S).obj := by
    refine gen_map _ _ ?_
    have h : (α_ P R S).hom.hom.f = (α_ P.obj.X R.obj.X S.obj.X).hom ≫ (P ⊗ R ⊗ S).obj.p :=
      associator_naturality P.obj.p R.obj.p S.obj.p
    rw [h]
    rfl
  have h1 : LocalMod.tensorπ (toLocal P ⊗ toLocal R) (toLocal S) ≫
      (tensorComparison P R ▷ toLocal S).1 =
        (tensorComparison P R).1 ▷ underlying S.obj ≫ proj (P ⊗ R) S :=
    LocalMod.tensorπ_whiskerRight _ _
  have h2 : LocalMod.tensorπ (toLocal P) (toLocal R ⊗ toLocal S) ≫
      (toLocal P ◁ tensorComparison R S).1 =
        underlying P.obj ◁ (tensorComparison R S).1 ≫ proj P (R ⊗ S) :=
    LocalMod.tensorπ_whiskerLeft _ _
  have h3 : proj P R ▷ underlying S.obj ≫ LocalMod.tensorπ (toLocal P ⊗ toLocal R) (toLocal S) ≫
      (α_ (toLocal P) (toLocal R) (toLocal S)).hom.1 = (α_ _ _ _).hom ≫
        underlying P.obj ◁ proj R S ≫ LocalMod.tensorπ (toLocal P) (toLocal R ⊗ toLocal S) :=
    LocalMod.tensorπ_associator (toLocal P) (toLocal R) (toLocal S)
  have e1 := gen_tensorComparison P R
  have e2 := gen_tensorComparison R S
  have e3 : (gen (P.obj ⊗ R.obj) ⊗ₘ gen S.obj) ≫ proj (P ⊗ R) S ≫ (tensorComparison (P ⊗ R) S).1 =
    gen ((P ⊗ R) ⊗ S).obj := gen_tensorComparison (P ⊗ R) S
  have e4 : (gen P.obj ⊗ₘ gen (R.obj ⊗ S.obj)) ≫ proj P (R ⊗ S) ≫ (tensorComparison P (R ⊗ S)).1 =
    gen (P ⊗ R ⊗ S).obj := gen_tensorComparison P (R ⊗ S)
  have hl : (((gen P.obj ⊗ₘ gen R.obj) ≫ proj P R) ⊗ₘ gen S.obj) ≫
      LocalMod.tensorπ (toLocal P ⊗ toLocal R) (toLocal S) ≫ (tensorComparison P R ▷ toLocal S ≫
        tensorComparison (P ⊗ R) S ≫ toLocalMap (α_ P R S).hom).1 =
      (α_ P.obj.X.of R.obj.X.of S.obj.X.of).hom ≫ gen (P ⊗ R ⊗ S).obj := by
    rw [LocalMod.comp_val, LocalMod.comp_val, reassoc_of% h1, tensorHom_comp_whiskerRight_assoc,
      Category.assoc, e1, reassoc_of% e3, hα]
  have hr : (((gen P.obj ⊗ₘ gen R.obj) ≫ proj P R) ⊗ₘ gen S.obj) ≫
      LocalMod.tensorπ (toLocal P ⊗ toLocal R) (toLocal S) ≫
        ((α_ (toLocal P) (toLocal R) (toLocal S)).hom ≫
          toLocal P ◁ tensorComparison R S ≫ tensorComparison P (R ⊗ S)).1 =
      (α_ P.obj.X.of R.obj.X.of S.obj.X.of).hom ≫ gen (P ⊗ R ⊗ S).obj := by
    rw [LocalMod.comp_val, LocalMod.comp_val, ← tensorHom_comp_whiskerRight, Category.assoc,
      reassoc_of% h3, reassoc_of% h2, associator_naturality_assoc,
      tensorHom_comp_whiskerLeft_assoc, tensorHom_comp_whiskerLeft_assoc, Category.assoc, e2, e4]
  exact hl.trans hr.symm

/-- The generator of the unit is the unit of the algebra. -/
theorem gen_unitIso_inv :
    gen (𝟙_ (Canon.LocalModules A)).obj ≫ (unitIso (A := A)).inv.1 = η[A] := by
  change gen (one A) ≫ (unitObjIso A).inv = η[A]
  rw [← one_unitObjIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The comparison is compatible with the left unitors. -/
theorem tensorComparison_leftUnitor (P : Canon.LocalModules A) :
    (λ_ (toLocal P)).hom = unitIso.hom ▷ toLocal P ≫
      tensorComparison (𝟙_ (Canon.LocalModules A)) P ≫ toLocalMap (λ_ P).hom := by
  rw [← cancel_epi (unitIso.inv ▷ toLocal P), inv_hom_whiskerRight_assoc]
  refine tensor_hom_ext ?_
  have hl : gen (𝟙_ (Canon.LocalModules A) ⊗ P).obj ≫ (toLocalMap (λ_ P).hom).1 =
      (λ_ P.obj.X.of).hom ≫ gen P.obj := gen_map _ _ rfl
  have h1 : proj (𝟙_ (Canon.LocalModules A)) P ≫ (unitIso.inv ▷ toLocal P).1 =
      unitIso.inv.1 ▷ underlying P.obj ≫ LocalMod.tensorπ (𝟙_ (TensorCat.LocalMod A)) (toLocal P) :=
    LocalMod.tensorπ_whiskerRight _ _
  have h2 : LocalMod.tensorπ (𝟙_ (TensorCat.LocalMod A)) (toLocal P) ≫ (λ_ (toLocal P)).hom.1 =
      (β_ A (underlying P.obj)).hom ≫ act P.obj := LocalMod.tensorπ_leftUnitor (toLocal P)
  have h3 : (gen (𝟙_ (Canon.LocalModules A)).obj ⊗ₘ gen P.obj) ≫
      proj (𝟙_ (Canon.LocalModules A)) P ≫ (tensorComparison (𝟙_ (Canon.LocalModules A)) P).1 =
      gen (𝟙_ (Canon.LocalModules A) ⊗ P).obj := gen_tensorComparison (𝟙_ (Canon.LocalModules A)) P
  have h4 : η[A] ▷ underlying P.obj ≫ (β_ A (underlying P.obj)).hom ≫ act P.obj =
      (λ_ (underlying P.obj)).hom := LocalMod.lact_one (toLocal P)
  rw [LocalMod.comp_val, LocalMod.comp_val, reassoc_of% h3, hl, reassoc_of% h1,
    tensorHom_comp_whiskerRight_assoc, gen_unitIso_inv]
  have h5 : (η[A] ⊗ₘ gen P.obj) ≫ (β_ A (underlying P.obj)).hom ≫ act P.obj =
      (λ_ P.obj.X.of).hom ≫ gen P.obj := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc, h4, leftUnitor_naturality]
  exact (congrArg ((η[A] ⊗ₘ gen P.obj) ≫ ·) h2).trans h5

/-- The comparison is compatible with the right unitors. -/
theorem tensorComparison_rightUnitor (P : Canon.LocalModules A) :
    (ρ_ (toLocal P)).hom = toLocal P ◁ unitIso.hom ≫
      tensorComparison P (𝟙_ (Canon.LocalModules A)) ≫ toLocalMap (ρ_ P).hom := by
  rw [← cancel_epi (toLocal P ◁ unitIso.inv), whiskerLeft_inv_hom_assoc]
  refine tensor_hom_ext ?_
  have hr : gen (P ⊗ 𝟙_ (Canon.LocalModules A)).obj ≫ (toLocalMap (ρ_ P).hom).1 =
      (ρ_ P.obj.X.of).hom ≫ gen P.obj := gen_map _ _ rfl
  have h1 : proj P (𝟙_ (Canon.LocalModules A)) ≫ (toLocal P ◁ unitIso.inv).1 =
      underlying P.obj ◁ unitIso.inv.1 ≫ LocalMod.tensorπ (toLocal P) (𝟙_ (TensorCat.LocalMod A)) :=
    LocalMod.tensorπ_whiskerLeft _ _
  have h2 : LocalMod.tensorπ (toLocal P) (𝟙_ (TensorCat.LocalMod A)) ≫ (ρ_ (toLocal P)).hom.1 =
      act P.obj := LocalMod.tensorπ_rightUnitor (toLocal P)
  have h3 : (gen P.obj ⊗ₘ gen (𝟙_ (Canon.LocalModules A)).obj) ≫
      proj P (𝟙_ (Canon.LocalModules A)) ≫ (tensorComparison P (𝟙_ (Canon.LocalModules A))).1 =
      gen (P ⊗ 𝟙_ (Canon.LocalModules A)).obj := gen_tensorComparison P (𝟙_ (Canon.LocalModules A))
  rw [LocalMod.comp_val, LocalMod.comp_val, reassoc_of% h3, hr, reassoc_of% h1,
    tensorHom_comp_whiskerLeft_assoc, gen_unitIso_inv]
  have h5 : (gen P.obj ⊗ₘ η[A]) ≫ act P.obj = (ρ_ P.obj.X.of).hom ≫ gen P.obj := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, act_one, rightUnitor_naturality]
  exact (congrArg ((gen P.obj ⊗ₘ η[A]) ≫ ·) h2).trans h5

/-- The comparison carries the braiding of the proofs to the official one. -/
theorem tensorComparison_braiding (P R : Canon.LocalModules A) :
    tensorComparison P R ≫ toLocalMap (Canon.LocalModules.braiding P R).hom =
      (LocalMod.braiding (toLocal P) (toLocal R)).hom ≫ tensorComparison R P := by
  refine tensor_hom_ext ?_
  have hb : gen (P ⊗ R).obj ≫ (toLocalMap (Canon.LocalModules.braiding P R).hom).1 =
      (β_ P.obj.X.of R.obj.X.of).hom ≫ gen (R ⊗ P).obj := by
    refine gen_map _ _ ?_
    have h : (Canon.LocalModules.braiding P R).hom.hom.f =
        (FreeModule.braid P.obj.X R.obj.X).hom ≫ (R ⊗ P).obj.p :=
      R.property.tensorHom_comp_braid P.obj.p
    rw [h]
    rfl
  have h1 : proj P R ≫ (LocalMod.braiding (toLocal P) (toLocal R)).hom.1 =
      (β_ (underlying P.obj) (underlying R.obj)).hom ≫ proj R P := LocalMod.tensorπ_braiding _ _
  have h2 : (gen P.obj ⊗ₘ gen R.obj) ≫ proj P R ≫ (tensorComparison P R).1 = gen (P ⊗ R).obj :=
    gen_tensorComparison P R
  have h3 : (gen R.obj ⊗ₘ gen P.obj) ≫ proj R P ≫ (tensorComparison R P).1 = gen (R ⊗ P).obj :=
    gen_tensorComparison R P
  rw [LocalMod.comp_val, LocalMod.comp_val, reassoc_of% h2, hb, reassoc_of% h1,
    BraidedCategory.braiding_naturality_assoc, h3]

/-- The functor is monoidal for the tensor product of the proofs and the official one. -/
instance : (functor A).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := unitIso
      μIso := tensorIso
      μIso_hom_natural_left := fun {P P'} f R => by
        have h := tensorComparison_naturality f (𝟙 R)
        rw [toLocalMap_id, tensorHom_id, tensorHom_id] at h
        exact h
      μIso_hom_natural_right := fun {R R'} P g => by
        have h := tensorComparison_naturality (𝟙 P) g
        rw [toLocalMap_id, id_tensorHom, id_tensorHom] at h
        exact h
      associativity := tensorComparison_assoc
      left_unitality := tensorComparison_leftUnitor
      right_unitality := tensorComparison_rightUnitor }

/-- The functor is braided. -/
instance : (functor A).Braided where
  braided := tensorComparison_braiding

/-- **Local modules.** The functor carries the braiding of the proofs to the braiding of the
official braided monoidal category of local modules. -/
theorem map_braiding (P R : Canon.LocalModules A) :
    (functor A).map (Canon.LocalModules.braiding P R).hom =
      Functor.OplaxMonoidal.δ (functor A) P R ≫
        ((TensorCat.LocalMod.braidedMonoidal A).2.braiding
          ((functor A).obj P) ((functor A).obj R)).hom ≫ Functor.LaxMonoidal.μ (functor A) R P :=
  Functor.map_braiding (functor A) P R

end Published3.Links.LocalModuleBraiding
