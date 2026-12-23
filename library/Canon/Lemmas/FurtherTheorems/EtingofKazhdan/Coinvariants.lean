/-
The braided functor of coinvariants on the tensor words in a Hopf monoid.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.CentreWord
import Canon.Lemmas.Quantization.CoinvariantBimonoid

/-!
# Coinvariants

Let `B` be a Hopf monoid with invertible antipode in a symmetric monoidal category.  The modules
underlying the tensor words in `B` are free or the unit module, so they have coinvariants.  These
form an oplax monoidal functor to the given category that commutes with the braidings.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.Coinvariants`: coinvariants of a module.
* `FurtherTheorems.EtingofKazhdan.CentreWord.coinvariants`: the functor of coinvariants.

## Main results

* `FurtherTheorems.EtingofKazhdan.CentreWord.isBraidedOplax_coinvariants`: the functor of coinvariants
  commutes with the braidings.
-/

noncomputable section

universe v u w

open CategoryTheory MonoidalCategory
open scoped ComonObj HopfObj

namespace FurtherTheorems.EtingofKazhdan

attribute [local instance] monoidalCategoryStruct monoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

section

variable {B : C} [BimonObj B]

/-- The trivial action is natural. -/
@[reassoc]
theorem whiskerLeft_trivialAct {X Y : C} (f : X ⟶ Y) :
    B ◁ f ≫ trivialAct Y = trivialAct X ≫ f := by
  rw [trivialAct, trivialAct, whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]

/-- A linear map respects the actions. -/
@[reassoc]
theorem act_hom {M N : Mod C B} (f : M ⟶ N) : act B M.X ≫ f.hom = B ◁ f.hom ≫ act B N.X :=
  f.isModHom.smul_hom

/-- The coinvariants of a module: the universal map `π` that does not see the action, with a
section `ι` of it. -/
structure Coinvariants (M : Mod C B) where
  /-- The object of coinvariants. -/
  obj : C
  /-- The class of an element. -/
  π : M.X ⟶ obj
  /-- A section. -/
  ι : obj ⟶ M.X
  ι_π : ι ≫ π = 𝟙 obj
  act_π : act B M.X ≫ π = trivialAct M.X ≫ π
  π_ι : ∀ {N : C} (f : M.X ⟶ N), act B M.X ≫ f = trivialAct M.X ≫ f → π ≫ ι ≫ f = f

namespace Coinvariants

variable {M N : Mod C B}

/-- The coinvariants of an isomorphic module. -/
@[simps]
def ofIso (K : Coinvariants M) (e : N ≅ M) : Coinvariants N where
  obj := K.obj
  π := e.hom.hom ≫ K.π
  ι := K.ι ≫ e.inv.hom
  ι_π := by
    have h : e.inv.hom ≫ e.hom.hom = 𝟙 M.X := congrArg Mod.Hom.hom e.inv_hom_id
    rw [Category.assoc, reassoc_of% h, K.ι_π]
  act_π := by
    rw [act_hom_assoc, K.act_π, whiskerLeft_trivialAct_assoc]
  π_ι f hf := by
    have h : e.hom.hom ≫ e.inv.hom = 𝟙 N.X := congrArg Mod.Hom.hom e.hom_inv_id
    rw [Category.assoc, Category.assoc, K.π_ι (e.inv.hom ≫ f), reassoc_of% h]
    rw [act_hom_assoc, hf, whiskerLeft_trivialAct_assoc]

variable (B) in
/-- The coinvariants of the unit module. -/
@[simps]
def unit : Coinvariants (𝟙_ (Mod C B)) where
  obj := 𝟙_ C
  π := 𝟙 _
  ι := 𝟙 _
  ι_π := Category.id_comp _
  act_π := rfl
  π_ι f _ := (Category.id_comp _).trans (Category.id_comp f)

/-- The coinvariants of a free module are the generators. -/
def ofIsFreeOn {U : C} {j : U ⟶ M.X} (hj : IsFreeOn j) : Coinvariants M :=
  have : IsIso (B ◁ j ≫ act B M.X) := hj
  { obj := U
    π := inv (B ◁ j ≫ act B M.X) ≫ trivialAct U
    ι := j
    ι_π := by
      conv_lhs => enter [1]; rw [← one_whiskerLeft_act j]
      simp only [Category.assoc]
      rw [← Category.assoc (B ◁ j), IsIso.hom_inv_id_assoc, one_trivialAct, Iso.inv_hom_id]
    act_π := by
      rw [← cancel_epi (B ◁ (B ◁ j ≫ act B M.X)), reassoc_of% (whiskerLeft_act_act j),
        ← Category.assoc (B ◁ j), IsIso.hom_inv_id_assoc, mul_trivialAct, Iso.inv_hom_id_assoc,
        whiskerLeft_trivialAct_assoc, IsIso.hom_inv_id_assoc, whiskerLeft_trivialAct]
    π_ι := fun f hf => by
      rw [Category.assoc, IsIso.inv_comp_eq, Category.assoc, hf, whiskerLeft_trivialAct_assoc] }

end Coinvariants

end

namespace CentreWord

variable {B : C} [HopfObj B] [IsIso 𝒮[B]]

/-- The module of a word is the unit module or a tensor product with `B` on the left. -/
theorem nonempty_iso_or (a : Word) : Nonempty ((toCentre B a).1 ≅ 𝟙_ (Mod C B)) ∨
    ∃ M : Mod C B, Nonempty ((toCentre B a).1 ≅ Mod.regular B ⊗ M) := by
  induction a with
  | unit => exact .inl ⟨Iso.refl _⟩
  | letter => exact .inr ⟨𝟙_ _, ⟨(ρ_ (Mod.regular B)).symm⟩⟩
  | tensor a b ha hb =>
    rcases ha with ⟨⟨e⟩⟩ | ⟨M, ⟨e⟩⟩
    · rcases hb with ⟨⟨e'⟩⟩ | ⟨N, ⟨e'⟩⟩
      · exact .inl ⟨(e ⊗ᵢ e') ≪≫ λ_ _⟩
      · exact .inr ⟨N, ⟨(e ⊗ᵢ e') ≪≫ λ_ _⟩⟩
    · exact .inr ⟨M ⊗ (toCentre B b).1, ⟨whiskerRightIso e _ ≪≫ α_ _ _ _⟩⟩

/-- Words have coinvariants. -/
theorem nonempty_coinvariants (a : CentreWord B) : Nonempty (Coinvariants a.mod) := by
  obtain ⟨⟨e⟩⟩ | ⟨M, ⟨e⟩⟩ := nonempty_iso_or (B := B) a.word
  · exact ⟨(Coinvariants.unit B).ofIso e⟩
  · exact ⟨(Coinvariants.ofIsFreeOn (isFreeOn_inLeft M)).ofIso e⟩

/-- The coinvariants of a word. -/
def coinv (a : CentreWord B) : Coinvariants a.mod :=
  (nonempty_coinvariants a).some

/-- The class of an element after a linear map. -/
@[reassoc]
theorem π_ι_map {a b : CentreWord B} (f : a.mod ⟶ b.mod) :
    a.coinv.π ≫ a.coinv.ι ≫ f.hom ≫ b.coinv.π = f.hom ≫ b.coinv.π :=
  a.coinv.π_ι _ (by rw [act_hom_assoc, b.coinv.act_π, whiskerLeft_trivialAct_assoc])

variable (B) in
/-- The functor of coinvariants. -/
@[simps]
def coinvariants : CentreWord B ⥤ C where
  obj a := a.coinv.obj
  map {a b} f := a.coinv.ι ≫ (Hom.map f).hom ≫ b.coinv.π
  map_id a := by
    change a.coinv.ι ≫ 𝟙 a.mod.X ≫ a.coinv.π = _
    rw [Category.id_comp, a.coinv.ι_π]
  map_comp {a b c} f g := by
    change a.coinv.ι ≫ ((Hom.map f).hom ≫ (Hom.map g).hom) ≫ c.coinv.π = _
    simp only [Category.assoc, π_ι_map]

/-- The class of an element in the coinvariants. -/
def cls (a : CentreWord B) : a.mod.X ⟶ (coinvariants B).obj a :=
  a.coinv.π

/-- The class map is an epimorphism. -/
instance (a : CentreWord B) : Epi a.cls :=
  (IsSplitEpi.mk' ⟨a.coinv.ι, a.coinv.ι_π⟩).epi

/-- The functor of coinvariants on the class of an element. -/
@[reassoc (attr := simp)]
theorem cls_map {a b : CentreWord B} (f : a ⟶ b) :
    a.cls ≫ (coinvariants B).map f = (Hom.map f).hom ≫ b.cls :=
  π_ι_map _

/-- The class map does not see the action. -/
@[reassoc]
theorem act_cls (a : CentreWord B) : act B a.mod.X ≫ a.cls = trivialAct a.mod.X ≫ a.cls :=
  a.coinv.act_π

omit [IsIso 𝒮[B]] in
/-- The action on a tensor product of two objects with trivial action is trivial. -/
theorem comul_trivialAct (X Y : C) : Δ[B] ▷ (X ⊗ Y) ≫ tensorμ B B X Y ≫
    (trivialAct X ⊗ₘ trivialAct Y) = trivialAct (X ⊗ Y) := by
  have h : Δ[B] ≫ (ε[B] ⊗ₘ ε[B]) = ε[B] ≫ (λ_ (𝟙_ C)).inv := by
    rw [MonoidalCategory.tensorHom_def, ComonObj.counit_comul_assoc, leftUnitor_inv_naturality]
  rw [trivialAct, trivialAct, ← tensorHom_comp_tensorHom, ← tensorμ_natural_left_assoc,
    ← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc, ← tensor_left_unitality, trivialAct]

/-- The class of an element of a tensor product. -/
abbrev tensorCls (a b : CentreWord B) : a.mod.X ⊗ b.mod.X ⟶ (coinvariants B).obj (a ⊗ b) :=
  (a ⊗ b).cls

/-- The map `F (a ⊗ b) ⟶ F a ⊗ F b` for the functor `F` of coinvariants. -/
def coinvδ (a b : CentreWord B) :
    (coinvariants B).obj (a ⊗ b) ⟶ (coinvariants B).obj a ⊗ (coinvariants B).obj b :=
  (a ⊗ b).coinv.ι ≫ (a.cls ⊗ₘ b.cls)

/-- The class of `x ⊗ y` goes to the tensor product of the classes. -/
@[reassoc (attr := simp)]
theorem tensorCls_coinvδ (a b : CentreWord B) :
    tensorCls a b ≫ coinvδ a b = (a.cls ⊗ₘ b.cls) :=
  (a ⊗ b).coinv.π_ι _ <| by
    change (Δ[B] ▷ (a.mod.X ⊗ b.mod.X) ≫ tensorμ B B _ _ ≫ (act B a.mod.X ⊗ₘ act B b.mod.X)) ≫
      (a.cls ⊗ₘ b.cls) = _
    rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom, act_cls, act_cls,
      ← tensorHom_comp_tensorHom, reassoc_of% comul_trivialAct]
    rfl

variable (B) in
/-- The map `F 𝟙 ⟶ 𝟙` for the functor `F` of coinvariants. -/
def coinvη : (coinvariants B).obj (𝟙_ _) ⟶ 𝟙_ C :=
  (𝟙_ (CentreWord B)).coinv.ι

variable (B) in
/-- The class of an element of the unit object. -/
abbrev unitCls : 𝟙_ C ⟶ (coinvariants B).obj (𝟙_ _) :=
  (𝟙_ (CentreWord B)).cls

/-- The class of an element of the unit object goes to the element. -/
@[reassoc (attr := simp)]
theorem unitCls_coinvη : unitCls B ≫ coinvη B = 𝟙 (𝟙_ C) := by
  refine Eq.trans ?_ ((𝟙_ (CentreWord B)).coinv.π_ι (𝟙 _) rfl)
  rw [Category.comp_id]
  rfl

/-- The class map of a tensor product is an epimorphism. -/
instance (a b : CentreWord B) : Epi (tensorCls a b) :=
  inferInstanceAs (Epi (a ⊗ b).cls)

/-- The functor of coinvariants on the class of an element of a tensor product. -/
@[reassoc]
theorem tensorCls_whiskerRight {a b : CentreWord B} (f : a ⟶ b) (c : CentreWord B) :
    tensorCls a c ≫ (coinvariants B).map (f ▷ c) =
      (Hom.map f).hom ▷ c.mod.X ≫ tensorCls b c :=
  cls_map _

/-- The functor of coinvariants on the class of an element of a tensor product. -/
@[reassoc]
theorem tensorCls_whiskerLeft (c : CentreWord B) {a b : CentreWord B} (f : a ⟶ b) :
    tensorCls c a ≫ (coinvariants B).map (c ◁ f) =
      c.mod.X ◁ (Hom.map f).hom ≫ tensorCls c b :=
  cls_map _

/-- The functor of coinvariants on an associator. -/
@[reassoc]
theorem tensorCls_associator (a b c : CentreWord B) :
    tensorCls (a ⊗ b) c ≫ (coinvariants B).map (α_ a b c).hom =
      (α_ a.mod.X b.mod.X c.mod.X).hom ≫ tensorCls a (b ⊗ c) :=
  cls_map _

/-- The functor of coinvariants on a left unitor. -/
@[reassoc]
theorem cls_leftUnitor_inv (a : CentreWord B) :
    a.cls ≫ (coinvariants B).map (λ_ a).inv = (λ_ a.mod.X).inv ≫ tensorCls (𝟙_ _) a := by
  have h : (Hom.map (λ_ a).inv).hom = (λ_ a.mod.X).inv :=
    congrArg Mod.Hom.hom (Center.leftUnitor_inv_f (toCentre B a.word))
  rw [cls_map, h]
  rfl

/-- The functor of coinvariants on a right unitor. -/
@[reassoc]
theorem cls_rightUnitor_inv (a : CentreWord B) :
    a.cls ≫ (coinvariants B).map (ρ_ a).inv = (ρ_ a.mod.X).inv ≫ tensorCls a (𝟙_ _) := by
  have h : (Hom.map (ρ_ a).inv).hom = (ρ_ a.mod.X).inv :=
    congrArg Mod.Hom.hom (Center.rightUnitor_inv_f (toCentre B a.word))
  rw [cls_map, h]
  rfl

/-- The functor of coinvariants is oplax monoidal. -/
instance : (coinvariants B).OplaxMonoidal where
  η := coinvη B
  δ := coinvδ
  δ_natural_left {a b} f c := by
    rw [← cancel_epi (tensorCls a c), tensorCls_coinvδ_assoc, tensorCls_whiskerRight_assoc,
      tensorCls_coinvδ, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, cls_map, Category.comp_id, Category.id_comp]
  δ_natural_right {a b} c f := by
    rw [← cancel_epi (tensorCls c a), tensorCls_coinvδ_assoc, tensorCls_whiskerLeft_assoc,
      tensorCls_coinvδ, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, cls_map, Category.comp_id, Category.id_comp]
  oplax_associativity a b c := by
    have h₁ : tensorCls (a ⊗ b) c ≫ coinvδ (a ⊗ b) c ≫ coinvδ a b ▷ (coinvariants B).obj c =
        ((a.cls ⊗ₘ b.cls) ⊗ₘ c.cls) := by
      rw [tensorCls_coinvδ_assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
      exact congrArg (· ⊗ₘ c.cls) (tensorCls_coinvδ a b)
    have h₂ : tensorCls a (b ⊗ c) ≫ coinvδ a (b ⊗ c) ≫ (coinvariants B).obj a ◁ coinvδ b c =
        (a.cls ⊗ₘ b.cls ⊗ₘ c.cls) := by
      rw [tensorCls_coinvδ_assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
      exact congrArg (a.cls ⊗ₘ ·) (tensorCls_coinvδ b c)
    rw [← cancel_epi (tensorCls (a ⊗ b) c), tensorCls_associator_assoc, reassoc_of% h₁]
    exact (associator_naturality _ _ _).trans
      ((congrArg (_ ≫ ·) h₂.symm).trans (Category.assoc _ _ _).symm)
  oplax_left_unitality a := by
    have h : tensorCls (𝟙_ _) a ≫ coinvδ (𝟙_ _) a ≫ coinvη B ▷ (coinvariants B).obj a =
        𝟙_ C ◁ a.cls := by
      rw [tensorCls_coinvδ_assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id,
        ← id_tensorHom]
      exact congrArg (· ⊗ₘ a.cls) unitCls_coinvη
    rw [← cancel_epi a.cls, cls_leftUnitor_inv_assoc]
    exact (leftUnitor_inv_naturality _).trans
      ((congrArg (_ ≫ ·) h.symm).trans (Category.assoc _ _ _).symm)
  oplax_right_unitality a := by
    have h : tensorCls a (𝟙_ _) ≫ coinvδ a (𝟙_ _) ≫ (coinvariants B).obj a ◁ coinvη B =
        a.cls ▷ 𝟙_ C := by
      rw [tensorCls_coinvδ_assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
        ← tensorHom_id]
      exact congrArg (a.cls ⊗ₘ ·) unitCls_coinvη
    rw [← cancel_epi a.cls, cls_rightUnitor_inv_assoc]
    exact (rightUnitor_inv_naturality _).trans
      ((congrArg (_ ≫ ·) h.symm).trans (Category.assoc _ _ _).symm)

open scoped MonObj in
omit [IsIso 𝒮[B]] in
/-- A shear along the trivial action is the identity. -/
theorem shear_trivial {D : B ⟶ B ⊗ B} (hD : D ≫ B ◁ ε[B] = (ρ_ B).inv) (N : C) :
    shear D (𝟙 B) (trivial B N).X = 𝟙 _ := by
  refine Eq.trans ?_ (shear_one D (trivial B N).X hD)
  change D ▷ N ≫ (α_ B B N).hom ≫ B ◁ (𝟙 B ▷ N ≫ trivialAct N) =
    D ▷ N ≫ (α_ B B N).hom ≫ B ◁ ((ε[B] ≫ η[B]) ▷ N ≫ trivialAct N)
  rw [comp_whiskerRight, Category.assoc, one_trivialAct, id_whiskerRight, Category.id_comp,
    trivialAct]

/-- The half-braiding of `B` with an object with trivial action is the symmetry. -/
theorem halfBraid_trivial (N : C) : (halfBraid (trivial B N)).hom.hom = (β_ B N).hom := by
  have h : (B ◁ inLeft (trivial B N) ≫ act B _) ≫ (halfBraid (trivial B N)).hom.hom =
      B ◁ inRight (trivial B N) ≫ act B _ := by
    rw [Category.assoc, act_hom, ← whiskerLeft_comp_assoc, inLeft_halfBraid]
  rw [whiskerLeft_inLeft_act, whiskerLeft_inRight_act, shear_trivial (ComonObj.comul_counit B),
    shear_trivial] at h
  · exact ((Category.id_comp _).symm.trans h).trans (Category.id_comp _)
  · rw [Category.assoc, ← BraidedCategory.braiding_naturality_left]
    simp

/-- The half-braiding of a word with an object with trivial action is the symmetry. -/
theorem braid_trivial (a : CentreWord B) (N : C) :
    (a.braid (trivial B N)).hom.hom = (β_ a.mod.X N).hom := by
  obtain ⟨a⟩ := a
  induction a with
  | unit =>
    change (λ_ N).hom ≫ (ρ_ N).inv = (β_ (𝟙_ C) N).hom
    rw [braiding_tensorUnit_left]
  | letter => exact halfBraid_trivial N
  | tensor a b ha hb =>
    change (α_ _ _ _).hom ≫ (toCentre B a).1.X ◁ ((toCentre B b).2.β (trivial B N)).hom.hom ≫
      (α_ _ _ _).inv ≫ ((toCentre B a).2.β (trivial B N)).hom.hom ▷ (toCentre B b).1.X ≫
        (α_ _ _ _).hom = (β_ ((toCentre B a).1.X ⊗ (toCentre B b).1.X) N).hom
    rw [ha, hb, BraidedCategory.braiding_tensor_left_hom]
    rfl

/-- The class map is linear for the trivial action on the coinvariants. -/
def clsHom (a : CentreWord B) : a.mod ⟶ trivial B ((coinvariants B).obj a) :=
  Mod.Hom.mk' a.cls ((act_cls a).trans (whiskerLeft_trivialAct _).symm)

/-- The functor of coinvariants commutes with the braidings. -/
theorem isBraidedOplax_coinvariants : Quantization.IsBraidedOplax (coinvariants B) := by
  intro a b
  have h : a.mod.X ◁ b.cls ≫ (β_ a.mod.X ((coinvariants B).obj b)).hom =
      a.braidHom b.mod ≫ b.cls ▷ a.mod.X := by
    rw [← braid_trivial]
    exact congrArg Mod.Hom.hom ((toCentre B a.word).2.naturality (clsHom b))
  have h' : tensorCls a b ≫ (coinvariants B).map (β_ a b).hom =
      a.braidHom b.mod ≫ tensorCls b a := cls_map _
  change (coinvariants B).map (β_ a b).hom ≫ coinvδ b a = coinvδ a b ≫ _
  rw [← cancel_epi (tensorCls a b), tensorCls_coinvδ_assoc, reassoc_of% h', tensorCls_coinvδ,
    MonoidalCategory.tensorHom_def, ← reassoc_of% h, ← BraidedCategory.braiding_naturality_left,
    MonoidalCategory.tensorHom_def', Category.assoc]

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

/-- The functor of coinvariants is additive. -/
instance : (coinvariants B).Additive where
  map_add {a b} f g := by
    change a.coinv.ι ≫ ((Hom.map f).hom + (Hom.map g).hom) ≫ b.coinv.π = _
    rw [Preadditive.add_comp, Preadditive.comp_add]
    rfl

variable {R : Type w} [CommRing R] [Linear R C] [MonoidalLinear R C]

/-- The functor of coinvariants is linear. -/
instance : (coinvariants B).Linear R where
  map_smul {a b} f r := by
    change a.coinv.ι ≫ (r • (Hom.map f).hom) ≫ b.coinv.π = _
    rw [Linear.smul_comp, Linear.comp_smul]
    rfl

end Linear

end CentreWord

end FurtherTheorems.EtingofKazhdan
