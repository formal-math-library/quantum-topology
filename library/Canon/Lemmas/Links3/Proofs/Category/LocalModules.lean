import Canon.CategoryTheory.Monoidal.AlgebraObject.Commutative
import Canon.Lemmas.TensorCat.LocalBridge.Functor
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.LocalModules

/-!
# Local modules

Let `A` be a commutative algebra of a braided category `Q` in which idempotents split. Some proofs
use as local modules over `A` the objects of `Canon.LocalModules A`: direct summands of free right
modules, given by idempotents. Each has an underlying object with an action of `A`, and this is a
fully faithful functor to the official category `CategoryTheory.LocalMod A` of local modules. Its
image consists of the modules whose action has a section of modules. Over a separable algebra, as in
those proofs, every module has one and the functor is an equivalence.

## Main results

* `Published3.Links.LocalModules.essImage_iff`: the image of the functor.
* `Published3.Links.LocalModules.equivalence`: the equivalence over a separable algebra.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj CategoryTheory.Idempotents
open Canon Canon.CentralAlgebra Canon.ModuleCompletion TensorCat

noncomputable section

namespace Published3.Links.LocalModules

variable {Q : Type u} [Category.{v} Q] [MonoidalCategory Q] [BraidedCategory Q] {A : Q}

/-- The double braiding with the algebra. -/
def monodromy (A X : Q) : X ⊗ A ⟶ X ⊗ A :=
  (β_ X A).hom ≫ (β_ A X).hom

/-- The double braiding is natural. -/
@[reassoc]
theorem monodromy_naturality {X Y : Q} (f : X ⟶ Y) :
    f ▷ A ≫ monodromy A Y = monodromy A X ≫ f ▷ A := by
  rw [monodromy, monodromy, BraidedCategory.braiding_naturality_left_assoc,
    BraidedCategory.braiding_naturality_right, Category.assoc]

variable [MonObj A]

/-! ### Left and right actions -/

/-- The right action on a left module, by the inverse braiding. -/
def rightAct (M : Mod Q A) : M.X ⊗ A ⟶ M.X :=
  (β_ A M.X).inv ≫ ModObj.smul (M := A) (X := M.X)

/-- A map commuting with the right actions is a module map. -/
def homMk {M N : Mod Q A} (f : M.X ⟶ N.X) (h : rightAct M ≫ f = f ▷ A ≫ rightAct N) : M ⟶ N :=
  Mod.Hom.mk' f <| by
    change ModObj.smul (M := A) (X := M.X) ≫ f = A ◁ f ≫ ModObj.smul (M := A) (X := N.X)
    rw [rightAct, Category.assoc, Iso.inv_comp_eq, rightAct,
      ← BraidedCategory.braiding_naturality_right_assoc, Iso.hom_inv_id_assoc] at h
    exact h

/-- A module map commutes with the right actions. -/
theorem rightAct_hom {M N : Mod Q A} (f : M ⟶ N) :
    rightAct M ≫ f.hom = f.hom ▷ A ≫ rightAct N := by
  have h : ModObj.smul (M := A) (X := M.X) ≫ f.hom =
      A ◁ f.hom ≫ ModObj.smul (M := A) (X := N.X) := f.isModHom.smul_hom
  rw [rightAct, Category.assoc, Iso.inv_comp_eq, rightAct,
    ← BraidedCategory.braiding_naturality_right_assoc, Iso.hom_inv_id_assoc, h]

/-- A module is local exactly when the double braiding does not change the right action. -/
theorem localModules_iff (M : Mod Q A) :
    Mod.localModules A M ↔ monodromy A M.X ≫ rightAct M = rightAct M := by
  rw [monodromy, rightAct, Category.assoc, Iso.hom_inv_id_assoc, Iso.eq_inv_comp]
  rfl

/-- The right action is unital. -/
theorem rightAct_one (M : Mod Q A) : M.X ◁ η[A] ≫ rightAct M = (ρ_ M.X).hom := by
  have h : η[A] ▷ M.X ≫ ModObj.smul (M := A) (X := M.X) = (λ_ M.X).hom :=
    ModObj.one_smul (M := A) M.X
  rw [rightAct, BraidedCategory.braiding_inv_naturality_right_assoc, h]
  simp

section Comm

variable [IsCommMonObj A]

/-- The right action is associative. -/
theorem rightAct_mul (M : Mod Q A) :
    M.X ◁ μ[A] ≫ rightAct M = (α_ M.X A A).inv ≫ rightAct M ▷ A ≫ rightAct M := by
  have h1 : μ[A] ▷ M.X ≫ ModObj.smul (M := A) (X := M.X) = (α_ A A M.X).hom ≫
      A ◁ ModObj.smul (M := A) (X := M.X) ≫ ModObj.smul (M := A) (X := M.X) :=
    ModObj.mul_smul (M := A) M.X
  have h2 : (β_ A A).inv ▷ M.X ≫ μ[A] ▷ M.X = μ[A] ▷ M.X := by
    rw [← comp_whiskerRight, IsCommMonObj.mul_comm']
  have h3 : A ◁ ModObj.smul (M := A) (X := M.X) ≫ ModObj.smul (M := A) (X := M.X) =
      (α_ A A M.X).inv ≫ μ[A] ▷ M.X ≫ ModObj.smul (M := A) (X := M.X) := by
    rw [h1, Iso.inv_hom_id_assoc]
  rw [rightAct, BraidedCategory.braiding_inv_naturality_right_assoc, comp_whiskerRight,
    Category.assoc, BraidedCategory.braiding_inv_naturality_left_assoc, h3,
    BraidedCategory.braiding_tensor_left_inv, BraidedCategory.braiding_tensor_right_inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% h2]

/-- A right module over a commutative algebra of a braided category, as a left module. -/
def ofRight {M : Q} (r : M ⊗ A ⟶ M) (h1 : M ◁ η[A] ≫ r = (ρ_ M).hom)
    (h2 : M ◁ μ[A] ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r) : Mod Q A where
  X := M
  mod :=
    { smul := (β_ A M).hom ≫ r
      one_smul := by
        change η[A] ▷ M ≫ (β_ A M).hom ≫ r = (λ_ M).hom
        rw [BraidedCategory.braiding_naturality_left_assoc, h1, braiding_tensorUnit_left]
        simp
      mul_smul := by
        change μ[A] ▷ M ≫ (β_ A M).hom ≫ r =
          (α_ A A M).hom ≫ A ◁ ((β_ A M).hom ≫ r) ≫ (β_ A M).hom ≫ r
        have h3 : M ◁ (β_ A A).hom ≫ (α_ M A A).inv ≫ r ▷ A ≫ r =
            (α_ M A A).inv ≫ r ▷ A ≫ r := by
          rw [← h2, ← whiskerLeft_comp_assoc, IsCommMonObj.mul_comm]
        rw [BraidedCategory.braiding_naturality_left_assoc, h2, whiskerLeft_comp_assoc,
          BraidedCategory.braiding_naturality_right_assoc,
          BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom]
        simp only [Category.assoc]
        rw [h3] }

/-- The right action of a right module seen as a left module. -/
theorem rightAct_ofRight {M : Q} (r : M ⊗ A ⟶ M) (h1 h2) : rightAct (ofRight r h1 h2) = r :=
  Iso.inv_hom_id_assoc _ _

/-- A local module with its right action. -/
def toRight (M : CategoryTheory.LocalMod A) : TensorCat.LocalMod A where
  X := M.obj.X
  act := rightAct M.obj
  act_one := rightAct_one M.obj
  act_mul := rightAct_mul M.obj
  act_local := (Category.assoc _ _ _).symm.trans ((localModules_iff M.obj).1 M.property)

/-- The double braiding of the algebra with a free module over it, followed by the action. -/
theorem monodromy_act (X : Q) : monodromy A (X ⊗ A) ≫ FreeMod.act A X =
    (α_ X A A).hom ≫ X ◁ (β_ A A).hom ≫ (α_ X A A).inv ≫ monodromy A X ▷ A ≫ FreeMod.act A X := by
  have h : X ◁ (β_ A A).hom ≫ X ◁ μ[A] = X ◁ μ[A] := by
    rw [← whiskerLeft_comp, IsCommMonObj.mul_comm]
  simp [monodromy, FreeMod.act, h]

/-- Exchanging the algebras does not change the action. -/
theorem exchange_act (X : Q) :
    (α_ X A A).hom ≫ X ◁ (β_ A A).hom ≫ (α_ X A A).inv ≫ FreeMod.act A X = FreeMod.act A X := by
  simp [FreeMod.act, ← whiskerLeft_comp]

end Comm

/-! ### Direct summands of free modules -/

/-- The underlying map of a map of free modules. -/
def under {X Y : FreeModule (centralOf A)} (f : X ⟶ Y) : X.of ⊗ A ⟶ Y.of ⊗ A :=
  f.map

/-- Maps of free modules commute with the action. -/
@[reassoc]
theorem map_act {X Y : FreeModule (centralOf A)} (f : X ⟶ Y) :
    under f ▷ A ≫ FreeMod.act A Y.of = FreeMod.act A X.of ≫ under f :=
  f.comm.trans (Category.assoc _ _ _).symm

variable [IsIdempotentComplete Q] {P R S : ModuleCompletion (centralOf A)}

section

variable (P)

/-- The inclusion of the underlying object of a direct summand of a free module. -/
def ι : underlying P ⟶ P.X.of ⊗ A := underlyingι P

/-- The projection to the underlying object of a direct summand of a free module. -/
def π : P.X.of ⊗ A ⟶ underlying P := underlyingπ P

/-- The underlying object is a direct summand. -/
@[reassoc (attr := simp)]
theorem ι_π : ι P ≫ π P = 𝟙 _ := underlyingι_π P

/-- The underlying object is the image of the idempotent. -/
theorem π_ι : π P ≫ ι P = under P.p := underlyingπ_ι P

/-- The right action on the underlying object of a direct summand of a free module. -/
def act : underlying P ⊗ A ⟶ underlying P :=
  ι P ▷ A ≫ FreeMod.act A P.X.of ≫ π P

/-- The projection to a direct summand is a module map. -/
@[reassoc]
theorem act_π : FreeMod.act A P.X.of ≫ π P = π P ▷ A ≫ act P := by
  have h := map_act P.p
  rw [← π_ι] at h
  rw [act, ← comp_whiskerRight_assoc, reassoc_of% h]
  simp

/-- The inclusion of a direct summand is a module map. -/
@[reassoc]
theorem act_ι : act P ≫ ι P = ι P ▷ A ≫ FreeMod.act A P.X.of := by
  have h := map_act P.p
  rw [← π_ι] at h
  rw [act, Category.assoc, Category.assoc, ← h, ← comp_whiskerRight_assoc, ι_π_assoc]

/-- The unit acts as the identity. -/
theorem act_one : underlying P ◁ η[A] ≫ act P = (ρ_ (underlying P)).hom := by
  rw [act, whisker_exchange_assoc, FreeMod.act]
  simp [← whiskerLeft_comp_assoc]

/-- Acting by a product is acting twice. -/
theorem act_mul : underlying P ◁ μ[A] ≫ act P =
    (α_ (underlying P) A A).inv ≫ act P ▷ A ≫ act P := by
  have h : (P.X.of ⊗ A) ◁ μ[A] ≫ FreeMod.act A P.X.of =
      (α_ (P.X.of ⊗ A) A A).inv ≫ FreeMod.act A P.X.of ▷ A ≫ FreeMod.act A P.X.of := by
    rw [FreeMod.act_whiskerRight_act, FreeMod.act.eq_1 A (P.X.of ⊗ A)]
    simp
  calc _ = ι P ▷ (A ⊗ A) ≫ ((P.X.of ⊗ A) ◁ μ[A] ≫ FreeMod.act A P.X.of) ≫ π P := by
        rw [act, whisker_exchange_assoc, Category.assoc]
    _ = _ := by
        rw [h, Category.assoc, Category.assoc, act_π, associator_inv_naturality_left_assoc,
          ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc]
        rfl

/-- The idempotent of a direct summand absorbs the double braiding exactly when the double braiding
with the algebra does not change the action. -/
theorem absorbsMonodromy_iff [IsCommMonObj A] :
    FreeModule.AbsorbsMonodromy P.p ↔ monodromy A (underlying P) ≫ act P = act P := by
  have h1 : FreeModule.AbsorbsMonodromy P.p ↔ monodromy A P.X.of ≫ π P = π P := by
    change monodromy A P.X.of ≫ under P.p = under P.p ↔ _
    rw [← π_ι]
    exact ⟨fun h => by simpa using congrArg (· ≫ π P) h, fun h => by rw [reassoc_of% h]⟩
  rw [h1]
  constructor
  · intro h
    have h2 := monodromy_act (A := A) P.X.of
    have h3 := exchange_act (A := A) P.X.of
    rw [act, ← monodromy_naturality_assoc, reassoc_of% h2, act_π, ← comp_whiskerRight_assoc, h,
      ← act_π, reassoc_of% h3]
  · intro h
    have h2 : (FreeMod.unit A P.X.of ≫ π P) ▷ A ≫ act P = π P := by
      rw [comp_whiskerRight, Category.assoc, ← act_π, FreeMod.unit_whiskerRight_act_assoc]
    rw [← h2, ← monodromy_naturality_assoc, h]

end

/-- The map of underlying objects given by a map of direct summands of free modules. -/
def mapHom (f : P ⟶ R) : underlying P ⟶ underlying R :=
  ι P ≫ under f.f ≫ π R

/-- The map of underlying objects and the projections. -/
@[reassoc]
theorem π_mapHom (f : P ⟶ R) : π P ≫ mapHom f = under f.f ≫ π R := by
  have h : under P.p ≫ under f.f = under f.f := congrArg FreeModule.Hom.map (Karoubi.p_comp f)
  rw [← π_ι, Category.assoc] at h
  rw [mapHom, reassoc_of% h]

/-- The map of underlying objects determines the map. -/
theorem π_mapHom_ι (f : P ⟶ R) : π P ≫ mapHom f ≫ ι R = under f.f := by
  rw [π_mapHom_assoc, π_ι]
  exact congrArg FreeModule.Hom.map (Karoubi.comp_p f)

/-- The map of underlying objects is a module map. -/
theorem act_mapHom (f : P ⟶ R) : act P ≫ mapHom f = mapHom f ▷ A ≫ act R := by
  rw [act, Category.assoc, Category.assoc, π_mapHom, ← map_act_assoc, act_π]
  simp [mapHom]

/-- The map of underlying objects of an identity. -/
theorem mapHom_id : mapHom (𝟙 P) = 𝟙 (underlying P) := by
  change ι P ≫ under P.p ≫ π P = _
  rw [← π_ι]
  simp

/-- The map of underlying objects of a composite. -/
theorem mapHom_comp (f : P ⟶ R) (g : R ⟶ S) : mapHom (f ≫ g) = mapHom f ≫ mapHom g := by
  change ι P ≫ (under f.f ≫ under g.f) ≫ π S = _
  rw [Category.assoc, ← π_mapHom, ← π_mapHom_assoc, ι_π_assoc]

/-- The map of direct summands of free modules given by a module map of underlying objects. -/
def ofMapHom (g : underlying P ⟶ underlying R) (h : act P ≫ g = g ▷ A ≫ act R) : P ⟶ R where
  f :=
    { map := π P ≫ g ≫ ι R
      comm := by
        have h1 : (π P ≫ g ≫ ι R) ▷ A ≫ FreeMod.act A R.X.of =
            FreeMod.act A P.X.of ≫ π P ≫ g ≫ ι R := by
          rw [act_π_assoc, reassoc_of% h, act_ι]
          simp
        exact h1.trans (Category.assoc _ _ _) }
  comm := by
    refine FreeModule.hom_ext ?_
    change under P.p ≫ (π P ≫ g ≫ ι R) ≫ under R.p = π P ≫ g ≫ ι R
    rw [← π_ι, ← π_ι]
    simp

/-- The map given by a module map of underlying objects gives it back. -/
theorem mapHom_ofMapHom (g : underlying P ⟶ underlying R) (h : act P ≫ g = g ▷ A ≫ act R) :
    mapHom (ofMapHom g h) = g := by
  change ι P ≫ (π P ≫ g ≫ ι R) ≫ π R = g
  simp

/-! ### The functor -/

variable [IsCommMonObj A]

variable (P) in
/-- The underlying module of a direct summand of a free module. -/
def toMod : Mod Q A :=
  ofRight (act P) (act_one P) (act_mul P)

variable (P) in
/-- The right action on the underlying module. -/
theorem rightAct_toMod : rightAct (toMod P) = act P :=
  rightAct_ofRight _ _ _

variable (A) in
/-- The underlying local module of a local summand of a free module. -/
def functor : Canon.LocalModules A ⥤ CategoryTheory.LocalMod A where
  obj P := ⟨toMod P.obj, (localModules_iff _).2 <| by
    rw [rightAct_toMod]
    exact (absorbsMonodromy_iff P.obj).1 P.property⟩
  map {P R} f := ObjectProperty.homMk <| homMk (M := toMod P.obj) (N := toMod R.obj)
    (mapHom f.hom) <| by
      rw [rightAct_toMod, rightAct_toMod]
      exact act_mapHom f.hom
  map_id P := by ext; exact mapHom_id
  map_comp f g := by ext; exact mapHom_comp f.hom g.hom

/-- Maps of the underlying local modules commute with the right actions. -/
theorem act_hom {P R : Canon.LocalModules A} (f : (functor A).obj P ⟶ (functor A).obj R) :
    act P.obj ≫ f.hom.hom = f.hom.hom ▷ A ≫ act R.obj := by
  have h := rightAct_hom (M := toMod P.obj) (N := toMod R.obj) f.hom
  rwa [rightAct_toMod, rightAct_toMod] at h

variable (A) in
/-- The functor is fully faithful. -/
def fullyFaithfulFunctor : (functor A).FullyFaithful where
  preimage f := ObjectProperty.homMk (ofMapHom f.hom.hom (act_hom f))
  map_preimage f := by
    ext
    exact mapHom_ofMapHom _ (act_hom f)
  preimage_map f := by
    ext
    exact π_mapHom_ι f.hom

/-- A module that is the image of the idempotent of a direct summand of a free module is the
underlying module of that direct summand. -/
def isoOfSplit (M : Mod Q A) (s : M.X ⟶ P.X.of ⊗ A) (t : P.X.of ⊗ A ⟶ M.X)
    (hs : rightAct M ≫ s = s ▷ A ≫ FreeMod.act A P.X.of)
    (ht : FreeMod.act A P.X.of ≫ t = t ▷ A ≫ rightAct M) (hst : s ≫ t = 𝟙 M.X)
    (hts : t ≫ s = under P.p) : toMod P ≅ M where
  hom := homMk (M := toMod P) (ι P ≫ t) <| by
    have h : act P ≫ ι P ≫ t = (ι P ≫ t) ▷ A ≫ rightAct M := by
      rw [act_ι_assoc, ht, comp_whiskerRight, Category.assoc]
    rw [rightAct_toMod]
    exact h
  inv := homMk (N := toMod P) (s ≫ π P) <| by
    have h : rightAct M ≫ s ≫ π P = (s ≫ π P) ▷ A ≫ act P := by
      rw [reassoc_of% hs, act_π, comp_whiskerRight, Category.assoc]
    rw [rightAct_toMod]
    exact h
  hom_inv_id := by
    have h : (ι P ≫ t) ≫ s ≫ π P = 𝟙 _ := by
      rw [Category.assoc, reassoc_of% hts, ← π_ι, Category.assoc, ι_π_assoc, ι_π]
    ext
    exact h
  inv_hom_id := by
    have h : (s ≫ π P) ≫ ι P ≫ t = 𝟙 M.X := by
      have h' := π_ι P
      rw [Category.assoc, reassoc_of% h', ← hts, Category.assoc, reassoc_of% hst, hst]
    ext
    exact h

/-! ### The image of the functor -/

section Section

variable {M : CategoryTheory.LocalMod A}

omit [IsIdempotentComplete Q] in
variable (M) in
/-- The action is a module map out of a free module. -/
@[reassoc]
theorem act_act : FreeMod.act A M.obj.X ≫ rightAct M.obj = rightAct M.obj ▷ A ≫ rightAct M.obj :=
  TensorCat.LocalMod.freeModAct_act (toRight M)

variable {s : M.obj.X ⟶ M.obj.X ⊗ A} (hs : s ≫ rightAct M.obj = 𝟙 M.obj.X)
  (hs' : rightAct M.obj ≫ s = s ▷ A ≫ FreeMod.act A M.obj.X)

/-- A module whose action has a section of modules, as a direct summand of the free module on it. -/
def summand : ModuleCompletion (centralOf A) where
  X := ⟨M.obj.X⟩
  p :=
    { map := rightAct M.obj ≫ s
      comm := by
        have h : (rightAct M.obj ≫ s) ▷ A ≫ FreeMod.act A M.obj.X =
            FreeMod.act A M.obj.X ≫ rightAct M.obj ≫ s := by
          rw [comp_whiskerRight, Category.assoc, ← hs', act_act_assoc]
        exact h.trans (Category.assoc _ _ _) }
  idem := by
    refine FreeModule.hom_ext ?_
    change (rightAct M.obj ≫ s) ≫ rightAct M.obj ≫ s = rightAct M.obj ≫ s
    rw [Category.assoc, reassoc_of% hs]

include hs hs' in
/-- Such a module comes from a direct summand of a free module. -/
theorem mem_essImage : (functor A).essImage M :=
  ⟨⟨summand hs hs', by
    have h := (localModules_iff M.obj).1 M.property
    have h' : monodromy A M.obj.X ≫ rightAct M.obj ≫ s = rightAct M.obj ≫ s := by
      rw [reassoc_of% h]
    exact h'⟩,
  ⟨(Mod.localModules A).isoMk <| isoOfSplit (P := summand hs hs') M.obj s (rightAct M.obj) hs'
    (act_act M) hs rfl⟩⟩

end Section

/-- **The image of the functor.** A local module comes from a direct summand of a free module exactly
when its action has a section of modules. -/
theorem essImage_iff (M : CategoryTheory.LocalMod A) :
    (functor A).essImage M ↔ ∃ s : M.obj.X ⟶ M.obj.X ⊗ A,
      s ≫ rightAct M.obj = 𝟙 M.obj.X ∧ rightAct M.obj ≫ s = s ▷ A ≫ FreeMod.act A M.obj.X := by
  refine ⟨fun ⟨P, ⟨e⟩⟩ => ?_, fun ⟨_, hs, hs'⟩ => mem_essImage hs hs'⟩
  obtain ⟨f, hf⟩ : ∃ f : P.obj.X.of ⟶ underlying P.obj, f ▷ A ≫ act P.obj = π P.obj :=
    ⟨FreeMod.unit A P.obj.X.of ≫ π P.obj, by
      rw [comp_whiskerRight, Category.assoc, ← act_π, FreeMod.unit_whiskerRight_act_assoc]⟩
  obtain ⟨i, hi⟩ : ∃ i : M.obj.X ⟶ underlying P.obj, i = e.inv.hom.hom := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : underlying P.obj ⟶ M.obj.X, q = e.hom.hom.hom := ⟨_, rfl⟩
  have hi' : rightAct M.obj ≫ i = i ▷ A ≫ act P.obj := by
    rw [hi, ← rightAct_toMod]
    exact rightAct_hom e.inv.hom
  have hq' : act P.obj ≫ q = q ▷ A ≫ rightAct M.obj := by
    rw [hq, ← rightAct_toMod]
    exact rightAct_hom e.hom.hom
  have h : i ≫ q = 𝟙 M.obj.X := by
    rw [hi, hq]
    exact congrArg (fun g => g.hom.hom) e.inv_hom_id
  refine ⟨i ≫ ι P.obj ≫ (f ≫ q) ▷ A, ?_, ?_⟩
  · rw [comp_whiskerRight, Category.assoc, Category.assoc, Category.assoc, ← hq', reassoc_of% hf,
      ι_π_assoc, h]
  · rw [reassoc_of% hi', comp_whiskerRight i, comp_whiskerRight (ι P.obj), Category.assoc,
      Category.assoc, FreeMod.act_naturality, act_ι_assoc]

/-- Every local module over a separable algebra comes from a direct summand of a free module. -/
theorem essSurj (hA : IsSeparableAlgebra A) : (functor A).EssSurj where
  mem_essImage M := mem_essImage (TensorCat.LocalMod.sec_act hA (toRight M))
    (TensorCat.LocalMod.act_sec hA (toRight M))

variable (A) in
/-- **Local modules.** Over a separable commutative algebra, the local modules of the proofs, which
are direct summands of free modules, form the official category of local modules: an idempotent
corresponds to its image, with the action of the algebra. -/
def equivalence (hA : IsSeparableAlgebra A) :
    Canon.LocalModules A ≌ CategoryTheory.LocalMod A :=
  haveI := (fullyFaithfulFunctor A).full
  haveI := (fullyFaithfulFunctor A).faithful
  haveI := essSurj hA
  haveI : (functor A).IsEquivalence := { }
  (functor A).asEquivalence

end Published3.Links.LocalModules
