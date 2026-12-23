/-
Module modifications out of the regular module are their values at the unit.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ModificationSquares

/-!
# Evaluation of module modifications at the unit

For module transformations `θ`, `φ : F ⟶ G` between module 2-functors out of the regular module
2-category of a monoidal 2-category, a 2-morphism `θ_I ⟶ φ_I` extends in exactly one way to a
module modification. At `c ⊗ I` it is forced by the comparisons, at `c` by the unitor `c ⊗ I ⟶ c`.

* `HigherFusion.ModuleTwoFunctor.natAt_actHom`, `HigherFusion.ModuleTwoFunctor.natAt_unitApp`: the
  naturality of forced values for any module 2-category.
* `HigherFusion.ModuleTwoFunctor.existsUnique_isModuleModification`: the extension.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.Bicategory

variable {B : Type u₂} [Bicategory.{w₂, v₂} B]

/-- Whiskering on the right with an equivalence is faithful. -/
theorem IsEquivalence.whiskerRight_injective {a b c : B} {f : b ⟶ c} (hf : IsEquivalence f)
    {p q : a ⟶ b} {x y : p ⟶ q} (h : x ▷ f = y ▷ f) : x = y := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hf
  exact ((Equivalence.mkOfAdjointifyCounit η ε).postcompEquivalence a).functor.map_injective h

/-- A component of a pseudonatural equivalence is an equivalence. -/
theorem isEquivalence_app {D : Type u₁} [Bicategory.{w₁, v₁} D] {P Q : D ⥤ᵖ B}
    (e : Bicategory.Equivalence P Q) (a : D) : IsEquivalence (e.hom.app a) :=
  ⟨e.inv.app a, ⟨⟨e.unit.hom.as.app a, e.unit.inv.as.app a,
      congrArg (fun t => t.as.app a) e.unit.hom_inv_id,
      congrArg (fun t => t.as.app a) e.unit.inv_hom_id⟩⟩,
    ⟨⟨e.counit.hom.as.app a, e.counit.inv.as.app a,
      congrArg (fun t => t.as.app a) e.counit.hom_inv_id,
      congrArg (fun t => t.as.app a) e.counit.inv_hom_id⟩⟩⟩

/-- A cube with five commuting faces: the face between the middle 1-morphisms commutes after
whiskering with the first leg. -/
theorem SquareComm.cube_middle {a a' b b' c c' d d' : B} {m : a ⟶ a'} {u : c ⟶ c'} {v : b ⟶ b'}
    {k : d ⟶ d'} {P : c ⟶ a} {P' : c' ⟶ a'} {Q Q₂ : a ⟶ b} {Q' Q₂' : a' ⟶ b'}
    {R R₂ : c ⟶ d} {R' R₂' : c' ⟶ d'} {S : d ⟶ b} {S' : d' ⟶ b'}
    {L₁ : u ≫ P' ≅ P ≫ m} {L₂ : m ≫ Q' ≅ Q ≫ v} {L₂₂ : m ≫ Q₂' ≅ Q₂ ≫ v}
    {R₁ : u ≫ R' ≅ R ≫ k} {R₁₂ : u ≫ R₂' ≅ R₂ ≫ k} {T : k ≫ S' ≅ S ≫ v}
    {w : P ≫ Q ≅ R ≫ S} {w' : P' ≫ Q' ≅ R' ≫ S'} {w₂ : P ≫ Q₂ ≅ R₂ ≫ S}
    {w₂' : P' ≫ Q₂' ≅ R₂' ≫ S'} {gQ : Q ⟶ Q₂} {gQ' : Q' ⟶ Q₂'} {gR : R ⟶ R₂}
    {gR' : R' ⟶ R₂'}
    (h₁ : SquareComm (pasteNat L₁ L₂) (pasteNat R₁ T) w.hom w'.hom)
    (h₂ : SquareComm (pasteNat L₁ L₂₂) (pasteNat R₁₂ T) w₂.hom w₂'.hom)
    (hR : SquareComm R₁ R₁₂ gR gR')
    (h : P ◁ gQ ≫ w₂.hom = w.hom ≫ gR ▷ S)
    (h' : P' ◁ gQ' ≫ w₂'.hom = w'.hom ≫ gR' ▷ S') :
    P ◁ (m ◁ gQ' ≫ L₂₂.hom) = P ◁ (L₂.hom ≫ gQ ▷ v) := by
  have e : SquareComm (pasteNat L₁ L₂) (pasteNat R₁₂ T) (w.hom ≫ gR ▷ S) (w'.hom ≫ gR' ▷ S') :=
    h₁.comp (hR.whiskerRight T)
  unfold SquareComm at e h₂
  rw [← h, ← h'] at e
  rw [whiskerLeft_comp u, Category.assoc, h₂, comp_whiskerRight, ← Category.assoc,
    ← Category.assoc, cancel_mono] at e
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc] at e
  rw [← cancel_epi (L₁.hom ▷ Q' ≫ (α_ P m Q').hom), ← cancel_mono (α_ P Q₂ v).inv]
  calc ((L₁.hom ▷ Q' ≫ (α_ P m Q').hom) ≫ P ◁ (m ◁ gQ' ≫ L₂₂.hom)) ≫ (α_ P Q₂ v).inv
      = 𝟙 _ ⊗≫ (L₁.hom ▷ Q' ≫ (P ≫ m) ◁ gQ') ⊗≫ P ◁ L₂₂.hom ⊗≫ 𝟙 _ := by bicategory
    _ = (α_ u P' Q').hom ≫ (u ◁ P' ◁ gQ' ≫ (α_ u P' Q₂').inv ≫ L₁.hom ▷ Q₂' ≫
          (α_ P m Q₂').hom ≫ P ◁ L₂₂.hom ≫ (α_ P Q₂ v).inv) := by
        rw [← whisker_exchange]; bicategory
    _ = _ := by rw [e]; bicategory

end CategoryTheory.Bicategory

namespace HigherFusion.ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₃} [Bicategory.{w₃, v₃} M] {A : ModuleTwoCategory MC M}
  {N : Type u₂} [Bicategory.{w₂, v₂} N] {B : ModuleTwoCategory MC N}
  {F G : ModuleTwoFunctor A B} {θ φ : Transformation F G}

/-- The square of `x` commutes with `s` and `t`. -/
abbrev NatAt (θ φ : Transformation F G) {p q : M} (x : p ⟶ q)
    (s : θ.trans.app p ⟶ φ.trans.app p) (t : θ.trans.app q ⟶ φ.trans.app q) : Prop :=
  SquareComm (θ.trans.naturality x) (φ.trans.naturality x) s t

namespace NatAt

variable {p q r : M}

/-- The square of an identity commutes with every 2-morphism. -/
theorem id (s : θ.trans.app p ⟶ φ.trans.app p) : NatAt θ φ (𝟙 p) s s := by
  unfold NatAt SquareComm
  rw [Pseudofunctor.StrongTrans.naturality_id_hom, Pseudofunctor.StrongTrans.naturality_id_hom,
    ← Category.assoc, whisker_exchange]
  simp only [Category.assoc]
  congr 1
  simp only [rightUnitor_inv_naturality_assoc]
  rw [whisker_exchange, ← comp_whiskerRight_assoc, leftUnitor_naturality, comp_whiskerRight_assoc]

/-- Isomorphic 1-morphisms have squares that commute with the same 2-morphisms. -/
theorem congr {x y : p ⟶ q} (e : x ≅ y) {s t} (h : NatAt θ φ x s t) : NatAt θ φ y s t := by
  unfold NatAt SquareComm at *
  rw [← cancel_epi (F.map₂ e.hom ▷ θ.trans.app q), ← Category.assoc, ← whisker_exchange,
    Category.assoc, φ.trans.naturality_naturality e.hom, reassoc_of% h,
    reassoc_of% (θ.trans.naturality_naturality e.hom), whisker_exchange]

/-- Squares paste. -/
theorem comp {x : p ⟶ q} {y : q ⟶ r} {s t u} (h : NatAt θ φ x s t) (h' : NatAt θ φ y t u) :
    NatAt θ φ (x ≫ y) s u := by
  unfold NatAt SquareComm at *
  rw [Pseudofunctor.StrongTrans.naturality_comp_hom, Pseudofunctor.StrongTrans.naturality_comp_hom,
    ← Category.assoc, whisker_exchange]
  simp only [Category.assoc]
  congr 1
  calc
    _ = 𝟙 _ ⊗≫ F.map x ◁ (F.map y ◁ u ≫ (φ.trans.naturality y).hom) ⊗≫
          (φ.trans.naturality x).hom ▷ G.map y ⊗≫
          φ.trans.app p ◁ (G.mapComp x y).inv := by bicategory
    _ = 𝟙 _ ⊗≫ F.map x ◁ (θ.trans.naturality y).hom ⊗≫
          (F.map x ◁ t ≫ (φ.trans.naturality x).hom) ▷ G.map y ⊗≫
          φ.trans.app p ◁ (G.mapComp x y).inv := by rw [h']; bicategory
    _ = 𝟙 _ ⊗≫ F.map x ◁ (θ.trans.naturality y).hom ⊗≫
          (θ.trans.naturality x).hom ▷ G.map y ⊗≫
          (s ▷ (G.map x ≫ G.map y) ≫ φ.trans.app p ◁ (G.mapComp x y).inv) := by
        rw [h]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The target is determined by the source along an equivalence. -/
theorem target_unique {x : p ⟶ q} (hx : IsEquivalence (F.map x)) {s t t'} (h : NatAt θ φ x s t)
    (h' : NatAt θ φ x s t') : t = t' :=
  hx.whiskerLeft_injective ((cancel_mono _).1 (h.trans h'.symm))

/-- The source is determined by the target along an equivalence. -/
theorem source_unique {x : p ⟶ q} (hx : IsEquivalence (G.map x)) {s s' t} (h : NatAt θ φ x s t)
    (h' : NatAt θ φ x s' t) : s = s' :=
  hx.whiskerRight_injective ((cancel_epi _).1 (h.symm.trans h'))

/-- A source has a target along an equivalence. -/
theorem exists_target {x : p ⟶ q} (hx : IsEquivalence (F.map x))
    (s : θ.trans.app p ⟶ φ.trans.app p) : ∃ t, NatAt θ φ x s t := by
  obtain ⟨t, ht⟩ := hx.exists_whiskerLeft_eq
    ((θ.trans.naturality x).hom ≫ s ▷ G.map x ≫ (φ.trans.naturality x).inv)
  exact ⟨t, by unfold NatAt SquareComm; rw [ht]; simp⟩

/-- A square commutes when its composite with an equivalence before it and that equivalence do. -/
theorem of_comp {x : p ⟶ q} {y : q ⟶ r} (hx : IsEquivalence (F.map x)) {s t u}
    (h : NatAt θ φ x s t) (h' : NatAt θ φ (x ≫ y) s u) : NatAt θ φ y t u := by
  unfold NatAt SquareComm at *
  refine hx.whiskerLeft_injective ?_
  rw [Pseudofunctor.StrongTrans.naturality_comp_hom, Pseudofunctor.StrongTrans.naturality_comp_hom,
    ← Category.assoc, whisker_exchange] at h'
  simp only [Category.assoc, cancel_epi] at h'
  let K : F.map x ≫ φ.trans.app q ≫ G.map y ⟶ φ.trans.app p ≫ G.map (x ≫ y) :=
    𝟙 _ ⊗≫ (φ.trans.naturality x).hom ▷ G.map y ⊗≫ φ.trans.app p ◁ (G.mapComp x y).inv
  have e : (F.map x ◁ (F.map y ◁ u ≫ (φ.trans.naturality y).hom)) ≫ K =
      (F.map x ◁ ((θ.trans.naturality y).hom ≫ t ▷ G.map y)) ≫ K := by
    calc _ = (α_ _ _ _).inv ≫ ((F.map x ≫ F.map y) ◁ u ≫ (α_ _ _ _).hom ≫
            F.map x ◁ (φ.trans.naturality y).hom ≫ (α_ _ _ _).inv ≫
            (φ.trans.naturality x).hom ▷ G.map y ≫ (α_ _ _ _).hom ≫
            φ.trans.app p ◁ (G.mapComp x y).inv) := by simp only [K]; bicategory
      _ = (α_ _ _ _).inv ≫ ((α_ _ _ _).hom ≫ F.map x ◁ (θ.trans.naturality y).hom ≫
            (α_ _ _ _).inv ≫ (θ.trans.naturality x).hom ▷ G.map y ≫ (α_ _ _ _).hom ≫
            θ.trans.app p ◁ (G.mapComp x y).inv ≫ s ▷ G.map (x ≫ y)) := by rw [h']
      _ = 𝟙 _ ⊗≫ F.map x ◁ (θ.trans.naturality y).hom ⊗≫
            ((θ.trans.naturality x).hom ≫ s ▷ G.map x) ▷ G.map y ⊗≫
            φ.trans.app p ◁ (G.mapComp x y).inv := by
          rw [whisker_exchange]; bicategory
      _ = _ := by rw [← h]; simp only [K]; bicategory
  have : IsIso K := by simp only [K, bicategoricalComp]; infer_instance
  exact (cancel_mono K).1 e

end NatAt

/-- The components of `χ` are equivalences. -/
theorem isEquivalence_χApp (F : ModuleTwoFunctor A B) (c : C) (m : M) :
    IsEquivalence (F.χApp c m) := by
  obtain ⟨e, he⟩ := F.χ_isEquivalence (c, m)
  exact ⟨e.inv, ⟨e.unit ≪≫ eqToIso (by rw [he]; rfl)⟩,
    ⟨eqToIso (by rw [he]; rfl) ≪≫ e.counit⟩⟩

open ModuleTwoFunctorData

/-- At `(c, m)` the comparisons carry a 2-morphism at `m` to a natural one at `c ▷ m`. -/
theorem natAt_actHom {c c' : C} {m : M} (f : c ⟶ c') {h : θ.trans.app m ⟶ φ.trans.app m}
    {s : θ.trans.app (A.actObj c m) ⟶ φ.trans.app (A.actObj c m)}
    {t : θ.trans.app (A.actObj c' m) ⟶ φ.trans.app (A.actObj c' m)}
    (hs : F.χApp c m ◁ s ≫ (φ.comparison c m).hom =
      (θ.comparison c m).hom ≫ B.act.map₂ (f := 𝟙 c ×ₘ θ.trans.app m)
        (g := 𝟙 c ×ₘ φ.trans.app m) (𝟙 (𝟙 c) ×ₘ h) ▷ G.χApp c m)
    (ht : F.χApp c' m ◁ t ≫ (φ.comparison c' m).hom =
      (θ.comparison c' m).hom ≫ B.act.map₂ (f := 𝟙 c' ×ₘ θ.trans.app m)
        (g := 𝟙 c' ×ₘ φ.trans.app m) (𝟙 (𝟙 c') ×ₘ h) ▷ G.χApp c' m) :
    NatAt θ φ (A.actHom f (𝟙 m)) s t := by
  refine (F.isEquivalence_χApp c m).whiskerLeft_injective ?_
  exact SquareComm.cube_middle (θ.comparison_naturality f (𝟙 _)) (φ.comparison_naturality f (𝟙 _))
    (B.actNat_squareComm₂ (idNat f) (NatAt.id (θ := θ) (φ := φ) h)) hs ht

/-- The unit equations carry the 2-morphism at `I ▷ m` back to the one at `m`. -/
theorem natAt_unitApp {m : M} {h : θ.trans.app m ⟶ φ.trans.app m}
    {s : θ.trans.app (A.actObj MC.tensorUnit.unit m) ⟶ φ.trans.app (A.actObj MC.tensorUnit.unit m)}
    (hs : F.χApp MC.tensorUnit.unit m ◁ s ≫ (φ.comparison MC.tensorUnit.unit m).hom =
      (θ.comparison MC.tensorUnit.unit m).hom ≫
        B.act.map₂ (f := 𝟙 MC.tensorUnit.unit ×ₘ θ.trans.app m)
          (g := 𝟙 MC.tensorUnit.unit ×ₘ φ.trans.app m) (𝟙 (𝟙 MC.tensorUnit.unit) ×ₘ h) ▷
          G.χApp MC.tensorUnit.unit m) :
    NatAt θ φ (A.unitApp m) s h := by
  have hu : B.unitApp (F.obj m) ◁ h ≫ (B.unitNat (φ.trans.app m)).inv =
      (B.unitNat (θ.trans.app m)).inv ≫
        B.act.map₂ (f := 𝟙 MC.tensorUnit.unit ×ₘ θ.trans.app m)
          (g := 𝟙 MC.tensorUnit.unit ×ₘ φ.trans.app m) (𝟙 (𝟙 MC.tensorUnit.unit) ×ₘ h) ▷
          B.unitApp (G.obj m) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (B.unit.hom.naturality_naturality h).symm
  unfold NatAt SquareComm
  refine (F.isEquivalence_χApp _ m).whiskerLeft_injective ?_
  let K : F.χApp MC.tensorUnit.unit m ≫
        φ.trans.app (A.actObj MC.tensorUnit.unit m) ≫ G.map (A.unitApp m) ⟶
      (B.actHom (𝟙 MC.tensorUnit.unit) (φ.trans.app m) ≫ G.χApp MC.tensorUnit.unit m) ≫
        G.map (A.unitApp m) :=
    𝟙 _ ⊗≫ (φ.comparison MC.tensorUnit.unit m).hom ▷ G.map (A.unitApp m)
  have : IsIso K := by simp only [K, bicategoricalComp]; infer_instance
  rw [← cancel_mono K, ← cancel_epi ((F.γ m).hom ▷ θ.trans.app m ≫ (α_ _ _ _).hom)]
  calc
    _ = ((F.γ m).hom ▷ θ.trans.app m ≫
          (F.χApp MC.tensorUnit.unit m ≫ F.map (A.unitApp m)) ◁ h) ⊗≫
          F.χApp MC.tensorUnit.unit m ◁ (φ.trans.naturality (A.unitApp m)).hom ⊗≫
          (φ.comparison MC.tensorUnit.unit m).hom ▷ G.map (A.unitApp m) := by
        simp only [K]; bicategory
    _ = B.unitApp (F.obj m) ◁ h ≫
          ((F.γ m).hom ▷ φ.trans.app m ⊗≫
            F.χApp MC.tensorUnit.unit m ◁ (φ.trans.naturality (A.unitApp m)).hom ⊗≫
            (φ.comparison MC.tensorUnit.unit m).hom ▷ G.map (A.unitApp m)) := by
        rw [← whisker_exchange]; bicategory
    _ = B.unitApp (F.obj m) ◁ h ≫ ((B.unitNat (φ.trans.app m)).inv ⊗≫
          B.actHom (𝟙 MC.tensorUnit.unit) (φ.trans.app m) ◁ (G.γ m).hom ⊗≫ 𝟙 _) := by
        rw [φ.unit_axiom m]
    _ = (B.unitApp (F.obj m) ◁ h ≫ (B.unitNat (φ.trans.app m)).inv) ⊗≫
          B.actHom (𝟙 MC.tensorUnit.unit) (φ.trans.app m) ◁ (G.γ m).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = (B.unitNat (θ.trans.app m)).inv ⊗≫
          (B.act.map₂ (f := 𝟙 MC.tensorUnit.unit ×ₘ θ.trans.app m)
              (g := 𝟙 MC.tensorUnit.unit ×ₘ φ.trans.app m) (𝟙 (𝟙 MC.tensorUnit.unit) ×ₘ h) ▷
              B.unitApp (G.obj m) ≫
            B.actHom (𝟙 MC.tensorUnit.unit) (φ.trans.app m) ◁ (G.γ m).hom) ⊗≫ 𝟙 _ := by
        rw [hu]; bicategory
    _ = ((B.unitNat (θ.trans.app m)).inv ⊗≫
          B.actHom (𝟙 MC.tensorUnit.unit) (θ.trans.app m) ◁ (G.γ m).hom ⊗≫
            𝟙 ((B.actHom (𝟙 MC.tensorUnit.unit) (θ.trans.app m) ≫
              G.χApp MC.tensorUnit.unit m) ≫ G.map (A.unitApp m))) ⊗≫
          B.act.map₂ (f := 𝟙 MC.tensorUnit.unit ×ₘ θ.trans.app m)
            (g := 𝟙 MC.tensorUnit.unit ×ₘ φ.trans.app m) (𝟙 (𝟙 MC.tensorUnit.unit) ×ₘ h) ▷
            G.χApp MC.tensorUnit.unit m ▷ G.map (A.unitApp m) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = (F.γ m).hom ▷ θ.trans.app m ⊗≫
          F.χApp MC.tensorUnit.unit m ◁ (θ.trans.naturality (A.unitApp m)).hom ⊗≫
          ((θ.comparison MC.tensorUnit.unit m).hom ≫
            B.act.map₂ (f := 𝟙 MC.tensorUnit.unit ×ₘ θ.trans.app m)
              (g := 𝟙 MC.tensorUnit.unit ×ₘ φ.trans.app m) (𝟙 (𝟙 MC.tensorUnit.unit) ×ₘ h) ▷
              G.χApp MC.tensorUnit.unit m) ▷ G.map (A.unitApp m) ⊗≫ 𝟙 _ := by
        rw [← θ.unit_axiom m]; bicategory
    _ = _ := by rw [← hs]; simp only [K]; bicategory

/-- A 2-morphism at the unit extends in exactly one way to a module modification. -/
theorem existsUnique_isModuleModification
    {F G : ModuleTwoFunctor (ModuleTwoCategory.regular MC) B} {θ φ : Transformation F G}
    (h : θ.trans.app MC.tensorUnit.unit ⟶ φ.trans.app MC.tensorUnit.unit) :
    ∃! Γ : θ.trans ⟶ φ.trans,
      Transformation.IsModuleModification Γ ∧ Γ.as.app MC.tensorUnit.unit = h := by
  let I := MC.tensorUnit.unit
  let R := ModuleTwoCategory.regular MC
  have hχ : ∀ c, IsEquivalence (F.χApp c I) := fun c => F.isEquivalence_χApp c I
  have hρ : ∀ c, IsEquivalence (MC.tensorUnit.rApp c) :=
    fun c => isEquivalence_app MC.tensorUnit.rightUnitor c
  -- the forced values at `c ⊗ I`, then at `c`
  choose s hs using fun c => (hχ c).exists_whiskerLeft_eq ((θ.comparison c I).hom ≫
    B.act.map₂ (f := 𝟙 c ×ₘ θ.trans.app I) (g := 𝟙 c ×ₘ φ.trans.app I) (𝟙 (𝟙 c) ×ₘ h) ▷
      G.χApp c I ≫ (φ.comparison c I).inv)
  replace hs : ∀ c, F.χApp c I ◁ s c ≫ (φ.comparison c I).hom = (θ.comparison c I).hom ≫
      B.act.map₂ (f := 𝟙 c ×ₘ θ.trans.app I) (g := 𝟙 c ×ₘ φ.trans.app I) (𝟙 (𝟙 c) ×ₘ h) ▷
        G.χApp c I := fun c => by rw [hs c]; simp
  choose g hg₀ using fun c =>
    NatAt.exists_target (θ := θ) (φ := φ) ((hρ c).map' F.toPseudofunctor) (s c)
  -- they are natural
  have hg : ∀ {c c' : C} (f : c ⟶ c'), NatAt θ φ f (g c) (g c') := fun {c c'} f =>
    NatAt.of_comp ((hρ c).map' F.toPseudofunctor) (hg₀ c)
      (((natAt_actHom f (hs c) (hs c')).comp (hg₀ c')).congr (MC.tensorUnit.rNat f))
  have hsg : ∀ c, g (R.actObj c I) = s c := fun c =>
    NatAt.source_unique ((hρ c).map' G.toPseudofunctor) (hg (MC.tensorUnit.rApp c)) (hg₀ c)
  -- the unit equations give the value at the unit
  have hI : g I = h :=
    NatAt.target_unique ((isEquivalence_app MC.tensorUnit.leftUnitor I).map' F.toPseudofunctor)
      ((congrArg (fun z => NatAt θ φ (R.unitApp I) z (g I)) (hsg I)).mp (hg (R.unitApp I)))
      (natAt_unitApp (hs I))
  have hmod₀ : ∀ c, IsModificationAt θ φ g c I := fun c => by
    unfold IsModificationAt
    rw [hI]
    exact (congrArg (fun z => F.χApp c I ◁ z ≫ (φ.comparison c I).hom) (hsg c)).trans (hs c)
  refine ⟨⟨⟨g, fun f => hg f⟩⟩, ⟨fun c m => ?_, hI⟩, ?_⟩
  · exact IsModificationAt.map hg
      (IsModificationAt.assoc hg (hmod₀ (MC.tensorObj c m)) (hmod₀ m))
      (MC.tensorUnit.rApp m) ((hρ m).map' F.toPseudofunctor)
  · rintro Γ ⟨hΓ, hΓI⟩
    refine Pseudofunctor.StrongTrans.homCategory.ext fun c => ?_
    have e : Γ.as.app (R.actObj c I) = s c := by
      refine (hχ c).whiskerLeft_injective ((cancel_mono (φ.comparison c I).hom).1 ?_)
      refine ((hΓ c I).trans ?_).trans (hs c).symm
      rw [← hΓI]
    exact NatAt.target_unique ((hρ c).map' F.toPseudofunctor)
      ((congrArg (fun z => NatAt θ φ (MC.tensorUnit.rApp c) z (Γ.as.app c)) e).mp
        (Γ.as.naturality (MC.tensorUnit.rApp c))) (hg₀ c)

end HigherFusion.ModuleTwoFunctor
