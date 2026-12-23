/-
The free and the forgetful module 2-functor of augmented objects are biadjoint.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.AlgRetraction.AdjointCut
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Biadjoint

/-!
# The free biadjunction

Let `σ ⊣ ν` join a free module 2-functor followed by forgetting to the identity, and let `retr` be
the compatible part of `ν`. At an augmented object `σ` followed by `retr` is the identity, the
action being free. So the other zigzag is idempotent; it has the identity as a retract, hence is
the identity as well.

* `HigherFusion.Reduction.zigIdempotent`: one zigzag from the other.
* `HigherFusion.Reduction.isBiadjunction_free`: the biadjunction.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

section Zig

open ModuleTwoFunctor

variable {C : Type*} [Bicategory C] {MC : MonoidalBicategory C} {M : Type*} [Bicategory M]
  {N : Type*} [Bicategory N] {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N}
  {F : ModuleTwoFunctor A B} {G : ModuleTwoFunctor B A}

/-- A zigzag is idempotent where the other is the identity. -/
def zigIdempotent (η : ModuleTwoFunctor.id A ⟶ F.comp G)
    (ε : G.comp F ⟶ ModuleTwoFunctor.id B) (m : M)
    (h : η.trans.app (G.obj (F.obj m)) ≫ G.map (ε.trans.app (F.obj m)) ≅ 𝟙 _) :
    (F.map (η.trans.app m) ≫ ε.trans.app (F.obj m)) ≫
        F.map (η.trans.app m) ≫ ε.trans.app (F.obj m) ≅
      F.map (η.trans.app m) ≫ ε.trans.app (F.obj m) :=
  let x := η.trans.app m
  let y := ε.trans.app (F.obj m)
  α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
    whiskerRightIso (ε.trans.naturality (F.map x)).symm y ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (ε.trans.naturality y).symm) ≪≫
  whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso
    ((F.mapComp (G.map (F.map x)) (G.map y)).symm) y) ≪≫ (α_ _ _ _).symm ≪≫
  whiskerRightIso ((F.mapComp x _).symm ≪≫ F.map₂Iso ((α_ _ _ _).symm ≪≫
    whiskerRightIso (η.trans.naturality x).symm _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso x h ≪≫ ρ_ x)) y

end Zig

open ModuleTwoFunctor

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {k : Type w₀} [Field k]
  [∀ p q : M, Preadditive (p ⟶ q)] [∀ p q : M, Linear k (p ⟶ q)] [LocallyLinear k M]


variable {a : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit} {μ : a ≫ a ⟶ a}
  {η : 𝟙 MC.tensorUnit.unit ⟶ a} {c₀ : 𝟙 MC.tensorUnit.unit ⟶ a ≫ a}
  {m n : (endMonad MC.toTensorAssociator μ η).Alg}


omit [∀ p q : M, Preadditive (p ⟶ q)] in
/-- A splitting of the idempotent passes along a compatible first factor. -/
theorem exists_splitting_comp_left {p : (endMonad MC.toTensorAssociator μ η).Alg} (E : p ⟶ n)
    {f q : n.obj ⟶ m.obj} {f₀ : p.obj ⟶ m.obj} (ξ : E.1 ≫ f ≅ f₀) {i : q ⟶ f} {r : f ⟶ q}
    (hir : i ≫ r = 𝟙 q) (hri : r ≫ i = cut MC c₀ n m f) :
    ∃ (i' : E.1 ≫ q ⟶ f₀) (r' : f₀ ⟶ E.1 ≫ q),
      i' ≫ r' = 𝟙 _ ∧ r' ≫ i' = cut MC c₀ p m f₀ := by
  refine ⟨E.1 ◁ i ≫ ξ.hom, ξ.inv ≫ E.1 ◁ r,
    by simp [← Bicategory.whiskerLeft_comp, hir], ?_⟩
  rw [Category.assoc, ← Bicategory.whiskerLeft_comp_assoc, hri, ← cut_comp_left MC c₀ E.2 f,
    cut_natural, Iso.inv_hom_id_assoc]

omit [∀ p q : M, Preadditive (p ⟶ q)] in
/-- A retraction onto the identity passes to the compatible part after a compatible factor. -/
theorem nonempty_retract_comp_cut (hc₀ : IsCasimir μ η c₀) (x : m ⟶ n) (q : n ⟶ m)
    {f : n.obj ⟶ m.obj} {i : q.1 ⟶ f} {r : f ⟶ q.1} (hri : r ≫ i = cut MC c₀ n m f)
    {y : m.obj ⟶ m.obj} (u : x.1 ≫ f ≅ y) (h : Retract (𝟙 m.obj) y) :
    Nonempty (Retract (𝟙 m) (x ≫ q)) := by
  let s' : 𝟙 m.obj ⟶ x.1 ≫ q.1 := (h.i ≫ u.inv) ≫ x.1 ◁ r
  let r' : x.1 ≫ q.1 ⟶ 𝟙 m.obj := x.1 ◁ i ≫ u.hom ≫ h.r
  refine ⟨⟨s', r', ?_⟩⟩
  change ((h.i ≫ u.inv) ≫ x.1 ◁ r) ≫ x.1 ◁ i ≫ u.hom ≫ h.r = 𝟙 (𝟙 m.obj)
  rw [Category.assoc, ← Bicategory.whiskerLeft_comp_assoc, hri, ← cut_comp_left MC c₀ x.2 f,
    cut_natural, cut_of_mem MC hc₀ (TransMonad.mem_id _), Category.comp_id]
  simp [h.retract]

variable (free : ModuleTwoFunctor (ModuleTwoCategory.regular MC) (algModule MC μ η))
  {ν : free.comp (forgetModule MC μ η) ⟶ ModuleTwoFunctor.id (ModuleTwoCategory.regular MC)}
  {σ : ModuleTwoFunctor.id (ModuleTwoCategory.regular MC) ⟶ free.comp (forgetModule MC μ η)}
  {J : (endMonad MC.toTensorAssociator μ η).Alg} {e₀ : free.obj MC.tensorUnit.unit ⟶ J}
  {g : J.obj ⟶ MC.tensorUnit.unit}

/-- **The free and the forgetful module 2-functor are biadjoint.** The unit is `σ` and the counit
is the compatible part of `ν`. -/
theorem isBiadjunction_free (hc₀ : IsCasimir μ η c₀) (hlin : MC.IsLinear k)
    (hC : IsFiniteSemisimpleTwoCategory M k) (hunit : η ▷ a ≫ μ = (λ_ a).hom)
    (adj : Bicategory.Adjunction σ ν) (he₀ : IsEquivalence e₀)
    (φ : ν.trans.app MC.tensorUnit.unit ≅ e₀.1 ≫ g)
    (hfree : ∀ Y : M, ∃ (F : (partialObj MC.tensor MC.tensorUnit.unit).obj Y ⟶
        (partialObj MC.tensor MC.tensorUnit.unit).obj (MC.tensorObj Y J.obj))
      (e : F ≫ (partialObj MC.tensor MC.tensorUnit.unit).map
          (MC.tensorHom (𝟙 Y) g ≫ MC.tensorUnit.rApp Y) ≅
        (endMonad MC.toTensorAssociator μ η).t.app Y),
      (α_ F _ _).hom ≫
          F ◁ leftAct ((endMonad MC.toTensorAssociator μ η).t.naturality
              (MC.tensorHom (𝟙 Y) g ≫ MC.tensorUnit.rApp Y))
            (tensorAlg MC.toTensorAssociator μ η Y J).aug ≫ e.hom =
        e.hom ▷ _ ≫ (endMonad MC.toTensorAssociator μ η).mul Y)
    (j : σ.trans.app MC.tensorUnit.unit ≫ ν.trans.app MC.tensorUnit.unit ≅ a)
    (h₁ : Retract (𝟙 (free.obj MC.tensorUnit.unit).obj)
      (ν.trans.app MC.tensorUnit.unit ≫ σ.trans.app MC.tensorUnit.unit))
    (retr : (forgetModule MC μ η).comp free ⟶ ModuleTwoFunctor.id (algModule MC μ η))
    (hretr : ∀ m : (endMonad MC.toTensorAssociator μ η).Alg,
      ∃ (i : (retr.trans.app m).1 ⟶ ν.trans.app m.obj)
        (p : ν.trans.app m.obj ⟶ (retr.trans.app m).1),
        i ≫ p = 𝟙 _ ∧ p ≫ i = cut MC c₀ (free.obj m.obj) m (ν.trans.app m.obj)) :
    IsBiadjunction (F := free) (G := forgetModule MC μ η) σ retr := by
  let I := MC.tensorUnit.unit
  -- the zigzag at the augmented objects
  have hzag : ∀ m : (endMonad MC.toTensorAssociator μ η).Alg,
      Nonempty (σ.trans.app m.obj ≫ (retr.trans.app m).1 ≅ 𝟙 m.obj) := by
    intro m
    let Y := m.obj
    obtain ⟨E, ⟨E', ⟨u₁⟩, ⟨u₂⟩⟩, ⟨ψ⟩⟩ := exists_component_factor free ν he₀ φ Y
    obtain ⟨F, e, he⟩ := hfree Y
    let q : (free.obj Y).obj ⟶ Y := (retr.trans.app m).1
    let νY : (free.obj Y).obj ⟶ Y := ν.trans.app Y
    let σY : Y ⟶ (free.obj Y).obj := σ.trans.app Y
    obtain ⟨i, p, hip, hpi⟩ : ∃ (i : q ⟶ νY) (p : νY ⟶ q),
        i ≫ p = 𝟙 q ∧ p ≫ i = cut MC c₀ (free.obj Y) m νY := hretr m
    let v₁ : 𝟙 (free.obj Y).obj ≅ E.1 ≫ E'.1 := TransMonad.isoVal u₁
    let v₂ : E'.1 ≫ E.1 ≅ 𝟙 _ := TransMonad.isoVal u₂
    let f₀ := MC.tensorHom (𝟙 Y) g ≫ MC.tensorUnit.rApp Y
    let ψ' : νY ≅ E.1 ≫ f₀ := ψ
    let ξ : E'.1 ≫ νY ≅ f₀ :=
      whiskerLeftIso _ ψ' ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso v₂ _ ≪≫ λ_ _
    let eqv := Bicategory.Equivalence.mkOfAdjointifyCounit v₁ v₂
    let adjE : Bicategory.Adjunction E.1 E'.1 :=
      ⟨eqv.unit.hom, eqv.counit.hom, eqv.left_triangle_hom, eqv.right_triangle_hom⟩
    let θ := σ ≫ ν
    obtain ⟨ρ⟩ := nonempty_component_conj (θ := θ) j Y
    let tY : Y ⟶ Y := σY ≫ νY
    have hd : Module.finrank k ((σY ≫ E.1) ≫ f₀ ⟶ (σY ≫ E.1) ≫ f₀) ≤
        Module.finrank k (MC.tensorHom (𝟙 Y) a ⟶ MC.tensorHom (𝟙 Y) a) :=
      let l : (σY ≫ E.1) ≫ f₀ ≅ tY := α_ _ _ _ ≪≫ whiskerLeftIso σY ψ'.symm
      ((Linear.homCongr k l l).finrank_eq.trans
        (finrank_end_of_conj (k := k) (isEquivalence_rApp Y) (isEquivalence_rApp Y) (x := tY) ρ)).le
    obtain ⟨i', p', hip', hpi'⟩ :=
      exists_splitting_comp_left (p := tensorAlg MC.toTensorAssociator μ η Y J) (m := m) E' ξ hip hpi
    obtain ⟨r⟩ := nonempty_adjoint_cut_iso_id (k := k)
      (n := tensorAlg MC.toTensorAssociator μ η Y J) (m := m) hc₀ hlin hC hunit (g := f₀)
      he (adjOfIsoRight ((show σY ⊣ νY from appAdjunction adj Y).comp adjE) ξ) hd hip' hpi'
    exact ⟨whiskerLeftIso σY
      ((λ_ q).symm ≪≫ whiskerRightIso v₁ _ ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ r⟩
  -- the zigzag at the free object of the unit
  let v : free.obj I ⟶ free.obj I := free.map (σ.trans.app I) ≫ retr.trans.app (free.obj I)
  have hv : Nonempty (v ≅ 𝟙 (free.obj I)) := by
    obtain ⟨i, p, -, hpi⟩ := hretr (free.obj I)
    obtain ⟨hr⟩ := nonempty_retract_comp_cut (m := free.obj I) (n := free.obj (free.obj I).obj)
      hc₀ (free.map (σ.trans.app I)) (retr.trans.app (free.obj I)) hpi
      (ν.trans.naturality (σ.trans.app I)) h₁
    let Φ := TransMonad.homVal (free.obj I) (free.obj I)
    have : FiniteDimensional k (Φ.obj (v ≫ v) ⟶ Φ.obj (v ≫ v)) :=
      (hC.isFiniteSemisimple _ _).2.1 _ _
    have : FiniteDimensional k (v ≫ v ⟶ v ≫ v) :=
      FiniteDimensional.of_injective (Φ.mapLinearMap k) Φ.map_injective
    exact nonempty_iso_id_of_idempotent (k := k)
      (zigIdempotent (F := free) (G := forgetModule MC μ η) σ retr I (hzag (free.obj I)).some) hr
  refine ⟨fun c => IsEquivalence.of_iso (zigTransformationApp σ retr c)
    (isEquivalence_app_of_unit _ (IsEquivalence.of_iso
      (hv.some.symm ≪≫ (zigTransformationApp σ retr I).symm) (isEquivalence_id _)) c),
    fun m => IsEquivalence.of_iso (hzag m).some.symm (isEquivalence_id _)⟩

end HigherFusion.Reduction

end
