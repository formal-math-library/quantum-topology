import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.TwoUnitors

/-!
# The monoidal structure of a fermion delooping

Let the charge of an associator and the scalars of its pentagonator be trivial whenever an element
is trivial. Then the unit of the group is a unit, and the delooping of the fermion is a monoidal
bicategory.

## Main definitions

* `FurtherProofs.EmergentFermions.FermionDelooping.monoidal`: the monoidal bicategory.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions.FermionDelooping

open StepDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {K : Type w} [Group K] {c : CentralInvolution K} (P : LineCrossing F) (x : AssociatorCochain c)

/-- Moving a trivial line past an object. -/
private def slide {L L' : M} (i' : 𝟙_ M ≅ L') (i : 𝟙_ M ≅ L) (X : M) : X ⊗ L' ⟶ L ⊗ X :=
  X ◁ i'.inv ≫ (ρ_ X).hom ≫ (λ_ X).inv ≫ i.hom ▷ X

private theorem slide_naturality {L L' X Y : M} (i' : 𝟙_ M ≅ L') (i : 𝟙_ M ≅ L) (φ : X ⟶ Y) :
    φ ▷ L' ≫ slide i' i Y = slide i' i X ≫ L ◁ φ := by
  simp only [slide, Category.assoc]
  rw [← MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.rightUnitor_naturality_assoc,
    MonoidalCategory.leftUnitor_inv_naturality_assoc φ, MonoidalCategory.whisker_exchange]

private theorem braiding_eq_slide {L : M} (i : 𝟙_ M ≅ L) (X : M) :
    (β_ X L).hom = slide i i X := by
  have h := BraidedCategory.braiding_naturality_right X i.hom
  rw [braiding_tensorUnit_right, Category.assoc] at h
  rw [slide, ← h, MonoidalCategory.whiskerLeft_inv_hom_assoc]

private theorem cross_eq_slide {b a' a : ZMod 2} {X : M} (hb : b = 0) (h' : a' = 0) (h : a = 0)
    (hX : F.Carries b X a' a) :
    (P.cross b X hX).hom = slide (F.unitIso h') (F.unitIso h) X := by
  subst hb h' h
  rw [P.cross_zero]
  exact braiding_eq_slide _ X

private theorem cross_unit_eq_slide {b a' a : ZMod 2} (h' : a' = 0) (h : a = 0)
    (hX : F.Carries b (𝟙_ M) a' a) :
    (P.cross b (𝟙_ M) hX).hom = slide (F.unitIso h') (F.unitIso h) (𝟙_ M) := by
  subst h' h
  rw [P.cross_unit, Iso.trans_hom, Iso.symm_hom, ← braiding_tensorUnit_left]
  exact braiding_eq_slide _ _

private theorem crossTensor_eq_slide {X Y L L' L'' : M} (i : 𝟙_ M ≅ L) (i' : 𝟙_ M ≅ L')
    (i'' : 𝟙_ M ≅ L'') {p : X ⊗ L' ≅ L ⊗ X} {q : Y ⊗ L'' ≅ L' ⊗ Y} (hp : p.hom = slide i' i X)
    (hq : q.hom = slide i'' i' Y) : (crossTensor p q).hom = slide i'' i (X ⊗ Y) := by
  have e : (X ◁ i'.hom) ▷ Y ≫ (X ◁ i'.inv) ▷ Y = 𝟙 _ := by
    rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp, i'.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight]
  simp only [crossTensor, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.whiskerLeftIso_hom,
    MonoidalCategory.whiskerRightIso_hom, hp, hq, slide, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [MonoidalCategory.associator_inv_naturality_middle_assoc, reassoc_of% e]
  monoidal

private theorem assocSquare_hom {A A' B B' C C' : FermionDelooping F c} (f : A ⟶ A') (g : B ⟶ B')
    (h : C ⟶ C') (h₀ : x.charge A.elt B.elt C.elt = 0) (h₁ : x.charge A'.elt B'.elt C'.elt = 0)
    (hc : ∀ hX : F.Carries (x.twist A.elt B.elt) h.obj (x.charge A'.elt B'.elt C'.elt)
      (x.charge A.elt B.elt C.elt), (P.cross (x.twist A.elt B.elt) h.obj hX).hom =
        slide (F.unitIso h₁) (F.unitIso h₀) h.obj) :
    (assocSquare P x f g h).hom = slide (F.unitIso h₁) (F.unitIso h₀) ((f.obj ⊗ g.obj) ⊗ h.obj) ≫
      F.line (x.charge A.elt B.elt C.elt) ◁ (α_ f.obj g.obj h.obj).hom := by
  by_cases hz : IsZero ((f.obj ⊗ g.obj) ⊗ h.obj)
  · exact (isZero_tensor_right (F.line (x.charge A.elt B.elt C.elt))
      (hz.of_iso (α_ f.obj g.obj h.obj).symm)).eq_of_tgt _ _
  · unfold assocSquare
    rw [dif_neg hz, Iso.trans_hom, MonoidalCategory.whiskerRightIso_hom, ← slide_naturality]
    exact whisker_eq _ (crossTensor_eq_slide (F.unitIso h₀) (F.unitIso h₀) (F.unitIso h₁)
      (braiding_eq_slide _ _) (crossTensor_eq_slide (F.unitIso h₀) (F.unitIso h₀) (F.unitIso h₁)
      (braiding_eq_slide _ _) (hc _)))

private theorem twist_one_left {x : AssociatorCochain c} (hx : x.IsNormal) (k : K) :
    x.twist 1 k = 0 := by
  have h := x.charge_shift 0 0 1 1 k 1
  have h' : 0 = x.twist 1 k := by simpa [CentralInvolution.shift, hx.one_left] using h
  exact h'.symm

private theorem twist_one_right {x : AssociatorCochain c} (hx : x.IsNormal) (k : K) :
    x.twist k 1 = 0 := by
  have h := x.charge_shift 0 0 1 k 1 1
  have h' : 0 = x.twist k 1 := by simpa [CentralInvolution.shift, hx.one_middle] using h
  exact h'.symm

set_option maxHeartbeats 1000000 in
private theorem lambda_coherence {X Y L L' : M} (i : 𝟙_ M ≅ L) (i' : 𝟙_ M ≅ L')
    {S : ((𝟙_ M ⊗ X) ⊗ Y) ⊗ L' ⟶ L ⊗ 𝟙_ M ⊗ X ⊗ Y}
    {T : ((𝟙_ M ⊗ X) ⊗ 𝟙_ M) ⊗ (Y ⊗ 𝟙_ M) ⟶ (𝟙_ M ⊗ X) ⊗ (𝟙_ M ⊗ Y)}
    (hS : S = slide i' i ((𝟙_ M ⊗ X) ⊗ Y) ≫ L ◁ (α_ (𝟙_ M) X Y).hom)
    (hT : T = ((ρ_ (𝟙_ M ⊗ X)).hom ≫ (λ_ X).hom ≫ (λ_ X).inv) ⊗ₘ ((ρ_ Y).hom ≫ (λ_ Y).inv)) :
    ((𝟙_ M ⊗ X) ⊗ Y) ◁ ((ρ_ (𝟙_ M)).hom ≫ i'.hom ≫ (ρ_ L').inv) ≫
      (α_ ((𝟙_ M ⊗ X) ⊗ Y) L' (𝟙_ M)).inv ≫ S ▷ 𝟙_ M ≫ (α_ L (𝟙_ M ⊗ X ⊗ Y) (𝟙_ M)).hom ≫
      L ◁ ((ρ_ (𝟙_ M ⊗ X ⊗ Y)).hom ≫ (λ_ (X ⊗ Y)).hom ≫ (λ_ (X ⊗ Y)).inv) ≫
      (α_ L (𝟙_ M) (X ⊗ Y)).inv =
    tensorδ (𝟙_ M ⊗ X) (𝟙_ M) Y (𝟙_ M) ≫ T ≫
      tensorμ (𝟙_ M) X (𝟙_ M) Y ≫ ((ρ_ (𝟙_ M)).hom ≫ i.hom ≫ (ρ_ L).inv) ▷ (X ⊗ Y) := by
  subst hS hT
  have e : (ρ_ (𝟙_ M)).hom ≫ i'.hom ≫ (ρ_ L').inv = i'.hom ▷ 𝟙_ M := by simp
  have e' : (((𝟙_ M ⊗ X) ⊗ Y) ◁ i'.hom) ▷ 𝟙_ M ≫ (((𝟙_ M ⊗ X) ⊗ Y) ◁ i'.inv) ▷ 𝟙_ M = 𝟙 _ := by
    rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp, i'.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight]
  rw [e, MonoidalCategory.associator_inv_naturality_middle_assoc]
  simp only [slide, MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [reassoc_of% e']
  simp only [tensorμ, tensorδ, braiding_tensorUnit_right, braiding_inv_tensorUnit_left]
  monoidal

set_option maxHeartbeats 1000000 in
private theorem mu_coherence {X Y L L' : M} (i : 𝟙_ M ≅ L) (i' : 𝟙_ M ≅ L')
    {S : ((X ⊗ 𝟙_ M) ⊗ Y) ⊗ L' ⟶ L ⊗ X ⊗ 𝟙_ M ⊗ Y}
    {m : 𝟙_ M ⊗ 𝟙_ M ⟶ L ⊗ 𝟙_ M ⊗ 𝟙_ M} {m' : 𝟙_ M ⊗ 𝟙_ M ⟶ L' ⊗ 𝟙_ M ⊗ 𝟙_ M}
    {T : ((X ⊗ 𝟙_ M) ⊗ 𝟙_ M) ⊗ (Y ⊗ 𝟙_ M) ⟶ (𝟙_ M ⊗ X) ⊗ (𝟙_ M ⊗ Y)}
    {W : (X ⊗ 𝟙_ M) ⊗ ((𝟙_ M ⊗ Y) ⊗ 𝟙_ M) ⟶ (𝟙_ M ⊗ X) ⊗ (𝟙_ M ⊗ Y)}
    (hS : S = slide i' i ((X ⊗ 𝟙_ M) ⊗ Y) ≫ L ◁ (α_ X (𝟙_ M) Y).hom)
    (hm : m = (λ_ (𝟙_ M ⊗ 𝟙_ M)).inv ≫ i.hom ▷ (𝟙_ M ⊗ 𝟙_ M))
    (hm' : m' = (λ_ (𝟙_ M ⊗ 𝟙_ M)).inv ≫ i'.hom ▷ (𝟙_ M ⊗ 𝟙_ M))
    (hT : T = ((ρ_ (X ⊗ 𝟙_ M)).hom ≫ (ρ_ X).hom ≫ (λ_ X).inv) ⊗ₘ ((ρ_ Y).hom ≫ (λ_ Y).inv))
    (hW : W = ((ρ_ X).hom ≫ (λ_ X).inv) ⊗ₘ
      ((ρ_ (𝟙_ M ⊗ Y)).hom ≫ (λ_ Y).hom ≫ (λ_ Y).inv)) :
    ((X ⊗ 𝟙_ M) ⊗ Y) ◁ m' ≫ (α_ ((X ⊗ 𝟙_ M) ⊗ Y) L' (𝟙_ M ⊗ 𝟙_ M)).inv ≫
      S ▷ (𝟙_ M ⊗ 𝟙_ M) ≫ (α_ L (X ⊗ 𝟙_ M ⊗ Y) (𝟙_ M ⊗ 𝟙_ M)).hom ≫
      L ◁ tensorδ X (𝟙_ M) (𝟙_ M ⊗ Y) (𝟙_ M) ≫ L ◁ W ≫ L ◁ tensorμ (𝟙_ M) X (𝟙_ M) Y ≫
      (α_ L (𝟙_ M ⊗ 𝟙_ M) (X ⊗ Y)).inv =
    tensorδ (X ⊗ 𝟙_ M) (𝟙_ M) Y (𝟙_ M) ≫ T ≫ tensorμ (𝟙_ M) X (𝟙_ M) Y ≫ m ▷ (X ⊗ Y) := by
  subst hS hm hm' hT hW
  have e' : (((X ⊗ 𝟙_ M) ⊗ Y) ◁ i'.hom) ▷ (𝟙_ M ⊗ 𝟙_ M) ≫
      (((X ⊗ 𝟙_ M) ⊗ Y) ◁ i'.inv) ▷ (𝟙_ M ⊗ 𝟙_ M) = 𝟙 _ := by
    rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp, i'.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight]
  rw [MonoidalCategory.whiskerLeft_comp ((X ⊗ 𝟙_ M) ⊗ Y), Category.assoc,
    MonoidalCategory.associator_inv_naturality_middle_assoc]
  simp only [slide, MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [reassoc_of% e']
  simp only [tensorμ, tensorδ, braiding_tensorUnit_right, braiding_inv_tensorUnit_left]
  monoidal

set_option maxHeartbeats 1000000 in
private theorem rho_coherence {X Y L L' : M} (i : 𝟙_ M ≅ L) (i' : 𝟙_ M ≅ L')
    {S : ((X ⊗ Y) ⊗ 𝟙_ M) ⊗ L' ⟶ L ⊗ X ⊗ Y ⊗ 𝟙_ M}
    {m : 𝟙_ M ⟶ L ⊗ 𝟙_ M ⊗ 𝟙_ M} {m' : 𝟙_ M ⟶ L' ⊗ 𝟙_ M ⊗ 𝟙_ M}
    {W : (X ⊗ 𝟙_ M) ⊗ ((Y ⊗ 𝟙_ M) ⊗ 𝟙_ M) ⟶ (𝟙_ M ⊗ X) ⊗ (𝟙_ M ⊗ Y)}
    (hS : S = slide i' i ((X ⊗ Y) ⊗ 𝟙_ M) ≫ L ◁ (α_ X Y (𝟙_ M)).hom)
    (hm : m = ((λ_ (𝟙_ M)).inv ≫ (λ_ (𝟙_ M ⊗ 𝟙_ M)).inv) ≫ i.hom ▷ (𝟙_ M ⊗ 𝟙_ M))
    (hm' : m' = ((λ_ (𝟙_ M)).inv ≫ (λ_ (𝟙_ M ⊗ 𝟙_ M)).inv) ≫ i'.hom ▷ (𝟙_ M ⊗ 𝟙_ M))
    (hW : W = ((ρ_ X).hom ≫ (λ_ X).inv) ⊗ₘ
      ((ρ_ (Y ⊗ 𝟙_ M)).hom ≫ (ρ_ Y).hom ≫ (λ_ Y).inv)) :
    ((X ⊗ Y) ⊗ 𝟙_ M) ◁ m' ≫ (α_ ((X ⊗ Y) ⊗ 𝟙_ M) L' (𝟙_ M ⊗ 𝟙_ M)).inv ≫
      S ▷ (𝟙_ M ⊗ 𝟙_ M) ≫ (α_ L (X ⊗ Y ⊗ 𝟙_ M) (𝟙_ M ⊗ 𝟙_ M)).hom ≫
      L ◁ tensorδ X (𝟙_ M) (Y ⊗ 𝟙_ M) (𝟙_ M) ≫ L ◁ W ≫ L ◁ tensorμ (𝟙_ M) X (𝟙_ M) Y ≫
      (α_ L (𝟙_ M ⊗ 𝟙_ M) (X ⊗ Y)).inv =
    ((ρ_ ((X ⊗ Y) ⊗ 𝟙_ M)).hom ≫ (ρ_ (X ⊗ Y)).hom ≫ (λ_ (X ⊗ Y)).inv) ≫ m ▷ (X ⊗ Y) := by
  subst hS hm hm' hW
  have e' : (((X ⊗ Y) ⊗ 𝟙_ M) ◁ i'.hom) ▷ (𝟙_ M ⊗ 𝟙_ M) ≫
      (((X ⊗ Y) ⊗ 𝟙_ M) ◁ i'.inv) ▷ (𝟙_ M ⊗ 𝟙_ M) = 𝟙 _ := by
    rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp, i'.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight]
  rw [MonoidalCategory.whiskerLeft_comp ((X ⊗ Y) ⊗ 𝟙_ M), Category.assoc,
    MonoidalCategory.associator_inv_naturality_middle_assoc]
  simp only [slide, MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [reassoc_of% e']
  simp only [tensorμ, tensorδ, braiding_tensorUnit_right, braiding_inv_tensorUnit_left]
  monoidal

open Bicategory in
set_option maxHeartbeats 1000000 in
/-- The 2-unitors. -/
noncomputable def twoUnitors (hx : x.IsNormal) : TwoUnitors (tensorUnit P x) where
  lambda A B :=
    let e := Iso.refl (𝟙_ M ⊗ 𝟙_ M) ≪≫
      MonoidalCategory.whiskerRightIso (F.unitIso (hx.one_left A.elt B.elt)) (𝟙_ M)
    ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  lambda_naturality f g := by
    simp
    delta pasteNat idNat TensorAssociator.tensorHom TensorAssociator.tensorNat
      TensorAssociator.assocNat CategoryTheory.TensorUnit.lNat tensorAssociator tensorUnit
      StatementNotions.equivalenceOfTrans leftUnitorTrans
    dsimp only
    simp
    refine lambda_coherence (F.unitIso (hx.one_left _ _)) (F.unitIso (hx.one_left _ _))
      (assocSquare_hom P x (𝟙 (⟨1⟩ : FermionDelooping F c)) f g (hx.one_left _ _)
        (hx.one_left _ _) fun hX => cross_eq_slide P (twist_one_left hx _) (hx.one_left _ _)
          (hx.one_left _ _) hX) ?_
    first
      | rfl
      | exact (MonoidalCategory.tensorHom_def _ _).symm
      | exact (MonoidalCategory.tensorHom_def' _ _).symm
  mu A B :=
    let e := (λ_ (𝟙_ M ⊗ 𝟙_ M)).symm ≪≫
      MonoidalCategory.whiskerRightIso (F.unitIso (hx.one_middle A.elt B.elt)) (𝟙_ M ⊗ 𝟙_ M)
    ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  mu_naturality f g := by
    simp
    delta pasteNat idNat TensorAssociator.tensorHom TensorAssociator.tensorNat
      TensorAssociator.assocNat CategoryTheory.TensorUnit.lNat CategoryTheory.TensorUnit.rNat
      tensorAssociator tensorUnit StatementNotions.equivalenceOfTrans leftUnitorTrans
      rightUnitorTrans
    dsimp only
    simp
    refine mu_coherence (F.unitIso (hx.one_middle _ _)) (F.unitIso (hx.one_middle _ _))
      (assocSquare_hom P x f (𝟙 (⟨1⟩ : FermionDelooping F c)) g (hx.one_middle _ _)
        (hx.one_middle _ _) fun hX => cross_eq_slide P (twist_one_right hx _) (hx.one_middle _ _)
          (hx.one_middle _ _) hX) ?_ ?_ ?_ ?_
    · first
        | (simp; done)
        | rfl
        | monoidal
    · first
        | (simp; done)
        | rfl
        | monoidal
    · first
        | rfl
        | exact (MonoidalCategory.tensorHom_def _ _).symm
        | exact (MonoidalCategory.tensorHom_def' _ _).symm
    · first
        | rfl
        | exact (MonoidalCategory.tensorHom_def _ _).symm
        | exact (MonoidalCategory.tensorHom_def' _ _).symm
  rho A B :=
    let e := ((λ_ (𝟙_ M)).symm ≪≫ (λ_ (𝟙_ M ⊗ 𝟙_ M)).symm) ≪≫
      MonoidalCategory.whiskerRightIso (F.unitIso (hx.one_right A.elt B.elt)) (𝟙_ M ⊗ 𝟙_ M)
    ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  rho_naturality f g := by
    simp
    delta pasteNat idNat TensorAssociator.tensorHom TensorAssociator.tensorNat
      TensorAssociator.assocNat CategoryTheory.TensorUnit.rNat tensorAssociator tensorUnit
      StatementNotions.equivalenceOfTrans rightUnitorTrans
    dsimp only
    simp
    refine rho_coherence (F.unitIso (hx.one_right _ _)) (F.unitIso (hx.one_right _ _))
      (assocSquare_hom P x f g (𝟙 (⟨1⟩ : FermionDelooping F c)) (hx.one_right _ _)
        (hx.one_right _ _) fun hX => cross_unit_eq_slide P (hx.one_right _ _)
          (hx.one_right _ _) hX) ?_ ?_ ?_
    · first
        | (simp; done)
        | rfl
        | monoidal
    · first
        | (simp; done)
        | rfl
        | monoidal
    · first
        | rfl
        | exact (MonoidalCategory.tensorHom_def _ _).symm
        | exact (MonoidalCategory.tensorHom_def' _ _).symm

noncomputable instance (A : FermionDelooping F c) : IsLine ((tensorUnit P x).lApp A) :=
  ⟨0, F.unit⟩

noncomputable instance (A : FermionDelooping F c) : IsLine ((tensorUnit P x).rApp A) :=
  ⟨0, F.unit⟩

omit [MonoidalPreadditive M] [MonoidalLinear ℂ M] in
theorem hasValue_unitIso {a : ZMod 2} (h : a = 0) :
    F.HasValue F.unit (Iso.refl (F.line a)) (F.unitIso h).hom 1 := by
  subst h
  exact ⟨rfl, by simp [FermionLines.unitIso]⟩

theorem value_lambda (hx : x.IsNormal) (A B : FermionDelooping F c) :
    Value ((twoUnitors P x hx).lambda A B).hom 1 := by
  have h := (FermionLines.HasValue.id (F.prodIso F.unit F.unit)).comp
    ((hasValue_unitIso (hx.one_left A.elt B.elt)).whiskerRight F.unit)
  rw [one_mul] at h
  exact h

theorem value_mu (hx : x.IsNormal) (A B : FermionDelooping F c) :
    Value ((twoUnitors P x hx).mu A B).hom 1 := by
  have h := ((FermionLines.HasValue.leftUnitor (F.prodIso F.unit F.unit)).inv (one_mul 1)).comp
    ((hasValue_unitIso (hx.one_middle A.elt B.elt)).whiskerRight (F.prodIso F.unit F.unit))
  rw [one_mul] at h
  exact h

theorem value_rho (hx : x.IsNormal) (A B : FermionDelooping F c) :
    Value ((twoUnitors P x hx).rho A B).hom 1 := by
  have h := (((FermionLines.HasValue.leftUnitor F.unit).inv (one_mul 1)).comp
    ((FermionLines.HasValue.leftUnitor (F.prodIso F.unit F.unit)).inv (one_mul 1))).comp
    ((hasValue_unitIso (hx.one_right A.elt B.elt)).whiskerRight (F.prodIso F.unit F.unit))
  rw [one_mul, one_mul] at h
  exact h

theorem value_leftApp (hx : x.IsNormal) (A B : FermionDelooping F c) :
    Value ((twoUnitors P x hx).leftApp A B).hom 1 :=
  (value_lambda P x hx A B).inv (one_mul 1)

theorem value_middleApp (hx : x.IsNormal) (A B : FermionDelooping F c) :
    Value ((twoUnitors P x hx).middleApp A B).hom 1 :=
  (value_mu P x hx A B).inv (one_mul 1)

theorem value_rightApp (hx : x.IsNormal) (A B : FermionDelooping F c) :
    Value ((twoUnitors P x hx).rightApp A B).hom 1 :=
  (value_rho P x hx A B).inv (one_mul 1)

@[simp] theorem charge_lApp (A : FermionDelooping F c) :
    IsLine.charge ((tensorUnit P x).lApp A) = 0 := rfl

@[simp] theorem charge_rApp (A : FermionDelooping F c) :
    IsLine.charge ((tensorUnit P x).rApp A) = 0 := rfl

/-- The first equation of the unit. -/
theorem unitPrism₂ (h₀ : ¬ IsZero (𝟙_ M)) (hx : x.IsNormal)
    {π : Bicategory.Pentagonator (tensorAssociator P x)}
    (hπ : ∀ A B C, Value (π.app A (tensorUnit P x).unit B C).hom 1) :
    (twoUnitors P x hx).UnitPrism₂ π := by
  intro A C D
  refine (Value.eq_iff h₀ (.bicategoricalComp (.whiskerLeft _ (.inv (z' := 1) (.comp
    (.tensorator P x _ _ _ _) (.tensorHomIso P x (.leftUnitor (𝟙 A)) (value_leftApp P x hx C D)))
    ?_))
    (.bicategoricalComp (.whiskerRight (hπ A C D) _)
    (.whiskerLeft _ (value_middleApp P x hx A _)))) (.bicategoricalComp (.id _) (.bicategoricalComp
    (.whiskerLeft _ (.inv (.assocNat P x h₀ _ _ _) (sign_mul_self _))) (.bicategoricalComp
    (.whiskerRight (.comp (.tensorator P x _ _ _ _)
    (.tensorHomIso P x (value_middleApp P x hx A C) (.leftUnitor (𝟙 D)))) _)
    (.bicategoricalComp (.assocNat P x h₀ _ _ _) (.bicategoricalComp (.whiskerLeft _
    (.tensorHomIso P x (.id _) (.tensorIdIso P x C D))) (.id _))))))).mpr ?_
  · simp
  · simp

/-- The second equation of the unit. -/
theorem unitPrism₃ (h₀ : ¬ IsZero (𝟙_ M)) (hx : x.IsNormal)
    {π : Bicategory.Pentagonator (tensorAssociator P x)}
    (hπ : ∀ A B C, Value (π.app A B (tensorUnit P x).unit C).hom 1) :
    (twoUnitors P x hx).UnitPrism₃ π := by
  intro A B D
  refine (Value.eq_iff h₀ (.bicategoricalComp (.whiskerLeft _ (.inv (z' := 1) (.comp
    (.tensorator P x _ _ _ _) (.tensorHomIso P x (.leftUnitor (𝟙 A)) (value_middleApp P x hx B D)))
    ?_)) (.whiskerRight (hπ A B D) _)) (.bicategoricalComp (.id _) (.bicategoricalComp
    (.whiskerLeft _ (.inv (.assocNat P x h₀ _ _ _) (sign_mul_self _))) (.bicategoricalComp
    (.whiskerRight (.comp (.tensorator P x _ _ _ _)
    (.tensorHomIso P x (value_rightApp P x hx A B) (.leftUnitor (𝟙 D)))) _) (.bicategoricalComp
    (.whiskerRight (.inv (value_middleApp P x hx _ D) (one_mul 1)) _) (.bicategoricalComp
    (.whiskerLeft _ (.comp (.whiskerRight (.tensorHomIso P x
    (.inv (.tensorIdIso P x A B) (one_mul 1)) (.id _)) _) (.assocNat P x h₀ _ _ _)))
    (.id _))))))).mpr ?_
  · simp
  · simp

/-- Over a category with a zero unit all lines are zero. -/
theorem eq_of_isZero (h₀ : IsZero (𝟙_ M)) {A B : FermionDelooping F c} {f g : A ⟶ B} [IsLine f]
    (η θ : f ⟶ g) : η = θ :=
  IsZero.eq_of_src (C := M) ((isZero_tensor_right (Hom.obj f) h₀).of_iso (ρ_ (Hom.obj f)).symm) η θ

/-- The monoidal bicategory of a charge and of scalars that are trivial when an element is. -/
noncomputable def monoidal {L : K → K → K → K → ℂˣ} (hx : x.IsCocycle) (hn : x.IsNormal)
    (hL : IsPentagonScalar x L) (hL' : IsAssociahedronScalar x L) (h₁ : ∀ k l m, L k 1 l m = 1)
    (h₂ : ∀ k l m, L k l 1 m = 1) : Bicategory.MonoidalBicategory (FermionDelooping F c) where
  toTensorAssociator := tensorAssociator P x
  pentagonator := pentagonator P x hL hx
  associahedron := pentagonator_associahedron P x hL hx hL'
  tensorUnit := tensorUnit P x
  twoUnitors := twoUnitors P x hn
  unitPrism₂ := by
    by_cases h₀ : IsZero (𝟙_ M)
    · exact fun _ _ _ => eq_of_isZero h₀ _ _
    · refine unitPrism₂ P x h₀ hn fun A B C => ?_
      have h := value_pentagonator P x hL hx A (tensorUnit P x).unit B C
      exact (congrArg (Value _) (congrArg Units.val (h₁ A.elt B.elt C.elt))).mp h
  unitPrism₃ := by
    by_cases h₀ : IsZero (𝟙_ M)
    · exact fun _ _ _ => eq_of_isZero h₀ _ _
    · refine unitPrism₃ P x h₀ hn fun A B C => ?_
      have h := value_pentagonator P x hL hx A B (tensorUnit P x).unit C
      exact (congrArg (Value _) (congrArg Units.val (h₂ A.elt B.elt C.elt))).mp h

end FurtherProofs.EmergentFermions.FermionDelooping
