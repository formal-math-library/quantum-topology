import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Yoneda

/-!
# Mates that are isomorphisms

The mate of a square of functors is an isomorphism, if and only if its objects represent the same
morphisms. So this does not depend on the choice of the adjoints, and can be shown after
equivalences of categories.

## Main results

* `WebsterWilliamson.isIso_mateEquiv_app_iff`
* `WebsterWilliamson.isIso_mateEquiv_of_isEquivalence`
-/

open CategoryTheory Functor

namespace WebsterWilliamson

section Mates

variable {C C' D D' : Type*} [Category* C] [Category* C'] [Category* D] [Category* D'] {L : C ⥤ D}
  {R : D ⥤ C} (adj : L ⊣ R) {L' : C' ⥤ D'} {R' : D' ⥤ C'} (adj' : L' ⊣ R') {G : C ⥤ C'}
  {H : D ⥤ D'} (α : TwoSquare G L L' H) {d : D}

/-- The mate of a square of functors consists of adjuncts. -/
theorem mateEquiv_app_eq_homEquiv : (mateEquiv adj adj' α).natTrans.app d =
    adj'.homEquiv _ _ (α.natTrans.app _ ≫ H.map (adj.counit.app d)) :=
  (Equiv.symm_apply_eq _).1 ((adj'.homEquiv_counit ..).trans (mateEquiv_counit adj adj' α d))

/-- The mate of a square of functors is an isomorphism, if and only if the objects represent the
same morphisms. -/
theorem isIso_mateEquiv_app_iff : IsIso ((mateEquiv adj adj' α).natTrans.app d) ↔
    ∀ X, Function.Bijective fun f : X ⟶ G.obj (R.obj d) ↦
      L'.map f ≫ α.natTrans.app _ ≫ H.map (adj.counit.app d) := by
  have h (X : C') (f : X ⟶ G.obj (R.obj d)) :
      (adj'.homEquiv X _).symm (f ≫ (mateEquiv adj adj' α).natTrans.app d) =
        L'.map f ≫ α.natTrans.app _ ≫ H.map (adj.counit.app d) := by
    rw [mateEquiv_app_eq_homEquiv, Equiv.symm_apply_eq]
    exact (adj'.homEquiv_naturality_left ..).symm
  have h' (X : C') : (Function.Bijective fun f : X ⟶ G.obj (R.obj d) ↦
      L'.map f ≫ α.natTrans.app _ ≫ H.map (adj.counit.app d)) ↔
        Function.Bijective fun f : X ⟶ G.obj (R.obj d) ↦
          f ≫ (mateEquiv adj adj' α).natTrans.app d := by
    rw [← funext (h X)]
    exact Function.Bijective.of_comp_iff' (adj'.homEquiv X _).symm.bijective _
  rw [forall_congr' h']
  exact ⟨fun _ X ↦ (asIso ((mateEquiv adj adj' α).natTrans.app d)).homToEquiv.bijective,
    isIso_of_yoneda_map_bijective _⟩

variable {adj} in
/-- It is enough to consider one universal morphism. -/
theorem bijective_of_universal {A : C} {c : L.obj A ⟶ d}
    (hc : ∀ X, Function.Bijective fun x : X ⟶ A ↦ L.map x ≫ c)
    (h : ∀ X, Function.Bijective fun f : X ⟶ G.obj A ↦ L'.map f ≫ α.natTrans.app _ ≫ H.map c)
    (X : C') : Function.Bijective fun f : X ⟶ G.obj (R.obj d) ↦
      L'.map f ≫ α.natTrans.app _ ≫ H.map (adj.counit.app d) := by
  let g := adj.homEquiv A d c
  have hg : L.map g ≫ adj.counit.app d = c :=
    (adj.homEquiv_counit ..).symm.trans ((adj.homEquiv A d).symm_apply_apply c)
  have : IsIso g := isIso_of_yoneda_map_bijective _ fun Y ↦ by
    convert (adj.homEquiv Y d).bijective.comp (hc Y) using 1
    exact funext fun x ↦ (adj.homEquiv_naturality_left x c).symm
  refine (Function.Bijective.of_comp_iff _
    (asIso (G.map g)).homToEquiv.bijective).1 ((congrArg _ (funext fun f ↦ ?_)).mp (h X))
  have h₁ := α.natTrans.naturality g
  dsimp at h₁ ⊢
  rw [L'.map_comp, Category.assoc, reassoc_of% h₁, ← H.map_comp, hg]

end Mates

section Equivalences

variable {S T X Y F G : Type*} [Category* S] [Category* T] [Category* X] [Category* Y] [Category* F]
  [Category* G] {δ : S ⥤ X} {δR : X ⥤ S} (hδ : δ ⊣ δR) {f : S ⥤ F} {fR : F ⥤ S} (hf : f ⊣ fR)
  {δ' : T ⥤ Y} {δR' : Y ⥤ T} (hδ' : δ' ⊣ δR') {p : T ⥤ G} {pR : G ⥤ T} (hp : p ⊣ pR) {ψ : S ⥤ T}
  {κ : X ⥤ Y} {q : F ⥤ G} {α : TwoSquare ψ δ δ' κ} {β : TwoSquare ψ f p q}
  {a : X ⥤ F} {b : Y ⥤ G} (i : δ ⋙ a ≅ f) (i' : δ' ⋙ b ≅ p) (γ : κ ⋙ b ≅ a ⋙ q)

/-- The mate of a square of functors is an isomorphism, if this is so up to equivalences of the
categories below. -/
theorem isIso_mateEquiv_of_isEquivalence [a.IsEquivalence] [b.IsEquivalence]
    (h : ∀ A, i'.hom.app (ψ.obj A) ≫ β.natTrans.app A =
      b.map (α.natTrans.app A) ≫ γ.hom.app (δ.obj A) ≫ q.map (i.hom.app A))
    [IsIso (mateEquiv hδ hδ' α).natTrans] : IsIso (mateEquiv hf hp β).natTrans := by
  have (d : F) : IsIso ((mateEquiv hf hp β).natTrans.app d) := by
    rw [← NatTrans.isIso_app_iff_of_iso _ (a.objObjPreimageIso d), isIso_mateEquiv_app_iff]
    let Z := a.objPreimage d
    let A := δR.obj Z
    let c : f.obj A ⟶ a.obj Z := i.inv.app A ≫ a.map (hδ.counit.app Z)
    have ha := Functor.FullyFaithful.ofFullyFaithful a
    have hb := Functor.FullyFaithful.ofFullyFaithful b
    refine bijective_of_universal β (c := c) (fun B ↦ ?_) fun B ↦ ?_
    · refine (congrArg _ (funext fun x ↦ ?_)).mp (((hδ.homEquiv B Z).symm.trans
        (ha.homEquiv.trans (i.app B).homFromEquiv)).bijective)
      change i.inv.app B ≫ a.map ((hδ.homEquiv B Z).symm x) = _
      rw [hδ.homEquiv_counit, a.map_comp]
      exact (i.inv.naturality_assoc x _).symm
    · have h₁ := (isIso_mateEquiv_app_iff hδ hδ' α (d := Z)).1 inferInstance B
      refine (congrArg _ (funext fun x ↦ ?_)).mp ((hb.homEquiv.trans ((i'.app B).homFromEquiv.trans
        (γ.app Z).homToEquiv)).bijective.comp h₁)
      change (i'.inv.app B ≫ b.map (δ'.map x ≫ α.natTrans.app A ≫ κ.map (hδ.counit.app Z))) ≫
        γ.hom.app Z = p.map x ≫ β.natTrans.app A ≫ q.map c
      have h₂ : b.map (κ.map (hδ.counit.app Z)) ≫ γ.hom.app Z =
        γ.hom.app (δ.obj A) ≫ q.map (a.map (hδ.counit.app Z)) := γ.hom.naturality _
      have h₃ : p.map x ≫ i'.inv.app (ψ.obj A) = i'.inv.app B ≫ b.map (δ'.map x) :=
        i'.inv.naturality x
      have h₄ : β.natTrans.app A = i'.inv.app (ψ.obj A) ≫ b.map (α.natTrans.app A) ≫
        γ.hom.app (δ.obj A) ≫ q.map (i.hom.app A) := (Iso.eq_inv_comp (i'.app _)).2 (h A)
      have h₅ : q.map (i.hom.app A) ≫ q.map c = q.map (a.map (hδ.counit.app Z)) := by
        rw [← q.map_comp, Iso.hom_inv_id_app_assoc]
      rw [h₄]
      simp only [b.map_comp, Category.assoc, h₂, h₅, reassoc_of% h₃]
  exact NatIso.isIso_of_isIso_app _

end Equivalences

end WebsterWilliamson
