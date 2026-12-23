/-
The action on equivariant objects as a pseudofunctor.
-/
import Canon.Lemmas.Bicategory.CompositeHomomorphismHTA2
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.ActionHom

/-!
# The action on equivariant objects

* `HigherFusion.Reduction.ModuleMerge.act`: the action `C × M^K ⥤ᵖ M^K`.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b a' b' : B} {x : a ⟶ b} {x' : a' ⟶ b'}
  {u u₂ : a ⟶ a'} {v v₂ v₃ : b ⟶ b'}

/-- Commuting legs into a square whose second leg is moved along an isomorphism. -/
theorem LegsComm.trans_right {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₃} {s : u ⟶ u₂}
    {t : v ⟶ v₂} (c : v₃ ≅ v₂) {t' : v ⟶ v₃} (ht : t' ≫ c.hom = t) (h : LegsComm n m s t') :
    LegsComm n (m ≪≫ whiskerLeftIso x c) s t := by
  unfold LegsComm at *
  simp only [Iso.trans_hom, whiskerLeftIso_hom]
  rw [reassoc_of% h, ← Bicategory.whiskerLeft_comp, ht]

end CategoryTheory.Bicategory

namespace HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] {A : ModuleTwoCategory MC M}

/-- The squares of the action respect 2-morphisms between legs. -/
theorem actNat_legsComm {c c' : C} {g g' : c ⟶ c'} (η : g ⟶ g') {X Y X' Y' : M} {x : X ⟶ Y}
    {x' : X' ⟶ Y'} {j j' : X ⟶ X'} {k k' : Y ⟶ Y'} {n : j ≫ x' ≅ x ≫ k}
    {n' : j' ≫ x' ≅ x ≫ k'} {s : j ⟶ j'} {t : k ⟶ k'} (h : LegsComm n n' s t) :
    LegsComm (A.actNat (idNat g) n) (A.actNat (idNat g') n') (A.actHom₂ η s) (A.actHom₂ η t) := by
  let Q : (g ×ₘ j : (c, X) ⟶ (c', X')) ≫ (𝟙 c' ×ₘ x') ≅ (𝟙 c ×ₘ x) ≫ (g ×ₘ k) :=
    Iso.prod (idNat g) n
  let Q' : (g' ×ₘ j' : (c, X) ⟶ (c', X')) ≫ (𝟙 c' ×ₘ x') ≅ (𝟙 c ×ₘ x) ≫ (g' ×ₘ k') :=
    Iso.prod (idNat g') n'
  have hQ : LegsComm Q Q' (η ×ₘ s) (η ×ₘ t) := Prod.ext (by simp [Q, Q', idNat]) h
  exact A.act.mapSquare_legsComm hQ

namespace ModuleMerge

variable {K : Type} [Mul K] (W : ModuleMerge A K)

/-- The 1-morphism `g ▷ f` respects 2-morphisms. -/
theorem isCompat_actHom₂ {c c' : C} {g g' : c ⟶ c'} (η : g ⟶ g') {a b : Pointed W.mergeData.T}
    {f f' : a ⟶ b} (θ : f ⟶ f') :
    Pointed.IsCompat (W.actPointed g f) (W.actPointed g' f') (A.actHom₂ η θ.1) := fun k =>
  sqPaste2_legs (actNat_legsComm η (θ.2 k))
    ((W.F k).χ.naturality_naturality (f := g ×ₘ f.hom) (g := g' ×ₘ f'.hom) (η ×ₘ θ.1))

/-- The comparison at identities is compatible. -/
theorem isCompat_actIdIso (c : C) (a : Pointed W.mergeData.T) :
    Pointed.IsCompat (W.actPointed (𝟙 c) (𝟙 a)) (𝟙 ((W.endo c).pointedObj a))
      (A.act.mapId (c, a.obj)).hom := fun k => by
  let Q : (𝟙 c ×ₘ 𝟙 a.obj : (c, a.obj) ⟶ (c, a.obj)) ≫ (𝟙 c ×ₘ a.pt k) ≅
      (𝟙 c ×ₘ a.pt k) ≫ (𝟙 c ×ₘ (W.F k).map (𝟙 a.obj)) :=
    Iso.prod (idNat (𝟙 c)) (Pointed.idSq a k)
  let U : 𝟙 (c, a.obj) ≫ (𝟙 c ×ₘ a.pt k : (c, a.obj) ⟶ (c, (W.F k).obj a.obj)) ≅
      (𝟙 c ×ₘ a.pt k) ≫ 𝟙 (c, (W.F k).obj a.obj) := unitSquare _
  have hQ : LegsComm Q U (𝟙 (𝟙 c ×ₘ 𝟙 a.obj)) (𝟙 (𝟙 c) ×ₘ ((W.F k).mapId a.obj).hom) := by
    refine Prod.ext ?_ ?_
    · simp [Q, U, idNat, unitSquare, unitors_equal]
    · simp [Q, U, Pointed.idSq, unitSquare]
  have h₁ := (A.act.mapSquare_legsComm hQ).comp (mapSquare_unitSquare A.act _)
  rw [A.act.map₂_id, Category.id_comp] at h₁
  have h₂ := (W.F k).χ.legsComm_mapId (c, a.obj)
  have h := sqPaste2_legs h₁ h₂
  refine LegsComm.trans_right ((W.F k).mapId (A.actObj c a.obj)).symm ?_ (m := λ_ _ ≪≫ (ρ_ _).symm)
    (t' := (W.F k).map₂ (A.act.mapId (c, a.obj)).hom ≫ ((W.F k).mapId (A.actObj c a.obj)).hom) ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans
      (Category.comp_id _))
  · exact (congrArg (fun m => LegsComm _ m _ _)
      (pasteNat_unitSquare (A.actHom (𝟙 c) (a.pt k)) ((W.F k).χApp c a.obj))).mp h

/-- The comparison at composites is compatible. -/
theorem isCompat_actComp {c c' c'' : C} (g : c ⟶ c') (g' : c' ⟶ c'')
    {a b d : Pointed W.mergeData.T} (f : a ⟶ b) (f' : b ⟶ d) :
    Pointed.IsCompat (W.actPointed (g ≫ g') (f ≫ f')) (W.actPointed g f ≫ W.actPointed g' f')
      (A.act.mapComp (g ×ₘ f.hom : (c, a.obj) ⟶ (c', b.obj)) (g' ×ₘ f'.hom)).hom := fun k => by
  let P : (c, a.obj) ⟶ (c', b.obj) := g ×ₘ f.hom
  let P' : (c', b.obj) ⟶ (c'', d.obj) := g' ×ₘ f'.hom
  let R : (c, (W.F k).obj a.obj) ⟶ (c', (W.F k).obj b.obj) := g ×ₘ (W.F k).map f.hom
  let R' : (c', (W.F k).obj b.obj) ⟶ (c'', (W.F k).obj d.obj) := g' ×ₘ (W.F k).map f'.hom
  let Q : P ≫ (𝟙 c' ×ₘ b.pt k) ≅ (𝟙 c ×ₘ a.pt k) ≫ R := Iso.prod (idNat g) (f.sq k)
  let Q' : P' ≫ (𝟙 c'' ×ₘ d.pt k) ≅ (𝟙 c' ×ₘ b.pt k) ≫ R' := Iso.prod (idNat g') (f'.sq k)
  let Q'' : (P ≫ P') ≫ (𝟙 c'' ×ₘ d.pt k) ≅
      (𝟙 c ×ₘ a.pt k) ≫ ((g ≫ g') ×ₘ (W.F k).map (f.hom ≫ f'.hom)) :=
    Iso.prod (idNat (g ≫ g')) (Pointed.compSq f f' k)
  have hQ : LegsComm Q'' (sqVPaste Q Q') (𝟙 (P ≫ P'))
      (𝟙 (g ≫ g') ×ₘ ((W.F k).mapComp f.hom f'.hom).hom) := by
    refine Prod.ext ?_ ?_
    · simp [Q, Q', Q'', P, P', R, R', sqVPaste, idNat]
    · simp [Q, Q', Q'', P, P', R, R', sqVPaste, Pointed.compSq]
  have h₁ := (A.act.mapSquare_legsComm hQ).comp
    (LegsComm.inv (A.act.mapComp P P').symm (A.act.mapComp R R').symm
      (A.act.mapSquare_sqVPaste Q Q'))
  rw [A.act.map₂_id, Category.id_comp] at h₁
  have h₂ := (W.F k).χ.legsComm_mapComp P P'
  have h := sqPaste2_legs h₁ h₂
  refine LegsComm.trans_right ((W.F k).mapComp _ _).symm ?_
    (m := sqVPaste (W.actSq g f k) (W.actSq g' f' k))
    (t' := (W.F k).map₂ (A.act.mapComp P P').hom ≫ ((W.F k).mapComp _ _).hom) ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans
      (Category.comp_id _))
  · unfold actSq
    erw [← pasteNat_sqVPaste]
    exact h

/-- The action on equivariant objects. -/
def act : C × W.mergeData.Equivariant ⥤ᵖ W.mergeData.Equivariant where
  obj p := (W.endo p.1).obj p.2
  map f := ⟨W.actPointed f.1 f.2.1, W.mem_actPointed f.1 f.2.2⟩
  map₂ θ := ⟨A.actHom₂ θ.1 θ.2.1, W.isCompat_actHom₂ θ.1 θ.2⟩
  map₂_id f := Pointed.hom₂_ext (A.act.map₂_id (f.1 ×ₘ f.2.1.hom))
  map₂_comp {_ _ f g h} θ θ' := Pointed.hom₂_ext
    (A.act.map₂_comp (f := f.1 ×ₘ f.2.1.hom) (g := g.1 ×ₘ g.2.1.hom) (h := h.1 ×ₘ h.2.1.hom)
      (θ.1 ×ₘ θ.2.1) (θ'.1 ×ₘ θ'.2.1))
  mapId p := MergeData.Equivariant.isoMk
    (Pointed.isoMk (A.act.mapId (p.1, p.2.obj)) (W.isCompat_actIdIso p.1 p.2.toPointed))
  mapComp f g := MergeData.Equivariant.isoMk
    (Pointed.isoMk (A.act.mapComp (f.1 ×ₘ f.2.1.hom) (g.1 ×ₘ g.2.1.hom))
      (W.isCompat_actComp f.1 g.1 f.2.1 g.2.1))
  map₂_whisker_left {_ _ _} f {g h} θ := Pointed.hom₂_ext
    (A.act.map₂_whisker_left (f.1 ×ₘ f.2.1.hom) (g := g.1 ×ₘ g.2.1.hom) (h := h.1 ×ₘ h.2.1.hom)
      (θ.1 ×ₘ θ.2.1))
  map₂_whisker_right {_ _ _ f g} θ h := Pointed.hom₂_ext
    (A.act.map₂_whisker_right (f := f.1 ×ₘ f.2.1.hom) (g := g.1 ×ₘ g.2.1.hom) (θ.1 ×ₘ θ.2.1)
      (h.1 ×ₘ h.2.1.hom))
  map₂_associator f g h := Pointed.hom₂_ext
    (A.act.map₂_associator (f.1 ×ₘ f.2.1.hom) (g.1 ×ₘ g.2.1.hom) (h.1 ×ₘ h.2.1.hom))
  map₂_left_unitor f := Pointed.hom₂_ext (A.act.map₂_left_unitor (f.1 ×ₘ f.2.1.hom))
  map₂_right_unitor f := Pointed.hom₂_ext (A.act.map₂_right_unitor (f.1 ×ₘ f.2.1.hom))

end ModuleMerge

end HigherFusion.Reduction
