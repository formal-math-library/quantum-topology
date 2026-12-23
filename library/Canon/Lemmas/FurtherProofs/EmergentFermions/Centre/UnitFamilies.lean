/-
Composite half-braidings with a trivial factor.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.UnitorPasting
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.UnitSquares

/-!
# Composites with a trivial factor

A composite half-braiding one of whose factors is trivial is the other factor. These are the plain
cells of this comparison: it respects the splitting of a product, and it does not matter whether a
trivial factor in the middle is dropped from the first or from the second composite.

* `FurtherProofs.EmergentFermions.core_conjUnit`: identity squares.
* `FurtherProofs.EmergentFermions.core_mergeFirst`,
  `FurtherProofs.EmergentFermions.core_mergeSecond`: the splitting.
* `FurtherProofs.EmergentFermions.core_familyMu`: three factors.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- A cell that passes a trivial 1-morphism is a conjugated identity square. -/
theorem core_conjUnit (K : P ⥤ᵖ Q) {o : Q} {c : P} {R : o ⟶ o} {g F : o ⟶ K.obj c}
    {R' : K.obj c ⟶ K.obj c} {γ : R ≫ g ≅ F ≫ R'} {tR : R ≅ 𝟙 o} {E : F ≅ g} {r : R' ≅ K.map (𝟙 c)}
    (h : IsUnitSquare γ.inv E.hom tR (r ≪≫ trivMap K (Iso.refl (𝟙 c)))) :
    whiskerRightIso tR.symm g ≪≫ γ ≪≫ whiskerLeftIso F r =
      conjSquare (K.idOver g) E.symm (Iso.refl g).symm := by
  rw [core_trivMap_refl] at h
  have h' : γ.hom ≫ F ◁ r.hom ≫ F ◁ (K.mapId c).hom ≫ (ρ_ F).hom ≫ E.hom =
      tR.hom ▷ g ≫ (λ_ g).hom := by
    rw [← whiskerLeft_comp_assoc]
    exact ((Iso.inv_comp_eq _).1 h).symm
  ext
  rw [← cancel_mono (F ◁ (K.mapId c).hom ≫ (ρ_ F).hom ≫ E.hom)]
  simp [conjSquare, Pseudofunctor.idOver, h', whisker_exchange_assoc]

section Split

variable (K : P ⥤ᵖ Q) {o : Q} {c d : P} {F F' F'' : o ⟶ K.obj d} {F₁ F₁' F₁'' : o ⟶ K.obj c}
  {F₂ F₂' F₂'' : c ⟶ d}

/-- A split 1-morphism read as itself. -/
theorem core_splitRefl (s : F ≅ F₁ ≫ K.map F₂) :
    s ≪≫ readComp (Iso.refl F₁) (K.map₂Iso (Iso.refl F₂)) = Iso.refl F ≪≫ s := by
  rw [show K.map₂Iso (Iso.refl F₂) = Iso.refl _ from Iso.ext (K.map₂_id F₂)]
  ext
  simp [readComp]

/-- A reading in two steps of a split 1-morphism. -/
theorem core_splitTwice {s : F ≅ F₁ ≫ K.map F₂} {r : F ≅ F'} {r₁ : F₁ ≅ F₁'} {r₂ : F₂ ≅ F₂'}
    {σ : F' ≅ F₁' ≫ K.map F₂'} {e : F' ≅ F''} {e₁ : F₁' ≅ F₁''} {e₂ : F₂' ≅ F₂''}
    {σ' : F'' ≅ F₁'' ≫ K.map F₂''} (h : s ≪≫ readComp r₁ (K.map₂Iso r₂) = r ≪≫ σ)
    (h' : σ ≪≫ readComp e₁ (K.map₂Iso e₂) = e ≪≫ σ') :
    s ≪≫ readComp (r₁ ≪≫ e₁) (K.map₂Iso (r₂ ≪≫ e₂)) = (r ≪≫ e) ≪≫ σ' := by
  rw [show K.map₂Iso (r₂ ≪≫ e₂) = K.map₂Iso r₂ ≪≫ K.map₂Iso e₂ from
    Iso.ext (K.map₂_comp r₂.hom e₂.hom), readComp_trans, ← Iso.trans_assoc, h, Iso.trans_assoc, h',
    Iso.trans_assoc]

end Split

section Image

variable (K : P ⥤ᵖ Q) {p q : P}

/-- The image of a composite with a trivial first factor. -/
theorem core_map_dropFirst {f : p ⟶ p} (t : f ≅ 𝟙 p) (g : p ⟶ q) :
    (K.map₂Iso (dropFirst t g)).hom =
      (K.mapComp f g).hom ≫ (trivMap K t).hom ▷ K.map g ≫ (λ_ (K.map g)).hom := by
  refine (K.map₂_comp (t.hom ▷ g) (λ_ g).hom).trans ?_
  rw [K.map₂_whisker_right, K.map₂_left_unitor]
  simp

/-- The image of a composite with a trivial second factor. -/
theorem core_map_dropSecond (g : p ⟶ q) {f : q ⟶ q} (t : f ≅ 𝟙 q) :
    (K.map₂Iso (dropSecond g t)).hom =
      (K.mapComp g f).hom ≫ K.map g ◁ (trivMap K t).hom ≫ (ρ_ (K.map g)).hom := by
  refine (K.map₂_comp (g ◁ t.hom) (ρ_ g).hom).trans ?_
  rw [K.map₂_whisker_left, K.map₂_right_unitor]
  simp

end Image

section Merge

variable {o o₁ o₂ : Q}

/-- Two composites with trivial first factors merge as the second factors do. -/
theorem core_mergeFirst {s p q : o ⟶ o} {q' : o₁ ⟶ o₁} {G : o ⟶ o₂} {G₁ : o ⟶ o₁} {G₂ E : o₁ ⟶ o₂}
    {rs : s ≅ p ≫ q} {rG : G ≅ G₁ ≫ G₂} {N : q ≫ G₁ ≅ G₁ ≫ q'} {ν : E ≅ q' ≫ G₂} {ts : s ≅ 𝟙 o}
    {tp : p ≅ 𝟙 o} {tq : q ≅ 𝟙 o} {tq' : q' ≅ 𝟙 o₁} {ε : E ≅ G₂}
    (hs : IsTriv rs.hom ts (trivComp tp tq)) (hN : IsUnitSquare N.inv (𝟙 G₁) tq tq')
    (hε : ε.hom = ν.hom ≫ tq'.hom ▷ G₂ ≫ (λ_ G₂).hom) :
    (readComp rs rG ≪≫ mergeIso N ν) ≪≫ readComp (dropFirst tp G₁) ε = dropFirst ts G ≪≫ rG := by
  have hs' : rs.hom ≫ tp.hom ▷ q ≫ (λ_ q).hom ≫ tq.hom = ts.hom := hs
  have hν : ν.inv ≫ ε.hom = tq'.hom ▷ G₂ ≫ (λ_ G₂).hom := by rw [hε, Iso.inv_hom_id_assoc]
  have hN' : N.hom ≫ G₁ ◁ tq'.hom ≫ (ρ_ G₁).hom = tq.hom ▷ G₁ ≫ (λ_ G₁).hom := by
    rw [← Iso.eq_inv_comp]
    exact Eq.trans (by rw [Category.comp_id]) hN.symm
  ext
  simp only [readComp, dropFirst, mergeIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ rs.hom ▷ G ⊗≫ (p ≫ q) ◁ rG.hom ⊗≫ p ◁ N.hom ▷ G₂ ⊗≫
          (p ≫ G₁) ◁ ν.inv ⊗≫ (tp.hom ▷ (G₁ ≫ E) ≫ 𝟙 o ◁ G₁ ◁ ε.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ rs.hom ▷ G ⊗≫ (p ≫ q) ◁ rG.hom ⊗≫ p ◁ N.hom ▷ G₂ ⊗≫
          (p ≫ G₁) ◁ (ν.inv ≫ ε.hom) ⊗≫ tp.hom ▷ (G₁ ≫ G₂) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ rs.hom ▷ G ⊗≫ (p ≫ q) ◁ rG.hom ⊗≫
          p ◁ (N.hom ≫ G₁ ◁ tq'.hom ≫ (ρ_ G₁).hom) ▷ G₂ ⊗≫ tp.hom ▷ (G₁ ≫ G₂) ⊗≫ 𝟙 _ := by
      rw [hν]
      bicategory
    _ = 𝟙 _ ⊗≫ rs.hom ▷ G ⊗≫ (p ≫ q) ◁ rG.hom ⊗≫
          (p ◁ (tq.hom ▷ (G₁ ≫ G₂) ≫ (λ_ (G₁ ≫ G₂)).hom) ≫ tp.hom ▷ (G₁ ≫ G₂)) ⊗≫ 𝟙 _ := by
      rw [hN']
      bicategory
    _ = 𝟙 _ ⊗≫ rs.hom ▷ G ⊗≫
          ((p ≫ q) ◁ rG.hom ≫ (tp.hom ▷ q ≫ (λ_ q).hom ≫ tq.hom) ▷ (G₁ ≫ G₂)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ (rs.hom ≫ tp.hom ▷ q ≫ (λ_ q).hom ≫ tq.hom) ▷ G ⊗≫ rG.hom := by
      rw [whisker_exchange]
      bicategory
    _ = _ := by
      rw [hs']
      bicategory

/-- Two composites with trivial second factors merge as the first factors do. -/
theorem core_mergeSecond {G : o ⟶ o₂} {G₁ : o ⟶ o₁} {G₂ E : o₁ ⟶ o₂} {s p q : o₂ ⟶ o₂}
    {p' : o₁ ⟶ o₁} {rG : G ≅ G₁ ≫ G₂} {rs : s ≅ p ≫ q} {N : G₂ ≫ p ≅ p' ≫ G₂} {ν : E ≅ G₂ ≫ q}
    {ts : s ≅ 𝟙 o₂} {tp : p ≅ 𝟙 o₂} {tq : q ≅ 𝟙 o₂} {tp' : p' ≅ 𝟙 o₁} {ε : E ≅ G₂}
    (hs : IsTriv rs.hom ts (trivComp tp tq)) (hN : IsUnitSquare N.hom (𝟙 G₂) tp' tp)
    (hε : ε.hom = ν.hom ≫ G₂ ◁ tq.hom ≫ (ρ_ G₂).hom) :
    (readComp rG rs ≪≫ mergeIso N ν) ≪≫ readComp (dropSecond G₁ tp') ε = dropSecond G ts ≪≫ rG := by
  have hs' : rs.hom ≫ tp.hom ▷ q ≫ (λ_ q).hom ≫ tq.hom = ts.hom := hs
  have hν : ν.inv ≫ ε.hom = G₂ ◁ tq.hom ≫ (ρ_ G₂).hom := by rw [hε, Iso.inv_hom_id_assoc]
  have hN' : N.hom ≫ tp'.hom ▷ G₂ ≫ (λ_ G₂).hom = G₂ ◁ tp.hom ≫ (ρ_ G₂).hom :=
    Eq.trans hN (by rw [Category.comp_id])
  ext
  simp only [readComp, dropSecond, mergeIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ rG.hom ▷ s ⊗≫ (G₁ ≫ G₂) ◁ rs.hom ⊗≫ G₁ ◁ N.hom ▷ q ⊗≫
          G₁ ◁ (p' ◁ ν.inv ≫ tp'.hom ▷ E) ⊗≫ G₁ ◁ ε.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ rG.hom ▷ s ⊗≫ (G₁ ≫ G₂) ◁ rs.hom ⊗≫
          G₁ ◁ (N.hom ≫ tp'.hom ▷ G₂ ≫ (λ_ G₂).hom) ▷ q ⊗≫ G₁ ◁ (ν.inv ≫ ε.hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ (rG.hom ▷ s ≫ (G₁ ≫ G₂) ◁ (rs.hom ≫ tp.hom ▷ q ≫ (λ_ q).hom ≫ tq.hom)) ⊗≫ 𝟙 _ := by
      rw [hN', hν]
      bicategory
    _ = _ := by
      rw [hs', ← whisker_exchange]
      bicategory

end Merge

/-- A reading of the image of a factor cancels. -/
theorem core_cancelImage (K : P ⥤ᵖ Q) {p q : P} {o : Q} {G F₀ F₁ : p ⟶ q} {H : K.obj q ⟶ o}
    {F F' : K.obj p ⟶ o} (r : F ≅ K.map F₀ ≫ H) (s : F₀ ≅ F₁) (d : F₁ ≅ G)
    (z : K.map G ≫ H ⟶ F') :
    (r ≪≫ whiskerRightIso (K.map₂Iso s) H).inv ≫
        r.hom ≫ (K.map₂ (s ≪≫ d).hom ▷ H ≫ K.map G ◁ 𝟙 H) ≫ z = (K.map₂Iso d).hom ▷ H ≫ z := by
  have h : K.map₂ s.inv ▷ H ≫ K.map₂ s.hom ▷ H = 𝟙 _ := by
    rw [← comp_whiskerRight, ← K.map₂_comp, Iso.inv_hom_id, K.map₂_id, id_whiskerRight]
  simp [reassoc_of% h]

/-- A trivial factor in the middle is dropped from either composite. -/
theorem core_familyMu (K : P ⥤ᵖ Q) {p q : P} {o : Q} {G F₀ : p ⟶ q} {B : q ⟶ q}
    {H T : K.obj q ⟶ o} {F F' F'' : K.obj p ⟶ o} (r₁ : F ≅ K.map G ≫ T) (r₂ : T ≅ K.map B ≫ H)
    (r₃ : F' ≅ K.map G ≫ H) (r₄ : F'' ≅ K.map F₀ ≫ H) (r₅ : F₀ ≅ G ≫ B) (t : B ≅ 𝟙 q)
    {ι : K.map G ⟶ K.map G} (hι : ι = 𝟙 _) :
    r₁.hom ≫ (ι ▷ T ≫ K.map G ◁ (r₂ ≪≫ dropFirst (trivMap K t) H).hom) ≫ r₃.inv =
      ((r₁ ≪≫ whiskerLeftIso _ r₂ ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (K.mapComp G B).symm H).hom ≫
        (r₄ ≪≫ whiskerRightIso (K.map₂Iso r₅) H).inv) ≫
          r₄.hom ≫ (K.map₂ (r₅ ≪≫ dropSecond G t).hom ▷ H ≫ K.map G ◁ 𝟙 H) ≫ r₃.inv := by
  subst hι
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  rw [core_cancelImage, core_map_dropSecond]
  simp

end FurtherProofs.EmergentFermions
