/-
Cells that read as identity squares are natural and monoidal.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeComposite

/-!
# Cells that read as identity squares

Cells between 1-morphisms to images under homomorphisms of bicategories can read as identity
squares, along isomorphisms of their ends. The laws of such cells are laws of these isomorphisms.

* `FurtherProofs.EmergentFermions.core_idOver_natural`: identity squares are natural.
* `FurtherProofs.EmergentFermions.core_endMonoidal`: cells over a composite of two homomorphisms.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory FarTopology.Fusion
open CategoryTheory.Bicategory (pasteNat)
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {R : Type u₃} [Bicategory.{w₃, v₃} R]

section Readings

/-- A cell given by an isomorphism of its ends reads as an identity square. -/
theorem core_readsOver_end {F : P ⥤ᵖ D} {z : D} {X : P} {r : z ⟶ z} {e e₀ e' : z ⟶ F.obj X}
    {l : F.obj X ⟶ F.obj X} (i : r ≅ 𝟙 z) (j : l ≅ F.map (𝟙 X)) (d : e ≅ e₀) (d' : e' ≅ e₀)
    {γ : r ≫ e' ≅ e ≫ l} (h : γ = whiskerRightIso i _ ≪≫ λ_ _ ≪≫ d' ≪≫
      (readComp d (j ≪≫ F.mapId X) ≪≫ ρ_ _).symm) :
    ReadsOver F (whiskerRightIso i.symm e' ≪≫ γ ≪≫ whiskerLeftIso e j) (Iso.refl _) (Iso.refl _)
      d d' (F.idOver e₀) := by
  subst h
  rw [readsOver_idOver_iff]
  simp [readComp, whisker_exchange_assoc, whisker_exchange]

/-- A 2-morphism between composites reads as itself. -/
theorem core_reads_self {a b c d : D} {f : a ⟶ b} {g : b ⟶ c} {f' : a ⟶ d} {g' : d ⟶ c}
    (η : f ≫ g ⟶ f' ≫ g') : Reads η (readComp (Iso.refl f) (Iso.refl g))
      (readComp (Iso.refl f') (Iso.refl g')) η := by
  simp [Reads, readComp]

/-- Identities at the ends of a reading drop out. -/
theorem core_reads_plainEnds {G : P ⥤ᵖ D} {p q p' q' : P} {r r' : D} {W W' : G.obj p ⟶ G.obj p'}
    {Z Z' : r ⟶ r'} {f : p ⟶ q} {g : G.obj q ⟶ r} {f' : p' ⟶ q'} {g' : G.obj q' ⟶ r'}
    {H : G.obj p ⟶ r} {H' : G.obj p' ⟶ r'} {e : W ≅ W'} {e' : Z ≅ Z'} {i : H ≅ G.map f ≫ g}
    {i' : H' ≅ G.map f' ≫ g'} {η : W ≫ H' ⟶ H ≫ Z} {η' : W' ≫ G.map f' ≫ g' ⟶ (G.map f ≫ g) ≫ Z'}
    (h : Reads η (readComp e (i' ≪≫ readComp (G.map₂Iso (Iso.refl f')) (Iso.refl g')))
      (readComp (i ≪≫ readComp (G.map₂Iso (Iso.refl f)) (Iso.refl g)) e') η') :
    Reads η (readComp e i') (readComp i e') η' := by
  have hi {x y : P} (f : x ⟶ y) : G.map₂Iso (Iso.refl f) = Iso.refl _ := Iso.ext (G.map₂_id f)
  have hr {x y z : D} (f : x ⟶ y) (g : y ⟶ z) :
      readComp (Iso.refl f) (Iso.refl g) = Iso.refl (f ≫ g) := Iso.ext (by simp)
  rwa [hi, hi, hr, hr, Iso.trans_refl, Iso.trans_refl] at h

/-- A cell reads as its square does. -/
theorem core_reads_cell {o p q r : D} {f₁ f₁' : o ⟶ p} {f₂ f₂' : p ⟶ r} {g₁ g₁' : o ⟶ q}
    {g₂ g₂' : q ⟶ r} (e : f₁ ≅ f₁') (d : g₂ ≅ g₂') (γ : f₁ ≫ f₂ ≅ g₁ ≫ g₂) {e' : f₂ ≅ f₂'}
    {d' : g₁ ≅ g₁'} {η : f₁' ≫ f₂' ⟶ g₁' ≫ g₂'}
    (h : Reads (whiskerRightIso e.symm f₂ ≪≫ γ ≪≫ whiskerLeftIso g₁ d).hom
      (readComp (Iso.refl _) e') (readComp d' (Iso.refl _)) η) :
    Reads γ.hom (readComp e e') (readComp d' d) η := by
  simpa only [Iso.trans_refl, Iso.refl_trans] using (core_readsSquare e d γ).transComp h

/-- A square that reads along two opposite sides reads along all four. -/
theorem core_reads_sides {o p q r : D} {f₁ f₁' : o ⟶ p} {f₂ f₂' : p ⟶ r} {g₁ g₁' : o ⟶ q}
    {g₂ g₂' : q ⟶ r} {η : f₁ ≫ f₂ ⟶ g₁ ≫ g₂} {e : f₁ ≅ f₁'} {d : g₂ ≅ g₂'}
    {n : f₁' ≫ f₂ ≅ g₁ ≫ g₂'}
    (h : Reads η (readComp e (Iso.refl _)) (readComp (Iso.refl _) d) n.hom) {κ : g₁ ≅ g₁'}
    {κ' : f₂ ≅ f₂'} {n' : f₁' ≫ f₂' ≅ g₁' ≫ g₂'}
    (hn : SquareComm n n' κ.hom κ'.hom) : Reads η (readComp e κ') (readComp κ d) n'.hom := by
  have h' : Reads n.hom (readComp (Iso.refl _) κ') (readComp κ (Iso.refl _)) n'.hom := by
    simpa [Reads, readComp] using hn.symm
  simpa only [Iso.trans_refl, Iso.refl_trans] using h.transComp h'

end Readings

/-- **Identity squares are natural** along a transformation. -/
theorem core_idOver_natural {F F' : P ⥤ᵖ D} (θ : F ⟶ F') {z z' : D} {x : P} {a : z ⟶ z'}
    {e : z ⟶ F.obj x} {e' : z' ⟶ F'.obj x} (n : a ≫ e' ≅ e ≫ θ.app x) :
    a ◁ (F'.idOver e').hom ≫ (pasteNat n (θ.naturality (𝟙 x)).symm).hom =
      (pasteNat (ρ_ a ≪≫ (λ_ a).symm) n).hom ≫ (F.idOver e).hom ▷ θ.app x := by
  have h : (θ.naturality (𝟙 x)).inv = θ.app x ◁ (F'.mapId x).hom ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫
      (F.mapId x).inv ▷ θ.app x := by
    rw [← cancel_epi (θ.naturality (𝟙 x)).hom, Iso.hom_inv_id, reassoc_of% θ.naturality_id x]
    simp
  have h' : θ.app x ◁ (F'.mapId x).inv ≫ θ.app x ◁ (F'.mapId x).hom = 𝟙 _ := by
    rw [← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id]
  simp only [Pseudofunctor.idOver, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, h]
  calc
    _ = 𝟙 _ ⊗≫ (a ◁ e' ◁ (F'.mapId x).inv ⊗≫ n.hom ▷ F'.map (𝟙 x)) ⊗≫
          e ◁ θ.app x ◁ (F'.mapId x).hom ⊗≫ e ◁ (F.mapId x).inv ▷ θ.app x ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((a ≫ e') ◁ (F'.mapId x).inv ≫ n.hom ▷ F'.map (𝟙 x)) ⊗≫
          e ◁ θ.app x ◁ (F'.mapId x).hom ⊗≫ e ◁ (F.mapId x).inv ▷ θ.app x ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ n.hom ⊗≫ e ◁ (θ.app x ◁ (F'.mapId x).inv ≫ θ.app x ◁ (F'.mapId x).hom) ⊗≫
          e ◁ (F.mapId x).inv ▷ θ.app x ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = _ := by
      rw [h']
      bicategory

section Monoidal

variable (F : P ⥤ᵖ D)

/-- The image of a square that reads as an identity square. -/
theorem core_mapSquare_end (G : R ⥤ᵖ P) {x : P} {y : R} {c t e : x ⟶ G.obj y}
    {n : 𝟙 x ≫ c ≅ t ≫ G.map (𝟙 y)} {l : t ≅ e} {r : c ≅ e}
    (h : ReadsOver G n (Iso.refl _) (Iso.refl _) l r (G.idOver e)) :
    (F.mapSquare n).hom = (F.mapId x).hom ▷ F.map c ≫ (λ_ _).hom ≫ F.map₂ r.hom ≫
      F.map₂ l.inv ≫ (ρ_ _).inv ≫ F.map t ◁ ((F.mapId _).inv ≫ F.map₂ (G.mapId y).inv) := by
  have hρ : F.map₂ (ρ_ t).inv ≫ F.map₂ (t ◁ (G.mapId y).inv) ≫ (F.mapComp t _).hom =
      (ρ_ _).inv ≫ F.map t ◁ ((F.mapId _).inv ≫ F.map₂ (G.mapId y).inv) := by
    rw [Pseudofunctor.map₂_whisker_left, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Pseudofunctor.mapComp_id_right_hom, Category.assoc, Category.assoc,
      ← F.map₂_comp_assoc, Iso.inv_hom_id, F.map₂_id, Category.id_comp, Bicategory.whiskerLeft_comp]
  simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    (readsOver_idOver_iff G).1 h, PrelaxFunctor.map₂_comp, Category.assoc, hρ,
    Pseudofunctor.map₂_left_unitor, Iso.inv_hom_id_assoc]

/-- The calculation behind `core_endMonoidal`. -/
theorem core_endMonoidal_aux {z : D} {x q : P} {c₁ t₁ e₁ : z ⟶ F.obj x} {c₂ t₂ e₂ : x ⟶ q}
    {c t e : z ⟶ F.obj q} {l₁ : t₁ ≅ e₁} {r₁ : c₁ ≅ e₁} {l₂ : t₂ ≅ e₂} {r₂ : c₂ ≅ e₂} {l : t ≅ e}
    {r : c ≅ e} {σ' : c ≅ c₁ ≫ F.map c₂} {σ : t ≅ t₁ ≫ F.map t₂} (μ : e ≅ e₁ ≫ F.map e₂)
    (hσ : σ ≪≫ readComp l₁ (F.map₂Iso l₂) = l ≪≫ μ)
    (hσ' : σ' ≪≫ readComp r₁ (F.map₂Iso r₂) = r ≪≫ μ) {u : F.obj q ⟶ F.obj q}
    (ι : 𝟙 (F.obj q) ⟶ u) :
    𝟙 z ◁ σ'.hom ≫ (α_ _ _ _).inv ≫ ((λ_ c₁).hom ≫ r₁.hom ≫ l₁.inv ≫ (ρ_ t₁).inv ≫
        t₁ ◁ (F.mapId x).inv) ▷ F.map c₂ ≫ (α_ _ _ _).hom ≫
        t₁ ◁ ((F.mapId x).hom ▷ F.map c₂ ≫ (λ_ _).hom ≫ F.map₂ r₂.hom ≫ F.map₂ l₂.inv ≫
          (ρ_ _).inv ≫ F.map t₂ ◁ ι) ≫ (α_ _ _ _).inv =
      ((λ_ c).hom ≫ r.hom ≫ l.inv ≫ (ρ_ t).inv ≫ t ◁ ι) ≫ σ.hom ▷ u := by
  have hs : σ'.hom ≫ (r₁.hom ≫ l₁.inv) ▷ F.map c₂ ≫ t₁ ◁ (F.map₂ r₂.hom ≫ F.map₂ l₂.inv) =
      (r.hom ≫ l.inv) ≫ σ.hom := by
    have a := congrArg Iso.hom hσ
    have a' := congrArg Iso.hom hσ'
    simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      PrelaxFunctor.map₂Iso_hom] at a a'
    rw [← cancel_mono (l₁.hom ▷ F.map t₂ ≫ e₁ ◁ F.map₂ l₂.hom), Category.assoc, Category.assoc,
      Category.assoc, Category.assoc, a, Iso.inv_hom_id_assoc, ← a']
    have b : e₁ ◁ F.map₂ l₂.inv ≫ e₁ ◁ F.map₂ l₂.hom = 𝟙 _ := by
      rw [← Bicategory.whiskerLeft_comp, ← F.map₂_comp, Iso.inv_hom_id, F.map₂_id,
        Bicategory.whiskerLeft_id]
    calc
      _ = σ'.hom ≫ (r₁.hom ≫ l₁.inv) ▷ F.map c₂ ≫ (t₁ ◁ (F.map₂ r₂.hom ≫ F.map₂ l₂.inv) ≫
            l₁.hom ▷ F.map t₂) ≫ e₁ ◁ F.map₂ l₂.hom := by simp
      _ = _ := by
        rw [whisker_exchange]
        simp [b]
  calc
    _ = 𝟙 _ ⊗≫ σ'.hom ⊗≫ (r₁.hom ≫ l₁.inv) ▷ F.map c₂ ⊗≫
          t₁ ◁ ((F.mapId x).inv ≫ (F.mapId x).hom) ▷ F.map c₂ ⊗≫
          t₁ ◁ (F.map₂ r₂.hom ≫ F.map₂ l₂.inv) ⊗≫ t₁ ◁ F.map t₂ ◁ ι ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (σ'.hom ≫ (r₁.hom ≫ l₁.inv) ▷ F.map c₂ ≫
            t₁ ◁ (F.map₂ r₂.hom ≫ F.map₂ l₂.inv)) ⊗≫ t₁ ◁ F.map t₂ ◁ ι ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]
      bicategory
    _ = 𝟙 _ ⊗≫ (r.hom ≫ l.inv) ⊗≫ (σ.hom ▷ 𝟙 _ ≫ (t₁ ≫ F.map t₂) ◁ ι) := by
      rw [hs]
      bicategory
    _ = _ := by
      rw [← whisker_exchange]
      bicategory

/-- **Cells that read as identity squares are monoidal** if the readings of their ends are. -/
theorem core_endMonoidal (G : R ⥤ᵖ P) {z : D} {x : P} {y : R} {c₁ t₁ e₁ : z ⟶ F.obj x}
    {c₂ t₂ e₂ : x ⟶ G.obj y} {c t e : z ⟶ F.obj (G.obj y)} {n₁ : 𝟙 z ≫ c₁ ≅ t₁ ≫ F.map (𝟙 x)}
    {n₂ : 𝟙 x ≫ c₂ ≅ t₂ ≫ G.map (𝟙 y)} {n : 𝟙 z ≫ c ≅ t ≫ F.map (G.map (𝟙 y))} {l₁ : t₁ ≅ e₁}
    {r₁ : c₁ ≅ e₁} {l₂ : t₂ ≅ e₂} {r₂ : c₂ ≅ e₂} {l : t ≅ e} {r : c ≅ e}
    (h₁ : ReadsOver F n₁ (Iso.refl _) (Iso.refl _) l₁ r₁ (F.idOver e₁))
    (h₂ : ReadsOver G n₂ (Iso.refl _) (Iso.refl _) l₂ r₂ (G.idOver e₂))
    (h : ReadsOver (G.comp F) n (Iso.refl _) (Iso.refl _) l r ((G.comp F).idOver e))
    {σ' : c ≅ c₁ ≫ F.map c₂} {σ : t ≅ t₁ ≫ F.map t₂} (μ : e ≅ e₁ ≫ F.map e₂)
    (hσ : σ ≪≫ readComp l₁ (F.map₂Iso l₂) = l ≪≫ μ)
    (hσ' : σ' ≪≫ readComp r₁ (F.map₂Iso r₂) = r ≪≫ μ) :
    𝟙 z ◁ σ'.hom ≫ (pasteNat n₁ (F.mapSquare n₂)).hom = n.hom ≫ σ.hom ▷ F.map (G.map (𝟙 y)) := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    (readsOver_idOver_iff F).1 h₁, core_mapSquare_end F G h₂]
  rw [(readsOver_idOver_iff (G.comp F)).1 h]
  exact core_endMonoidal_aux F μ hσ hσ' ((G.comp F).mapId y).inv

/-- The splitting of a composite undoes the interchange of the middle factors. -/
theorem core_splitMerge {p q p₁ : P} {o o₁ o₂ : D} {x : p ⟶ q} {h' : p ⟶ p₁} {g' : p₁ ⟶ q}
    (y : x ≅ h' ≫ g') {c : o ⟶ F.obj p} {h : o ⟶ o₁} {g : o₁ ⟶ F.obj p} (z : c ≅ h ≫ g)
    {k : o₁ ⟶ o₂} {g₁ : o₂ ⟶ F.obj p₁} (ν : k ≫ g₁ ≅ g ≫ F.map h') {l : o ⟶ o₂} {κ κ' : l ≅ h ≫ k}
    (hκ : κ = κ') : splitComposite (F := F) y z ν κ.symm ≪≫
        readComp κ' (Iso.refl (g₁ ≫ F.map g')) ≪≫ mergeIso ν (F.mapComp h' g') =
      readComp z (F.map₂Iso y) := by
  subst hκ
  ext
  simp [splitComposite, mergeIso, readComp]

end Monoidal

end FurtherProofs.EmergentFermions

end
