/-
Squares over a pseudofunctor that read as identity squares.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.FunctorExchangeSplit

/-!
# Squares that read as identity squares

A square over a pseudofunctor reads as another one along isomorphisms of its sides. If squares lie
over one another, so do the squares that they read as. Hence a square reads as an identity square
if the other squares of a pentagon do, or if a square inverse to it does.

* `FurtherProofs.EmergentFermions.ReadsOver.overCell`: readings lie over one another.
* `FurtherProofs.EmergentFermions.readsOver_of_pentagon`: four of five squares.
* `FurtherProofs.EmergentFermions.readsOver_of_inverse`: an inverse square.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory FarTopology.Fusion
open CategoryTheory.Pseudofunctor (OverCell)
open scoped Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {E : Type u₁} [Bicategory.{w₁, v₁} E] {F : D ⥤ᵖ E}
  {z w : E} {X Y : D}

/-- The inverse of a cell between identities reads as an identity square. -/
theorem readsOver_dropSides {e x : z ⟶ F.obj X} (ω : x ≫ F.map (𝟙 X) ≅ 𝟙 z ≫ e) :
    ReadsOver F ω.symm (Iso.refl _) (Iso.refl _) (dropSides ω) (Iso.refl _) (F.idOver e) := by
  rw [readsOver_idOver_iff]
  simp only [dropSides, Iso.symm_hom, Iso.refl_hom, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom,
    whiskerLeftIso_hom, Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc,
    Bicategory.whiskerLeft_hom_inv, Category.comp_id]

/-- What squares read as lies over one another if the squares do. -/
theorem ReadsOver.overCell {e e₂ : z ⟶ F.obj X} {e' e₂' : w ⟶ F.obj Y} {u u₀ v v₀ : z ⟶ w}
    {p p₀ q q₀ : X ⟶ Y} {n : u ≫ e' ≅ e ≫ F.map p} {eu : u ≅ u₀} {ep : p ≅ p₀} {L : e ≅ e₂}
    {R : e' ≅ e₂'} {N : u₀ ≫ e₂' ≅ e₂ ≫ F.map p₀} {m : v ≫ e' ≅ e ≫ F.map q} {ev : v ≅ v₀}
    {eq : q ≅ q₀} {K : v₀ ≫ e₂' ≅ e₂ ≫ F.map q₀} (h : ReadsOver F n eu ep L R N)
    (h' : ReadsOver F m ev eq L R K) {t : u ⟶ v} {t₀ : u₀ ⟶ v₀} {s : p ⟶ q} {s₀ : p₀ ⟶ q₀}
    (H : F.OverCell n m t s) (ht : Reads t eu ev t₀) (hs : Reads s ep eq s₀) :
    F.OverCell N K t₀ s₀ := by
  have hF : Reads (F.map₂ s) (F.map₂Iso ep) (F.map₂Iso eq) (F.map₂ s₀) := by
    simpa [Reads] using congrArg F.map₂ hs
  exact (reads_eq_iff (ht.whiskerRight.comp h') (h.comp hF.whiskerLeft)).1 H

/-- Squares lie over one another if and only if what they read as does. -/
theorem ReadsOver.overCell_iff {e e₂ : z ⟶ F.obj X} {e' e₂' : w ⟶ F.obj Y} {u u₀ v v₀ : z ⟶ w}
    {p p₀ q q₀ : X ⟶ Y} {n : u ≫ e' ≅ e ≫ F.map p} {eu : u ≅ u₀} {ep : p ≅ p₀} {L : e ≅ e₂}
    {R : e' ≅ e₂'} {N : u₀ ≫ e₂' ≅ e₂ ≫ F.map p₀} {m : v ≫ e' ≅ e ≫ F.map q} {ev : v ≅ v₀}
    {eq : q ≅ q₀} {K : v₀ ≫ e₂' ≅ e₂ ≫ F.map q₀} (h : ReadsOver F n eu ep L R N)
    (h' : ReadsOver F m ev eq L R K) {t : u ⟶ v} {t₀ : u₀ ⟶ v₀} {s : p ⟶ q} {s₀ : p₀ ⟶ q₀}
    (ht : Reads t eu ev t₀) (hs : Reads s ep eq s₀) : F.OverCell n m t s ↔ F.OverCell N K t₀ s₀ :=
  ⟨fun H ↦ h.overCell h' H ht hs, overCell_of_readsOver h h' ht hs⟩

/-- A square reads as its conjugate. -/
theorem readsOver_conj {e e₂ : z ⟶ F.obj X} {e' e₂' : w ⟶ F.obj Y} {u u₀ : z ⟶ w} {p p₀ : X ⟶ Y}
    (n : u ≫ e' ≅ e ≫ F.map p) (eu : u ≅ u₀) (ep : p ≅ p₀) (L : e ≅ e₂) (R : e' ≅ e₂') :
    ReadsOver F n eu ep L R (Bicategory.conjSquare
      (whiskerRightIso eu.symm e' ≪≫ n ≪≫ whiskerLeftIso e (F.map₂Iso ep)) L R) := by
  simp only [ReadsOver, Reads, readComp, Bicategory.conjSquare, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc]
  rw [← whisker_exchange]
  simp

variable {e e₁ e₂ e₃ e₄ E₀ : z ⟶ F.obj X}

/-- If four squares of a pentagon read as identity squares, so does the fifth. -/
theorem readsOver_of_pentagon {u v v' w w' : z ⟶ z} {p q q' r r' : X ⟶ X}
    {n : u ≫ e₁ ≅ e ≫ F.map p} {m : v ≫ e₂ ≅ e₁ ≫ F.map q} {m' : v' ≫ e₃ ≅ e₂ ≫ F.map q'}
    {l : w ≫ e₄ ≅ e ≫ F.map r} {l' : w' ≫ e₃ ≅ e₄ ≫ F.map r'} {eu : u ≅ 𝟙 z} {ep : p ≅ 𝟙 X}
    {ev : v ≅ 𝟙 z} {eq : q ≅ 𝟙 X} {ev' : v' ≅ 𝟙 z} {eq' : q' ≅ 𝟙 X} {ew : w ≅ 𝟙 z} {er : r ≅ 𝟙 X}
    {ew' : w' ≅ 𝟙 z} {er' : r' ≅ 𝟙 X} {R₁ : e₁ ≅ E₀} {R₂ : e₂ ≅ E₀} {R₃ : e₃ ≅ E₀} {R₄ : e₄ ≅ E₀}
    {L : e ≅ E₀} (hm : ReadsOver F m ev eq R₁ R₂ (F.idOver E₀))
    (hm' : ReadsOver F m' ev' eq' R₂ R₃ (F.idOver E₀))
    (hl : ReadsOver F l ew er L R₄ (F.idOver E₀)) (hl' : ReadsOver F l' ew' er' R₄ R₃ (F.idOver E₀))
    {t : u ≫ v ≫ v' ⟶ w ≫ w'} {s : p ≫ q ≫ q' ⟶ r ≫ r'}
    (h : F.OverCell (F.compOver n (F.compOver m m')) (F.compOver l l') t s)
    (ht : t ≫ (readComp ew ew').hom = (readComp eu (readComp ev ev')).hom ≫ (λ_ _).hom)
    (hs : s ≫ (readComp er er').hom = (readComp ep (readComp eq eq')).hom ≫ (λ_ _).hom) :
    ReadsOver F n eu ep L R₁ (F.idOver E₀) := by
  have hN := readsOver_conj n eu ep L R₁
  have h₁ := (hN.compOver (hm.compOver hm')).overCell (hl.compOver hl') h ht hs
  have h₂ : F.OverCell (F.compOver (F.idOver E₀) (F.compOver (F.idOver E₀) (F.idOver E₀)))
      (F.compOver (F.idOver E₀) (F.idOver E₀)) (λ_ _).hom (λ_ _).hom := OverCell.leftUnitor_hom _
  have hU := OverCell.leftUnitor_inv (F.idOver E₀)
  have hU' := OverCell.leftUnitor_hom (F.idOver E₀)
  rwa [eq_of_overCell ((((OverCell.rightUnitor_inv _).comp (hU.whiskerLeft _)).comp
      (h₁.comp (OverCell.inv (t := λ_ _) (s := λ_ _) h₂))).comp
      ((hU'.whiskerLeft (F.idOver E₀)).comp (OverCell.rightUnitor_hom (F.idOver E₀))) |>.of_eq
        (by simp) (congrArg F.map₂ (by simp)))] at hN

/-- If a square inverse to a square reads as an identity square, so does the square. -/
theorem readsOver_of_inverse {u v : z ⟶ z} {p q : X ⟶ X} {n : u ≫ e₁ ≅ e ≫ F.map p}
    {m : v ≫ e ≅ e₁ ≫ F.map q} {eu : u ≅ 𝟙 z} {ep : p ≅ 𝟙 X} {ev : v ≅ 𝟙 z} {eq : q ≅ 𝟙 X}
    {R : e₁ ≅ E₀} {L : e ≅ E₀} (hm : ReadsOver F m ev eq R L (F.idOver E₀)) {t : 𝟙 z ⟶ u ≫ v}
    {s : 𝟙 X ⟶ p ≫ q} (h : F.OverCell (F.idOver e) (F.compOver n m) t s)
    (ht : t ≫ (readComp eu ev).hom = (λ_ (𝟙 z)).inv)
    (hs : s ≫ (readComp ep eq).hom = (λ_ (𝟙 X)).inv) :
    ReadsOver F n eu ep L R (F.idOver E₀) := by
  have hN := readsOver_conj n eu ep L R
  have h₁ := (readsOver_idOver (F := F) L).overCell (hN.compOver hm) h (t₀ := (λ_ (𝟙 z)).inv)
    (s₀ := (λ_ (𝟙 X)).inv) (by rw [Reads, ht]; simp) (by rw [Reads, hs]; simp)
  rwa [← eq_of_overCell ((h₁.comp (OverCell.rightUnitor_hom _)).of_eq (by simp)
    (congrArg F.map₂ (by simp)))] at hN

/-- A reading with the same legs is a commuting square. -/
theorem readsOver_iff_squareComm {e e₂ : z ⟶ F.obj X} {e' e₂' : w ⟶ F.obj Y} {u : z ⟶ w} {p : X ⟶ Y}
    {n : u ≫ e' ≅ e ≫ F.map p} {N : u ≫ e₂' ≅ e₂ ≫ F.map p} {L : e ≅ e₂} {R : e' ≅ e₂'} :
    ReadsOver F n (Iso.refl _) (Iso.refl _) L R N ↔ SquareComm n N L.hom R.hom := by
  unfold ReadsOver Reads
  simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    id_whiskerRight, Category.id_comp, PrelaxFunctor.map₂Iso_hom, F.map₂_id,
    Bicategory.whiskerLeft_id, Category.comp_id]
  exact eq_comm

end FurtherProofs.EmergentFermions
