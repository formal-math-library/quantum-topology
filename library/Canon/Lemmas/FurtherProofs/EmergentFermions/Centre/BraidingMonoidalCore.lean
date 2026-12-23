/-
The square of a braiding at a composite, over plain cells.
-/
import Canon.Lemmas.Bicategory.SquareCalculus
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.TensorMonoidalityCore

/-!
# Squares of braidings over plain cells

At an object the square of a braiding consists of a naturality square between two split cells. The
square at a composite is pasted from the squares at the two factors, since the naturality square
at the composite is pasted from those at the factors and the splittings obey the cocycle law.

* `FurtherProofs.EmergentFermions.braidIso`: the square.
* `FurtherProofs.EmergentFermions.core_mapBraidIso`: its image under a homomorphism.
* `FurtherProofs.EmergentFermions.core_braidMonoidal`,
  `FurtherProofs.EmergentFermions.core_braidIso_pasteNat`: the pasting.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory FarTopology.Fusion

namespace FurtherProofs.EmergentFermions

variable {Q : Type u₁} [Bicategory.{w₁, v₁} Q]

/-- **The braiding is monoidal**, over plain cells. -/
theorem core_braidMonoidal {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ o₉ o₁₀ o₁₁ : Q}
    {β : o₀ ⟶ o₁} {p : o₁ ⟶ o₂} {q : o₂ ⟶ o₃} {u' : o₃ ⟶ o₄} {w : o₄ ⟶ o₅} {u : o₂ ⟶ o₆}
    {v : o₆ ⟶ o₄} {c : o₀ ⟶ o₇} {d : o₇ ⟶ o₈} {r : o₇ ⟶ o₉} {βx : o₉ ⟶ o₆} {r' : o₈ ⟶ o₁₀}
    {t : o₉ ⟶ o₁₀} {s : o₁₀ ⟶ o₁₁} {βxy : o₁₁ ⟶ o₅} {pq : o₁ ⟶ o₃} {uw : o₃ ⟶ o₅}
    {cd : o₀ ⟶ o₈} {rs : o₈ ⟶ o₁₁} {hbx : o₀ ⟶ o₂} {hxb : o₇ ⟶ o₆} {hby : o₉ ⟶ o₄}
    {hyb : o₁₀ ⟶ o₅} {H₁ H₂ : o₀ ⟶ o₃} {H₃ H₄ : o₇ ⟶ o₄} {H₅ H₆ : o₈ ⟶ o₅}
    (s₁ : hbx ≅ β ≫ p) (s₂ : hxb ≅ r ≫ βx) (s₃ : hby ≅ βx ≫ v) (s₄ : hyb ≅ s ≫ βxy)
    (t₁ : H₁ ≅ hbx ≫ q) (t₂ : H₂ ≅ β ≫ pq) (t₃ : H₃ ≅ hxb ≫ v) (t₄ : H₄ ≅ r ≫ hby)
    (t₅ : H₅ ≅ r' ≫ hyb) (t₆ : H₆ ≅ rs ≫ βxy) (r₁ : H₂ ≅ H₁) (r₂ : H₄ ≅ H₃) (r₃ : H₅ ≅ H₆)
    (e₁ : pq ≅ p ≫ q) (e₂ : uw ≅ u' ≫ w) (e₃ : cd ≅ c ≫ d) (e₄ : rs ≅ r' ≫ s)
    (ν₁ : q ≫ u' ≅ u ≫ v) (ν₂ : d ≫ r' ≅ r ≫ t) (NX : c ≫ hxb ≅ hbx ≫ u)
    (NY : t ≫ hyb ≅ hby ≫ w) (nG : cd ≫ H₆ ≅ H₂ ≫ uw) (QX : c ≫ H₃ ≅ H₁ ≫ u')
    (PY : d ≫ H₅ ≅ H₄ ≫ w)
    (F₁ : r₁.hom ≫ t₁.hom ≫ s₁.hom ▷ q = t₂.hom ≫ β ◁ e₁.hom ≫ (α_ β p q).inv)
    (F₂ : r₂.hom ≫ t₃.hom ≫ s₂.hom ▷ v = t₄.hom ≫ r ◁ s₃.hom ≫ (α_ r βx v).inv)
    (F₃ : r₃.hom ≫ t₆.hom ≫ e₄.hom ▷ βxy = t₅.hom ≫ r' ◁ s₄.hom ≫ (α_ r' s βxy).inv)
    (F₄ : nG.inv = H₂ ◁ e₂.hom ≫ r₁.hom ▷ (u' ≫ w) ≫ (α_ H₁ u' w).inv ≫ QX.inv ▷ w ≫
      (α_ c H₃ w).hom ≫ c ◁ (r₂.inv ▷ w ≫ PY.inv ≫ d ◁ r₃.hom) ≫ (α_ c d H₆).inv ≫
        e₃.inv ▷ H₆)
    (F₅ : SquareComm QX (pasteNat NX ν₁.symm) t₁.hom t₃.hom)
    (F₆ : SquareComm PY (pasteNat ν₂ NY) t₄.hom t₅.hom) :
    𝟙 _ ⊗≫ t₂.inv ▷ uw ⊗≫ nG.inv ⊗≫ cd ◁ t₆.hom ⊗≫ e₃.hom ▷ (rs ≫ βxy) ⊗≫
        c ◁ d ◁ e₄.hom ▷ βxy ⊗≫ c ◁ ν₂.hom ▷ (s ≫ βxy) ⊗≫ 𝟙 (c ≫ r ≫ t ≫ s ≫ βxy) =
      𝟙 (β ≫ pq ≫ uw) ⊗≫ β ◁ e₁.hom ▷ uw ⊗≫ β ◁ p ◁ q ◁ e₂.hom ⊗≫ β ◁ p ◁ ν₁.hom ▷ w ⊗≫
        s₁.inv ▷ (u ≫ v ≫ w) ⊗≫ NX.inv ▷ (v ≫ w) ⊗≫ c ◁ s₂.hom ▷ (v ≫ w) ⊗≫
        c ◁ r ◁ s₃.inv ▷ w ⊗≫ c ◁ r ◁ NY.inv ⊗≫ c ◁ r ◁ t ◁ s₄.hom ⊗≫ 𝟙 _ := by
  have F₁' : r₁.hom ≫ t₁.hom = t₂.hom ≫ β ◁ e₁.hom ≫ (α_ β p q).inv ≫ s₁.inv ▷ q := by
    rw [← cancel_mono (s₁.hom ▷ q)]
    simpa using F₁
  have F₂' : r₂.inv ≫ t₄.hom = t₃.hom ≫ s₂.hom ▷ v ≫ (α_ r βx v).hom ≫ r ◁ s₃.inv := by
    rw [Iso.inv_comp_eq, reassoc_of% F₂]
    simp
  have F₅' : QX.inv ≫ c ◁ t₃.hom = t₁.hom ▷ u' ≫ (α_ hbx q u').hom ≫ hbx ◁ ν₁.hom ≫
      (α_ hbx u v).inv ≫ NX.inv ▷ v ≫ (α_ c hxb v).hom := by
    rw [Iso.inv_comp_eq, ← reassoc_of% F₅]
    simp [pasteNat]
  have F₆' : PY.inv ≫ d ◁ t₅.hom = t₄.hom ▷ w ≫ (α_ r hby w).hom ≫ r ◁ NY.inv ≫
      (α_ r t hyb).inv ≫ ν₂.inv ▷ hyb ≫ (α_ d r' hyb).hom := by
    rw [Iso.inv_comp_eq, ← reassoc_of% F₆]
    simp [pasteNat]
  calc
    _ = 𝟙 _ ⊗≫ t₂.inv ▷ uw ⊗≫ H₂ ◁ e₂.hom ⊗≫ r₁.hom ▷ (u' ≫ w) ⊗≫ QX.inv ▷ w ⊗≫
          c ◁ (r₂.inv ▷ w ≫ PY.inv) ⊗≫ c ◁ d ◁ r₃.hom ⊗≫ (e₃.inv ▷ H₆ ≫ cd ◁ t₆.hom) ⊗≫
          e₃.hom ▷ (rs ≫ βxy) ⊗≫ c ◁ d ◁ e₄.hom ▷ βxy ⊗≫ c ◁ ν₂.hom ▷ (s ≫ βxy) ⊗≫ 𝟙 _ := by
      rw [F₄]; bicategory
    _ = 𝟙 _ ⊗≫ t₂.inv ▷ uw ⊗≫ H₂ ◁ e₂.hom ⊗≫ r₁.hom ▷ (u' ≫ w) ⊗≫ QX.inv ▷ w ⊗≫
          c ◁ (r₂.inv ▷ w ≫ PY.inv) ⊗≫ c ◁ d ◁ (r₃.hom ≫ t₆.hom) ⊗≫
          (e₃.inv ≫ e₃.hom) ▷ (rs ≫ βxy) ⊗≫ c ◁ d ◁ e₄.hom ▷ βxy ⊗≫
          c ◁ ν₂.hom ▷ (s ≫ βxy) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ t₂.inv ▷ uw ⊗≫ H₂ ◁ e₂.hom ⊗≫ r₁.hom ▷ (u' ≫ w) ⊗≫ QX.inv ▷ w ⊗≫
          c ◁ (r₂.inv ▷ w ≫ PY.inv) ⊗≫ c ◁ d ◁ (r₃.hom ≫ t₆.hom ≫ e₄.hom ▷ βxy) ⊗≫
          c ◁ ν₂.hom ▷ (s ≫ βxy) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ t₂.inv ▷ uw ⊗≫ H₂ ◁ e₂.hom ⊗≫ r₁.hom ▷ (u' ≫ w) ⊗≫ QX.inv ▷ w ⊗≫
          c ◁ r₂.inv ▷ w ⊗≫ c ◁ (PY.inv ≫ d ◁ t₅.hom) ⊗≫
          c ◁ ((d ≫ r') ◁ s₄.hom ≫ ν₂.hom ▷ (s ≫ βxy)) ⊗≫ 𝟙 _ := by
      rw [F₃]; bicategory
    _ = 𝟙 _ ⊗≫ t₂.inv ▷ uw ⊗≫ H₂ ◁ e₂.hom ⊗≫ r₁.hom ▷ (u' ≫ w) ⊗≫ QX.inv ▷ w ⊗≫
          c ◁ (r₂.inv ≫ t₄.hom) ▷ w ⊗≫ c ◁ r ◁ NY.inv ⊗≫ c ◁ (ν₂.inv ≫ ν₂.hom) ▷ hyb ⊗≫
          c ◁ r ◁ t ◁ s₄.hom ⊗≫ 𝟙 _ := by
      rw [F₆', whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ t₂.inv ▷ uw ⊗≫ H₂ ◁ e₂.hom ⊗≫ r₁.hom ▷ (u' ≫ w) ⊗≫
          (QX.inv ≫ c ◁ t₃.hom) ▷ w ⊗≫ c ◁ s₂.hom ▷ (v ≫ w) ⊗≫ c ◁ r ◁ s₃.inv ▷ w ⊗≫
          c ◁ r ◁ NY.inv ⊗≫ c ◁ r ◁ t ◁ s₄.hom ⊗≫ 𝟙 _ := by
      rw [F₂', Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ t₂.inv ▷ uw ⊗≫ (H₂ ◁ e₂.hom ≫ (r₁.hom ≫ t₁.hom) ▷ (u' ≫ w)) ⊗≫
          hbx ◁ ν₁.hom ▷ w ⊗≫ NX.inv ▷ (v ≫ w) ⊗≫ c ◁ s₂.hom ▷ (v ≫ w) ⊗≫
          c ◁ r ◁ s₃.inv ▷ w ⊗≫ c ◁ r ◁ NY.inv ⊗≫ c ◁ r ◁ t ◁ s₄.hom ⊗≫ 𝟙 _ := by
      rw [F₅']; bicategory
    _ = 𝟙 _ ⊗≫ (t₂.inv ≫ t₂.hom) ▷ uw ⊗≫ β ◁ e₁.hom ▷ uw ⊗≫
          (s₁.inv ▷ (q ≫ uw) ≫ hbx ◁ q ◁ e₂.hom) ⊗≫
          hbx ◁ ν₁.hom ▷ w ⊗≫ NX.inv ▷ (v ≫ w) ⊗≫ c ◁ s₂.hom ▷ (v ≫ w) ⊗≫
          c ◁ r ◁ s₃.inv ▷ w ⊗≫ c ◁ r ◁ NY.inv ⊗≫ c ◁ r ◁ t ◁ s₄.hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, F₁']; bicategory
    _ = 𝟙 _ ⊗≫ β ◁ e₁.hom ▷ uw ⊗≫ β ◁ p ◁ q ◁ e₂.hom ⊗≫
          (s₁.inv ▷ ((q ≫ u') ≫ w) ≫ hbx ◁ ν₁.hom ▷ w) ⊗≫ NX.inv ▷ (v ≫ w) ⊗≫
          c ◁ s₂.hom ▷ (v ≫ w) ⊗≫ c ◁ r ◁ s₃.inv ▷ w ⊗≫ c ◁ r ◁ NY.inv ⊗≫
          c ◁ r ◁ t ◁ s₄.hom ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, ← whisker_exchange]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The square of a braiding from a naturality square and two split cells. -/
abbrev braidIso {o o₁ o₂ o₃ o₄ o₅ : Q} {β : o ⟶ o₁} {p : o₁ ⟶ o₂} {u : o₂ ⟶ o₃} {c : o ⟶ o₄}
    {r : o₄ ⟶ o₅} {β' : o₅ ⟶ o₃} {H : o ⟶ o₂} {H' : o₄ ⟶ o₃} (s : H ≅ β ≫ p) (s' : H' ≅ r ≫ β')
    (N : c ≫ H' ≅ H ≫ u) : β ≫ p ≫ u ≅ (c ≫ r) ≫ β' :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso s.symm u ≪≫ N.symm ≪≫ whiskerLeftIso c s' ≪≫ (α_ _ _ _).symm

/-- The image of the square of a braiding. -/
theorem core_mapBraidIso {R : Type u₂} [Bicategory.{w₂, v₂} R] (F : Q ⥤ᵖ R)
    {o o₁ o₂ o₃ o₄ o₅ : Q} {β : o ⟶ o₁} {p : o₁ ⟶ o₂} {u : o₂ ⟶ o₃} {c : o ⟶ o₄}
    {r : o₄ ⟶ o₅} {β' : o₅ ⟶ o₃} {H : o ⟶ o₂} {H' : o₄ ⟶ o₃} (s : H ≅ β ≫ p) (s' : H' ≅ r ≫ β')
    (N : c ≫ H' ≅ H ≫ u) :
    SquareComm (F.mapSquare (braidIso s s' N))
      (braidIso (F.map₂Iso s ≪≫ F.mapComp β p) (F.map₂Iso s' ≪≫ F.mapComp r β') (F.mapSquare N))
      (F.mapComp c r).hom (F.mapComp p u).hom := by
  have e₁ : (F.mapComp β (p ≫ u)).inv ≫ F.map₂ (α_ β p u).inv ≫ (F.mapComp (β ≫ p) u).hom =
      F.map β ◁ (F.mapComp p u).hom ≫ (α_ _ _ _).inv ≫ (F.mapComp β p).inv ▷ F.map u := by
    rw [Iso.inv_comp_eq, reassoc_of% F.mapComp_assoc_right_hom]
    simp
  have e₂ : (F.mapComp c (r ≫ β')).inv ≫ F.map₂ (α_ c r β').inv ≫ (F.mapComp (c ≫ r) β').hom ≫
      (F.mapComp c r).hom ▷ F.map β' = F.map c ◁ (F.mapComp r β').hom ≫ (α_ _ _ _).inv := by
    rw [F.mapComp_assoc_left_hom, ← PrelaxFunctor.map₂_comp_assoc, Iso.inv_hom_id, F.map₂_id,
      Category.id_comp, Iso.inv_hom_id_assoc]
  simp only [SquareComm, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂_comp, Category.assoc,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right, comp_whiskerRight,
    whiskerLeft_comp, e₂, reassoc_of% e₁]

/-- **The square of a braiding at a composite** is pasted from those at its factors. -/
theorem core_braidIso_pasteNat {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ o₉ o₁₀ o₁₁ : Q}
    {β : o₀ ⟶ o₁} {p : o₁ ⟶ o₂} {q : o₂ ⟶ o₃} {u' : o₃ ⟶ o₄} {w : o₄ ⟶ o₅} {u : o₂ ⟶ o₆}
    {v : o₆ ⟶ o₄} {c : o₀ ⟶ o₇} {d : o₇ ⟶ o₈} {r : o₇ ⟶ o₉} {βx : o₉ ⟶ o₆} {r' : o₈ ⟶ o₁₀}
    {t : o₉ ⟶ o₁₀} {s : o₁₀ ⟶ o₁₁} {βxy : o₁₁ ⟶ o₅} {pq : o₁ ⟶ o₃} {uw : o₃ ⟶ o₅}
    {cd : o₀ ⟶ o₈} {rs : o₈ ⟶ o₁₁} {hbx : o₀ ⟶ o₂} {hxb : o₇ ⟶ o₆} {hby : o₉ ⟶ o₄}
    {hyb : o₁₀ ⟶ o₅} {H₂ : o₀ ⟶ o₃} {H₆ : o₈ ⟶ o₅} {E : o₆ ⟶ o₅} {E' : o₉ ⟶ o₁₁}
    (s₁ : hbx ≅ β ≫ p) (s₂ : hxb ≅ r ≫ βx) (s₃ : hby ≅ βx ≫ v) (s₄ : hyb ≅ s ≫ βxy)
    (t₂ : H₂ ≅ β ≫ pq) (t₆ : H₆ ≅ rs ≫ βxy)
    (e₁ : pq ≅ p ≫ q) (e₂ : uw ≅ u' ≫ w) (e₃ : cd ≅ c ≫ d) (e₄ : rs ≅ r' ≫ s)
    (ν₁ : q ≫ u' ≅ u ≫ v) (ν₂ : d ≫ r' ≅ r ≫ t) (NX : c ≫ hxb ≅ hbx ≫ u)
    (NY : t ≫ hyb ≅ hby ≫ w) (nG : cd ≫ H₆ ≅ H₂ ≫ uw) (ν : E ≅ v ≫ w) (ν' : E' ≅ t ≫ s)
    (m : βx ≫ E ≅ E' ≫ βxy) (hm : SquareComm m (braidIso s₃ s₄ NY) ν'.hom ν.hom)
    (h : 𝟙 _ ⊗≫ t₂.inv ▷ uw ⊗≫ nG.inv ⊗≫ cd ◁ t₆.hom ⊗≫ e₃.hom ▷ (rs ≫ βxy) ⊗≫
        c ◁ d ◁ e₄.hom ▷ βxy ⊗≫ c ◁ ν₂.hom ▷ (s ≫ βxy) ⊗≫ 𝟙 (c ≫ r ≫ t ≫ s ≫ βxy) =
      𝟙 (β ≫ pq ≫ uw) ⊗≫ β ◁ e₁.hom ▷ uw ⊗≫ β ◁ p ◁ q ◁ e₂.hom ⊗≫ β ◁ p ◁ ν₁.hom ▷ w ⊗≫
        s₁.inv ▷ (u ≫ v ≫ w) ⊗≫ NX.inv ▷ (v ≫ w) ⊗≫ c ◁ s₂.hom ▷ (v ≫ w) ⊗≫
        c ◁ r ◁ s₃.inv ▷ w ⊗≫ c ◁ r ◁ NY.inv ⊗≫ c ◁ r ◁ t ◁ s₄.hom ⊗≫ 𝟙 _) :
    β ◁ (readComp e₁ e₂ ≪≫ mergeIso ν₁ ν).hom ≫ (pasteNat (braidIso s₁ s₂ NX) m).hom =
      (braidIso t₂ t₆ nG).hom ≫ (readComp e₃ e₄ ≪≫ mergeIso ν₂ ν').hom ▷ βxy := by
  have hm' : m.hom = βx ◁ ν.hom ≫ (braidIso s₃ s₄ NY).hom ≫ ν'.inv ▷ βxy := by
    rw [reassoc_of% hm, hom_inv_whiskerRight, Category.comp_id]
  have hr : (braidIso t₂ t₆ nG).hom ≫ (readComp e₃ e₄ ≪≫ mergeIso ν₂ ν').hom ▷ βxy =
      (𝟙 _ ⊗≫ t₂.inv ▷ uw ⊗≫ nG.inv ⊗≫ cd ◁ t₆.hom ⊗≫ e₃.hom ▷ (rs ≫ βxy) ⊗≫
        c ◁ d ◁ e₄.hom ▷ βxy ⊗≫ c ◁ ν₂.hom ▷ (s ≫ βxy) ⊗≫ 𝟙 (c ≫ r ≫ t ≫ s ≫ βxy)) ⊗≫
        (c ≫ r) ◁ ν'.inv ▷ βxy ⊗≫ 𝟙 _ := by
    simp only [braidIso, readComp, mergeIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom]
    bicategory
  have hl (K : β ≫ p ≫ u ⟶ (c ≫ r) ≫ βx) (K' : βx ≫ v ≫ w ⟶ (t ≫ s) ≫ βxy) :
      β ◁ (readComp e₁ e₂ ≪≫ mergeIso ν₁ ν).hom ≫ (α_ _ _ _).inv ≫ K ▷ E ≫ (α_ _ _ _).hom ≫
          (c ≫ r) ◁ (βx ◁ ν.hom ≫ K' ≫ ν'.inv ▷ βxy) ≫ (α_ _ _ _).inv =
        𝟙 (β ≫ pq ≫ uw) ⊗≫ β ◁ e₁.hom ▷ uw ⊗≫ β ◁ p ◁ q ◁ e₂.hom ⊗≫ β ◁ p ◁ ν₁.hom ▷ w ⊗≫
          K ▷ (v ≫ w) ⊗≫ (c ≫ r) ◁ K' ⊗≫ (c ≫ r) ◁ ν'.inv ▷ βxy ⊗≫ 𝟙 _ := by
    calc
      _ = 𝟙 (β ≫ pq ≫ uw) ⊗≫ β ◁ e₁.hom ▷ uw ⊗≫ β ◁ p ◁ q ◁ e₂.hom ⊗≫ β ◁ p ◁ ν₁.hom ▷ w ⊗≫
            ((β ≫ p ≫ u) ◁ ν.inv ≫ K ▷ E) ⊗≫ (c ≫ r) ◁ βx ◁ ν.hom ⊗≫ (c ≫ r) ◁ K' ⊗≫
            (c ≫ r) ◁ ν'.inv ▷ βxy ⊗≫ 𝟙 _ := by
        simp only [readComp, mergeIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
          whiskerLeftIso_hom]
        bicategory
      _ = 𝟙 (β ≫ pq ≫ uw) ⊗≫ β ◁ e₁.hom ▷ uw ⊗≫ β ◁ p ◁ q ◁ e₂.hom ⊗≫ β ◁ p ◁ ν₁.hom ▷ w ⊗≫
            K ▷ (v ≫ w) ⊗≫ (c ≫ r) ◁ βx ◁ (ν.inv ≫ ν.hom) ⊗≫ (c ≫ r) ◁ K' ⊗≫
            (c ≫ r) ◁ ν'.inv ▷ βxy ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  have hp : (pasteNat (braidIso s₁ s₂ NX) m).hom = (α_ _ _ _).inv ≫ (braidIso s₁ s₂ NX).hom ▷ E ≫
      (α_ _ _ _).hom ≫ (c ≫ r) ◁ m.hom ≫ (α_ _ _ _).inv := rfl
  rw [hr, h, hp, hm', hl]
  simp only [braidIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

end FurtherProofs.EmergentFermions
