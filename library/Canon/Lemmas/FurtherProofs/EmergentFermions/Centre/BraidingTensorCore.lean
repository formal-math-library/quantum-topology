/-
The square of a braiding of a composite half-braiding, over plain cells.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.BraidingMonoidalCore

/-!
# Squares of braidings of composites, over plain cells

The square of the braiding of a composite half-braiding is composed of the squares of the braidings
of its factors. All these are pasted from the same cells, in different orders.

* `FurtherProofs.EmergentFermions.core_braidIso_tensor`: the square of a composite.
* `FurtherProofs.EmergentFermions.core_reads_braidIso`,
  `FurtherProofs.EmergentFermions.core_reads_braidSquare`: squares read along isomorphisms.
-/

universe w₁ v₁ u₁

open CategoryTheory Bicategory FarTopology.Fusion

namespace FurtherProofs.EmergentFermions

variable {Q : Type u₁} [Bicategory.{w₁, v₁} Q]

/-- **The square of a composite half-braiding** is composed of those of its factors. -/
theorem core_braidIso_tensor {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ o₉ o₁₀ o₁₁ : Q} {β₁ : o₀ ⟶ o₁}
    {β₂ : o₁ ⟶ o₂} {p₁ : o₂ ⟶ o₃} {p₂ : o₃ ⟶ o₄} {u : o₄ ⟶ o₅} {c : o₀ ⟶ o₆} {r₁ : o₆ ⟶ o₇}
    {r₂ : o₇ ⟶ o₈} {b₁ : o₈ ⟶ o₉} {b₂ : o₉ ⟶ o₅} {q₁ : o₁ ⟶ o₁₀} {q₂ : o₁₀ ⟶ o₁₁}
    {q₃ : o₁₁ ⟶ o₉} {β₃ : o₁₀ ⟶ o₃} {b₃ : o₇ ⟶ o₁₁} {G₁ : o₀ ⟶ o₁₀} {G₂ : o₆ ⟶ o₁₁}
    {H₁ : o₁₀ ⟶ o₄} {H₂ : o₁₁ ⟶ o₅} {W₁ : o₀ ⟶ o₇} {W₂ : o₁ ⟶ o₁₁} {P : o₂ ⟶ o₄} {B : o₈ ⟶ o₅}
    (w₁ : W₁ ≅ c ≫ r₁) (w₂ : W₂ ≅ q₁ ≫ q₂) (μ : P ≅ p₁ ≫ p₂) (μ' : B ≅ b₁ ≫ b₂)
    (sg : G₁ ≅ β₁ ≫ q₁) (sg' : G₂ ≅ r₁ ≫ b₃) (sh : H₁ ≅ β₃ ≫ p₂) (sh' : H₂ ≅ q₃ ≫ b₂)
    (ν : q₁ ≫ β₃ ≅ β₂ ≫ p₁) (ν' : b₃ ≫ q₃ ≅ r₂ ≫ b₁) (Ng : c ≫ G₂ ≅ G₁ ≫ q₂)
    (Nh : q₂ ≫ H₂ ≅ H₁ ≫ u) (m : β₁ ≫ W₂ ≅ W₁ ≫ b₃)
    (hm : SquareComm m (braidIso sg sg' Ng) w₁.hom w₂.hom) :
    (braidIso (readComp sg sh ≪≫ mergeIso ν μ) (readComp sg' sh' ≪≫ mergeIso ν' μ')
        (pasteNat Ng Nh)).hom ≫ ((α_ _ _ _).symm ≪≫ whiskerRightIso w₁.symm r₂).hom ▷ B =
      (Bicategory.sqVPaste (pasteNat m ν') (Bicategory.conjSquare (pasteNat ν.symm
        (braidIso sh sh' Nh)) ((α_ _ _ _).symm ≪≫ whiskerRightIso w₂.symm q₃)
          ((α_ _ _ _).symm ≪≫ whiskerRightIso μ.symm u))).hom ≫ (W₁ ≫ r₂) ◁ μ'.inv := by
  have hm' : m.hom = β₁ ◁ w₂.hom ≫ (braidIso sg sg' Ng).hom ≫ w₁.inv ▷ b₃ := by
    rw [reassoc_of% hm, hom_inv_whiskerRight, Category.comp_id]
  simp only [Bicategory.sqVPaste, Bicategory.conjSquare, pasteNat, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv,
    whiskerLeftIso_inv, hm', mergeIso, readComp]
  calc
    _ = 𝟙 _ ⊗≫ (β₁ ≫ β₂) ◁ μ.hom ▷ u ⊗≫ β₁ ◁ ν.inv ▷ (p₂ ≫ u) ⊗≫ (β₁ ≫ q₁) ◁ sh.inv ▷ u ⊗≫
          (sg.inv ▷ (H₁ ≫ u) ≫ G₁ ◁ Nh.inv) ⊗≫ Ng.inv ▷ H₂ ⊗≫ c ◁ sg'.hom ▷ H₂ ⊗≫
          (c ≫ r₁ ≫ b₃) ◁ sh'.hom ⊗≫ c ◁ r₁ ◁ ν'.hom ▷ b₂ ⊗≫
          ((c ≫ r₁) ◁ r₂ ◁ μ'.inv ≫ w₁.inv ▷ (r₂ ≫ B)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (β₁ ≫ β₂) ◁ μ.hom ▷ u ⊗≫ β₁ ◁ ν.inv ▷ (p₂ ≫ u) ⊗≫ (β₁ ≫ q₁) ◁ sh.inv ▷ u ⊗≫
          (β₁ ≫ q₁) ◁ Nh.inv ⊗≫
          ((𝟙 (β₁ ≫ q₁ ≫ q₂) ⊗≫ sg.inv ▷ q₂ ⊗≫ Ng.inv ⊗≫ c ◁ sg'.hom ⊗≫ 𝟙 (c ≫ r₁ ≫ b₃)) ▷ H₂ ≫
            (c ≫ r₁ ≫ b₃) ◁ sh'.hom) ⊗≫
          ((c ≫ r₁) ◁ ν'.hom ▷ b₂ ≫ w₁.inv ▷ ((r₂ ≫ b₁) ≫ b₂)) ⊗≫ W₁ ◁ r₂ ◁ μ'.inv ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, whisker_exchange w₁.inv]; bicategory
    _ = 𝟙 _ ⊗≫ (β₁ ≫ β₂) ◁ μ.hom ▷ u ⊗≫ β₁ ◁ ν.inv ▷ (p₂ ≫ u) ⊗≫ (β₁ ≫ q₁) ◁ sh.inv ▷ u ⊗≫
          (β₁ ≫ q₁) ◁ Nh.inv ⊗≫ (β₁ ≫ q₁ ≫ q₂) ◁ sh'.hom ⊗≫
          β₁ ◁ (w₂.inv ≫ w₂.hom) ▷ (q₃ ≫ b₂) ⊗≫ sg.inv ▷ (q₂ ≫ q₃ ≫ b₂) ⊗≫
          Ng.inv ▷ (q₃ ≫ b₂) ⊗≫ c ◁ sg'.hom ▷ (q₃ ≫ b₂) ⊗≫ w₁.inv ▷ (b₃ ≫ q₃ ≫ b₂) ⊗≫
          W₁ ◁ ν'.hom ▷ b₂ ⊗≫ W₁ ◁ r₂ ◁ μ'.inv ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, whisker_exchange w₁.inv, Iso.inv_hom_id]
      bicategory
    _ = _ := by bicategory

/-- The square of a braiding read along isomorphisms of its sides. -/
theorem core_reads_braidIso {o o₁ o₂ o₃ o₄ o₅ : Q} {β β₀ : o ⟶ o₁} {p p₀ : o₁ ⟶ o₂} {u : o₂ ⟶ o₃}
    {c : o ⟶ o₄} {r r₀ : o₄ ⟶ o₅} {b b₀ : o₅ ⟶ o₃} {H H₀ : o ⟶ o₂} {H' H₀' : o₄ ⟶ o₃}
    {s : H ≅ β ≫ p} {s' : H' ≅ r ≫ b} {N : c ≫ H' ≅ H ≫ u} {t : H₀ ≅ β₀ ≫ p₀} {t' : H₀' ≅ r₀ ≫ b₀}
    {N₀ : c ≫ H₀' ≅ H₀ ≫ u} {i : H ≅ H₀} {i' : H' ≅ H₀'} (hN : SquareComm N N₀ i.hom i'.hom)
    {eβ : β ≅ β₀} {ep : p ≅ p₀} {er : r ≅ r₀} {eb : b ≅ b₀} (hs : s ≪≫ readComp eβ ep = i ≪≫ t)
    (hs' : s' ≪≫ readComp er eb = i' ≪≫ t') :
    Reads (braidIso s s' N).hom (readComp eβ (whiskerRightIso ep u))
      (readComp (whiskerLeftIso c er) eb) (braidIso t t' N₀).hom := by
  have ht : t = i.symm ≪≫ s ≪≫ readComp eβ ep := by rw [hs]; simp
  have ht' : t' = i'.symm ≪≫ s' ≪≫ readComp er eb := by rw [hs']; simp
  have hN' : i.hom ▷ u ≫ N₀.inv = N.inv ≫ c ◁ i'.hom := by
    rw [Iso.comp_inv_eq, Category.assoc, hN, Iso.inv_hom_id_assoc]
  subst ht ht'
  simp only [Reads, readComp, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv]
  calc
    _ = 𝟙 _ ⊗≫ s.inv ▷ u ⊗≫ N.inv ⊗≫ c ◁ (i'.hom ≫ i'.inv) ⊗≫ c ◁ s'.hom ⊗≫
          c ◁ er.hom ▷ b ⊗≫ c ◁ r₀ ◁ eb.hom ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ s.inv ▷ u ⊗≫ (N.inv ≫ c ◁ i'.hom) ⊗≫ c ◁ i'.inv ⊗≫ c ◁ s'.hom ⊗≫
          c ◁ er.hom ▷ b ⊗≫ c ◁ r₀ ◁ eb.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((readComp eβ ep).hom ≫ (readComp eβ ep).inv) ▷ u ⊗≫ s.inv ▷ u ⊗≫
          i.hom ▷ u ⊗≫ N₀.inv ⊗≫ c ◁ i'.inv ⊗≫ c ◁ s'.hom ⊗≫
          c ◁ er.hom ▷ b ⊗≫ c ◁ r₀ ◁ eb.hom ⊗≫ 𝟙 _ := by
      rw [← hN', Iso.hom_inv_id]; bicategory
    _ = _ := by
      simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
        Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv]
      bicategory

/-- A square that reads as the square of a braiding. -/
theorem core_reads_braidSquare {o o₁ o₂ o₃ o₄ o₅ : Q} {β β₀ : o ⟶ o₁} {p p₀ : o₁ ⟶ o₂}
    {u : o₂ ⟶ o₃} {c : o ⟶ o₄} {r r₀ : o₄ ⟶ o₅} {b b₀ : o₅ ⟶ o₃} {K' : o₁ ⟶ o₃} {K E : o ⟶ o₅}
    {n : β ≫ K' ≅ K ≫ b} {B : β ≫ p ≫ u ≅ (c ≫ r) ≫ b} {B₀ : β₀ ≫ p₀ ≫ u ≅ (c ≫ r₀) ≫ b₀}
    {N : β₀ ≫ p₀ ≫ u ≅ E ≫ b₀} {T : K ≅ c ≫ r} {T' : K' ≅ p ≫ u} {eβ : β ≅ β₀} {ep : p ≅ p₀}
    {er : r ≅ r₀} {eb : b ≅ b₀} (j : c ≫ r₀ ≅ E) (hn : SquareComm n B T.hom T'.hom)
    (hB : Reads B.hom (readComp eβ (whiskerRightIso ep u)) (readComp (whiskerLeftIso c er) eb)
      B₀.hom)
    (hN : B₀.hom ≫ j.hom ▷ b₀ = N.hom) :
    Reads n.hom (readComp eβ (T' ≪≫ whiskerRightIso ep u))
      (readComp (T ≪≫ whiskerLeftIso c er ≪≫ j) eb) N.hom := by
  unfold SquareComm at hn
  simp only [Reads, readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc, comp_whiskerRight, Bicategory.whiskerLeft_comp] at hB ⊢
  rw [← reassoc_of% hn, ← whisker_exchange j.hom eb.hom, reassoc_of% hB, hN,
    whisker_exchange_assoc]

end FurtherProofs.EmergentFermions
