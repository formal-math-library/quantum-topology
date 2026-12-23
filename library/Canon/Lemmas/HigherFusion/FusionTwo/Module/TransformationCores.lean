import Canon.Lemmas.Bicategory.SquareCalculus

/-!
# Pasting of the prisms of module transformations

A module transformation satisfies two equations between pastings of squares. The lemmas here say,
over the cells of an arbitrary bicategory, that two such prisms paste to a prism for the pasted
squares, whatever invertible 2-cells are used to merge the composites of their edges.

## Main results

* `HigherFusion.core_assocPrism_comp`: the prism of the associativity equation.
* `HigherFusion.core_unitPrism_comp`: the prism of the unit equation.
* `HigherFusion.core_assocPrism_id`, `HigherFusion.core_unitPrism_id`: the prisms of an identity.
-/

universe w v u

open CategoryTheory Bicategory

namespace HigherFusion

variable {B : Type u} [Bicategory.{w, v} B]
  {P₁ Q₁ R₁ S₁ T₁ P₂ Q₂ R₂ S₂ T₂ P₃ Q₃ R₃ S₃ T₃ : B}
  {a₁ : P₁ ⟶ Q₁} {c₁ : Q₁ ⟶ R₁} {d₁ : R₁ ⟶ T₁} {e₁ : P₁ ⟶ S₁} {h₁ : S₁ ⟶ T₁}
  {a₂ : P₂ ⟶ Q₂} {c₂ : Q₂ ⟶ R₂} {d₂ : R₂ ⟶ T₂} {e₂ : P₂ ⟶ S₂} {h₂ : S₂ ⟶ T₂}
  {a₃ : P₃ ⟶ Q₃} {c₃ : Q₃ ⟶ R₃} {d₃ : R₃ ⟶ T₃} {e₃ : P₃ ⟶ S₃} {h₃ : S₃ ⟶ T₃}
  {p : P₁ ⟶ P₂} {q : Q₁ ⟶ Q₂} {r : R₁ ⟶ R₂} {s : S₁ ⟶ S₂} {t : T₁ ⟶ T₂}
  {p' : P₂ ⟶ P₃} {q' : Q₂ ⟶ Q₃} {r' : R₂ ⟶ R₃} {s' : S₂ ⟶ S₃} {t' : T₂ ⟶ T₃}
  {p'' : P₁ ⟶ P₃} {q'' : Q₁ ⟶ Q₃} {r'' : R₁ ⟶ R₃}

/-- Two prisms of the associativity equation of module transformations paste to a prism, the
composites of the edges being merged by arbitrary invertible 2-cells `mp`, `mq`, `mr`. -/
theorem core_assocPrism_comp
    (ω₁ : e₁ ≫ h₁ ≅ a₁ ≫ c₁ ≫ d₁) (ω₂ : e₂ ≫ h₂ ≅ a₂ ≫ c₂ ≫ d₂)
    (ω₃ : e₃ ≫ h₃ ≅ a₃ ≫ c₃ ≫ d₃)
    (N : h₁ ≫ t ≅ s ≫ h₂) (Se : e₁ ≫ s ≅ p ≫ e₂) (Sd : d₁ ≫ t ≅ r ≫ d₂)
    (Sc : c₁ ≫ r ≅ q ≫ c₂) (Sa : p ≫ a₂ ≅ a₁ ≫ q)
    (N' : h₂ ≫ t' ≅ s' ≫ h₃) (Se' : e₂ ≫ s' ≅ p' ≫ e₃) (Sd' : d₂ ≫ t' ≅ r' ≫ d₃)
    (Sc' : c₂ ≫ r' ≅ q' ≫ c₃) (Sa' : p' ≫ a₃ ≅ a₂ ≫ q')
    (hθ : e₁ ◁ N.inv ⊗≫ ω₁.hom ▷ t ⊗≫ (a₁ ≫ c₁) ◁ Sd.hom ⊗≫ a₁ ◁ Sc.hom ▷ d₂ =
      𝟙 _ ⊗≫ Se.hom ▷ h₂ ⊗≫ p ◁ ω₂.hom ⊗≫ Sa.hom ▷ (c₂ ≫ d₂) ⊗≫ 𝟙 _)
    (hφ : e₂ ◁ N'.inv ⊗≫ ω₂.hom ▷ t' ⊗≫ (a₂ ≫ c₂) ◁ Sd'.hom ⊗≫ a₂ ◁ Sc'.hom ▷ d₃ =
      𝟙 _ ⊗≫ Se'.hom ▷ h₃ ⊗≫ p' ◁ ω₃.hom ⊗≫ Sa'.hom ▷ (c₃ ≫ d₃) ⊗≫ 𝟙 _)
    (mp : p ≫ p' ≅ p'') (mq : q ≫ q' ≅ q'') (mr : r ≫ r' ≅ r'') :
    e₁ ◁ (pasteNat N N').inv ⊗≫ ω₁.hom ▷ (t ≫ t') ⊗≫
        (a₁ ≫ c₁) ◁ ((pasteNat Sd Sd').hom ≫ mr.hom ▷ d₃) ⊗≫
        a₁ ◁ (c₁ ◁ mr.inv ≫ (pasteNat Sc Sc').hom ≫ mq.hom ▷ c₃) ▷ d₃ =
      𝟙 _ ⊗≫ ((pasteNat Se Se').hom ≫ mp.hom ▷ e₃) ▷ h₃ ⊗≫ p'' ◁ ω₃.hom ⊗≫
        (mp.inv ▷ a₃ ≫ (sqVPaste Sa Sa').hom ≫ a₁ ◁ mq.hom) ▷ (c₃ ≫ d₃) ⊗≫ 𝟙 _ := by
  simp only [pasteNat, sqVPaste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv]
  calc
    _ = 𝟙 _ ⊗≫ e₁ ◁ s ◁ N'.inv ⊗≫ e₁ ◁ N.inv ▷ t' ⊗≫ ω₁.hom ▷ (t ≫ t') ⊗≫
          (a₁ ≫ c₁) ◁ Sd.hom ▷ t' ⊗≫ (a₁ ≫ c₁) ◁ r ◁ Sd'.hom ⊗≫
          (a₁ ≫ c₁) ◁ (mr.hom ≫ mr.inv) ▷ d₃ ⊗≫ a₁ ◁ Sc.hom ▷ (r' ≫ d₃) ⊗≫
          a₁ ◁ q ◁ Sc'.hom ▷ d₃ ⊗≫ a₁ ◁ mq.hom ▷ (c₃ ≫ d₃) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ e₁ ◁ s ◁ N'.inv ⊗≫ e₁ ◁ N.inv ▷ t' ⊗≫ ω₁.hom ▷ (t ≫ t') ⊗≫
          (a₁ ≫ c₁) ◁ Sd.hom ▷ t' ⊗≫
          a₁ ◁ ((c₁ ≫ r) ◁ Sd'.hom ≫ Sc.hom ▷ (r' ≫ d₃)) ⊗≫
          a₁ ◁ q ◁ Sc'.hom ▷ d₃ ⊗≫ a₁ ◁ mq.hom ▷ (c₃ ≫ d₃) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]
      bicategory
    _ = 𝟙 _ ⊗≫ e₁ ◁ s ◁ N'.inv ⊗≫
          (e₁ ◁ N.inv ⊗≫ ω₁.hom ▷ t ⊗≫ (a₁ ≫ c₁) ◁ Sd.hom ⊗≫ a₁ ◁ Sc.hom ▷ d₂) ▷ t' ⊗≫
          a₁ ◁ q ◁ c₂ ◁ Sd'.hom ⊗≫
          a₁ ◁ q ◁ Sc'.hom ▷ d₃ ⊗≫ a₁ ◁ mq.hom ▷ (c₃ ≫ d₃) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ ((e₁ ≫ s) ◁ N'.inv ≫ Se.hom ▷ (h₂ ≫ t')) ⊗≫ p ◁ ω₂.hom ▷ t' ⊗≫
          (Sa.hom ▷ (c₂ ≫ d₂ ≫ t') ≫
            (a₁ ≫ q) ◁ (c₂ ◁ Sd'.hom ⊗≫ Sc'.hom ▷ d₃)) ⊗≫
          a₁ ◁ mq.hom ▷ (c₃ ≫ d₃) ⊗≫ 𝟙 _ := by
      rw [hθ]
      bicategory
    _ = 𝟙 _ ⊗≫ Se.hom ▷ (s' ≫ h₃) ⊗≫
          p ◁ (e₂ ◁ N'.inv ⊗≫ ω₂.hom ▷ t' ⊗≫ (a₂ ≫ c₂) ◁ Sd'.hom ⊗≫ a₂ ◁ Sc'.hom ▷ d₃) ⊗≫
          Sa.hom ▷ ((q' ≫ c₃) ≫ d₃) ⊗≫ a₁ ◁ mq.hom ▷ (c₃ ≫ d₃) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, ← whisker_exchange (η := Sa.hom)]
      bicategory
    _ = 𝟙 _ ⊗≫ Se.hom ▷ (s' ≫ h₃) ⊗≫ p ◁ Se'.hom ▷ h₃ ⊗≫ (p ≫ p') ◁ ω₃.hom ⊗≫
          (mp.hom ≫ mp.inv) ▷ (a₃ ≫ c₃ ≫ d₃) ⊗≫ p ◁ Sa'.hom ▷ (c₃ ≫ d₃) ⊗≫
          Sa.hom ▷ (q' ≫ c₃ ≫ d₃) ⊗≫ a₁ ◁ mq.hom ▷ (c₃ ≫ d₃) ⊗≫ 𝟙 _ := by
      rw [hφ, Iso.hom_inv_id]
      bicategory
    _ = 𝟙 _ ⊗≫ Se.hom ▷ (s' ≫ h₃) ⊗≫ p ◁ Se'.hom ▷ h₃ ⊗≫
          ((p ≫ p') ◁ ω₃.hom ≫ mp.hom ▷ (a₃ ≫ c₃ ≫ d₃)) ⊗≫
          mp.inv ▷ (a₃ ≫ c₃ ≫ d₃) ⊗≫ p ◁ Sa'.hom ▷ (c₃ ≫ d₃) ⊗≫
          Sa.hom ▷ (q' ≫ c₃ ≫ d₃) ⊗≫ a₁ ◁ mq.hom ▷ (c₃ ≫ d₃) ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

/-- Two prisms of the unit equation of module transformations paste to a prism, the composite of
the edges being merged by an arbitrary invertible 2-cell `mp`. -/
theorem core_unitPrism_comp {u₁ : P₁ ⟶ T₁} {u₂ : P₂ ⟶ T₂} {u₃ : P₃ ⟶ T₃}
    (γ₁ : u₁ ≅ e₁ ≫ h₁) (γ₂ : u₂ ≅ e₂ ≫ h₂) (γ₃ : u₃ ≅ e₃ ≫ h₃)
    (N : h₁ ≫ t ≅ s ≫ h₂) (Se : e₁ ≫ s ≅ p ≫ e₂) (Su : p ≫ u₂ ≅ u₁ ≫ t)
    (N' : h₂ ≫ t' ≅ s' ≫ h₃) (Se' : e₂ ≫ s' ≅ p' ≫ e₃) (Su' : p' ≫ u₃ ≅ u₂ ≫ t')
    (hθ : γ₁.hom ▷ t ⊗≫ e₁ ◁ N.hom ⊗≫ Se.hom ▷ h₂ = Su.inv ⊗≫ p ◁ γ₂.hom ⊗≫ 𝟙 _)
    (hφ : γ₂.hom ▷ t' ⊗≫ e₂ ◁ N'.hom ⊗≫ Se'.hom ▷ h₃ = Su'.inv ⊗≫ p' ◁ γ₃.hom ⊗≫ 𝟙 _)
    (mp : p ≫ p' ≅ p'') :
    γ₁.hom ▷ (t ≫ t') ⊗≫ e₁ ◁ (pasteNat N N').hom ⊗≫
        ((pasteNat Se Se').hom ≫ mp.hom ▷ e₃) ▷ h₃ =
      ((sqVPaste Su Su').inv ≫ mp.hom ▷ u₃) ⊗≫ p'' ◁ γ₃.hom ⊗≫ 𝟙 _ := by
  simp only [pasteNat, sqVPaste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv]
  calc
    _ = 𝟙 _ ⊗≫ γ₁.hom ▷ (t ≫ t') ⊗≫ e₁ ◁ N.hom ▷ t' ⊗≫
          ((e₁ ≫ s) ◁ N'.hom ≫ Se.hom ▷ (s' ≫ h₃)) ⊗≫ p ◁ Se'.hom ▷ h₃ ⊗≫
          mp.hom ▷ (e₃ ≫ h₃) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (γ₁.hom ▷ t ⊗≫ e₁ ◁ N.hom ⊗≫ Se.hom ▷ h₂) ▷ t' ⊗≫
          p ◁ (e₂ ◁ N'.hom ⊗≫ Se'.hom ▷ h₃) ⊗≫ mp.hom ▷ (e₃ ≫ h₃) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ Su.inv ▷ t' ⊗≫
          p ◁ (γ₂.hom ▷ t' ⊗≫ e₂ ◁ N'.hom ⊗≫ Se'.hom ▷ h₃) ⊗≫
          mp.hom ▷ (e₃ ≫ h₃) ⊗≫ 𝟙 _ := by
      rw [hθ]
      bicategory
    _ = 𝟙 _ ⊗≫ Su.inv ▷ t' ⊗≫ p ◁ Su'.inv ⊗≫
          ((p ≫ p') ◁ γ₃.hom ≫ mp.hom ▷ (e₃ ≫ h₃)) ⊗≫ 𝟙 _ := by
      rw [hφ]
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

/-- The prism of the associativity equation of an identity, the edges being identities up to
invertible 2-cells `εp`, `εq`, `εr`. -/
theorem core_assocPrism_id {p₀ : P₁ ⟶ P₁} {q₀ : Q₁ ⟶ Q₁} {r₀ : R₁ ⟶ R₁}
    (ω₁ : e₁ ≫ h₁ ≅ a₁ ≫ c₁ ≫ d₁) (εp : p₀ ≅ 𝟙 P₁) (εq : q₀ ≅ 𝟙 Q₁) (εr : r₀ ≅ 𝟙 R₁) :
    e₁ ◁ (idNat h₁).inv ⊗≫ ω₁.hom ▷ 𝟙 T₁ ⊗≫
        (a₁ ≫ c₁) ◁ ((idNat d₁).hom ≫ εr.inv ▷ d₁) ⊗≫
        a₁ ◁ (c₁ ◁ εr.hom ≫ (idNat c₁).hom ≫ εq.inv ▷ c₁) ▷ d₁ =
      𝟙 _ ⊗≫ ((idNat e₁).hom ≫ εp.inv ▷ e₁) ▷ h₁ ⊗≫ p₀ ◁ ω₁.hom ⊗≫
        (εp.hom ▷ a₁ ≫ (λ_ a₁).hom ≫ (ρ_ a₁).inv ≫ a₁ ◁ εq.inv) ▷ (c₁ ≫ d₁) ⊗≫ 𝟙 _ := by
  simp only [idNat, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv]
  calc
    _ = 𝟙 _ ⊗≫ ω₁.hom ⊗≫ (a₁ ≫ c₁) ◁ (εr.inv ≫ εr.hom) ▷ d₁ ⊗≫
          a₁ ◁ εq.inv ▷ (c₁ ≫ d₁) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ ω₁.hom ⊗≫ (εp.inv ≫ εp.hom) ▷ (a₁ ≫ c₁ ≫ d₁) ⊗≫
          a₁ ◁ εq.inv ▷ (c₁ ≫ d₁) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, Iso.inv_hom_id]
      bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 P₁ ◁ ω₁.hom ≫ εp.inv ▷ (a₁ ≫ c₁ ≫ d₁)) ⊗≫
          εp.hom ▷ (a₁ ≫ c₁ ≫ d₁) ⊗≫ a₁ ◁ εq.inv ▷ (c₁ ≫ d₁) ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

/-- The prism of the unit equation of an identity. -/
theorem core_unitPrism_id {u₁ : P₁ ⟶ T₁} {p₀ : P₁ ⟶ P₁} (γ₁ : u₁ ≅ e₁ ≫ h₁) (εp : p₀ ≅ 𝟙 P₁) :
    γ₁.hom ▷ 𝟙 T₁ ⊗≫ e₁ ◁ (idNat h₁).hom ⊗≫ ((idNat e₁).hom ≫ εp.inv ▷ e₁) ▷ h₁ =
      ((ρ_ u₁).hom ≫ (λ_ u₁).inv ≫ εp.inv ▷ u₁) ⊗≫ p₀ ◁ γ₁.hom ⊗≫ 𝟙 _ := by
  simp only [idNat, Iso.trans_hom, Iso.symm_hom]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 P₁ ◁ γ₁.hom ≫ εp.inv ▷ (e₁ ≫ h₁)) ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

end HigherFusion
