import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.HigherFusion.FusionTwo.Module.TransformationCores
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ModificationSquares

/-!
# Cancelling prisms of module transformations

If the first of two composable prisms commutes and so does their pasting, then the second one
commutes when its first edge is cancellable.

* `HigherFusion.core_assocPrism_cancel`: the prism of the associativity equation.
* `HigherFusion.core_unitPrism_cancel`: the prism of the unit equation.
* `HigherFusion.core_unitPrism_transfer`: the two sides agree after a map to a commuting prism.
* `CategoryTheory.Bicategory.SquareComm.of_isEquivalence_whiskerLeft`: cancelling a pasted square.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- A modification law pasted to a square along an equivalence can be cancelled. -/
theorem SquareComm.of_isEquivalence_whiskerLeft {a a' b b' a₀ a₀' : B} {u : a ⟶ a'} {v : b ⟶ b'}
    {u₀ : a₀ ⟶ a₀'} {z : a₀ ⟶ a} {z' : a₀' ⟶ a'} (hz : IsEquivalence z)
    (p : u₀ ≫ z' ≅ z ≫ u) {x y : a ⟶ b} {x' y' : a' ⟶ b'} {n₁ : u ≫ x' ≅ x ≫ v}
    {n₂ : u ≫ y' ≅ y ≫ v} {σ : x ⟶ y} {σ' : x' ⟶ y'}
    (h : SquareComm (pasteNat p n₁) (pasteNat p n₂) (z ◁ σ) (z' ◁ σ')) :
    SquareComm n₁ n₂ σ σ' := by
  refine hz.whiskerLeft_injective ?_
  unfold SquareComm at h
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc] at h
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc] at h
  simp only [cancel_epi] at h
  simpa [cancel_epi, cancel_mono] using h

end CategoryTheory.Bicategory

namespace HigherFusion

variable {B : Type u} [Bicategory.{w, v} B]
  {P₁ Q₁ R₁ S₁ T₁ P₂ Q₂ R₂ S₂ T₂ P₃ Q₃ R₃ S₃ T₃ : B}
  {a₁ : P₁ ⟶ Q₁} {c₁ : Q₁ ⟶ R₁} {d₁ : R₁ ⟶ T₁} {e₁ : P₁ ⟶ S₁} {h₁ : S₁ ⟶ T₁}
  {a₂ : P₂ ⟶ Q₂} {c₂ : Q₂ ⟶ R₂} {d₂ : R₂ ⟶ T₂} {e₂ : P₂ ⟶ S₂} {h₂ : S₂ ⟶ T₂}
  {a₃ : P₃ ⟶ Q₃} {c₃ : Q₃ ⟶ R₃} {d₃ : R₃ ⟶ T₃} {e₃ : P₃ ⟶ S₃} {h₃ : S₃ ⟶ T₃}
  {p : P₁ ⟶ P₂} {q : Q₁ ⟶ Q₂} {r : R₁ ⟶ R₂} {s : S₁ ⟶ S₂} {t : T₁ ⟶ T₂}
  {p' : P₂ ⟶ P₃} {q' : Q₂ ⟶ Q₃} {r' : R₂ ⟶ R₃} {s' : S₂ ⟶ S₃} {t' : T₂ ⟶ T₃}
  {p'' : P₁ ⟶ P₃} {q'' : Q₁ ⟶ Q₃} {r'' : R₁ ⟶ R₃}

/-- A prism of the associativity equation whose pasting to a commuting one commutes is itself
commuting. -/
theorem core_assocPrism_cancel (hp : Bicategory.IsEquivalence p)
    (ω₁ : e₁ ≫ h₁ ≅ a₁ ≫ c₁ ≫ d₁) (ω₂ : e₂ ≫ h₂ ≅ a₂ ≫ c₂ ≫ d₂)
    (ω₃ : e₃ ≫ h₃ ≅ a₃ ≫ c₃ ≫ d₃)
    (N : h₁ ≫ t ≅ s ≫ h₂) (Se : e₁ ≫ s ≅ p ≫ e₂) (Sd : d₁ ≫ t ≅ r ≫ d₂)
    (Sc : c₁ ≫ r ≅ q ≫ c₂) (Sa : p ≫ a₂ ≅ a₁ ≫ q)
    (N' : h₂ ≫ t' ≅ s' ≫ h₃) (Se' : e₂ ≫ s' ≅ p' ≫ e₃) (Sd' : d₂ ≫ t' ≅ r' ≫ d₃)
    (Sc' : c₂ ≫ r' ≅ q' ≫ c₃) (Sa' : p' ≫ a₃ ≅ a₂ ≫ q')
    (hθ : e₁ ◁ N.inv ⊗≫ ω₁.hom ▷ t ⊗≫ (a₁ ≫ c₁) ◁ Sd.hom ⊗≫ a₁ ◁ Sc.hom ▷ d₂ =
      𝟙 _ ⊗≫ Se.hom ▷ h₂ ⊗≫ p ◁ ω₂.hom ⊗≫ Sa.hom ▷ (c₂ ≫ d₂) ⊗≫ 𝟙 _)
    (mp : p ≫ p' ≅ p'') (mq : q ≫ q' ≅ q'') (mr : r ≫ r' ≅ r'')
    (hθφ : e₁ ◁ (pasteNat N N').inv ⊗≫ ω₁.hom ▷ (t ≫ t') ⊗≫
        (a₁ ≫ c₁) ◁ ((pasteNat Sd Sd').hom ≫ mr.hom ▷ d₃) ⊗≫
        a₁ ◁ (c₁ ◁ mr.inv ≫ (pasteNat Sc Sc').hom ≫ mq.hom ▷ c₃) ▷ d₃ =
      𝟙 _ ⊗≫ ((pasteNat Se Se').hom ≫ mp.hom ▷ e₃) ▷ h₃ ⊗≫ p'' ◁ ω₃.hom ⊗≫
        (mp.inv ▷ a₃ ≫ (sqVPaste Sa Sa').hom ≫ a₁ ◁ mq.hom) ▷ (c₃ ≫ d₃) ⊗≫ 𝟙 _) :
    e₂ ◁ N'.inv ⊗≫ ω₂.hom ▷ t' ⊗≫ (a₂ ≫ c₂) ◁ Sd'.hom ⊗≫ a₂ ◁ Sc'.hom ▷ d₃ =
      𝟙 _ ⊗≫ Se'.hom ▷ h₃ ⊗≫ p' ◁ ω₃.hom ⊗≫ Sa'.hom ▷ (c₃ ≫ d₃) ⊗≫ 𝟙 _ := by
  refine hp.whiskerLeft_injective ?_
  let L := e₂ ◁ N'.inv ⊗≫ ω₂.hom ▷ t' ⊗≫ (a₂ ≫ c₂) ◁ Sd'.hom ⊗≫ a₂ ◁ Sc'.hom ▷ d₃
  let R : e₂ ≫ s' ≫ h₃ ⟶ a₂ ≫ (q' ≫ c₃) ≫ d₃ :=
    𝟙 _ ⊗≫ Se'.hom ▷ h₃ ⊗≫ p' ◁ ω₃.hom ⊗≫ Sa'.hom ▷ (c₃ ≫ d₃) ⊗≫ 𝟙 _
  let X (z : e₂ ≫ s' ≫ h₃ ⟶ a₂ ≫ (q' ≫ c₃) ≫ d₃) :
      e₁ ≫ (s ≫ s') ≫ h₃ ⟶ a₁ ≫ (q'' ≫ c₃) ≫ d₃ :=
    𝟙 _ ⊗≫ Se.hom ▷ (s' ≫ h₃) ⊗≫ p ◁ z ⊗≫ Sa.hom ▷ ((q' ≫ c₃) ≫ d₃) ⊗≫
      a₁ ◁ mq.hom ▷ (c₃ ≫ d₃) ⊗≫ 𝟙 _
  suffices h : X L = X R by
    have h' : p ◁ L = p ◁ R := by simpa [X, bicategoricalComp, cancel_epi, cancel_mono] using h
    exact h'
  refine Eq.trans ?_ (hθφ.trans ?_)
  · simp only [X, L, pasteNat, Iso.trans_inv, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
      whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv]
    symm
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
      _ = _ := by
        rw [whisker_exchange, ← whisker_exchange (η := Sa.hom)]
        bicategory
  · simp only [X, R, pasteNat, sqVPaste, Iso.trans_hom, Iso.symm_hom,
      whiskerRightIso_hom, whiskerLeftIso_hom]
    symm
    calc
      _ = 𝟙 _ ⊗≫ Se.hom ▷ (s' ≫ h₃) ⊗≫ p ◁ Se'.hom ▷ h₃ ⊗≫ (p ≫ p') ◁ ω₃.hom ⊗≫
            (mp.hom ≫ mp.inv) ▷ (a₃ ≫ c₃ ≫ d₃) ⊗≫ p ◁ Sa'.hom ▷ (c₃ ≫ d₃) ⊗≫
            Sa.hom ▷ (q' ≫ c₃ ≫ d₃) ⊗≫ a₁ ◁ mq.hom ▷ (c₃ ≫ d₃) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]
        bicategory
      _ = 𝟙 _ ⊗≫ Se.hom ▷ (s' ≫ h₃) ⊗≫ p ◁ Se'.hom ▷ h₃ ⊗≫
            ((p ≫ p') ◁ ω₃.hom ≫ mp.hom ▷ (a₃ ≫ c₃ ≫ d₃)) ⊗≫
            mp.inv ▷ (a₃ ≫ c₃ ≫ d₃) ⊗≫ p ◁ Sa'.hom ▷ (c₃ ≫ d₃) ⊗≫
            Sa.hom ▷ (q' ≫ c₃ ≫ d₃) ⊗≫ a₁ ◁ mq.hom ▷ (c₃ ≫ d₃) ⊗≫ 𝟙 _ := by
        bicategory
      _ = _ := by
        rw [whisker_exchange]
        bicategory

/-- A prism of the unit equation whose pasting to a commuting one commutes is itself
commuting. -/
theorem core_unitPrism_cancel {u₁ : P₁ ⟶ T₁} {u₂ : P₂ ⟶ T₂} {u₃ : P₃ ⟶ T₃}
    (hp : Bicategory.IsEquivalence p)
    (γ₁ : u₁ ≅ e₁ ≫ h₁) (γ₂ : u₂ ≅ e₂ ≫ h₂) (γ₃ : u₃ ≅ e₃ ≫ h₃)
    (N : h₁ ≫ t ≅ s ≫ h₂) (Se : e₁ ≫ s ≅ p ≫ e₂) (Su : p ≫ u₂ ≅ u₁ ≫ t)
    (N' : h₂ ≫ t' ≅ s' ≫ h₃) (Se' : e₂ ≫ s' ≅ p' ≫ e₃) (Su' : p' ≫ u₃ ≅ u₂ ≫ t')
    (hθ : γ₁.hom ▷ t ⊗≫ e₁ ◁ N.hom ⊗≫ Se.hom ▷ h₂ = Su.inv ⊗≫ p ◁ γ₂.hom ⊗≫ 𝟙 _)
    (mp : p ≫ p' ≅ p'')
    (hθφ : γ₁.hom ▷ (t ≫ t') ⊗≫ e₁ ◁ (pasteNat N N').hom ⊗≫
        ((pasteNat Se Se').hom ≫ mp.hom ▷ e₃) ▷ h₃ =
      ((sqVPaste Su Su').inv ≫ mp.hom ▷ u₃) ⊗≫ p'' ◁ γ₃.hom ⊗≫ 𝟙 _) :
    γ₂.hom ▷ t' ⊗≫ e₂ ◁ N'.hom ⊗≫ Se'.hom ▷ h₃ = Su'.inv ⊗≫ p' ◁ γ₃.hom ⊗≫ 𝟙 _ := by
  refine hp.whiskerLeft_injective ?_
  let L := γ₂.hom ▷ t' ⊗≫ e₂ ◁ N'.hom ⊗≫ Se'.hom ▷ h₃
  let R : u₂ ≫ t' ⟶ (p' ≫ e₃) ≫ h₃ := Su'.inv ⊗≫ p' ◁ γ₃.hom ⊗≫ 𝟙 _
  let X (z : u₂ ≫ t' ⟶ (p' ≫ e₃) ≫ h₃) : u₁ ≫ t ≫ t' ⟶ (p'' ≫ e₃) ≫ h₃ :=
    𝟙 _ ⊗≫ Su.inv ▷ t' ⊗≫ p ◁ z ⊗≫ mp.hom ▷ (e₃ ≫ h₃) ⊗≫ 𝟙 _
  suffices h : X L = X R by
    have h' : p ◁ L = p ◁ R := by simpa [X, bicategoricalComp, cancel_epi, cancel_mono] using h
    exact h'
  refine Eq.trans ?_ (hθφ.trans ?_)
  · simp only [X, L, pasteNat, Iso.trans_hom, Iso.symm_hom,
      whiskerRightIso_hom, whiskerLeftIso_hom]
    symm
    calc
      _ = 𝟙 _ ⊗≫ γ₁.hom ▷ (t ≫ t') ⊗≫ e₁ ◁ N.hom ▷ t' ⊗≫
            ((e₁ ≫ s) ◁ N'.hom ≫ Se.hom ▷ (s' ≫ h₃)) ⊗≫ p ◁ Se'.hom ▷ h₃ ⊗≫
            mp.hom ▷ (e₃ ≫ h₃) ⊗≫ 𝟙 _ := by
        bicategory
      _ = 𝟙 _ ⊗≫ (γ₁.hom ▷ t ⊗≫ e₁ ◁ N.hom ⊗≫ Se.hom ▷ h₂) ▷ t' ⊗≫
            p ◁ (e₂ ◁ N'.hom ⊗≫ Se'.hom ▷ h₃) ⊗≫ mp.hom ▷ (e₃ ≫ h₃) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        bicategory
      _ = _ := by
        rw [hθ]
        bicategory
  · simp only [X, R, sqVPaste, Iso.trans_inv, Iso.symm_inv,
      whiskerRightIso_inv, whiskerLeftIso_inv]
    symm
    calc
      _ = 𝟙 _ ⊗≫ Su.inv ▷ t' ⊗≫ p ◁ Su'.inv ⊗≫
            ((p ≫ p') ◁ γ₃.hom ≫ mp.hom ▷ (e₃ ≫ h₃)) ⊗≫ 𝟙 _ := by
        bicategory
      _ = _ := by
        rw [whisker_exchange]
        bicategory

/-- The two sides of a prism of the unit equation agree after a map of its edges to a prism
whose sides agree. -/
theorem core_unitPrism_transfer {P₁ S₁ T₁ P₂ S₂ T₂ : B}
    {e₁ : P₁ ⟶ S₁} {h₁ : S₁ ⟶ T₁} {e₂ : P₂ ⟶ S₂} {h₂ : S₂ ⟶ T₂} {u₁ : P₁ ⟶ T₁} {u₂ : P₂ ⟶ T₂}
    {p p' : P₁ ⟶ P₂} {s s' : S₁ ⟶ S₂} {t t' : T₁ ⟶ T₂}
    (γ₁ : u₁ ≅ e₁ ≫ h₁) (γ₂ : u₂ ≅ e₂ ≫ h₂)
    (N : h₁ ≫ t ≅ s ≫ h₂) (Se : e₁ ≫ s ≅ p ≫ e₂) (Su : p ≫ u₂ ≅ u₁ ≫ t)
    (N' : h₁ ≫ t' ≅ s' ≫ h₂) (Se' : e₁ ≫ s' ≅ p' ≫ e₂) (Su' : p' ≫ u₂ ≅ u₁ ≫ t')
    (hφ : γ₁.hom ▷ t' ⊗≫ e₁ ◁ N'.hom ⊗≫ Se'.hom ▷ h₂ = Su'.inv ⊗≫ p' ◁ γ₂.hom ⊗≫ 𝟙 _)
    {gp : p ⟶ p'} {gs : s ⟶ s'} {gt : t ⟶ t'}
    (hN : SquareComm N N' gs gt) (hSe : SquareComm Se Se' gp gs) (hSu : LegsComm Su Su' gp gt) :
    (γ₁.hom ▷ t ⊗≫ e₁ ◁ N.hom ⊗≫ Se.hom ▷ h₂) ≫ gp ▷ e₂ ▷ h₂ =
      (Su.inv ⊗≫ p ◁ γ₂.hom ⊗≫ 𝟙 _) ≫ gp ▷ e₂ ▷ h₂ := by
  unfold SquareComm at hN hSe
  have hu : u₁ ◁ gt ≫ Su'.inv = Su.inv ≫ gp ▷ u₂ := by
    rw [Iso.comp_inv_eq, Category.assoc, hSu, Iso.inv_hom_id_assoc]
  calc
    _ = γ₁.hom ▷ t ⊗≫ e₁ ◁ N.hom ⊗≫ (Se.hom ≫ gp ▷ e₂) ▷ h₂ := by bicategory
    _ = γ₁.hom ▷ t ⊗≫ e₁ ◁ (N.hom ≫ gs ▷ h₂) ⊗≫ Se'.hom ▷ h₂ := by rw [← hSe]; bicategory
    _ = 𝟙 _ ⊗≫ (γ₁.hom ▷ t ≫ (e₁ ≫ h₁) ◁ gt) ⊗≫ e₁ ◁ N'.hom ⊗≫ Se'.hom ▷ h₂ := by
      rw [← hN]; bicategory
    _ = 𝟙 _ ⊗≫ u₁ ◁ gt ⊗≫ (γ₁.hom ▷ t' ⊗≫ e₁ ◁ N'.hom ⊗≫ Se'.hom ▷ h₂) := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (u₁ ◁ gt ≫ Su'.inv) ⊗≫ p' ◁ γ₂.hom ⊗≫ 𝟙 _ := by rw [hφ]; bicategory
    _ = 𝟙 _ ⊗≫ Su.inv ⊗≫ (gp ▷ u₂ ≫ p' ◁ γ₂.hom) ⊗≫ 𝟙 _ := by rw [hu]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

end HigherFusion
