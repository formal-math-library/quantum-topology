/-
Saddles out natural in a map of two lines from fingers natural in it.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandMaps

/-!
# Naturality of the saddles out from that of the fingers

A map between two lines of stages, with bands at both, may change the width of the band, as a cap
at the slid component does.  If before compatible maps the fingers commute with it up to units,
then so do the saddles out, since the two composites of saddles and fingers are units there.

## Main results

* `FoamCat.BandLevels.exists_fwdMap_natural`: from fingers to saddles out.
* `FoamCat.exists_bandFwd_natural`: the same for the maps of a band slide.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace FoamCat

open ShiftedDottedTL

variable {k : Type} [Field k] [CharZero k]

namespace BandLevels

variable {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
  {F F' F₁ F₁' : ShiftedDottedTL k ⥤ E} {w w₁ : ℕ}
  [F.Additive] [F.Linear k] [F₁.Additive] [F₁.Linear k] [F₁'.Additive] [F₁'.Linear k]
  (L : BandLevels k E F F' w) (L₁ : BandLevels k E F₁ F₁' w₁)

omit [F.Additive] [F.Linear k] in
/-- Compatible maps behind the saddles out are compatible up to one family of units. -/
theorem exists_stepCocone_fwdMap :
    ∃ c : ℕ → kˣ, ∀ {Z : E} {h : ∀ n, F₁'.obj (strandPower k n) ⟶ Z}, IsStepCocone F₁' h →
      IsStepCocone F₁ fun n => (c n : k) • (L₁.fwdMap n ≫ h (n + w₁)) := by
  choose σ hσ using L₁.exists_fwdMap_dottedCup
  refine ⟨stepUnit σ, fun {Z h} hh n => ?_⟩
  simp only [Linear.comp_smul]
  rw [strandStep_comp_of_dottedCup F₁ (L₁.fwdMap n ≫ h (n + w₁))
      (L₁.fwdMap (n + 2) ≫ h (n + 2 + w₁)) _ (fun l a b hl hn => L₁.fwdMap_cup hh hl hn)
      (fun l a b hl hn => L₁.fwdMap_cup hh hl hn) (hσ n hh), smul_smul, stepUnit_add_two]

/-- **Saddles out commute with a map of lines if the fingers do**, before compatible maps and up
to units. -/
theorem exists_fwdMap_natural (τ : F ⟶ F₁) (τ' : F' ⟶ F₁')
    (hnat : ∀ l, ∃ c : kˣ, ∀ {Z : E} {h : ∀ n, F₁.obj (strandPower k n) ⟶ Z},
      IsStepCocone F₁ h → τ'.app (strandPower k l) ≫ L₁.bwdMap l ≫ h (l + w₁) =
        (c : k) • (L.bwdMap l ≫ τ.app (strandPower k (l + w)) ≫ h (l + w)))
    (m : ℕ) : ∃ c : kˣ, ∀ {Z : E} {h : ∀ n, F₁'.obj (strandPower k n) ⟶ Z},
      IsStepCocone F₁' h → τ.app (strandPower k m) ≫ L₁.fwdMap m ≫ h (m + w₁) =
        (c : k) • (L.fwdMap m ≫ τ'.app (strandPower k (m + w)) ≫ h (m + w)) := by
  obtain ⟨s, hs⟩ := L₁.exists_stepCocone_fwdMap
  obtain ⟨c₁, hc₁⟩ := L.exists_fwdMap_bwdMap m
  obtain ⟨c₂, hc₂⟩ := hnat (m + w)
  obtain ⟨c₃, hc₃⟩ := L₁.exists_bwdMap_fwdMap (m + w)
  refine ⟨(c₁ * c₂ * s m)⁻¹ * (s (m + w + w₁) * c₃), fun {Z h} hh => ?_⟩
  have hG : IsStepCocone F fun n =>
      τ.app (strandPower k n) ≫ ((s n : k) • (L₁.fwdMap n ≫ h (n + w₁))) := fun n => by
    show F.map (strandStep k n) ≫ τ.app _ ≫ _ = _
    rw [τ.naturality_assoc]
    exact congrArg (τ.app _ ≫ ·) (hs hh n)
  have e₁ := hc₁ hG
  have e₂ := hc₂ (hs hh)
  simp only [Linear.comp_smul, hc₃ hh, smul_smul] at e₁ e₂
  have key : ((c₁ * c₂ * s m : kˣ) : k) • (τ.app (strandPower k m) ≫ L₁.fwdMap m ≫ h (m + w₁)) =
      ((s (m + w + w₁) * c₃ : kˣ) : k) •
        (L.fwdMap m ≫ τ'.app (strandPower k (m + w)) ≫ h (m + w)) := by
    have e₃ := congrArg (L.fwdMap m ≫ ·) e₂
    simp only [Linear.comp_smul] at e₃
    rw [mul_smul (c₂ : k), e₁, smul_smul] at e₃
    rw [Units.val_mul (s (m + w + w₁)), e₃]
    congr 1
    push_cast
    ring
  rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_smul, ← key, smul_smul,
    inv_mul_cancel₀ (Units.ne_zero _), one_smul]

end BandLevels

attribute [local instance] FoamCat.Indization.preadditive FoamCat.Indization.linear

variable {n : ℕ} {D : Type 1} [Category.{0} D] [Preadditive D] [Linear k D]
  [HasFiniteBiproducts D] {i : Fin (n + 1)} {Φ Φ' : (Fin (n + 1) → ShiftedDottedTL k) ⥤ D}
  {w : (Fin n → ℕ) → ℕ}

omit [HasFiniteBiproducts D] in
/-- **The map of a band slide commutes with a map of the other places if the fingers do.** -/
theorem exists_bandFwd_natural (hΦ : LinearInEach Φ) (hΦ' : LinearInEach Φ')
    (L : ∀ t μ, BandLevels k (Ind D) (indLine i Φ t μ) (indLine i Φ' t μ) (w μ))
    {t t₁ : Fin n → ℤ} {μ μ₁ : Fin n → ℕ}
    (g : (otherPlaces (ShiftedDottedTL k) i).obj (powerTuple k t μ) ⟶
      (otherPlaces (ShiftedDottedTL k) i).obj (powerTuple k t₁ μ₁))
    (hnat : ∀ l, ∃ c : kˣ, ∀ {Z : Ind D}
        {h : ∀ p, (indLine i Φ t₁ μ₁).obj (strandPower k p) ⟶ Z},
      IsStepCocone (indLine i Φ t₁ μ₁) h →
      Ind.yoneda.map (((insertPowers i Φ').obj (strandPower k l)).map g) ≫
          (L t₁ μ₁).bwdMap l ≫ h (l + w μ₁) =
        (c : k) • ((L t μ).bwdMap l ≫
          Ind.yoneda.map (((insertPowers i Φ).obj (strandPower k (l + w μ))).map g) ≫
            h (l + w μ)))
    (m : ℕ) : ∃ c : kˣ, ∀ {Z : Ind D}
        {h : ∀ p, (indLine i Φ' t₁ μ₁).obj (strandPower k p) ⟶ Z},
      IsStepCocone (indLine i Φ' t₁ μ₁) h →
      Ind.yoneda.map (((insertPowers i Φ).obj (strandPower k m)).map g ≫ bandFwd L t₁ μ₁ m) ≫
          h (m + w μ₁) =
        (c : k) • (Ind.yoneda.map (bandFwd L t μ m ≫
          ((insertPowers i Φ').obj (strandPower k (m + w μ))).map g) ≫ h (m + w μ)) := by
  have hya := Indization.yoneda_additive (A := D)
  have hyl := Indization.yoneda_linear (k := k) (A := D)
  have hline : ∀ {Φ : (Fin (n + 1) → ShiftedDottedTL k) ⥤ D}, LinearInEach Φ → ∀ t μ,
      (indLine i Φ t μ).Additive ∧ (indLine i Φ t μ).Linear k := fun {Φ} hΦ t μ => by
    have : ((insertPowers i Φ).flip.obj ((otherPlaces _ i).obj (powerTuple k t μ))).Additive :=
      (hΦ i _).1
    have : ((insertPowers i Φ).flip.obj ((otherPlaces _ i).obj (powerTuple k t μ))).Linear k :=
      (hΦ i _).2
    exact ⟨inferInstanceAs ((insertPowers i Φ).flip.obj _ ⋙ Ind.yoneda).Additive,
      inferInstanceAs (((insertPowers i Φ).flip.obj _ ⋙ Ind.yoneda).Linear k)⟩
  obtain ⟨_, _⟩ := hline hΦ t μ
  obtain ⟨_, _⟩ := hline hΦ t₁ μ₁
  obtain ⟨_, _⟩ := hline hΦ' t₁ μ₁
  obtain ⟨c, hc⟩ := (L t μ).exists_fwdMap_natural (L t₁ μ₁)
    (Functor.whiskerRight ((insertPowers i Φ).flip.map g) Ind.yoneda)
    (Functor.whiskerRight ((insertPowers i Φ').flip.map g) Ind.yoneda) hnat m
  refine ⟨c, fun {Z h} hh => ?_⟩
  simp only [bandFwd, Functor.map_comp, Functor.map_preimage, Category.assoc]
  exact hc hh

end FoamCat

end
