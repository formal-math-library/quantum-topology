import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.LineCrossing

/-!
# Crossings from absorptions

An object that crosses the line of a fermion may absorb a part of the line and pass the rest. We
construct crossings from the absorptions alone: a natural map from the product of the object with
the absorbed line to the object.

## Main definitions

* `FurtherProofs.EmergentFermions.LineAbsorption`: the absorptions.
* `FurtherProofs.EmergentFermions.LineAbsorption.lineCrossing`: the crossings.
-/

universe v u

open CategoryTheory MonoidalCategory Limits

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] [BraidedCategory M]

/-- A tensor product absorbs `H` when its factors absorb `G'` and `G`, one after the other. -/
def AbsorbsTensor {G G' H X Y : M} (n : G' ⊗ G ⟶ H) (w : X ⊗ G ⟶ X) (u : Y ⊗ G' ⟶ Y)
    (v : (X ⊗ Y) ⊗ H ⟶ X ⊗ Y) : Prop :=
  (X ⊗ Y) ◁ n ≫ v = (α_ X Y (G' ⊗ G)).hom ≫ X ◁ ((α_ Y G' G).inv ≫ u ▷ G ≫ (β_ Y G).hom) ≫
    (α_ X G Y).inv ≫ w ▷ Y

theorem crossTensor_of_absorb {X Y L G G' H P Q : M} (m₁ : G ⊗ L ≅ P) (m₂ : G' ⊗ P ≅ Q)
    (m₃ : H ⊗ L ≅ Q) (n : G' ⊗ G ≅ H)
    (hm : n.hom ▷ L ≫ m₃.hom = (α_ G' G L).hom ≫ G' ◁ m₁.hom ≫ m₂.hom)
    {s : X ⊗ P ≅ L ⊗ X} {t : Y ⊗ Q ≅ P ⊗ Y} {r : (X ⊗ Y) ⊗ Q ≅ L ⊗ (X ⊗ Y)} {w : X ⊗ G ⟶ X}
    {u : Y ⊗ G' ⟶ Y} {v : (X ⊗ Y) ⊗ H ⟶ X ⊗ Y}
    (hs : X ◁ m₁.hom ≫ s.hom = (α_ X G L).inv ≫ w ▷ L ≫ (β_ X L).hom)
    (ht : Y ◁ m₂.hom ≫ t.hom = (α_ Y G' P).inv ≫ u ▷ P ≫ (β_ Y P).hom)
    (hr : (X ⊗ Y) ◁ m₃.hom ≫ r.hom = (α_ (X ⊗ Y) H L).inv ≫ v ▷ L ≫ (β_ (X ⊗ Y) L).hom)
    (hv : AbsorbsTensor n.hom w u v) : r = crossTensor s t := by
  ext
  rw [← cancel_epi ((X ⊗ Y) ◁ (n.hom ▷ L ≫ m₃.hom))]
  calc
    _ = (X ⊗ Y) ◁ n.hom ▷ L ≫ (X ⊗ Y) ◁ m₃.hom ≫ r.hom := by simp
    _ = 𝟙 _ ⊗≫ ((X ⊗ Y) ◁ n.hom ≫ v) ▷ L ⊗≫ (β_ (X ⊗ Y) L).hom ⊗≫ 𝟙 _ := by
      rw [hr]
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (u ▷ G ≫ (β_ Y G).hom) ▷ L ⊗≫ (w ▷ (Y ⊗ L) ≫ X ◁ (β_ Y L).hom) ⊗≫
        (β_ X L).hom ▷ Y ⊗≫ 𝟙 _ := by
      rw [hv, BraidedCategory.braiding_tensor_left_hom]
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (u ▷ (G ⊗ L) ≫ (β_ Y (G ⊗ L)).hom) ⊗≫ (w ▷ L ≫ (β_ X L).hom) ▷ Y ⊗≫
        𝟙 _ := by
      rw [← whisker_exchange, BraidedCategory.braiding_tensor_right_hom]
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (u ▷ (G ⊗ L) ≫ (β_ Y (G ⊗ L)).hom) ⊗≫ (X ◁ m₁.hom ≫ s.hom) ▷ Y ⊗≫
        𝟙 _ := by
      rw [hs]
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (u ▷ (G ⊗ L) ≫ (β_ Y (G ⊗ L)).hom ≫ m₁.hom ▷ Y) ⊗≫ s.hom ▷ Y ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((Y ⊗ G') ◁ m₁.hom ≫ u ▷ P ≫ (β_ Y P).hom) ⊗≫ s.hom ▷ Y ⊗≫ 𝟙 _ := by
      rw [← BraidedCategory.braiding_naturality_right, whisker_exchange_assoc]
    _ = 𝟙 _ ⊗≫ X ◁ Y ◁ G' ◁ m₁.hom ⊗≫ X ◁ (Y ◁ m₂.hom ≫ t.hom) ⊗≫ s.hom ▷ Y ⊗≫ 𝟙 _ := by
      rw [ht]
      monoidal
    _ = _ := by
      rw [hm, crossTensor_hom]
      monoidal

variable [Preadditive M] [Linear ℂ M]

theorem FermionLines.mul_eq (F : FermionLines M) {a b c : ZMod 2} (h : a + b = c)
    (h' : b + a = c) :
    (F.mul h).hom = sign (a * b) • (β_ (F.line a) (F.line b)).hom ≫ (F.mul h').hom := by
  rw [F.braiding h h', smul_smul, sign_mul_self, one_smul]

theorem FermionLines.mul_zero_left (F : FermionLines M) (a : ZMod 2) :
    (F.mul (zero_add a)).hom = F.unit.inv ▷ F.line a ≫ (λ_ _).hom := by
  rw [← F.unit_mul, inv_hom_whiskerRight_assoc]

theorem FermionLines.associator_inv_mul_zero (F : FermionLines M) (X : M) (a : ZMod 2) :
    (α_ X _ _).inv ≫ (X ◁ F.unit.inv ≫ (ρ_ X).hom) ▷ F.line a = X ◁ (F.mul (zero_add a)).hom := by
  rw [F.mul_zero_left]
  monoidal

theorem FermionLines.mul_zero_right (F : FermionLines M) (a : ZMod 2) :
    (F.mul (add_zero a)).hom = F.line a ◁ F.unit.inv ≫ (ρ_ _).hom := by
  rw [← F.mul_unit, whiskerLeft_inv_hom_assoc]

/-- Objects absorb the lines of a fermion: an object of charge `e` may absorb the line of `e`. -/
structure LineAbsorption (F : FermionLines M) where
  /-- The object absorbs the line of `g`. -/
  absorb (b g : ZMod 2) (X : M) : X ⊗ F.line g ⟶ X
  natural (b g : ZMod 2) {X Y : M} (f : X ⟶ Y) : f ▷ F.line g ≫ absorb b g Y = absorb b g X ≫ f
  zero (X : M) : absorb 0 0 X = X ◁ F.unit.inv ≫ (ρ_ X).hom
  line (b e : ZMod 2) : absorb b 0 (F.line e) = sign (b * e) • (F.mul (add_zero e)).hom
  tensor {b e f g g' g'' : ZMod 2} {X Y : M} (hX : F.HasCharge e X) (hY : F.HasCharge f Y)
    (hg : b * e = g) (hg' : b * f = g') (h : g' + g = g'') :
    AbsorbsTensor (F.mul h).hom (absorb b g X) (absorb b g' Y) (absorb b g'' (X ⊗ Y))
  mul {b b' e g g' g'' : ZMod 2} {X : M} (hX : F.HasCharge e X) (hg : b * e = g)
    (hg' : b' * e = g') (h : g + g' = g'') :
    absorb b g X ▷ F.line g' ≫ absorb b' g' X =
      (if e * b * b' = 0 then 1 else Complex.I) •
        (α_ X _ _).hom ≫ X ◁ (F.mul h).hom ≫ absorb (b + b') g'' X

section

variable [MonoidalPreadditive M]

/-- An object that is not zero has at most one charge. -/
theorem FermionLines.HasCharge.unique {F : FermionLines M} {X : M} {e e' : ZMod 2}
    (h : F.HasCharge e X) (h' : F.HasCharge e' X) : IsZero X ∨ e = e' := by
  refine or_iff_not_imp_right.2 fun he => ?_
  have h1 : (sign e - sign e') • 𝟙 (X ⊗ F.line 1) = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact h.symm.trans h'
  have h2 : sign e - sign e' ≠ 0 := by
    obtain rfl | rfl := bit_cases e <;> obtain rfl | rfl := bit_cases e'
    · exact absurd rfl he
    · norm_num
    · norm_num
    · exact absurd rfl he
  have h3 := isZero_tensor_left ((IsZero.iff_id_eq_zero _).2 ((smul_eq_zero_iff_right h2).1 h1))
    (F.line 1)
  exact h3.of_iso ((ρ_ X).symm ≪≫ whiskerLeftIso X (F.unit ≪≫
    (F.mul (CharTwo.add_self_eq_zero 1)).symm) ≪≫ (α_ _ _ _).symm)

variable [MonoidalLinear ℂ M]

/-- The products of two pairs of lines are interchanged up to a sign. -/
theorem FermionLines.tensorμ_mul (F : FermionLines M) {g a g' c a' c' s' k s : ZMod 2}
    (h₁ : g + a = a') (h₂ : g' + c = c') (h₃ : a' + c' = s') (h₄ : g + g' = k) (h₅ : a + c = s)
    (h₆ : k + s = s') :
    ((F.mul h₁).hom ⊗ₘ (F.mul h₂).hom) ≫ (F.mul h₃).hom = sign (a * g') •
      tensorμ (F.line g) (F.line a) (F.line g') (F.line c) ≫
        ((F.mul h₄).hom ⊗ₘ (F.mul h₅).hom) ≫ (F.mul h₆).hom := by
  obtain ⟨p, hp⟩ : ∃ p, g' + s = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, g' + a = q := ⟨_, rfl⟩
  have hp' : a + c' = p := by rw [← h₂, ← hp, ← h₅]; ring
  have hq' : a + g' = q := by rw [← hq, add_comm]
  have hqc : q + c = p := by rw [← hq, ← hp, ← h₅]; ring
  have hgp : g + p = s' := by rw [← h₆, ← h₄, ← hp]; ring
  have e1 := F.mul_assoc hq' hqc h₂ hp'
  rw [F.mul_eq hq' hq, ← Iso.inv_comp_eq] at e1
  calc
    _ = (F.line g ⊗ F.line a) ◁ (F.mul h₂).hom ≫ (F.mul h₁).hom ▷ F.line c' ≫
        (F.mul h₃).hom := by
      rw [MonoidalCategory.tensorHom_def', Category.assoc]
    _ = (α_ _ _ _).hom ≫ F.line g ◁ (F.line a ◁ (F.mul h₂).hom ≫ (F.mul hp').hom) ≫
        (F.mul hgp).hom := by
      rw [F.mul_assoc h₁ h₃ hp' hgp]
      simp
    _ = sign (a * g') • (α_ _ _ _).hom ≫ F.line g ◁ ((α_ _ _ _).inv ≫
        (β_ (F.line a) (F.line g')).hom ▷ F.line c ≫ (F.mul hq).hom ▷ F.line c ≫
          (F.mul hqc).hom) ≫ (F.mul hgp).hom := by
      rw [← e1]
      simp
    _ = sign (a * g') • (α_ _ _ _).hom ≫ F.line g ◁ ((α_ _ _ _).inv ≫
        (β_ (F.line a) (F.line g')).hom ▷ F.line c ≫ (α_ _ _ _).hom ≫
          F.line g' ◁ (F.mul h₅).hom) ≫ (α_ _ _ _).inv ≫ (F.mul h₄).hom ▷ F.line s ≫
            (F.mul h₆).hom := by
      rw [F.mul_assoc hq hqc h₅ hp, F.mul_assoc h₄ h₆ hp hgp]
      simp
    _ = _ := by
      rw [MonoidalCategory.tensorHom_def', tensorμ]
      simp

theorem crossPair_of_absorb {X A C G G' A' C' S S' H : M} (m₁ : G ⊗ A ≅ A') (m₂ : G' ⊗ C ≅ C')
    (m₃ : H ⊗ S ≅ S') (n : A ⊗ C ≅ S) (n' : A' ⊗ C' ≅ S') (k : G ⊗ G' ≅ H) {x z : ℂ}
    (hm : (m₁.hom ⊗ₘ m₂.hom) ≫ n'.hom = x • tensorμ G A G' C ≫ (k.hom ⊗ₘ n.hom) ≫ m₃.hom)
    (hβ : (β_ A G').hom ≫ (β_ G' A).hom = 𝟙 _)
    {s : X ⊗ A' ≅ A ⊗ X} {t : X ⊗ C' ≅ C ⊗ X} {r : X ⊗ S' ≅ S ⊗ X} {w : X ⊗ G ⟶ X}
    {u : X ⊗ G' ⟶ X} {v : X ⊗ H ⟶ X}
    (hs : X ◁ m₁.hom ≫ s.hom = (α_ X G A).inv ≫ w ▷ A ≫ (β_ X A).hom)
    (ht : X ◁ m₂.hom ≫ t.hom = (α_ X G' C).inv ≫ u ▷ C ≫ (β_ X C).hom)
    (hr : X ◁ m₃.hom ≫ r.hom = (α_ X H S).inv ≫ v ▷ S ≫ (β_ X S).hom)
    (hv : (α_ X G G').hom ≫ X ◁ k.hom ≫ v = z • w ▷ G' ≫ u) :
    X ◁ n'.hom ≫ r.hom = (x * z) • (crossPair s t).hom ≫ n.hom ▷ X := by
  have h1 : X ◁ (β_ A G').hom ⊗≫ u ▷ A ≫ (β_ X A).hom = 𝟙 _ ⊗≫ (β_ X A).hom ▷ G' ⊗≫ A ◁ u := by
    rw [BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
    calc
      _ = 𝟙 _ ⊗≫ X ◁ ((β_ A G').hom ≫ (β_ G' A).hom) ⊗≫ (β_ X A).hom ▷ G' ⊗≫ A ◁ u := by
        monoidal
      _ = _ := by
        rw [hβ]
        monoidal
  rw [← cancel_epi (X ◁ (m₁.hom ⊗ₘ m₂.hom))]
  calc
    _ = x • X ◁ tensorμ G A G' C ≫ X ◁ (k.hom ⊗ₘ n.hom) ≫ X ◁ m₃.hom ≫ r.hom := by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, hm]
      simp
    _ = x • (X ◁ tensorμ G A G' C ⊗≫ ((α_ X G G').hom ≫ X ◁ k.hom ≫ v) ▷ (A ⊗ C) ≫ X ◁ n.hom ≫
        (β_ X S).hom) := by
      rw [hr, MonoidalCategory.tensorHom_def]
      congr 1
      calc
        _ = X ◁ tensorμ G A G' C ⊗≫ X ◁ k.hom ▷ (A ⊗ C) ⊗≫ ((X ⊗ H) ◁ n.hom ≫ v ▷ S) ≫
            (β_ X S).hom := by
          monoidal
        _ = _ := by
          rw [whisker_exchange]
          monoidal
    _ = (x * z) • (X ◁ tensorμ G A G' C ⊗≫ (w ▷ G' ≫ u) ▷ (A ⊗ C) ≫ (β_ X (A ⊗ C)).hom ≫
        n.hom ▷ X) := by
      rw [hv, BraidedCategory.braiding_naturality_right, mul_smul]
      congr 1
      simp [monoidalComp]
    _ = (x * z) • (𝟙 _ ⊗≫ w ▷ (A ⊗ G' ⊗ C) ⊗≫ (X ◁ (β_ A G').hom ⊗≫ u ▷ A ≫ (β_ X A).hom) ▷ C ⊗≫
        A ◁ (β_ X C).hom ⊗≫ n.hom ▷ X) := by
      congr 1
      calc
        _ = 𝟙 _ ⊗≫ ((X ⊗ G) ◁ (β_ A G').hom ≫ w ▷ (G' ⊗ A)) ▷ C ⊗≫ u ▷ (A ⊗ C) ⊗≫
            (β_ X (A ⊗ C)).hom ≫ n.hom ▷ X := by
          rw [tensorμ]
          monoidal
        _ = _ := by
          rw [whisker_exchange, BraidedCategory.braiding_tensor_right_hom]
          monoidal
    _ = (x * z) • (𝟙 _ ⊗≫ (w ▷ A ≫ (β_ X A).hom) ▷ (G' ⊗ C) ⊗≫ A ◁ (u ▷ C ≫ (β_ X C).hom) ⊗≫
        n.hom ▷ X) := by
      rw [h1]
      congr 1
      monoidal
    _ = (x * z) • (𝟙 _ ⊗≫ (X ◁ m₁.hom ≫ s.hom) ▷ (G' ⊗ C) ⊗≫ A ◁ (X ◁ m₂.hom ≫ t.hom) ⊗≫
        n.hom ▷ X) := by
      rw [hs, ht]
      congr 1
      monoidal
    _ = (x * z) • (𝟙 _ ⊗≫ X ◁ m₁.hom ▷ (G' ⊗ C) ⊗≫ (s.hom ▷ (G' ⊗ C) ≫ (A ⊗ X) ◁ m₂.hom) ⊗≫
        A ◁ t.hom ⊗≫ n.hom ▷ X) := by
      congr 1
      monoidal
    _ = _ := by
      rw [← whisker_exchange, MonoidalCategory.tensorHom_def, Linear.comp_smul, crossPair_hom]
      congr 1
      monoidal

end

namespace LineAbsorption

variable {F : FermionLines M} (A : LineAbsorption F) {X Y : M}

/-- A homogeneous object absorbs the line of its charge isomorphically. -/
theorem isIso_absorb {b e g : ZMod 2} (hX : F.HasCharge e X) (hg : b * e = g) :
    IsIso (A.absorb b g X) := by
  have h0 : (if e * b * b = 0 then 1 else Complex.I) ≠ 0 := by split_ifs <;> simp
  have h1 := A.mul hX hg hg (CharTwo.add_self_eq_zero g)
  rw [CharTwo.add_self_eq_zero, A.zero] at h1
  let i := (α_ X _ _) ≪≫ whiskerLeftIso X (F.mul (CharTwo.add_self_eq_zero g)) ≪≫
    whiskerLeftIso X F.unit.symm ≪≫ ρ_ X
  have h2 : IsIso (A.absorb b g X ▷ F.line g ≫ A.absorb b g X) := by
    refine ⟨(if e * b * b = 0 then 1 else Complex.I)⁻¹ • i.inv, ?_, ?_⟩
    · rw [h1, Linear.comp_smul, Linear.smul_comp, smul_smul, inv_mul_cancel₀ h0, one_smul]
      exact i.hom_inv_id
    · rw [h1, Linear.comp_smul, Linear.smul_comp, smul_smul, mul_inv_cancel₀ h0, one_smul]
      exact i.inv_hom_id
  have h3 : IsSplitMono (A.absorb b g X ▷ F.line g) := IsSplitMono.mk'
    ⟨A.absorb b g X ≫ inv (A.absorb b g X ▷ F.line g ≫ A.absorb b g X), by
      rw [← Category.assoc, IsIso.hom_inv_id]⟩
  have h4 : IsSplitEpi (A.absorb b g X) := IsSplitEpi.mk'
    ⟨inv (A.absorb b g X ▷ F.line g ≫ A.absorb b g X) ≫ A.absorb b g X ▷ F.line g, by
      rw [Category.assoc, IsIso.inv_hom_id]⟩
  have h5 : IsSplitEpi (A.absorb b g X ▷ F.line g) :=
    inferInstanceAs (IsSplitEpi ((tensorRight (F.line g)).map (A.absorb b g X)))
  have := isIso_of_mono_of_isSplitEpi (A.absorb b g X ▷ F.line g)
  exact IsIso.of_isIso_comp_left (A.absorb b g X ▷ F.line g) _

theorem absorb_unit (b : ZMod 2) : A.absorb b 0 (𝟙_ M) = (λ_ _).hom ≫ F.unit.inv := by
  rw [← cancel_mono F.unit.hom, ← A.natural, A.line, mul_zero, sign_zero, one_smul, F.unit_mul,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable [MonoidalPreadditive M]

theorem isIso_absorb_of_carries {b a' a g : ZMod 2} (h : F.Carries b X a' a) (hg : g + a = a') :
    IsIso (A.absorb b g X) := by
  obtain h | ⟨e, h, rfl⟩ := h
  · exact (isZero_tensor_left h _).isIso h _
  · exact A.isIso_absorb h (by rwa [add_comm, eq_comm, add_right_inj] at hg)

theorem add_add_self_right (a' a : ZMod 2) : a' + a + a = a' := by
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- The object absorbs a part of the line and passes the rest. -/
noncomputable def cross (b : ZMod 2) {a' a : ZMod 2} (X : M) (h : F.Carries b X a' a) :
    X ⊗ F.line a' ≅ F.line a ⊗ X :=
  have := A.isIso_absorb_of_carries h (add_add_self_right a' a)
  whiskerLeftIso X (F.mul (add_add_self_right a' a)).symm ≪≫ (α_ X _ _).symm ≪≫
    whiskerRightIso (asIso (A.absorb b (a' + a) X)) (F.line a) ≪≫ β_ X (F.line a)

theorem mul_cross {b a' a g : ZMod 2} (h : F.Carries b X a' a) (hg : g + a = a') :
    X ◁ (F.mul hg).hom ≫ (A.cross b X h).hom =
      (α_ X _ _).inv ≫ A.absorb b g X ▷ F.line a ≫ (β_ X (F.line a)).hom := by
  obtain rfl : g = a' + a := by
    rw [← hg, add_add_self_right]
  simp [cross]

theorem cross_natural {b a' a : ZMod 2} (f : X ⟶ Y) (hX : F.Carries b X a' a)
    (hY : F.Carries b Y a' a) : Slides f f (A.cross b X hX) (A.cross b Y hY) := by
  rw [Slides, ← cancel_epi (X ◁ (F.mul (add_add_self_right a' a)).hom), ← Category.assoc,
    ← Category.assoc, A.mul_cross, whisker_exchange, Category.assoc, A.mul_cross]
  simp only [Category.assoc]
  rw [← BraidedCategory.braiding_naturality_left, ← comp_whiskerRight_assoc, ← A.natural,
    comp_whiskerRight_assoc]
  simp

theorem cross_unit {b a : ZMod 2} (h : F.Carries b (𝟙_ M) a a) :
    A.cross b (𝟙_ M) h = λ_ (F.line a) ≪≫ (ρ_ (F.line a)).symm := by
  ext
  rw [← cancel_epi (𝟙_ M ◁ (F.mul (zero_add a)).hom), A.mul_cross, A.absorb_unit,
    F.mul_zero_left, braiding_tensorUnit_left]
  simp

theorem cross_zero {a : ZMod 2} {X : M} (h : F.Carries 0 X a a) :
    A.cross 0 X h = β_ X (F.line a) := by
  ext
  rw [← cancel_epi (X ◁ (F.mul (zero_add a)).hom), A.mul_cross, A.zero, ← Category.assoc,
    F.associator_inv_mul_zero]

theorem cross_line [MonoidalLinear ℂ M] {b a e : ZMod 2} (h : F.Carries b (F.line e) a a) :
    (A.cross b (F.line e) h).hom = sign (b * e) • (β_ (F.line e) (F.line a)).hom := by
  rw [← cancel_epi (F.line e ◁ (F.mul (zero_add a)).hom), A.mul_cross, A.line, F.mul_zero_right,
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul,
    ← Category.assoc, F.associator_inv_mul_zero]

theorem cross_tensor {b a'' a' a : ZMod 2} (hX : F.Carries b X a' a) (hY : F.Carries b Y a'' a')
    (h : F.Carries b (X ⊗ Y) a'' a) :
    A.cross b (X ⊗ Y) h = crossTensor (A.cross b X hX) (A.cross b Y hY) := by
  have hX' := hX
  have hY' := hY
  obtain hX0 | ⟨e, he, rfl⟩ := hX'
  · exact Iso.ext ((isZero_tensor_left (isZero_tensor_left hX0 Y) _).eq_of_src _ _)
  obtain hY0 | ⟨f, hf, rfl⟩ := hY'
  · exact Iso.ext ((isZero_tensor_left (isZero_tensor_right X hY0) _).eq_of_src _ _)
  have h1 := A.mul_cross hX (add_comm (b * e) a)
  have h2 := A.mul_cross hY (add_comm (b * f) (a + b * e))
  have h3 := A.mul_cross h (show b * f + b * e + a = a + b * e + b * f by ring)
  have h4 := A.tensor he hf rfl rfl (show b * f + b * e = b * f + b * e from rfl)
  have h5 := F.mul_assoc (show b * f + b * e = b * f + b * e from rfl)
    (show b * f + b * e + a = a + b * e + b * f by ring) (add_comm (b * e) a)
    (add_comm (b * f) (a + b * e))
  exact crossTensor_of_absorb _ _ _ _ h5 h1 h2 h3 h4

variable [MonoidalLinear ℂ M]

theorem cross_mul {b b' a' a c' c s' s e : ZMod 2} (hX : F.HasCharge e X)
    (ha : F.Carries b X a' a) (hc : F.Carries b' X c' c) (h : F.Carries (b + b') X s' s)
    (h' : a' + c' = s') (h'' : a + c = s) :
    X ◁ (F.mul h').hom ≫ (A.cross (b + b') X h).hom =
      (sign (e * a * b') * if e * b * b' = 0 then 1 else -Complex.I) •
        (crossPair (A.cross b X ha) (A.cross b' X hc)).hom ≫ (F.mul h'').hom ▷ X := by
  have h0 (hX0 : IsZero X) := (isZero_tensor_left hX0 (F.line a' ⊗ F.line c')).eq_of_src
    (X ◁ (F.mul h').hom ≫ (A.cross (b + b') X h).hom)
    ((sign (e * a * b') * if e * b * b' = 0 then 1 else -Complex.I) •
        (crossPair (A.cross b X ha) (A.cross b' X hc)).hom ≫ (F.mul h'').hom ▷ X)
  have ha' := ha
  have hc' := hc
  obtain hX0 | ⟨e₁, he₁, rfl⟩ := ha'
  · exact h0 hX0
  obtain hX0 | ⟨e₂, he₂, rfl⟩ := hc'
  · exact h0 hX0
  obtain hX0 | rfl := hX.unique he₁
  · exact h0 hX0
  obtain hX0 | rfl := hX.unique he₂
  · exact h0 hX0
  have h1 := A.mul_cross ha (add_comm (b * e) a)
  have h2 := A.mul_cross hc (add_comm (b' * e) c)
  have h3 := A.mul_cross h (show b * e + b' * e + s = s' by rw [← h', ← h'']; ring)
  have h4 := F.tensorμ_mul (add_comm (b * e) a) (add_comm (b' * e) c) h'
    (show b * e + b' * e = b * e + b' * e from rfl) h''
      (show b * e + b' * e + s = s' by rw [← h', ← h'']; ring)
  have h5 := A.mul hX rfl rfl (show b * e + b' * e = b * e + b' * e from rfl)
  rw [show e * a * b' = a * (b' * e) by ring]
  refine crossPair_of_absorb _ _ _ _ _ _ h4 (F.braiding_comp_braiding _ _) h1 h2 h3 ?_
  rw [h5, smul_smul]
  split_ifs <;> simp

/-- **Crossings from absorptions.** -/
noncomputable def lineCrossing : LineCrossing F where
  cross := A.cross
  cross_natural := A.cross_natural
  cross_unit := A.cross_unit
  cross_tensor := A.cross_tensor
  cross_zero := A.cross_zero
  cross_line := A.cross_line
  cross_mul := A.cross_mul

end LineAbsorption

end FurtherProofs.EmergentFermions
