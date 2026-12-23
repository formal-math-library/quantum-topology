import Canon.Lemmas.FurtherProofs.EmergentFermions.Delooping.Charge
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.LineAction
import Canon.Lemmas.Semisimple.AdditiveExtension

/-!
# Absorptions from an action of the lines

Let every object be a finite direct sum of the lines of a fermion and one more object, on which the
lines act. The fermion acts on the two factors of the square of this object, one after the other. If
this endomorphism fixes the maps from the unit, then all objects absorb the lines.

## Main results

* `FurtherProofs.EmergentFermions.LineAction.nonempty_lineAbsorption`: the absorptions.
-/

universe v u

open CategoryTheory MonoidalCategory Semisimple Limits

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [Preadditive M] [MonoidalCategory M] [BraidedCategory M]

section Summands

variable [MonoidalPreadditive M] {I : Type*} {S : I → M} {G G' H X Y : M} {n : G' ⊗ G ⟶ H}

theorem AbsorbsTensor.of_decomposition_left {w : X ⊗ G ⟶ X} {u : Y ⊗ G' ⟶ Y}
    {v : (X ⊗ Y) ⊗ H ⟶ X ⊗ Y} (D : Decomposition S X) {w' : ∀ i, S (D.idx i) ⊗ G ⟶ S (D.idx i)}
    {v' : ∀ i, (S (D.idx i) ⊗ Y) ⊗ H ⟶ S (D.idx i) ⊗ Y}
    (hw : ∀ i, D.ι i ▷ G ≫ w = w' i ≫ D.ι i) (hv : ∀ i, D.ι i ▷ Y ▷ H ≫ v = v' i ≫ D.ι i ▷ Y)
    (h : ∀ i, AbsorbsTensor n (w' i) u (v' i)) : AbsorbsTensor n w u v := by
  refine D.hom_ext_of_map_ι (P := tensorRight Y ⋙ tensorRight (G' ⊗ G)) fun i => ?_
  calc
    _ = (_ ◁ n ≫ v' i) ≫ D.ι i ▷ Y := by
      rw [Category.assoc, ← hv, whisker_exchange_assoc]
      rfl
    _ = (α_ _ _ _).hom ≫ _ ◁ ((α_ Y G' G).inv ≫ u ▷ G ≫ (β_ Y G).hom) ≫ (α_ _ G Y).inv ≫
        (w' i ≫ D.ι i) ▷ Y := by
      rw [h]
      simp
    _ = (α_ _ _ _).hom ≫ (_ ◁ ((α_ Y G' G).inv ≫ u ▷ G ≫ (β_ Y G).hom) ≫ D.ι i ▷ (G ⊗ Y)) ≫
        (α_ _ G Y).inv ≫ w ▷ Y := by
      rw [← hw]
      simp
    _ = _ := by
      rw [whisker_exchange]
      simp

theorem AbsorbsTensor.of_decomposition_right {w : X ⊗ G ⟶ X} {u : Y ⊗ G' ⟶ Y}
    {v : (X ⊗ Y) ⊗ H ⟶ X ⊗ Y} (D : Decomposition S Y) {u' : ∀ i, S (D.idx i) ⊗ G' ⟶ S (D.idx i)}
    {v' : ∀ i, (X ⊗ S (D.idx i)) ⊗ H ⟶ X ⊗ S (D.idx i)}
    (hu : ∀ i, D.ι i ▷ G' ≫ u = u' i ≫ D.ι i) (hv : ∀ i, (X ◁ D.ι i) ▷ H ≫ v = v' i ≫ X ◁ D.ι i)
    (h : ∀ i, AbsorbsTensor n w (u' i) (v' i)) : AbsorbsTensor n w u v := by
  refine D.hom_ext_of_map_ι (P := tensorLeft X ⋙ tensorRight (G' ⊗ G)) fun i => ?_
  calc
    _ = (_ ◁ n ≫ v' i) ≫ X ◁ D.ι i := by
      rw [Category.assoc, ← hv, whisker_exchange_assoc]
      rfl
    _ = (α_ _ _ _).hom ≫ X ◁ ((α_ _ G' G).inv ≫ u' i ▷ G ≫ (β_ _ G).hom) ≫ (α_ X G _).inv ≫
        w ▷ _ ≫ X ◁ D.ι i := by
      rw [h]
      simp
    _ = (α_ _ _ _).hom ≫ X ◁ ((α_ _ G' G).inv ≫ (u' i ≫ D.ι i) ▷ G ≫ (β_ _ G).hom) ≫
        (α_ X G _).inv ≫ w ▷ _ := by
      rw [← whisker_exchange]
      simp
    _ = _ := by
      rw [← hu]
      simp

end Summands

variable [Linear ℂ M]

/-- The lines of a fermion and one more object. -/
abbrev FermionLines.withObject (F : FermionLines M) (σ : M) : Option (ZMod 2) → M
  | some a => F.line a
  | none => σ

variable {F : FermionLines M} {σ : M}

namespace LineAction

variable (A : LineAction F σ)

/-- The lines absorb only the unit. -/
def absorb (b g : ZMod 2) : ∀ i, F.withObject σ i ⊗ F.line g ⟶ F.withObject σ i
  | some c => if h : c + g = c then sign (b * c) • (F.mul h).hom else 0
  | none => (A.act g).hom

/-- The fermion acts on the second factor of the square of the object, then on the first. -/
def onSquare : σ ⊗ σ ⟶ σ ⊗ σ :=
  actTwice F.square (actSecond σ (A.act 1).hom) (actFirst (A.act 1).hom σ)

theorem absorb_line (b c : ZMod 2) :
    A.absorb b 0 (some c) = sign (b * c) • (F.mul (add_zero c)).hom :=
  dif_pos (add_zero c)

theorem absorb_zero :
    ∀ i, A.absorb 0 0 i = F.withObject σ i ◁ F.unit.inv ≫ (ρ_ (F.withObject σ i)).hom
  | some c => by
    rw [A.absorb_line, zero_mul, sign_zero, one_smul, F.mul_zero_right]
  | none => A.act_zero

variable [MonoidalPreadditive M]

theorem eq_of_hasCharge (hσ : F.HasCharge 1 σ) (h0 : ∀ i, ¬IsZero (F.withObject σ i)) {e : ZMod 2} :
    ∀ i, F.HasCharge e (F.withObject σ i) → (e = 0 ∧ ∃ c, i = some c) ∨ (e = 1 ∧ i = none)
  | some c, h => .inl ⟨(h.unique (F.hasCharge_line c)).resolve_left (h0 (some c)), c, rfl⟩
  | none, h => .inr ⟨(h.unique hσ).resolve_left (h0 none), rfl⟩

variable [MonoidalLinear ℂ M]

theorem absorb_mul (hσ : F.HasCharge 1 σ) (h0 : ∀ i, ¬IsZero (F.withObject σ i))
    {b b' e g g' g'' : ZMod 2} {i : Option (ZMod 2)} (hi : F.HasCharge e (F.withObject σ i))
    (hg : b * e = g) (hg' : b' * e = g') (h : g + g' = g'') :
    A.absorb b g i ▷ F.line g' ≫ A.absorb b' g' i = (if e * b * b' = 0 then 1 else Complex.I) •
      (α_ _ _ _).hom ≫ F.withObject σ i ◁ (F.mul h).hom ≫ A.absorb (b + b') g'' i := by
  obtain ⟨rfl, c, rfl⟩ | ⟨rfl, rfl⟩ := eq_of_hasCharge hσ h0 i hi
  · obtain rfl : g = 0 := by rw [← hg, mul_zero]
    obtain rfl : g' = 0 := by rw [← hg', mul_zero]
    obtain rfl : g'' = 0 := by rw [← h, add_zero]
    rw [zero_mul, zero_mul, if_pos rfl, one_smul, A.absorb_line, A.absorb_line, A.absorb_line,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul, ← sign_add,
      ← add_mul, F.mul_assoc (add_zero c) (add_zero c) h (add_zero c), Linear.comp_smul,
      Linear.comp_smul]
  · rw [mul_one] at hg hg'
    subst hg hg' h
    rw [one_mul]
    exact A.act_act rfl

theorem comp_onSquare (h1 : ∀ f : 𝟙_ M ⟶ σ ⊗ σ, f ≫ A.onSquare = f) {c : ZMod 2}
    (f : F.line c ⟶ σ ⊗ σ) : f ≫ A.onSquare = sign c • f := by
  obtain rfl | rfl := bit_cases c
  · rw [sign_zero, one_smul, ← cancel_epi F.unit.hom, ← Category.assoc, h1]
  · have : Mono (actSecond σ (A.act 1).hom) := by
      unfold actSecond
      infer_instance
    rw [sign_one, neg_one_smul]
    refine comp_actTwice_eq_neg F.square_whiskerRight (actSecond_actSecond A.act_one_act_one) ?_
      h1 f
    rw [actSecond_actFirst F.braiding_one_one, neg_one_smul]

section Laws

variable {a : ZMod 2 → ∀ (g : ZMod 2) (X : M), X ⊗ F.line g ⟶ X}
  (ha : ∀ (b g : ZMod 2) {X Y : M} (f : X ⟶ Y), f ▷ F.line g ≫ a b g Y = a b g X ≫ f)
  (hA : ∀ b g i, a b g (F.withObject σ i) = A.absorb b g i)
  (hD : ∀ X, Nonempty (Decomposition (F.withObject σ) X))

include ha hA hD

omit [MonoidalLinear ℂ M] in
theorem extension_zero (X : M) : a 0 0 X = X ◁ F.unit.inv ≫ (ρ_ X).hom := by
  obtain ⟨D⟩ := hD X
  refine D.hom_ext_of_map_ι (P := tensorRight (F.line 0)) fun j => ?_
  change D.ι j ▷ F.line 0 ≫ _ = D.ι j ▷ F.line 0 ≫ _
  rw [ha, hA, A.absorb_zero, ← whisker_exchange_assoc]
  simp

variable (hσ : F.HasCharge 1 σ) (h0 : ∀ i, ¬IsZero (F.withObject σ i))

include hσ h0

theorem extension_mul {b b' e g g' g'' : ZMod 2} {X : M} (hX : F.HasCharge e X) (hg : b * e = g)
    (hg' : b' * e = g') (h : g + g' = g'') :
    a b g X ▷ F.line g' ≫ a b' g' X = (if e * b * b' = 0 then 1 else Complex.I) •
      (α_ X _ _).hom ≫ X ◁ (F.mul h).hom ≫ a (b + b') g'' X := by
  obtain ⟨D⟩ := hD X
  refine D.hom_ext_of_map_ι (P := tensorRight (F.line g) ⋙ tensorRight (F.line g')) fun j => ?_
  have h1 := A.absorb_mul hσ h0 (hX.of_retract ⟨_, _, D.ι_π j⟩) hg hg' h
  generalize (if e * b * b' = 0 then 1 else Complex.I) = z at h1 ⊢
  rw [← hA, ← hA, ← hA] at h1
  calc
    _ = (D.ι j ▷ F.line g ≫ a b g X) ▷ F.line g' ≫ a b' g' X := by
      simp
    _ = a b g _ ▷ F.line g' ≫ D.ι j ▷ F.line g' ≫ a b' g' X := by
      rw [ha b g (D.ι j), comp_whiskerRight_assoc]
    _ = z • (α_ _ _ _).hom ≫ _ ◁ (F.mul h).hom ≫ D.ι j ▷ F.line g'' ≫ a (b + b') g'' X := by
      rw [ha b' g' (D.ι j), reassoc_of% h1, ha _ g'' (D.ι j)]
      simp
    _ = _ := by
      simp [whisker_exchange_assoc]

variable (h1 : ∀ f : 𝟙_ M ⟶ σ ⊗ σ, f ≫ A.onSquare = f)

include h1

/-- The square of the object absorbs the square of the fermion. -/
theorem extension_object_object :
    a 1 0 (σ ⊗ σ) = (σ ⊗ σ) ◁ F.unit.inv ≫ (ρ_ (σ ⊗ σ)).hom ≫ A.onSquare := by
  obtain ⟨D⟩ := hD (σ ⊗ σ)
  refine D.hom_ext_of_map_ι (P := tensorRight (F.line 0)) fun j => ?_
  have h2 : F.HasCharge 0 (F.withObject σ (D.idx j)) := by
    simpa [CharTwo.add_self_eq_zero] using (hσ.tensor hσ).of_retract ⟨_, _, D.ι_π j⟩
  obtain ⟨-, c, hc⟩ | ⟨h, -⟩ := eq_of_hasCharge hσ h0 _ h2
  · generalize D.ι j = f
    generalize D.idx j = i at f hc
    subst hc
    change f ▷ F.line 0 ≫ _ = f ▷ F.line 0 ≫ _
    rw [ha, hA, A.absorb_line, one_mul, F.mul_zero_right, ← whisker_exchange_assoc]
    simp [A.comp_onSquare h1]
  · exact absurd h (by decide)

theorem extension_tensor {b e f g g' g'' : ZMod 2} {X Y : M} (hX : F.HasCharge e X)
    (hY : F.HasCharge f Y) (hg : b * e = g) (hg' : b * f = g') (h : g' + g = g'') :
    AbsorbsTensor (F.mul h).hom (a b g X) (a b g' Y) (a b g'' (X ⊗ Y)) := by
  have hn (b g : ZMod 2) : a b g σ = (A.act g).hom := hA b g none
  have hl (b c : ZMod 2) : a b 0 (F.line c) = sign (b * c) • (F.mul (add_zero c)).hom :=
    (hA b 0 (some c)).trans (A.absorb_line b c)
  obtain ⟨D⟩ := hD X
  obtain ⟨E⟩ := hD Y
  refine .of_decomposition_left D (fun i => ha b g (D.ι i)) (fun i => ha b g'' (D.ι i ▷ Y))
    fun i => .of_decomposition_right E (fun j => ha b g' (E.ι j)) (fun j => ha b g'' (_ ◁ E.ι j))
      fun j => ?_
  rw [hA, hA]
  have hi := hX.of_retract ⟨_, _, D.ι_π i⟩
  have hj := hY.of_retract ⟨_, _, E.ι_π j⟩
  generalize D.idx i = i at hi ⊢
  generalize E.idx j = j at hj ⊢
  obtain ⟨rfl, c, rfl⟩ | ⟨rfl, rfl⟩ := eq_of_hasCharge hσ h0 i hi <;>
    obtain ⟨rfl, d, rfl⟩ | ⟨rfl, rfl⟩ := eq_of_hasCharge hσ h0 j hj
  · obtain rfl : g = 0 := by rw [← hg, mul_zero]
    obtain rfl : g' = 0 := by rw [← hg', mul_zero]
    obtain rfl : g'' = 0 := by rw [← h, add_zero]
    rw [A.absorb_line, A.absorb_line]
    refine absorbsTensor_line_line rfl ?_
    rw [← ha, hl, mul_add, sign_add]
  · obtain rfl : g = 0 := by rw [← hg, mul_zero]
    obtain rfl : g' = b := by rw [← hg', mul_one]
    obtain rfl : g'' = g' := by rw [← h, add_zero]
    rw [A.absorb_line]
    refine absorbsTensor_line_object A ?_
    rw [← ha, hn]
  · obtain rfl : g = b := by rw [← hg, mul_one]
    obtain rfl : g' = 0 := by rw [← hg', mul_zero]
    obtain rfl : g'' = g := by rw [← h, zero_add]
    rw [A.absorb_line]
    refine absorbsTensor_object_line A ?_
    rw [← ha, hn]
  · obtain rfl : g = b := by rw [← hg, mul_one]
    obtain rfl : g' = g := by rw [← hg', mul_one]
    obtain rfl : g'' = 0 := by rw [← h, CharTwo.add_self_eq_zero]
    obtain rfl | rfl := bit_cases g'
    · have h2 := absorbsTensor_zero F σ 1 (A.act 0).hom
      have h3 : a 0 0 (σ ⊗ σ) = (α_ σ σ _).hom ≫ σ ◁ (A.act 0).hom := by
        rw [A.extension_zero ha hA hD, A.act_zero]
        simp
      rw [one_smul, one_smul, ← A.act_zero, ← h3] at h2
      exact h2
    · rw [A.extension_object_object ha hA hD hσ h0 h1]
      exact absorbsTensor_object_object F _ _

end Laws

/-- **Absorptions from an action of the lines.** -/
theorem nonempty_lineAbsorption (o : HomOrthogonal (F.withObject σ))
    (hs : ∀ i (f : F.withObject σ i ⟶ F.withObject σ i), ∃ c : ℂ, f = c • 𝟙 _)
    (hD : ∀ X, Nonempty (Decomposition (F.withObject σ) X)) (hσ : F.HasCharge 1 σ)
    (h0 : ∀ i, ¬IsZero (F.withObject σ i)) (h1 : ∀ f : 𝟙_ M ⟶ σ ⊗ σ, f ≫ A.onSquare = f) :
    Nonempty (LineAbsorption F) := by
  have h (b g : ZMod 2) : ∃ τ : tensorRight (F.line g) ⟶ 𝟭 M,
      ∀ i, τ.app (F.withObject σ i) = A.absorb b g i := by
    refine exists_natTrans_of_additive hD _ _ _ fun {i i'} u => ?_
    by_cases h : i = i'
    · subst h
      obtain ⟨c, rfl⟩ := hs i u
      simp
    · rw [o.eq_zero h u]
      simp
  choose τ hA using h
  let a (b g : ZMod 2) (X : M) : X ⊗ F.line g ⟶ X := (τ b g).app X
  have ha (b g : ZMod 2) {X Y : M} (f : X ⟶ Y) : f ▷ F.line g ≫ a b g Y = a b g X ≫ f :=
    (τ b g).naturality f
  exact ⟨{
    absorb := a
    natural := ha
    zero := A.extension_zero ha hA hD
    line b e := (hA b 0 (some e)).trans (A.absorb_line b e)
    tensor := A.extension_tensor ha hA hD hσ h0 h1
    mul := A.extension_mul ha hA hD hσ h0 }⟩

end LineAction

end FurtherProofs.EmergentFermions
