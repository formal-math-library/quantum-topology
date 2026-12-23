/-
A band sum gives slides of the halves of the Kirby colour from a few identities.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.StepCocones
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.TwistedHalves

/-!
# The identities of a band slide

At each tuple of the other components a band slide has a map `fwd` from the band sum, at `m`
strands of the component slid over, and a finger `bwd` back, each adding `w` strands.  It is
enough to know, before all maps out of the stages that commute with the steps, that both carry
cups to zero and dotted cups to dotted cups up to units, that the finger followed by `fwd` is a
unit, that each stage factors through a finger, and that `fwd` commutes with the generators at the
other places up to units.  Then the Kirby colour does not tell the two functors apart.  The units
of the steps may depend on the shifts of the other tuples: where a dot at another place is not
killed they agree from that stage on, so their products are made to agree by one constant for
each shift.

## Main definitions

* `FoamCat.BandSlides`: the maps and their identities.

## Main results

* `FoamCat.BandSlides.nonempty_iso_kirbyColour`: the isomorphism.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] FoamCat.Indization.preadditive FoamCat.Indization.linear

namespace FoamCat

open ShiftedDottedTL

variable {k : Type} [Field k] [CharZero k]

/-- Maps from two stages that kill cups and agree through a dotted cup agree through the step. -/
theorem strandStep_comp_of_dottedCup {E : Type*} [Category E] [Preadditive E] [Linear k E]
    (F : ShiftedDottedTL k ⥤ E) [F.Additive] [F.Linear k] {n : ℕ} {Z : E}
    (g : F.obj (strandPower k n) ⟶ Z) (g₂ : F.obj (strandPower k (n + 2)) ⟶ Z) (c : k)
    (hg : ∀ (l a b : ℕ) (hl : a + DottedTLGen.cup.dom + b = l)
      (hn : a + DottedTLGen.cup.cod + b = n),
      F.map (gen (s := -(n : ℤ)) .cup a b hl hn (sub_self _).symm) ≫ g = 0)
    (hg₂ : ∀ (l a b : ℕ) (hl : a + DottedTLGen.cup.dom + b = l)
      (hn : a + DottedTLGen.cup.cod + b = n + 2),
      F.map (gen (s := -((n + 2 : ℕ) : ℤ)) .cup a b hl hn (sub_self _).symm) ≫ g₂ = 0)
    (h : F.map (dottedCup n (by push_cast; ring)) ≫ g₂ = c • g) :
    F.map (strandStep k n) ≫ g₂ = c • g := by
  rw [strandStep, F.map_comp_assoc, F.map_comp_assoc, symmetrizer_comp_of_cup_comp F _ _ g₂ hg₂, h,
    Linear.comp_smul, symmetrizer_comp_of_cup_comp F _ _ g hg]

variable {n : ℕ} {D : Type 1} [Category.{0} D] [Preadditive D] [Linear k D]
  [HasFiniteBiproducts D]

/-- The values in the place `i` at a tuple of powers at the other places. -/
abbrev indLine (i : Fin (n + 1)) (Φ : (Fin (n + 1) → ShiftedDottedTL k) ⥤ D) (t : Fin n → ℤ)
    (μ : Fin n → ℕ) : ShiftedDottedTL k ⥤ Ind D :=
  (insertPowers i Φ).flip.obj ((otherPlaces _ i).obj (powerTuple k t μ)) ⋙ Ind.yoneda

/-- **The maps of a band slide and their identities.** -/
structure BandSlides (i : Fin (n + 1)) (Φ Φ' : (Fin (n + 1) → ShiftedDottedTL k) ⥤ D)
    (w : (Fin n → ℕ) → ℕ) where
  /-- The map from the band sum. -/
  fwd : ∀ t μ m,
    ((insertPowers i Φ).obj (strandPower k m)).obj ((otherPlaces _ i).obj (powerTuple k t μ)) ⟶
    ((insertPowers i Φ').obj (strandPower k (m + w μ))).obj
      ((otherPlaces _ i).obj (powerTuple k t μ))
  /-- The finger. -/
  bwd : ∀ t μ m,
    ((insertPowers i Φ').obj (strandPower k m)).obj ((otherPlaces _ i).obj (powerTuple k t μ)) ⟶
    ((insertPowers i Φ).obj (strandPower k (m + w μ))).obj
      ((otherPlaces _ i).obj (powerTuple k t μ))
  /-- The scalar of a dotted cup. -/
  σ : (Fin n → ℤ) → (Fin n → ℕ) → ℕ → kˣ
  /-- The scalar of a dot at the other places, for each parity of the stage. -/
  δ : ℕ → Fin n → (Fin n → ℕ) → kˣ
  /-- The map carries cups to zero. -/
  fwd_cup : ∀ t μ m {Z : Ind D} (h : ∀ l, (indLine i Φ' t μ).obj (strandPower k l) ⟶ Z),
    IsStepCocone (indLine i Φ' t μ) h → ∀ (l a b : ℕ) (hl : a + DottedTLGen.cup.dom + b = l)
      (hm : a + DottedTLGen.cup.cod + b = m),
    (indLine i Φ t μ).map (gen (s := -(m : ℤ)) .cup a b hl hm (sub_self _).symm) ≫
      Ind.yoneda.map (fwd t μ m) ≫ h (m + w μ) = 0
  /-- The map carries the dotted cup to a step. -/
  fwd_dottedCup : ∀ t μ m {Z : Ind D} (h : ∀ l, (indLine i Φ' t μ).obj (strandPower k l) ⟶ Z),
    IsStepCocone (indLine i Φ' t μ) h →
    (indLine i Φ t μ).map (dottedCup m (by push_cast; ring)) ≫
        Ind.yoneda.map (fwd t μ (m + 2)) ≫ h (m + 2 + w μ) =
      (σ t μ m : k) • (Ind.yoneda.map (fwd t μ m) ≫ h (m + w μ))
  /-- The finger carries cups to zero. -/
  bwd_cup : ∀ t μ m {Z : Ind D} (h : ∀ l, (indLine i Φ t μ).obj (strandPower k l) ⟶ Z),
    IsStepCocone (indLine i Φ t μ) h → ∀ (l a b : ℕ) (hl : a + DottedTLGen.cup.dom + b = l)
      (hm : a + DottedTLGen.cup.cod + b = m),
    (indLine i Φ' t μ).map (gen (s := -(m : ℤ)) .cup a b hl hm (sub_self _).symm) ≫
      Ind.yoneda.map (bwd t μ m) ≫ h (m + w μ) = 0
  /-- The finger carries the dotted cup to a step. -/
  bwd_dottedCup : ∀ t μ m, ∃ c : kˣ, ∀ {Z : Ind D}
    (h : ∀ l, (indLine i Φ t μ).obj (strandPower k l) ⟶ Z),
    IsStepCocone (indLine i Φ t μ) h →
    (indLine i Φ' t μ).map (dottedCup m (by push_cast; ring)) ≫
        Ind.yoneda.map (bwd t μ (m + 2)) ≫ h (m + 2 + w μ) =
      (c : k) • (Ind.yoneda.map (bwd t μ m) ≫ h (m + w μ))
  /-- The finger followed by the map is a unit. -/
  bwd_fwd : ∀ t μ m, ∃ c : kˣ, ∀ {Z : Ind D}
    (h : ∀ l, (indLine i Φ' t μ).obj (strandPower k l) ⟶ Z),
    IsStepCocone (indLine i Φ' t μ) h →
    Ind.yoneda.map (bwd t μ m ≫ fwd t μ (m + w μ)) ≫ h (m + w μ + w μ) = (c : k) • h m
  /-- Each stage factors through a finger. -/
  exists_factor : ∀ t μ m,
    ∃ (l : ℕ) (_ : (l + w μ) % 2 = m % 2)
      (s : ((insertPowers i Φ).obj (strandPower k m)).obj
          ((otherPlaces _ i).obj (powerTuple k t μ)) ⟶
        ((insertPowers i Φ').obj (strandPower k l)).obj
          ((otherPlaces _ i).obj (powerTuple k t μ))) (c : kˣ),
    ∀ {Z : Ind D} (h : ∀ l, (indLine i Φ t μ).obj (strandPower k l) ⟶ Z),
      IsStepCocone (indLine i Φ t μ) h →
      Ind.yoneda.map (s ≫ bwd t μ l) ≫ h (l + w μ) = (c : k) • h m
  /-- The map commutes with the generators at the other places up to units. -/
  fwd_gen : ∀ (g : DottedTLGen) (t : Fin n → ℤ) (μ : Fin n → ℕ) (j : Fin n) (a b : ℕ)
    (hn : a + g.dom + b = μ j) (m : ℕ), ∃ c : kˣ, (g = .dot → c = δ (m % 2) j μ) ∧
    ∀ {Z : Ind D} (h : ∀ l, (indLine i Φ' (Function.update t j (t j - g.degree))
        (Function.update μ j (a + g.cod + b))).obj (strandPower k l) ⟶ Z),
      IsStepCocone (indLine i Φ' (Function.update t j (t j - g.degree))
        (Function.update μ j (a + g.cod + b))) h →
    Ind.yoneda.map (((insertPowers i Φ).obj (strandPower k m)).map
        ((otherPlaces _ i).map (tupleGen g t μ j a b hn)) ≫ fwd _ _ m) ≫
        h (m + w (Function.update μ j (a + g.cod + b))) =
      (c : k) • (Ind.yoneda.map (fwd t μ m ≫ ((insertPowers i Φ').obj (strandPower k (m + w μ))).map
        ((otherPlaces _ i).map (tupleGen g t μ j a b hn))) ≫ h (m + w μ))

/-- Units that turn maps agreeing with the steps up to the units `σ` into compatible ones. -/
def stepUnit (σ : ℕ → kˣ) : ℕ → kˣ
  | 0 => 1
  | 1 => 1
  | m + 2 => stepUnit σ m * (σ m)⁻¹

omit [CharZero k] in
/-- The units absorb those of the steps. -/
theorem stepUnit_add_two (σ : ℕ → kˣ) (m : ℕ) :
    (stepUnit σ (m + 2) : k) * σ m = stepUnit σ m := by
  rw [stepUnit, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]

omit [CharZero k] in
/-- Units that agree from a stage on have products in a fixed proportion from there on. -/
theorem stepUnit_eq_mul_of_eq {σ σ' : ℕ → kˣ} (m : ℕ) (h : ∀ i, σ' (m + 2 * i) = σ (m + 2 * i)) :
    ∀ i, stepUnit σ' (m + 2 * i) =
      stepUnit σ' m * (stepUnit σ m)⁻¹ * stepUnit σ (m + 2 * i)
  | 0 => by simp
  | i + 1 => by
    show stepUnit σ' (m + 2 * i + 2) = _ * stepUnit σ (m + 2 * i + 2)
    rw [stepUnit, stepUnit, stepUnit_eq_mul_of_eq m h i, h i, mul_assoc]

omit [CharZero k] in
/-- Constants for sequences of units, proportional where the sequences are in the end. -/
theorem exists_normalisation {ι : Type*} (f : ι → ℕ → kˣ) :
    ∃ K : ι → kˣ, ∀ a b (c : kˣ) (N : ℕ), (∀ i, N ≤ i → f a i = c * f b i) → K a = c * K b := by
  let r : Setoid ι := ⟨fun a b => ∃ (c : kˣ) (N : ℕ), ∀ i, N ≤ i → f a i = c * f b i,
    ⟨fun a => ⟨1, 0, fun i _ => (one_mul _).symm⟩,
      fun {a b} ⟨c, N, h⟩ => ⟨c⁻¹, N, fun i hi => by rw [h i hi, inv_mul_cancel_left]⟩,
      fun {a b d} ⟨c, N, h⟩ ⟨c', N', h'⟩ => ⟨c * c', max N N', fun i hi => by
        rw [h i ((le_max_left _ _).trans hi), h' i ((le_max_right _ _).trans hi), mul_assoc]⟩⟩⟩
  have key : ∀ a, ∃ (c : kˣ) (N : ℕ), ∀ i, N ≤ i → f a i = c * f (Quotient.mk r a).out i :=
    fun a => r.symm (Quotient.mk_out (s := r) a)
  choose K N hK using key
  refine ⟨K, fun a b c M h => ?_⟩
  have e : (Quotient.mk r a).out = (Quotient.mk r b).out :=
    congrArg Quotient.out (Quotient.sound (s := r) ⟨c, M, h⟩)
  have h₁ := hK a (max (N a) (max (N b) M)) (le_max_left _ _)
  rw [h _ ((le_max_right _ _).trans (le_max_right _ _)),
    hK b _ ((le_max_left _ _).trans (le_max_right _ _)), e, ← mul_assoc] at h₁
  exact (mul_right_cancel h₁).symm

section Cocone

variable {i : Fin (n + 1)} {Φ : (Fin (n + 1) → ShiftedDottedTL k) ⥤ D}
  {Ψ : (Fin (n + 1) → AnnularColour k) ⥤ Ind D} (hΨ : IsColourExtension (Φ ⋙ Ind.yoneda) Ψ)

/-- The maps from the stages of one parity, with zero at the others. -/
def halfCocone {q : ℕ} (hq : q < 2) (t : Fin n → ℤ) (μ : Fin n → ℕ) (m : ℕ) :
    (indLine i Φ t μ).obj (strandPower k m) ⟶ ((insertColour i Ψ).obj (kirbyColourPart k q)).obj
      ((otherPlaces (ShiftedDottedTL k) i).obj (powerTuple k t μ)) :=
  if hm : m % 2 = q % 2 then otherStage hΨ hq t μ m hm else 0

omit [Linear k D] [HasFiniteBiproducts D] in
/-- At the stages of the parity it is the map from the stage. -/
theorem halfCocone_eq {q : ℕ} (hq : q < 2) (t : Fin n → ℤ) (μ : Fin n → ℕ) {m : ℕ}
    (hm : m % 2 = q % 2) :
    halfCocone (i := i) hΨ hq t μ m = otherStage (i := i) hΨ hq t μ m hm :=
  dif_pos hm

omit [Linear k D] [HasFiniteBiproducts D] in
/-- It commutes with the steps. -/
theorem isStepCocone_halfCocone {q : ℕ} (hq : q < 2) (t : Fin n → ℤ) (μ : Fin n → ℕ) :
    IsStepCocone (indLine i Φ t μ) (halfCocone hΨ hq t μ) := fun m => by
  by_cases hm : m % 2 = q % 2
  · rw [halfCocone_eq hΨ hq t μ hm, halfCocone_eq hΨ hq t μ (show (m + 2) % 2 = q % 2 by omega)]
    exact strandStep_comp_strandStage
      (insertColourRestriction i (Classical.choice hΨ.restriction)) hq _ m hm
  · rw [halfCocone, halfCocone, dif_neg hm, dif_neg (show ¬(m + 2) % 2 = q % 2 by omega),
      comp_zero]

end Cocone

namespace BandSlides

variable {i : Fin (n + 1)} {Φ Φ' : (Fin (n + 1) → ShiftedDottedTL k) ⥤ D}
  {w : (Fin n → ℕ) → ℕ} (S : BandSlides i Φ Φ' w)
  {Ψ Ψ' : (Fin (n + 1) → AnnularColour k) ⥤ Ind D}

include S in
omit [HasFiniteBiproducts D] in
/-- **The units of the steps agree from where a dot at another place is not killed.** -/
theorem σ_eq_of_dot (hΦ : LinearInEach Φ) (t : Fin n → ℤ) (μ : Fin n → ℕ) (j : Fin n) (a b : ℕ)
    (hn : a + DottedTLGen.dot.dom + b = μ j) {Z : Ind D}
    (h : ∀ l, (indLine i Φ' (Function.update t j (t j - DottedTLGen.dot.degree))
      (Function.update μ j (a + DottedTLGen.dot.cod + b))).obj (strandPower k l) ⟶ Z)
    (hh : IsStepCocone (indLine i Φ' (Function.update t j (t j - DottedTLGen.dot.degree))
      (Function.update μ j (a + DottedTLGen.dot.cod + b))) h) (m : ℕ)
    (hX : Ind.yoneda.map (S.fwd t μ m ≫ ((insertPowers i Φ').obj (strandPower k (m + w μ))).map
      ((otherPlaces _ i).map (tupleGen .dot t μ j a b hn))) ≫ h (m + w μ) ≠ 0) :
    ∀ l, S.σ (Function.update t j (t j - DottedTLGen.dot.degree))
        (Function.update μ j (a + DottedTLGen.dot.cod + b)) (m + 2 * l) =
      S.σ t μ (m + 2 * l) := by
  have hya := Indization.yoneda_additive (A := D)
  have hyl := Indization.yoneda_linear (k := k) (A := D)
  have hline : ∀ t μ, (indLine i Φ t μ).Additive ∧ (indLine i Φ t μ).Linear k := fun t μ => by
    have : ((insertPowers i Φ).flip.obj ((otherPlaces _ i).obj (powerTuple k t μ))).Additive :=
      (hΦ i _).1
    have : ((insertPowers i Φ).flip.obj ((otherPlaces _ i).obj (powerTuple k t μ))).Linear k :=
      (hΦ i _).2
    exact ⟨inferInstanceAs ((insertPowers i Φ).flip.obj _ ⋙ Ind.yoneda).Additive,
      inferInstanceAs (((insertPowers i Φ).flip.obj _ ⋙ Ind.yoneda).Linear k)⟩
  let t' := Function.update t j (t j - DottedTLGen.dot.degree)
  let μ' := Function.update μ j (a + DottedTLGen.dot.cod + b)
  let g := (otherPlaces _ i).map (tupleGen (k := k) .dot t μ j a b hn)
  -- the compatible maps behind the dot
  let hd : ∀ l, (indLine i Φ' t μ).obj (strandPower k l) ⟶ Z := fun l =>
    Ind.yoneda.map (((insertPowers i Φ').obj (strandPower k l)).map g) ≫ h l
  have hhd : IsStepCocone (indLine i Φ' t μ) hd := fun l => by
    simp only [hd]
    rw [← hh l]
    show Ind.yoneda.map (((insertPowers i Φ').map (strandStep k l)).app _) ≫ _ = _
    rw [← Functor.map_comp_assoc, ← NatTrans.naturality, Functor.map_comp_assoc]
    rfl
  let X : ∀ M, Ind.yoneda.obj (((insertPowers i Φ).obj (strandPower k M)).obj
      ((otherPlaces _ i).obj (powerTuple k t μ))) ⟶ Z := fun M =>
    Ind.yoneda.map (S.fwd t μ M) ≫ hd (M + w μ)
  have hX' : X m ≠ 0 := fun e => hX (by
    simpa only [X, hd, Functor.map_comp, Category.assoc] using e)
  have step : ∀ M, (indLine i Φ t μ).map (strandStep k M) ≫ X (M + 2) = (S.σ t μ M : k) • X M := by
    intro M
    obtain ⟨_, _⟩ := hline t μ
    exact strandStep_comp_of_dottedCup (indLine i Φ t μ) (X M) (X (M + 2)) _
      (fun l a b hl hn => S.fwd_cup t μ M _ hhd l a b hl hn)
      (fun l a b hl hn => S.fwd_cup t μ (M + 2) _ hhd l a b hl hn) (S.fwd_dottedCup t μ M _ hhd)
  have step' : ∀ M, (S.δ (M % 2) j μ : k) • ((indLine i Φ t μ).map (strandStep k M) ≫ X (M + 2)) =
      ((S.σ t' μ' M : k) * S.δ (M % 2) j μ) • X M := by
    intro M
    obtain ⟨_, _⟩ := hline t' μ'
    obtain ⟨c₂, hc₂, e₂⟩ := S.fwd_gen .dot t μ j a b hn (M + 2)
    obtain ⟨c₁, hc₁, e₁⟩ := S.fwd_gen .dot t μ j a b hn M
    have k₂ := e₂ h hh
    have k₁ := e₁ h hh
    rw [hc₂ rfl, show (M + 2) % 2 = M % 2 by omega] at k₂
    rw [hc₁ rfl] at k₁
    simp only [Functor.map_comp, Category.assoc] at k₁ k₂
    have key := strandStep_comp_of_dottedCup (indLine i Φ t' μ')
      (Ind.yoneda.map (S.fwd t' μ' M) ≫ h (M + w μ'))
      (Ind.yoneda.map (S.fwd t' μ' (M + 2)) ≫ h (M + 2 + w μ')) _
      (fun l a b hl hn => S.fwd_cup t' μ' M _ hh l a b hl hn)
      (fun l a b hl hn => S.fwd_cup t' μ' (M + 2) _ hh l a b hl hn)
      (S.fwd_dottedCup t' μ' M _ hh)
    calc (S.δ (M % 2) j μ : k) • ((indLine i Φ t μ).map (strandStep k M) ≫ X (M + 2))
        = (indLine i Φ t μ).map (strandStep k M) ≫
            Ind.yoneda.map (((insertPowers i Φ).obj (strandPower k (M + 2))).map g) ≫
              Ind.yoneda.map (S.fwd t' μ' (M + 2)) ≫ h (M + 2 + w μ') := by
          rw [← Linear.comp_smul]
          exact congrArg _ k₂.symm
      _ = Ind.yoneda.map (((insertPowers i Φ).obj (strandPower k M)).map g) ≫
            (indLine i Φ t' μ').map (strandStep k M) ≫
              Ind.yoneda.map (S.fwd t' μ' (M + 2)) ≫ h (M + 2 + w μ') := by
          show Ind.yoneda.map (((insertPowers i Φ).map (strandStep k M)).app _) ≫ _ = _
          rw [← Functor.map_comp_assoc, ← NatTrans.naturality, Functor.map_comp_assoc]
          rfl
      _ = _ := by
          rw [key, Linear.comp_smul, k₁, smul_smul]
  have ne : ∀ l, X (m + 2 * l) ≠ 0 := by
    intro l
    induction l with
    | zero => exact hX'
    | succ l ih =>
      intro e
      have h₁ := step (m + 2 * l)
      rw [show m + 2 * (l + 1) = m + 2 * l + 2 by ring] at e
      rw [e, comp_zero, eq_comm] at h₁
      exact ih ((smul_eq_zero.1 h₁).resolve_left (Units.ne_zero _))
  intro l
  have h₁ := step' (m + 2 * l)
  rw [step, smul_smul, mul_comm (S.δ _ j μ : k)] at h₁
  exact Units.ext (mul_right_cancel₀ (Units.ne_zero _) (smul_left_injective k (ne l) h₁).symm)

include S in
/-- **A band slide exchanges the Kirby colour with itself**, naturally in the other tensor
powers. -/
theorem nonempty_iso_kirbyColour (hΦ : LinearInEach Φ) (hΦ' : LinearInEach Φ')
    (hΨ : IsColourExtension (Φ ⋙ Ind.yoneda) Ψ) (hΨ' : IsColourExtension (Φ' ⋙ Ind.yoneda) Ψ')
    (hw : ∀ μ μ' : Fin n → ℕ, (∀ l, μ l % 2 = μ' l % 2) → w μ % 2 = w μ' % 2) :
    Nonempty ((insertColour i Ψ).obj (kirbyColour k) ≅
      (insertColour i Ψ').obj (kirbyColour k)) := by
  have hya := Indization.yoneda_additive (A := D)
  have hyl := Indization.yoneda_linear (k := k) (A := D)
  have hadd : ∀ t μ, (indLine i Φ t μ).Additive ∧ (indLine i Φ t μ).Linear k := fun t μ => by
    have : ((insertPowers i Φ).flip.obj ((otherPlaces _ i).obj (powerTuple k t μ))).Additive :=
      (hΦ i _).1
    have : ((insertPowers i Φ).flip.obj ((otherPlaces _ i).obj (powerTuple k t μ))).Linear k :=
      (hΦ i _).2
    exact ⟨inferInstanceAs ((insertPowers i Φ).flip.obj _ ⋙ Ind.yoneda).Additive,
      inferInstanceAs (((insertPowers i Φ).flip.obj _ ⋙ Ind.yoneda).Linear k)⟩
  have hadd' : ∀ t μ, (indLine i Φ' t μ).Additive ∧ (indLine i Φ' t μ).Linear k := fun t μ => by
    have : ((insertPowers i Φ').flip.obj ((otherPlaces _ i).obj (powerTuple k t μ))).Additive :=
      (hΦ' i _).1
    have : ((insertPowers i Φ').flip.obj ((otherPlaces _ i).obj (powerTuple k t μ))).Linear k :=
      (hΦ' i _).2
    exact ⟨inferInstanceAs ((insertPowers i Φ').flip.obj _ ⋙ Ind.yoneda).Additive,
      inferInstanceAs (((insertPowers i Φ').flip.obj _ ⋙ Ind.yoneda).Linear k)⟩
  obtain ⟨K, hK⟩ := exists_normalisation fun (x : ℕ × (Fin n → ℤ) × (Fin n → ℕ)) l =>
    stepUnit (S.σ x.2.1 x.2.2) (x.1 + 2 * l)
  let C t μ m := stepUnit (S.σ t μ) m * (K (m % 2, t, μ))⁻¹
  have hC : ∀ t μ m, (C t μ (m + 2) : k) * S.σ t μ m = C t μ m := fun t μ m => by
    simp only [C, show (m + 2) % 2 = m % 2 by omega, Units.val_mul]
    rw [mul_right_comm, stepUnit_add_two]
  refine ParallelSlides.nonempty_iso_kirbyColour (hΨ := hΨ) (hΨ' := hΨ') (w := w)
    { fwd := fun t μ m => (C t μ m : k) • S.fwd t μ m
      bwd := S.bwd
      δ := S.δ
      hfwd := fun t μ m q hq hm => ?_
      hbwd := fun t μ m q hq hm => ?_
      hbf := fun t μ m q hq hm => ?_
      hfac := fun t μ m q hq hm => ?_
      hgen := fun g t μ j a b hn m q hq hm hm' => ?_ } hΦ hΦ' hw
  · obtain ⟨_, _⟩ := hadd t μ
    have H := isStepCocone_halfCocone (i := i) hΨ' hq t μ
    have key := strandStep_comp_of_dottedCup (indLine i Φ t μ)
      (Ind.yoneda.map (S.fwd t μ m) ≫ halfCocone hΨ' hq t μ (m + w μ))
      (Ind.yoneda.map (S.fwd t μ (m + 2)) ≫ halfCocone hΨ' hq t μ (m + 2 + w μ)) _
      (fun l a b hl hn => S.fwd_cup t μ m _ H l a b hl hn)
      (fun l a b hl hn => S.fwd_cup t μ (m + 2) _ H l a b hl hn) (S.fwd_dottedCup t μ m _ H)
    rw [halfCocone_eq hΨ' hq t μ hm,
      halfCocone_eq hΨ' hq t μ (show (m + 2 + w μ) % 2 = q % 2 by omega)] at key
    simp only [Functor.map_comp, Functor.map_smul, Linear.comp_smul, Linear.smul_comp,
      Category.assoc]
    erw [key, smul_smul, hC]
  · obtain ⟨_, _⟩ := hadd' t μ
    have H := isStepCocone_halfCocone (i := i) hΨ hq t μ
    obtain ⟨c, hc⟩ := S.bwd_dottedCup t μ m
    have key := strandStep_comp_of_dottedCup (indLine i Φ' t μ)
      (Ind.yoneda.map (S.bwd t μ m) ≫ halfCocone hΨ hq t μ (m + w μ))
      (Ind.yoneda.map (S.bwd t μ (m + 2)) ≫ halfCocone hΨ hq t μ (m + 2 + w μ)) _
      (fun l a b hl hn => S.bwd_cup t μ m _ H l a b hl hn)
      (fun l a b hl hn => S.bwd_cup t μ (m + 2) _ H l a b hl hn) (hc _ H)
    rw [halfCocone_eq hΨ hq t μ hm,
      halfCocone_eq hΨ hq t μ (show (m + 2 + w μ) % 2 = q % 2 by omega)] at key
    refine ⟨c, ?_⟩
    simp only [Functor.map_comp, Category.assoc]
    exact key
  · obtain ⟨c, hc⟩ := S.bwd_fwd t μ m
    have key := hc _ (isStepCocone_halfCocone (i := i) hΨ' hq t μ)
    rw [halfCocone_eq hΨ' hq t μ hm,
      halfCocone_eq hΨ' hq t μ (show (m + w μ + w μ) % 2 = q % 2 by omega)] at key
    refine ⟨C t μ (m + w μ) * c, ?_⟩
    simp only [Functor.map_comp, Functor.map_smul, Linear.comp_smul, Linear.smul_comp,
      Category.assoc, Units.val_mul, mul_smul] at key ⊢
    exact congrArg _ key
  · obtain ⟨l, hl, s, c, hc⟩ := S.exists_factor t μ m
    have key := hc _ (isStepCocone_halfCocone (i := i) hΨ hq t μ)
    rw [halfCocone_eq hΨ hq t μ hm,
      halfCocone_eq hΨ hq t μ (show (l + w μ) % 2 = q % 2 by omega)] at key
    refine ⟨l, by omega, (c⁻¹ : kˣ).val • s, ?_⟩
    rw [Linear.smul_comp, Functor.map_smul, Linear.smul_comp, key, smul_smul, Units.inv_mul,
      one_smul]
  · obtain ⟨c, hcd, hc⟩ := S.fwd_gen g t μ j a b hn m
    have hh := isStepCocone_halfCocone (i := i) hΨ' hq
      (Function.update t j (t j - g.degree)) (Function.update μ j (a + g.cod + b))
    have key := hc _ hh
    rw [halfCocone_eq hΨ' hq _ _ hm, halfCocone_eq hΨ' hq _ _ hm'] at key
    let t' := Function.update t j (t j - g.degree)
    let μ' := Function.update μ j (a + g.cod + b)
    simp only [Functor.map_comp, Functor.map_smul, Linear.comp_smul, Linear.smul_comp,
      Category.assoc, smul_smul] at key ⊢
    by_cases hX : Ind.yoneda.map (S.fwd t μ m) ≫
        Ind.yoneda.map (((insertPowers i Φ').obj (strandPower k (m + w μ))).map
          ((otherPlaces _ i).map (tupleGen g t μ j a b hn))) ≫
        otherStage (i := i) hΨ' hq t' μ' (m + w μ) hm' = 0
    · refine ⟨S.δ (m % 2) j μ, fun _ => rfl, ?_⟩
      rw [key, hX, smul_zero, smul_zero, smul_zero]
    · refine ⟨C t' μ' m * c * (C t μ m)⁻¹, fun hg => ?_, ?_⟩
      · subst hg
        have eσ := S.σ_eq_of_dot hΦ t μ j a b hn _ hh m
          (by rw [halfCocone_eq hΨ' hq _ _ hm', Functor.map_comp, Category.assoc]; exact hX)
        have eC : C t' μ' m = C t μ m := by
          have r := stepUnit_eq_mul_of_eq m eσ
          have hk := hK (m % 2, t', μ') (m % 2, t, μ) _ (m / 2) fun l hl => by
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
            rw [show m % 2 + 2 * (m / 2 + d) = m + 2 * d by omega]
            exact r d
          simp only [C, t', μ'] at hk ⊢
          rw [hk, mul_inv, mul_inv, inv_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
        rw [eC, hcd rfl, mul_comm (C t μ m), mul_inv_cancel_right]
      · rw [key, smul_smul]
        congr 1
        push_cast
        rw [mul_assoc (_ * (c : k)), inv_mul_cancel₀ (Units.ne_zero _), mul_one]

end BandSlides

end FoamCat
