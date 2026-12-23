/-
A category of summands of powers in which lower powers leave scalars has the fusion rule of one
row.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.RankOne
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.RowChain

/-!
# The fusion rule of one row from scalar tops

Let every simple object be a summand of a power of `X`, let tangles span, and let every
endomorphism of a power be a scalar on the morphisms that all maps to lower powers kill (this is
the Temperley–Lieb case). The simple objects are then classified by the first power they occur in.

* `TubaWenzl.IsScalarTop`: the hypothesis on the endomorphisms.
* `TubaWenzl.IsScalarTop.exists_isRowChain`: with finitely many simple classes there is at most one
  new simple object in every power, and either `X ⊗ X ≅ 𝟙` or the fusion rule is that of one row.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat KazhdanWenzl Module
open BraidRep (tensorPow)

namespace TubaWenzl

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

variable (k) in
/-- Every endomorphism of a power of `X` is a scalar on the morphisms into it that all morphisms
to lower powers kill. -/
def IsScalarTop (X : C) : Prop :=
  ∀ n (f : tensorPow X n ⟶ tensorPow X n), ∃ c : k, ∀ (W : C) (ι : W ⟶ tensorPow X n),
    (∀ m < n, ∀ g : tensorPow X n ⟶ tensorPow X m, ι ≫ g = 0) → ι ≫ f = c • ι

/-- A simple object whose first power of `X` is the `n`th. -/
def IsFirstPower (X Z : C) (n : ℕ) : Prop :=
  Simple Z ∧ (∃ f : Z ⟶ tensorPow X n, f ≠ 0) ∧ ∀ m < n, ∀ f : Z ⟶ tensorPow X m, f = 0

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsSemisimple C]

omit [Field k] [Linear k C] [MonoidalLinear k C] in
/-- A nonzero morphism into `X ⊗ A` lands in `X ⊗ Q` for a simple summand `Q` of `A`. -/
theorem exists_simple_factor_whiskerLeft {X A Z : C} (f : Z ⟶ X ⊗ A) (hf : f ≠ 0) :
    ∃ (Q : C) (u : Q ⟶ A) (v : A ⟶ Q) (g : Z ⟶ X ⊗ Q), Simple Q ∧ u ≫ v = 𝟙 Q ∧ g ≠ 0 := by
  obtain ⟨l, Q, b, hQ, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject A
  obtain ⟨i, hi⟩ : ∃ i, f ≫ X ◁ (e.hom ≫ b.π i) ≠ 0 := by
    by_contra hne
    push Not at hne
    refine hf ?_
    calc f = f ≫ X ◁ (e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv) := by
          rw [IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id, whiskerLeft_id,
            Category.comp_id]
      _ = ∑ i, (f ≫ X ◁ (e.hom ≫ b.π i)) ≫ X ◁ (b.ι i ≫ e.inv) := by
          simp only [Preadditive.sum_comp, Preadditive.comp_sum, whiskerLeft_sum, whiskerLeft_comp,
            Category.assoc]
      _ = 0 := Finset.sum_eq_zero fun i _ => by rw [hne i, zero_comp]
  refine ⟨Q i, b.ι i ≫ e.inv, e.hom ≫ b.π i, f ≫ X ◁ (e.hom ≫ b.π i), hQ i, ?_, hi⟩
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  exact bicone_ι_π_self b i

variable {X : C}

omit [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSemisimple C] in
/-- A nonzero morphism into `X ⊗ Q` stays nonzero in `X ⊗ A` along a section `Q ⟶ A`. -/
theorem exists_ne_zero_succ {Q A Z : C} (u : Q ⟶ A) (v : A ⟶ Q) (huv : u ≫ v = 𝟙 Q)
    (g : Z ⟶ X ⊗ Q) (hg : g ≠ 0) : g ≫ X ◁ u ≠ 0 := fun h0 => hg <| by
  rw [← Category.comp_id g, ← whiskerLeft_id, ← huv, whiskerLeft_comp, ← Category.assoc, h0,
    zero_comp]

variable [IsAlgClosed k] [IsTensor k C]

variable (k) in
omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsAlgClosed k] in
include k in
/-- A nonzero morphism out of a simple object has a left inverse. -/
theorem exists_retraction_of_ne_zero {Q A : C} (hQ : Simple Q) {u : Q ⟶ A} (hu : u ≠ 0) :
    ∃ v : A ⟶ Q, u ≫ v = 𝟙 Q := by
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨g, hg⟩ := exists_comp_ne_zero k u hu
  have := isIso_of_hom_simple hg
  exact ⟨g ≫ inv (u ≫ g), by rw [← Category.assoc, IsIso.hom_inv_id]⟩

namespace IsScalarTop

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsAlgClosed k] in
/-- The morphisms from simple objects of the first power `n` into that power factor through any
one of them. -/
theorem exists_factor (h : IsScalarTop k X) {n : ℕ} {Z Z' : C} (hZ : IsFirstPower X Z n)
    (hZ' : IsFirstPower X Z' n) {ι' : Z' ⟶ tensorPow X n} (hι' : ι' ≠ 0)
    (ι : Z ⟶ tensorPow X n) : ∃ φ : Z ⟶ Z', φ ≫ ι' = ι := by
  obtain ⟨v, hv⟩ := exists_retraction_of_ne_zero k hZ'.1 hι'
  obtain ⟨c, hc⟩ := h n (v ≫ ι')
  have hkill : ∀ {W : C}, IsFirstPower X W n → ∀ (j : W ⟶ tensorPow X n) (m : ℕ), m < n →
      ∀ g : tensorPow X n ⟶ tensorPow X m, j ≫ g = 0 := fun hW j m hm g => hW.2.2 m hm _
  have h1 : ι' = c • ι' := by
    rw [← hc Z' ι' (fun m hm g => hkill hZ' ι' m hm g), ← Category.assoc, hv, Category.id_comp]
  have hc1 : c = 1 := (smul_left_injective k hι' (by simpa using h1)).symm
  refine ⟨ι ≫ v, ?_⟩
  rw [Category.assoc, hc Z ι (fun m hm g => hkill hZ ι m hm g), hc1, one_smul]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsAlgClosed k] in
/-- At most one new simple object in each power. -/
theorem nonempty_iso (h : IsScalarTop k X) {n : ℕ} {Z Z' : C} (hZ : IsFirstPower X Z n)
    (hZ' : IsFirstPower X Z' n) : Nonempty (Z ≅ Z') := by
  have := IsLocallyFinite.hasKernels k C
  have := hZ.1
  have := hZ'.1
  obtain ⟨ι, hι⟩ := hZ.2.1
  obtain ⟨ι', hι'⟩ := hZ'.2.1
  obtain ⟨φ, hφ⟩ := h.exists_factor hZ hZ' hι' ι
  have : φ ≠ 0 := fun h0 => hι (by rw [← hφ, h0, zero_comp])
  have := isIso_of_hom_simple this
  exact ⟨asIso φ⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The new simple object occurs once. -/
theorem finrank_hom_eq_one (h : IsScalarTop k X) {n : ℕ} {Z : C} (hZ : IsFirstPower X Z n) :
    finrank k (Z ⟶ tensorPow X n) = 1 := by
  have := IsLocallyFinite.hasKernels k C
  have := hZ.1
  have : FiniteDimensional k (Z ⟶ Z) := IsLocallyFinite.finite_hom (k := k) Z Z
  obtain ⟨ι, hι⟩ := hZ.2.1
  refine finrank_eq_one ι hι fun j => ?_
  obtain ⟨φ, hφ⟩ := h.exists_factor hZ hZ hι j
  obtain ⟨c, rfl⟩ := FSymbol.exists_eq_smul_id_of_simple (k := k) Z φ
  exact ⟨c, by rw [← hφ, Linear.smul_comp, Category.id_comp]⟩

end IsScalarTop

section

variable (hpar : ∀ n m, ¬ n ≡ m [MOD 2] → ∀ f : tensorPow X n ⟶ tensorPow X m, f = 0)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsAlgClosed k] in
include hpar k in
/-- The powers in which a simple object occurs have the parity of the first. -/
theorem modEq_of_ne_zero {Z : C} {n m : ℕ} (hZ : IsFirstPower X Z n) {f : Z ⟶ tensorPow X m}
    (hf : f ≠ 0) : n ≡ m [MOD 2] := by
  obtain ⟨ι, hι⟩ := hZ.2.1
  obtain ⟨v, hv⟩ := exists_retraction_of_ne_zero k hZ.1 hι
  by_contra hne
  refine hf ?_
  rw [← Category.id_comp f, ← hv, Category.assoc, hpar n m hne (v ≫ f), comp_zero]

end

omit [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSemisimple C]
  [IsAlgClosed k] [IsTensor k C] in
/-- A simple object in some power has a first power. -/
theorem exists_isFirstPower {Z : C} (hZ : Simple Z) {m : ℕ} {f : Z ⟶ tensorPow X m} (hf : f ≠ 0) :
    ∃ n ≤ m, IsFirstPower X Z n := by
  classical
  have hex : ∃ n, ∃ f : Z ⟶ tensorPow X n, f ≠ 0 := ⟨m, f, hf⟩
  refine ⟨Nat.find hex, Nat.find_min' hex ⟨f, hf⟩, hZ, Nat.find_spec hex, fun i hi g => ?_⟩
  by_contra hg
  exact Nat.find_min hex hi ⟨g, hg⟩

namespace IsScalarTop

omit [MonoidalLinear k C] [IsAlgClosed k] in
include k in
/-- Above a power without a new simple object there is none. -/
theorem isFirstPower_lt_of_gap {n : ℕ} (hn : ∀ Z : C, ¬ IsFirstPower X Z n) :
    ∀ (m : ℕ) (Z : C), Simple Z → ∀ f : Z ⟶ tensorPow X m, f ≠ 0 →
      ∃ i, i < n ∧ IsFirstPower X Z i := by
  intro m
  induction m with
  | zero =>
    intro Z hZ f hf
    obtain ⟨i, hi, hZi⟩ := exists_isFirstPower hZ hf
    obtain rfl : i = 0 := by omega
    exact ⟨0, Nat.pos_of_ne_zero fun h0 => hn Z (h0 ▸ hZi), hZi⟩
  | succ m ih =>
    intro Z hZ f hf
    obtain ⟨Q, u, v, g, hQ, huv, hg⟩ := exists_simple_factor_whiskerLeft f hf
    have hu : u ≠ 0 := fun h0 => id_nonzero Q (by rw [← huv, h0, zero_comp])
    obtain ⟨i, hi, hQi⟩ := ih Q hQ u hu
    obtain ⟨w, hw⟩ := hQi.2.1
    obtain ⟨w', hw'⟩ := exists_retraction_of_ne_zero k hQ hw
    obtain ⟨i', hi', hZi⟩ :=
      exists_isFirstPower (X := X) (m := i + 1) hZ (exists_ne_zero_succ w w' hw' g hg)
    exact ⟨i', lt_of_le_of_ne (by omega) fun e => hn Z (e ▸ hZi), hZi⟩

variable [BraidedCategory C]

include k in
/-- **The chain.** If every simple object lies in a power of `X`, there are finitely many classes,
lower powers leave scalars and `X` has a pairing with a nonzero loop, then `X ⊗ X ≅ 𝟙` with two
simple objects or the category has the fusion rule of one row. -/
theorem exists_isRowChain (h : IsScalarTop k X) (p : ExactPairing X X) {d : k}
    (hd : p.coevaluation' ≫ p.evaluation' = d • 𝟙 (𝟙_ C)) (hd0 : d ≠ 0)
    (hpar : ∀ n m, ¬ n ≡ m [MOD 2] → ∀ f : tensorPow X n ⟶ tensorPow X m, f = 0)
    (hret : ∀ Z : C, Simple Z → ∃ n, ∃ f : Z ⟶ tensorPow X n, f ≠ 0)
    (hfin : (GrothendieckRing.simpleClasses C).Finite) :
    Nonempty (X ⊗ X ≅ 𝟙_ C) ∨
      ∃ (S : ℕ → C) (M : ℕ), IsRowChain S M ∧ Nonempty (S 1 ≅ X) := by
  classical
  let := p
  have := IsLocallyFinite.hasKernels k C
  have : ∀ A B : C, FiniteDimensional k (A ⟶ B) := fun A B =>
    IsLocallyFinite.finite_hom (k := k) A B
  have h1 : Simple (𝟙_ C) := TensorCat.simple_unit k
  -- the first power of a simple object is unique and all powers below a used one are used
  have huniq : ∀ {Z Z' : C} {n n' : ℕ}, IsFirstPower X Z n → IsFirstPower X Z' n' →
      Nonempty (Z ≅ Z') → n = n' := by
    rintro Z Z' n n' hZ hZ' ⟨e⟩
    obtain ⟨f, hf⟩ := hZ.2.1
    obtain ⟨f', hf'⟩ := hZ'.2.1
    rcases lt_trichotomy n n' with hlt | heq | hgt
    · exact absurd (hZ'.2.2 n hlt (e.inv ≫ f)) fun h0 => hf (by
        rw [← e.hom_inv_id_assoc f, h0, comp_zero])
    · exact heq
    · exact absurd (hZ.2.2 n' hgt (e.hom ≫ f')) fun h0 => hf' (by
        rw [← e.inv_hom_id_assoc f', h0, comp_zero])
  have hdown : ∀ {n m : ℕ} {Z : C}, IsFirstPower X Z m → n ≤ m → ∃ Z', IsFirstPower X Z' n := by
    intro n m Z hZ hnm
    by_contra hne
    obtain ⟨f, hf⟩ := hZ.2.1
    obtain ⟨i, hi, hZi⟩ := isFirstPower_lt_of_gap (k := k) (fun Z' hZ' => hne ⟨Z', hZ'⟩) m Z hZ.1 f hf
    have := huniq hZ hZi ⟨Iso.refl _⟩
    omega
  let U : Set ℕ := {n | ∃ Z, IsFirstPower X Z n}
  have hU : U.Finite := by
    refine Set.Finite.of_finite_image (f := fun n =>
      if hn : n ∈ U then (GrothendieckRing.mk hn.choose : GrothendieckRing C) else 0)
      (hfin.subset ?_) ?_
    · rintro _ ⟨n, hn, rfl⟩
      simp only [dif_pos hn]
      exact ⟨_, hn.choose_spec.1, rfl⟩
    · intro n hn n' hn' e
      simp only [dif_pos hn, dif_pos hn'] at e
      exact huniq hn.choose_spec hn'.choose_spec (GrothendieckRing.nonempty_iso_of_mk_eq k e)
  have h0 : IsFirstPower X (𝟙_ C) 0 := ⟨h1, ⟨𝟙 _, id_nonzero _⟩, fun m hm => absurd hm (by omega)⟩
  obtain ⟨M, hM, hMmax⟩ := hU.exists_maximalFor id U ⟨0, _, h0⟩
  have hle : ∀ {n : ℕ} {Z : C}, IsFirstPower X Z n → n ≤ M := fun {n Z} hZ => by
    by_contra hlt
    exact hlt (hMmax ⟨Z, hZ⟩ (by show M ≤ n; omega))
  have hex : ∀ j, ∃ Z : C, j ≤ M → IsFirstPower X Z j := fun j =>
    if hj : j ≤ M then ⟨_, fun _ => (hdown hM.choose_spec hj).choose_spec⟩
    else ⟨𝟙_ C, fun h' => absurd h' hj⟩
  choose S hS using hex
  -- every simple object is one of them
  have hall : ∀ Y : C, Simple Y → ∃ j ≤ M, Nonempty (Y ≅ S j) := fun Y hY => by
    obtain ⟨n, f, hf⟩ := hret Y hY
    obtain ⟨j, -, hYj⟩ := exists_isFirstPower hY hf
    exact ⟨j, hle hYj, h.nonempty_iso hYj (hS j (hle hYj))⟩
  have hS0 : Nonempty (S 0 ≅ 𝟙_ C) := h.nonempty_iso (hS 0 (Nat.zero_le M)) h0
  -- `X` is the first new object
  have hX1 : ∀ (Z : C) (q : Z ⟶ tensorPow X 1), Simple Z → q ≠ 0 → IsFirstPower X Z 1 := by
    intro Z q hZ hq
    obtain ⟨i, hi, hZi⟩ := exists_isFirstPower hZ hq
    have := modEq_of_ne_zero (k := k) hpar hZi hq
    rw [Nat.ModEq] at this
    obtain rfl : i = 1 := by omega
    exact hZi
  have hM1 : 1 ≤ M := by
    have hid : 𝟙 (tensorPow X 1) ≠ 0 := fun h0' => id_nonzero (𝟙_ C) <| by
      have hz : IsZero (tensorPow X 1) := (IsZero.iff_id_eq_zero _).2 h0'
      have hzX : 𝟙 X = 0 := (IsZero.iff_id_eq_zero _).1 (hz.of_iso (ρ_ X).symm)
      have : (d • 𝟙 (𝟙_ C)) = 0 := by
        rw [← hd, show p.coevaluation' = p.coevaluation' ≫ (𝟙 X ▷ X) by simp, hzX,
          MonoidalPreadditive.zero_whiskerRight, comp_zero, zero_comp]
      exact (smul_eq_zero.1 this).resolve_left hd0
    obtain ⟨l, Q, b, hQ, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject (tensorPow X 1)
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · exfalso
      apply hid
      have e1 := IsBilimit.total hb
      rw [Finset.univ_eq_empty, Finset.sum_empty] at e1
      rw [← e.hom_inv_id, ← Category.id_comp e.inv, ← e1, zero_comp, comp_zero]
    · refine hle (hX1 (Q ⟨0, hl⟩) (b.ι ⟨0, hl⟩ ≫ e.inv) (hQ _) fun h0' => ?_)
      have := hQ ⟨0, hl⟩
      refine id_nonzero (Q ⟨0, hl⟩) ?_
      rw [← bicone_ι_π_self b ⟨0, hl⟩, show b.ι ⟨0, hl⟩ = 0 by
        rwa [← cancel_mono e.inv, zero_comp], zero_comp]
  obtain ⟨e1⟩ : Nonempty (S 1 ≅ X) := by
    obtain ⟨ι, hι⟩ := (hS 1 hM1).2.1
    obtain ⟨v, hv⟩ := exists_retraction_of_ne_zero k (hS 1 hM1).1 hι
    obtain ⟨l, Q, b, hQ, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject (tensorPow X 1)
    have hfix : v ≫ ι = 𝟙 _ := by
      calc v ≫ ι = e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv ≫ v ≫ ι := by
            rw [IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id_assoc]
        _ = e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv := by
            simp only [Preadditive.sum_comp, Preadditive.comp_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Category.assoc]
            rcases eq_or_ne (b.ι i ≫ e.inv) 0 with hq | hq
            · rw [reassoc_of% hq, hq]
              simp only [zero_comp, comp_zero]
            · obtain ⟨φ, hφ⟩ :=
                h.exists_factor (hX1 (Q i) _ (hQ i) hq) (hS 1 hM1) hι (b.ι i ≫ e.inv)
              rw [← reassoc_of% hφ, reassoc_of% hv, hφ]
        _ = 𝟙 _ := by rw [IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id]
    exact ⟨(⟨ι, v, hv, hfix⟩ : S 1 ≅ tensorPow X 1) ≪≫ ρ_ X⟩
  -- multiplicities
  let N : ℕ → ℕ → ℕ := fun l j => finrank k (S l ⟶ X ⊗ S j)
  have hsymm : ∀ l j, N l j = N j l := fun l j =>
    ((Semisimple.tensorLeftHomLinearEquiv (k := k) (S l) X X (S j)).finrank_eq.symm).trans
      (finrank_hom_symm k _ _)
  have hzero : ∀ l ≤ M, ∀ j ≤ M, N l j ≠ 0 → l = j + 1 ∨ j = l + 1 := by
    have key : ∀ l ≤ M, ∀ j ≤ M, N l j ≠ 0 → l ≤ j + 1 ∧ l ≡ j + 1 [MOD 2] := by
      intro l hl j hj hne
      obtain ⟨g, hg⟩ := finrank_pos_iff_exists_ne_zero.1 (Nat.pos_of_ne_zero hne)
      obtain ⟨w, hw⟩ := (hS j hj).2.1
      obtain ⟨w', hw'⟩ := exists_retraction_of_ne_zero k (hS j hj).1 hw
      have hnz := exists_ne_zero_succ w w' hw' g hg
      refine ⟨?_, modEq_of_ne_zero (k := k) (m := j + 1) hpar (hS l hl) hnz⟩
      by_contra hlt
      exact hnz ((hS l hl).2.2 (j + 1) (by omega) _)
    intro l hl j hj hne
    obtain ⟨h3, h4⟩ := key l hl j hj hne
    obtain ⟨h5, -⟩ := key j hj l hl (hsymm l j ▸ hne)
    rw [Nat.ModEq] at h4
    omega
  have hone : ∀ j, j + 1 ≤ M → N (j + 1) j = 1 := by
    intro j hj
    obtain ⟨w, hw⟩ := (hS j (by omega)).2.1
    obtain ⟨w', hw'⟩ := exists_retraction_of_ne_zero k (hS j (by omega)).1 hw
    refine le_antisymm ?_ (Nat.pos_of_ne_zero ?_)
    · refine (LinearMap.finrank_le_finrank_of_injective
        (f := Linear.rightComp k (S (j + 1)) (X ◁ w)) fun a b e => ?_).trans
        (h.finrank_hom_eq_one (hS (j + 1) hj)).le
      have e' : a ≫ X ◁ w = b ≫ X ◁ w := e
      have e'' := congrArg (· ≫ X ◁ w') e'
      simpa [← whiskerLeft_comp, hw'] using e''
    · obtain ⟨f, hf⟩ := (hS (j + 1) hj).2.1
      obtain ⟨Q, u, v, g, hQ, huv, hg⟩ := exists_simple_factor_whiskerLeft f hf
      have hu : u ≠ 0 := fun h0' => id_nonzero Q (by rw [← huv, h0', zero_comp])
      obtain ⟨i, hi, hQi⟩ := exists_isFirstPower hQ hu
      obtain ⟨φ⟩ := h.nonempty_iso hQi (hS i (by omega))
      have hne : N (j + 1) i ≠ 0 := fun h0' => hg <| by
        have := finrank_zero_iff_forall_zero.1 h0' (g ≫ X ◁ φ.hom)
        rwa [← cancel_mono (X ◁ φ.hom), zero_comp]
      rcases hzero (j + 1) hj i (by omega) hne with e | e
      · obtain rfl : i = j := by omega
        exact hne
      · omega
  have hN : ∀ l ≤ M, ∀ j ≤ M, N l j = if l = j + 1 ∨ j = l + 1 then 1 else 0 := by
    intro l hl j hj
    split_ifs with hlj
    · rcases hlj with rfl | rfl
      · exact hone j hl
      · rw [hsymm]; exact hone l hj
    · by_contra hne
      exact hlj (hzero l hl j hj hne)
  -- classes
  have hcls : ∀ j ≤ M, (GrothendieckRing.mk (S j ⊗ S 1) : GrothendieckRing C) =
      ∑ l ∈ Finset.range (M + 1), N l j • GrothendieckRing.mk (S l) := by
    intro j hj
    rw [GrothendieckRing.mk_eq_of_iso
      ((S j ◁ᵢ e1) ≪≫ β_ (S j) X : S j ⊗ S 1 ≅ X ⊗ S j)]
    have := IsLocallyFinite.hasFiniteBiproducts k C
    obtain ⟨n, Q, b, hQ, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject (X ⊗ S j)
    choose f hf hfe using fun i => hall (Q i) (hQ i)
    have hcount : ∀ l ≤ M, N l j = (Finset.univ.filter fun i => f i = l).card := fun l hl => by
      obtain ⟨m, hm⟩ := GrothendieckRing.exists_addMonoidHom_finrank_hom k (S l)
      have e2 := congrArg m (show (GrothendieckRing.mk (X ⊗ S j) : GrothendieckRing C) =
        ∑ i, GrothendieckRing.mk (Q i) by
          rw [GrothendieckRing.mk_eq_of_iso e, GrothendieckRing.mk_eq_sum_of_bicone b hb])
      rw [hm, map_sum] at e2
      have e3 : ∀ i, m (GrothendieckRing.mk (Q i)) = if f i = l then 1 else 0 := fun i => by
        rw [GrothendieckRing.mk_eq_of_iso (hfe i).some, hm]
        have := (hS l hl).1
        have := (hS (f i) (hf i)).1
        split_ifs with hil
        · rw [hil, finrank_end_simple k (S l), Nat.cast_one]
        · rw [finrank_hom_simple_eq_zero k ⟨fun φ => hil
            (huniq (hS (f i) (hf i)) (hS l hl) ⟨φ.symm⟩)⟩, Nat.cast_zero]
      simp only [e3, Finset.sum_boole] at e2
      exact_mod_cast e2
    rw [GrothendieckRing.mk_eq_of_iso e, GrothendieckRing.mk_eq_sum_of_bicone b hb,
      ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (M + 1)) (g := f)
        (fun i _ => Finset.mem_range.2 (Nat.lt_succ_of_le (hf i)))]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hcount l (Nat.le_of_lt_succ (Finset.mem_range.1 hl)), ← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi => by
      rw [GrothendieckRing.mk_eq_of_iso (hfe i).some, (Finset.mem_filter.1 hi).2]
  by_cases hM2 : M = 1
  · subst hM2
    refine Or.inl ?_
    have e := hcls 1 le_rfl
    rw [Finset.sum_range_succ, Finset.sum_range_one, hN 0 (by omega) 1 le_rfl,
      hN 1 le_rfl 1 le_rfl, if_pos (by omega), if_neg (by omega), one_smul, zero_smul,
      add_zero] at e
    exact ⟨(e1.symm ⊗ᵢ e1.symm) ≪≫ (GrothendieckRing.nonempty_iso_of_mk_eq k e).some ≪≫ hS0.some⟩
  · refine Or.inr ⟨S, M, ⟨by omega, hS0, fun j hj => (hS j hj).1,
      fun i hi j hj e => huniq (hS i hi) (hS j hj) e, hall, fun j hj => ?_, fun j hj => ?_⟩, ⟨e1⟩⟩
    · rw [hcls (j + 1) (by omega),
        Finset.sum_eq_add_of_mem j (j + 2) (Finset.mem_range.2 (by omega))
          (Finset.mem_range.2 (by omega)) (by omega)
          (fun l hl hne => by
            rw [hN l (Nat.le_of_lt_succ (Finset.mem_range.1 hl)) (j + 1) (by omega),
              if_neg (by omega), zero_smul]),
        hN j (by omega) (j + 1) (by omega), hN (j + 2) hj (j + 1) (by omega), if_pos (by omega),
        if_pos (by omega), one_smul, one_smul]
    · rw [hcls M le_rfl, Finset.sum_eq_single_of_mem j (Finset.mem_range.2 (by omega))
        (fun l hl hne => by
          rw [hN l (Nat.le_of_lt_succ (Finset.mem_range.1 hl)) M le_rfl, if_neg (by
            have := Finset.mem_range.1 hl; omega), zero_smul]),
        hN j (by omega) M le_rfl, if_pos (by omega), one_smul]

end IsScalarTop

end TubaWenzl
