/-
Categories with the fusion rule of one row: multiplicities and spanning by tangles.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.Bracket
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.TangleSpan
import Canon.Lemmas.KazhdanWenzl.BCD.HomCount
import Canon.Lemmas.TensorCat.UnitEndTrace.Simple

/-!
# The fusion rule of one row

Let `S 0 ≅ 𝟙`, …, `S M` be the simple objects of a semisimple braided tensor category, `2 ≤ M`,
with `S j ⊗ S 1 = S (j - 1) + S (j + 1)`, the last term absent for `j = M`. These are the fusion
rules of the categories of `Sp(2)` at a root of unity.

* `TubaWenzl.IsRowChain`: this hypothesis.
* `TubaWenzl.IsRowChain.exists_pairing`: `X = S 1` is dual to itself with a nonzero loop value and
  the braiding `a + a⁻¹ e`.
* `TubaWenzl.IsRowChain.span_eq_top`: tangles span the morphisms between the powers of `X`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat KazhdanWenzl Module
open BraidRep (tensorPow)

namespace TubaWenzl

universe w v u

/-- A morphism out of `X ⊗ A` is bent from one out of `A`. -/
theorem eq_bend_down {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}
    (p : ExactPairing X X) {A B : C} (g : X ⊗ A ⟶ B) :
    g = X ◁ ((λ_ A).inv ≫ p.coevaluation' ▷ A ≫ (α_ X X A).hom ≫ X ◁ g) ≫
      (α_ X X B).inv ≫ p.evaluation' ▷ B ≫ (λ_ B).hom := by
  symm
  let := p
  calc X ◁ ((λ_ A).inv ≫ η_ X X ▷ A ≫ (α_ X X A).hom ≫ X ◁ g) ≫
        (α_ X X B).inv ≫ ε_ X X ▷ B ≫ (λ_ B).hom
      = 𝟙 _ ⊗≫ (X ◁ η_ X X) ▷ A ⊗≫ ((X ⊗ X) ◁ g ≫ ε_ X X ▷ B) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ η_ X X) ▷ A ⊗≫ (ε_ X X ▷ (X ⊗ A) ≫ 𝟙_ C ◁ g) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (X ◁ η_ X X ≫ (α_ X X X).inv ≫ ε_ X X ▷ X) ▷ A ⊗≫ g ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((ρ_ X).hom ≫ (λ_ X).inv) ▷ A ⊗≫ g ⊗≫ 𝟙 _ := by
        rw [ExactPairing.coevaluation_evaluation]
    _ = g := by monoidal

/-- A morphism into `X ⊗ A` is bent from one into `A`. -/
theorem eq_bend_up {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}
    (p : ExactPairing X X) {A B : C} (g : B ⟶ X ⊗ A) :
    g = ((λ_ B).inv ≫ p.coevaluation' ▷ B ≫ (α_ X X B).hom) ≫
      X ◁ (X ◁ g ≫ (α_ X X A).inv ≫ p.evaluation' ▷ A ≫ (λ_ A).hom) := by
  symm
  let := p
  calc ((λ_ B).inv ≫ η_ X X ▷ B ≫ (α_ X X B).hom) ≫
        X ◁ (X ◁ g ≫ (α_ X X A).inv ≫ ε_ X X ▷ A ≫ (λ_ A).hom)
      = 𝟙 _ ⊗≫ (η_ X X ▷ B ≫ (X ⊗ X) ◁ g) ⊗≫ (X ◁ ε_ X X) ▷ A ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ g ≫ η_ X X ▷ (X ⊗ A)) ⊗≫ (X ◁ ε_ X X) ▷ A ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ g ⊗≫ (η_ X X ▷ X ≫ (α_ X X X).hom ≫ X ◁ ε_ X X) ▷ A ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ g ⊗≫ ((λ_ X).hom ≫ (ρ_ X).inv) ▷ A ⊗≫ 𝟙 _ := by
        rw [ExactPairing.evaluation_coevaluation]
    _ = g := by monoidal

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The objects `S 0 ≅ 𝟙`, …, `S M`, `2 ≤ M`, are the simple objects, with the fusion rule of one
row for the product with `S 1`. -/
structure IsRowChain (S : ℕ → C) (M : ℕ) : Prop where
  two_le : 2 ≤ M
  unit : Nonempty (S 0 ≅ 𝟙_ C)
  simple : ∀ j ≤ M, Simple (S j)
  eq_of_iso : ∀ i ≤ M, ∀ j ≤ M, Nonempty (S i ≅ S j) → i = j
  exists_iso : ∀ Y : C, Simple Y → ∃ j ≤ M, Nonempty (Y ≅ S j)
  mk_mul : ∀ j, j + 2 ≤ M → (GrothendieckRing.mk (S (j + 1) ⊗ S 1) : GrothendieckRing C) =
    GrothendieckRing.mk (S j) + GrothendieckRing.mk (S (j + 2))
  mk_mul_last : ∀ j, j + 1 = M →
    (GrothendieckRing.mk (S M ⊗ S 1) : GrothendieckRing C) = GrothendieckRing.mk (S j)

namespace IsRowChain

variable [IsAlgClosed k] [IsTensor k C] [IsSemisimple C] {S : ℕ → C} {M : ℕ}

omit [IsSemisimple C] in
include k in
/-- The dimensions of the morphism spaces between the simple objects. -/
theorem finrank_hom (h : IsRowChain S M) {i j : ℕ} (hi : i ≤ M) (hj : j ≤ M) :
    finrank k (S i ⟶ S j) = if i = j then 1 else 0 := by
  have := h.simple i hi
  have := h.simple j hj
  split_ifs with e
  · subst e; exact finrank_end_simple k _
  · exact finrank_hom_simple_eq_zero k ⟨fun f => e (h.eq_of_iso i hi j hj ⟨f⟩)⟩

omit [IsAlgClosed k] in
include k in
/-- The multiplicities in a product with `S 1`, seen from any object. -/
theorem finrank_hom_mul (h : IsRowChain S M) (T : C) {j : ℕ} (hj : j ≤ M) :
    finrank k (T ⟶ S j ⊗ S 1) = (if j = 0 then 0 else finrank k (T ⟶ S (j - 1))) +
      if j = M then 0 else finrank k (T ⟶ S (j + 1)) := by
  obtain ⟨m, hm⟩ := GrothendieckRing.exists_addMonoidHom_finrank_hom k T
  have h2 := h.two_le
  rcases j with _ | j
  · obtain ⟨e⟩ := h.unit
    rw [if_pos rfl, if_neg (by omega), zero_add]
    exact (Linear.homCongr k (Iso.refl T) (whiskerRightIso e (S 1) ≪≫ λ_ _)).finrank_eq
  · rw [if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel]
    by_cases hM : j + 1 = M
    · have e := congrArg m (h.mk_mul_last j hM)
      rw [hm, hm, ← hM] at e
      rw [if_pos hM, add_zero]
      exact_mod_cast e
    · have e := congrArg m (h.mk_mul j (by omega))
      rw [map_add, hm, hm, hm] at e
      rw [if_neg hM]
      exact_mod_cast e

include k in
/-- `S 1` is dual to itself. -/
theorem nonempty_exactPairing (h : IsRowChain S M) : Nonempty (ExactPairing (S 1) (S 1)) := by
  have h2 := h.two_le
  have := h.simple 1 (by omega)
  have := IsLocallyFinite.finite_hom (k := k) (𝟙_ C) (S 1 ⊗ S 1)
  obtain ⟨e⟩ := h.unit
  refine nonempty_exactPairing_of_hom k
    ((finrank_pos_iff_exists_ne_zero (R := k)).1 ?_)
  rw [(Linear.homCongr k e.symm (Iso.refl (S 1 ⊗ S 1))).finrank_eq,
    h.finrank_hom_mul (k := k) (S 0) (by omega), if_neg one_ne_zero,
    h.finrank_hom (k := k) (Nat.zero_le _) (Nat.zero_le _), if_pos rfl]
  omega

variable [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

include k in
/-- The multiplicities of the simple objects in the powers of `S 1`: the recursion. -/
theorem finrank_hom_tensorPow_succ (h : IsRowChain S M) (n : ℕ) {i : ℕ} (hi : i ≤ M) :
    finrank k (S i ⟶ tensorPow (S 1) (n + 1)) =
      (if i = 0 then 0 else finrank k (S (i - 1) ⟶ tensorPow (S 1) n)) +
        if i = M then 0 else finrank k (S (i + 1) ⟶ tensorPow (S 1) n) := by
  obtain ⟨p⟩ := h.nonempty_exactPairing (k := k)
  let := p
  calc finrank k (S i ⟶ tensorPow (S 1) (n + 1))
      = finrank k (S 1 ⊗ S i ⟶ tensorPow (S 1) n) :=
        (Semisimple.tensorLeftHomLinearEquiv (k := k) (S i) (S 1) (S 1)
          (tensorPow (S 1) n)).finrank_eq.symm
    _ = finrank k (tensorPow (S 1) n ⟶ S i ⊗ S 1) := by
        rw [(Linear.homCongr k (β_ (S 1) (S i)) (Iso.refl (tensorPow (S 1) n))).finrank_eq]
        exact finrank_hom_symm k _ _
    _ = _ := by
        rw [h.finrank_hom_mul (k := k) _ hi, finrank_hom_symm k (tensorPow (S 1) n) (S (i - 1)),
          finrank_hom_symm k (tensorPow (S 1) n) (S (i + 1))]

include k in
/-- The simple objects in the `n`th power: those of the parity of `n` below it, and `S n` once. -/
theorem finrank_hom_tensorPow (h : IsRowChain S M) : ∀ (n i : ℕ), i ≤ M →
    (finrank k (S i ⟶ tensorPow (S 1) n) ≠ 0 → i ≤ n ∧ i ≡ n [MOD 2]) ∧
      (i = n → finrank k (S i ⟶ tensorPow (S 1) n) = 1)
  | 0, i, hi => by
    have e : finrank k (S i ⟶ tensorPow (S 1) 0) = finrank k (S i ⟶ S 0) :=
      (Linear.homCongr k (Iso.refl _) h.unit.some.symm).finrank_eq
    rw [e, h.finrank_hom (k := k) hi (Nat.zero_le M)]
    split_ifs with hi0
    · subst hi0; exact ⟨fun _ => ⟨le_rfl, rfl⟩, fun _ => rfl⟩
    · exact ⟨fun h0 => absurd rfl h0, fun e => absurd e hi0⟩
  | n + 1, i, hi => by
    rw [h.finrank_hom_tensorPow_succ (k := k) n hi]
    refine ⟨fun hne => ?_, ?_⟩
    · by_cases ha : i ≠ 0 ∧ finrank k (S (i - 1) ⟶ tensorPow (S 1) n) ≠ 0
      · obtain ⟨h1, h2⟩ := (finrank_hom_tensorPow h n (i - 1) (by omega)).1 ha.2
        rw [Nat.ModEq] at h2 ⊢
        omega
      · by_cases hb : i ≠ M ∧ finrank k (S (i + 1) ⟶ tensorPow (S 1) n) ≠ 0
        · obtain ⟨h1, h2⟩ := (finrank_hom_tensorPow h n (i + 1) (by omega)).1 hb.2
          rw [Nat.ModEq] at h2 ⊢
          omega
        · exfalso
          apply hne
          split_ifs <;> simp_all
    · rintro rfl
      have h1 := (finrank_hom_tensorPow h n n (by omega)).2 rfl
      rw [if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel, h1]
      split_ifs with hM
      · rfl
      · rw [add_eq_left]
        by_contra h0
        obtain ⟨hle, -⟩ := (finrank_hom_tensorPow h n (n + 1 + 1) (by omega)).1 h0
        omega

include k in
/-- **The braiding of `S 1`.** It is `a + a⁻¹ e` for a pairing with nonzero loop value. -/
theorem exists_pairing (h : IsRowChain S M) :
    ∃ (p : ExactPairing (S 1) (S 1)) (a : k), a ≠ 0 ∧ a ^ 2 + a⁻¹ ^ 2 ≠ 0 ∧
      p.coevaluation' ≫ p.evaluation' = (-(a ^ 2 + a⁻¹ ^ 2)) • 𝟙 (𝟙_ C) ∧
      (β_ (S 1) (S 1)).hom = a • 𝟙 (S 1 ⊗ S 1) + a⁻¹ • (p.evaluation' ≫ p.coevaluation') ∧
      (β_ (S 1) (S 1)).inv = a⁻¹ • 𝟙 (S 1 ⊗ S 1) + a • (p.evaluation' ≫ p.coevaluation') ∧
      p.coevaluation' ≫ (β_ (S 1) (S 1)).hom = (-(a⁻¹ ^ 3)) • p.coevaluation' ∧
      (β_ (S 1) (S 1)).hom ≫ p.evaluation' = (-(a⁻¹ ^ 3)) • p.evaluation' := by
  have h2 := h.two_le
  have := IsLocallyFinite.hasKernels k C
  have : ∀ A B : C, FiniteDimensional k (A ⟶ B) := fun A B =>
    IsLocallyFinite.finite_hom (k := k) A B
  have hX := h.simple 1 (by omega)
  have : Simple (𝟙_ C) := TensorCat.simple_unit k
  obtain ⟨p⟩ := h.nonempty_exactPairing (k := k)
  let := p
  obtain ⟨d, hd⟩ := FSymbol.exists_eq_smul_id_of_simple (k := k) (𝟙_ C) (η_ (S 1) (S 1) ≫ ε_ _ _)
  obtain ⟨e0⟩ := h.unit
  have hη : η_ (S 1) (S 1) ≠ 0 := fun h0 => id_nonzero (S 1) <| by
    rw [← SelfDual.capFirst_cupLast (X := S 1), SelfDual.capFirst, h0,
      MonoidalPreadditive.zero_whiskerRight, comp_zero, zero_comp]
  have hε : ε_ (S 1) (S 1) ≠ 0 := fun h0 => id_nonzero (S 1) <| by
    rw [← SelfDual.capFirst_cupLast (X := S 1), SelfDual.cupLast, h0,
      MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero, comp_zero]
  have hunit : finrank k (S 1 ⊗ S 1 ⟶ 𝟙_ C) = 1 := by
    rw [finrank_hom_symm k, (Linear.homCongr k e0.symm (Iso.refl (S 1 ⊗ S 1))).finrank_eq,
      h.finrank_hom_mul (k := k) (S 0) (by omega : 1 ≤ M), if_neg one_ne_zero, if_neg (by omega : ¬ 1 = M),
      h.finrank_hom (k := k) (Nat.zero_le _) (Nat.zero_le _),
      h.finrank_hom (k := k) (Nat.zero_le _) (by omega : 1 + 1 ≤ M)]
    simp
  have hd0 : d ≠ 0 := fun h0 => by
    obtain ⟨g, hg⟩ := exists_comp_ne_zero k (η_ (S 1) (S 1)) hη
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ hε).1 hunit g
    rw [Linear.comp_smul, hd, h0, zero_smul, smul_zero] at hg
    exact hg rfl
  have hηe : η_ (S 1) (S 1) ≫ cupcap (S 1) = d • η_ (S 1) (S 1) := by
    rw [cupcap, reassoc_of% hd, Linear.smul_comp, Category.id_comp]
  have hcap : cupcap (S 1) ≠ 0 := fun h0 => smul_ne_zero hd0 hη (by rw [← hηe, h0, comp_zero])
  obtain ⟨f, hf⟩ : ∃ f : S 2 ⟶ S 1 ⊗ S 1, f ≠ 0 := finrank_pos_iff_exists_ne_zero.1 <| by
    rw [h.finrank_hom_mul (k := k) (S 2) (by omega : 1 ≤ M), if_neg one_ne_zero,
      if_neg (by omega : ¬ 1 = M), h.finrank_hom (k := k) h2 (Nat.zero_le _),
      h.finrank_hom (k := k) h2 (by omega : 1 + 1 ≤ M)]
    simp
  have hfε : f ≫ ε_ (S 1) (S 1) = 0 := by
    by_contra hne
    have := h.simple 2 h2
    have := isIso_of_hom_simple hne
    exact absurd (h.eq_of_iso 2 h2 0 (Nat.zero_le _) ⟨asIso (f ≫ ε_ (S 1) (S 1)) ≪≫ e0.symm⟩)
      (by omega)
  have hind : ∀ s t : k, s • 𝟙 (S 1 ⊗ S 1) + t • cupcap (S 1) = 0 → s = 0 ∧ t = 0 := by
    intro s t hst
    have hs : s = 0 := by
      have e := congrArg (f ≫ ·) hst
      simp only [Preadditive.comp_add, Linear.comp_smul, Category.comp_id, cupcap,
        reassoc_of% hfε, zero_comp, smul_zero, add_zero, comp_zero] at e
      exact (smul_eq_zero.1 e).resolve_right hf
    subst hs
    rw [zero_smul, zero_add] at hst
    exact ⟨rfl, (smul_eq_zero.1 hst).resolve_right hcap⟩
  have h22 : finrank k (S 1 ⊗ S 1 ⟶ S 1 ⊗ S 1) = 2 := by
    rw [h.finrank_hom_mul (k := k) (S 1 ⊗ S 1) (by omega : 1 ≤ M), if_neg one_ne_zero,
      if_neg (by omega : ¬ 1 = M), finrank_hom_symm k _ (S (1 - 1)),
      finrank_hom_symm k _ (S (1 + 1)), h.finrank_hom_mul (k := k) (S (1 - 1)) (by omega : 1 ≤ M),
      h.finrank_hom_mul (k := k) (S (1 + 1)) (by omega : 1 ≤ M), if_neg one_ne_zero,
      if_neg (by omega : ¬ 1 = M), h.finrank_hom (k := k) (Nat.zero_le _) (Nat.zero_le _),
      h.finrank_hom (k := k) (Nat.zero_le _) h2, h.finrank_hom (k := k) h2 (Nat.zero_le _),
      h.finrank_hom (k := k) h2 h2]
    simp [show ¬ 1 = M by omega]
  obtain ⟨s, t, hst⟩ : ∃ s t : k,
      s • 𝟙 (S 1 ⊗ S 1) + t • cupcap (S 1) = (β_ (S 1) (S 1)).hom := by
    have hli : LinearIndependent k ![𝟙 (S 1 ⊗ S 1), cupcap (S 1)] :=
      LinearIndependent.pair_iff.2 hind
    have hspan := hli.span_eq_top_of_card_eq_finrank (by rw [h22, Fintype.card_fin])
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.union_singleton, Set.pair_comm] at hspan
    exact Submodule.mem_span_pair.1 (hspan.symm ▸ Submodule.mem_top)
  obtain ⟨ha, hb, hd', hinv, hk1, hk2⟩ := SelfDual.exists_bracket hind hd hst.symm
  subst hb
  subst hd'
  exact ⟨p, s, ha, neg_ne_zero.1 hd0, hd, hst.symm, hinv, hk1, hk2⟩

variable {p : ExactPairing (S 1) (S 1)} {d : k}

include k in
/-- A simple object of lower degree and the same parity is a retract of a lower power, by
tangles. -/
theorem exists_retract_tensorPow (h : IsRowChain S M)
    (hd : p.coevaluation' ≫ p.evaluation' = d • 𝟙 (𝟙_ C)) (hd0 : d ≠ 0) :
    ∀ (l j : ℕ), j ≤ M → Nonempty (Retract (S j) (tensorPow (S 1) (j + 2 * l)))
  | 0, j, hj => by
    have := h.simple j hj
    have := IsLocallyFinite.hasKernels k C
    have := IsLocallyFinite.finite_hom (k := k) (S j) (S j)
    have : FiniteDimensional k (S j ⟶ tensorPow (S 1) j) :=
      IsLocallyFinite.finite_hom (k := k) _ _
    obtain ⟨f, hf⟩ := finrank_pos_iff_exists_ne_zero.1
      (by rw [(h.finrank_hom_tensorPow (k := k) j j hj).2 rfl]; exact one_pos :
        0 < finrank k (S j ⟶ tensorPow (S 1) j))
    obtain ⟨g, hg⟩ := exists_comp_ne_zero k f hf
    have := isIso_of_hom_simple hg
    exact ⟨⟨f, g ≫ inv (f ≫ g), by rw [← Category.assoc, IsIso.hom_inv_id]⟩⟩
  | l + 1, j, hj => by
    obtain ⟨r⟩ := exists_retract_tensorPow h hd hd0 l j hj
    have e := cup_comp_cap (X := S 1) hd (tensorPow (S 1) (j + 2 * l))
    change Nonempty (Retract (S j) (S 1 ⊗ S 1 ⊗ tensorPow (S 1) (j + 2 * l)))
    refine ⟨⟨d⁻¹ • (r.i ≫ (λ_ _).inv ≫ p.coevaluation' ▷ _ ≫ (α_ (S 1) (S 1) _).hom),
      ((α_ (S 1) (S 1) _).inv ≫ p.evaluation' ▷ _ ≫ (λ_ _).hom) ≫ r.r, ?_⟩⟩
    rw [Linear.smul_comp]
    simp only [Category.assoc]
    rw [reassoc_of% e, Linear.smul_comp, Category.id_comp, Linear.comp_smul, smul_smul, r.retract,
      inv_mul_cancel₀ hd0, one_smul]

include k in
/-- Tangles span the endomorphisms of the powers. -/
theorem span_end_eq_top (h : IsRowChain S M)
    (hd : p.coevaluation' ≫ p.evaluation' = d • 𝟙 (𝟙_ C)) (hd0 : d ≠ 0) :
    ∀ n, Submodule.span k {f | IsTangleValue p n n f} = ⊤ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have := IsLocallyFinite.hasKernels k C
    have : ∀ A B : C, FiniteDimensional k (A ⟶ B) := fun A B =>
      IsLocallyFinite.finite_hom (k := k) A B
    have hscal : ∀ {m : ℕ} [Simple (tensorPow (S 1) m)],
        Submodule.span k {f | IsTangleValue p m m f} = ⊤ := fun {m} _ =>
      Submodule.eq_top_iff'.2 fun f => by
        obtain ⟨c, rfl⟩ := FSymbol.exists_eq_smul_id_of_simple (k := k) (tensorPow (S 1) m) f
        exact Submodule.smul_mem _ c (Submodule.subset_span (IsTangleValue.id m))
    rcases n with _ | _ | n
    · have : Simple (tensorPow (S 1) 0) := TensorCat.simple_unit (k := k) (C := C)
      exact hscal
    · have : Simple (S 1) := h.simple 1 (by have := h.two_le; omega)
      have : Simple (tensorPow (S 1) 1) := Simple.of_iso (ρ_ (S 1))
      exact hscal
    · have h1 := ih (n + 1) (by omega)
      have hm : ∀ x : tensorPow (S 1) (n + 1) ⟶ tensorPow (S 1) (n + 1),
          S 1 ◁ x ∈ Submodule.span k {f | IsTangleValue p (n + 2) (n + 2) f} := fun x => by
        have hx : x ∈ Submodule.span k {f | IsTangleValue p (n + 1) (n + 1) f} :=
          h1.symm ▸ Submodule.mem_top
        induction hx using Submodule.span_induction with
        | mem x hx => exact Submodule.subset_span hx.strand
        | zero => rw [MonoidalPreadditive.whiskerLeft_zero]; exact zero_mem _
        | add x y _ _ hx hy =>
          rw [MonoidalPreadditive.whiskerLeft_add]; exact add_mem hx hy
        | smul c x _ hx => rw [MonoidalLinear.whiskerLeft_smul]; exact Submodule.smul_mem _ c hx
      have hdown : ∀ g : tensorPow (S 1) (n + 2) ⟶ tensorPow (S 1) n,
          g ∈ Submodule.span k {f | IsTangleValue p (n + 2) n f} := fun g => by
        rw [eq_bend_down p g]
        refine comp_mem_span_isTangleValue (m := n + 2) ?_
          (Submodule.subset_span (IsTangleValue.cap n))
        exact hm _
      have hup : ∀ g : tensorPow (S 1) n ⟶ tensorPow (S 1) (n + 2),
          g ∈ Submodule.span k {f | IsTangleValue p n (n + 2) f} := fun g => by
        rw [eq_bend_up p g]
        refine comp_mem_span_isTangleValue (m := n + 2)
          (Submodule.subset_span (IsTangleValue.cup n)) ?_
        exact hm _
      refine Submodule.eq_top_iff'.2 fun f => ?_
      obtain ⟨l, Q, b, hQ, ⟨hb⟩, ⟨e⟩⟩ :=
        IsSemisimple.isSemisimpleObject (tensorPow (S 1) (n + 2))
      obtain ⟨c, hc⟩ : ∃ c : k, n + 2 ≤ M → ∀ u : S (n + 2) ⟶ tensorPow (S 1) (n + 2),
          u ≫ f = c • u := by
        by_cases hn : n + 2 ≤ M
        · obtain ⟨u₀, hu₀, hu⟩ := finrank_eq_one_iff'.1
            ((h.finrank_hom_tensorPow (k := k) (n + 2) (n + 2) hn).2 rfl)
          obtain ⟨c, hc⟩ := hu (u₀ ≫ f)
          refine ⟨c, fun _ u => ?_⟩
          obtain ⟨s, rfl⟩ := hu u
          rw [Linear.smul_comp, ← hc, smul_comm]
        · exact ⟨0, fun h' => absurd h' hn⟩
      let ι : ∀ i, Q i ⟶ tensorPow (S 1) (n + 2) := fun i => b.ι i ≫ e.inv
      let π : ∀ i, tensorPow (S 1) (n + 2) ⟶ Q i := fun i => e.hom ≫ b.π i
      have htot : ∑ i, π i ≫ ι i = 𝟙 _ := by
        calc ∑ i, π i ≫ ι i = e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv := by
              rw [Preadditive.sum_comp, Preadditive.comp_sum]
              exact Finset.sum_congr rfl fun i _ => by
                change (e.hom ≫ b.π i) ≫ b.ι i ≫ e.inv = _
                simp only [Category.assoc]
          _ = 𝟙 _ := by rw [IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id]
      have hιπ : ∀ i, ι i ≫ π i = 𝟙 _ := fun i => by
        change (b.ι i ≫ e.inv) ≫ e.hom ≫ b.π i = _
        rw [Category.assoc, Iso.inv_hom_id_assoc]
        exact bicone_ι_π_self b i
      have hf : f = c • 𝟙 _ + ∑ i, π i ≫ (ι i ≫ f - c • ι i) := by
        simp only [Preadditive.comp_sub, Linear.comp_smul, Finset.sum_sub_distrib,
          ← Finset.smul_sum, htot]
        rw [← add_sub_assoc, add_sub_cancel_left]
        simp only [← Category.assoc, ← Preadditive.sum_comp, htot, Category.id_comp]
      rw [hf]
      refine add_mem (Submodule.smul_mem _ c (Submodule.subset_span (IsTangleValue.id _)))
        (Submodule.sum_mem _ fun i _ => ?_)
      have := hQ i
      obtain ⟨j, hjM, ⟨ej⟩⟩ := h.exists_iso (Q i) (hQ i)
      have hne : ej.inv ≫ ι i ≠ 0 := fun h0 => id_nonzero (Q i) <| by
        rw [← hιπ i, show ι i = 0 by rw [← Iso.hom_inv_id_assoc ej (ι i), h0, comp_zero],
          zero_comp]
      obtain ⟨hle, hmod⟩ := (h.finrank_hom_tensorPow (k := k) (n + 2) j hjM).1
        fun h0 => hne ((finrank_zero_iff_forall_zero.1 h0) _)
      by_cases hj : j = n + 2
      · subst hj
        have e1 := hc hjM (ej.inv ≫ ι i)
        have e2 : ι i ≫ f - c • ι i = 0 := by
          rw [← Iso.hom_inv_id_assoc ej (ι i), Category.assoc ej.hom, e1, Linear.comp_smul,
            sub_self]
        rw [e2, comp_zero]
        exact zero_mem _
      · obtain ⟨l', hl'⟩ : ∃ l', n = j + 2 * l' := by
          rw [Nat.ModEq] at hmod
          exact ⟨(n - j) / 2, by omega⟩
        obtain ⟨r⟩ := h.exists_retract_tensorPow (k := k) hd hd0 l' j hjM
        rw [← hl'] at r
        have e1 : π i ≫ (ι i ≫ f - c • ι i) =
            (π i ≫ ej.hom ≫ r.i) ≫ (r.r ≫ ej.inv ≫ (ι i ≫ f - c • ι i)) := by
          calc π i ≫ (ι i ≫ f - c • ι i)
              = π i ≫ ej.hom ≫ (r.i ≫ r.r) ≫ ej.inv ≫ (ι i ≫ f - c • ι i) := by
                rw [r.retract, Category.id_comp, Iso.hom_inv_id_assoc]
            _ = _ := by simp only [Category.assoc]
        rw [e1]
        exact comp_mem_span_isTangleValue (hdown _) (hup _)

include k in
/-- **Tangles span.** -/
theorem span_eq_top (h : IsRowChain S M)
    (hd : p.coevaluation' ≫ p.evaluation' = d • 𝟙 (𝟙_ C)) (hd0 : d ≠ 0) (n m : ℕ) :
    Submodule.span k {f | IsTangleValue p n m f} = ⊤ := by
  refine span_isTangleValue_of_end hd hd0 (h.span_end_eq_top hd hd0) (fun n m hnm f => ?_) n m
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨l, Q, b, hQ, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject (tensorPow (S 1) n)
  by_contra hf
  obtain ⟨i, hi⟩ : ∃ i, b.ι i ≫ e.inv ≫ f ≠ 0 := by
    by_contra hne
    push Not at hne
    refine hf ?_
    calc f = e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv ≫ f := by
          rw [IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id_assoc]
      _ = 0 := by
          simp only [Preadditive.sum_comp, Category.assoc, hne, comp_zero, Finset.sum_const_zero]
  have := hQ i
  obtain ⟨j, hjM, ⟨ej⟩⟩ := h.exists_iso (Q i) (hQ i)
  have hn : ej.inv ≫ b.ι i ≫ e.inv ≠ 0 := fun h0 => hi <| by
    rw [← Category.assoc, ← Iso.hom_inv_id_assoc ej (b.ι i ≫ e.inv), h0, comp_zero, zero_comp]
  have hm : ej.inv ≫ b.ι i ≫ e.inv ≫ f ≠ 0 := fun h0 => hi <| by
    rw [← Iso.hom_inv_id_assoc ej (b.ι i ≫ e.inv ≫ f), h0, comp_zero]
  have : ∀ A B : C, FiniteDimensional k (A ⟶ B) := fun A B =>
    IsLocallyFinite.finite_hom (k := k) A B
  obtain ⟨-, h1⟩ := (h.finrank_hom_tensorPow (k := k) n j hjM).1
    fun h0 => hn ((finrank_zero_iff_forall_zero.1 h0) _)
  obtain ⟨-, h2⟩ := (h.finrank_hom_tensorPow (k := k) m j hjM).1
    fun h0 => hm ((finrank_zero_iff_forall_zero.1 h0) _)
  exact hnm (h1.symm.trans h2)

end IsRowChain

end TubaWenzl
