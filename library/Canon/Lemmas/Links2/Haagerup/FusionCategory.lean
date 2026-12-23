import Canon.Lemmas.ModularExtension.SixteenFold
import Canon.Lemmas.TensorCat.HasFusionRules
import Canon.Published2.Haagerup.FusionCategory
import Canon.Published2.Haagerup.FusionRules

/-!
# Fusion categories with Haagerup fusion rules

Over an algebraically closed field the objects `S` and `Y` of a fusion category obey the fusion
rules of the Haagerup subfactor exactly when the six products `S ^ i Y ^ j` realise the table
`Published2.Haagerup.fusion` of multiplicities.
-/

namespace Published2.Haagerup

open CategoryTheory MonoidalCategory Limits Module

universe w v u t

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C]

omit [IsAlgClosed k] in
/-- Morphisms into a binary direct sum are pairs of morphisms. -/
theorem finrank_hom_biprod (W X Y : C) [HasBinaryBiproduct X Y] [Module.Finite k (W ⟶ X)]
    [Module.Finite k (W ⟶ Y)] :
    finrank k (W ⟶ X ⊞ Y) = finrank k (W ⟶ X) + finrank k (W ⟶ Y) := by
  let E : (W ⟶ X ⊞ Y) ≃ₗ[k] (W ⟶ X) × (W ⟶ Y) :=
    { toFun g := (g ≫ biprod.fst, g ≫ biprod.snd)
      invFun p := biprod.lift p.1 p.2
      map_add' g g' := by simp [Preadditive.add_comp]
      map_smul' a g := by simp [Linear.smul_comp]
      left_inv g := by apply biprod.hom_ext <;> simp
      right_inv p := by simp }
  rw [E.finrank_eq, Module.finrank_prod]

variable [MonoidalCategory C] [TensorCat.IsFusion k C]

/-- In a fusion category two objects are isomorphic when the simple objects of a labelled family
occur in them equally often. -/
theorem nonempty_iso_of_finrank_eq {ι : Type t} [Zero ι] {N : ι → ι → ι → ℕ} {L : ι → C}
    (h : TensorCat.RealisesFusionRules k N L) {A B : C}
    (hAB : ∀ i, finrank k (L i ⟶ A) = finrank k (L i ⟶ B)) : Nonempty (A ≅ B) := by
  refine TensorCat.nonempty_iso_of_finrank_hom_eq k fun w => ?_
  obtain ⟨i, ⟨e⟩⟩ := h.exists_iso w.out
  rw [(Linear.homCongr k e (Iso.refl A)).finrank_eq, (Linear.homCongr k e (Iso.refl B)).finrank_eq,
    hAB]

/-- The six products `S ^ i Y ^ j`, by their labels. -/
def word (S Y : C) : ZMod 3 × ZMod 2 → C
  | (0, 0) => 𝟙_ C
  | (1, 0) => S
  | (2, 0) => S ⊗ S
  | (0, 1) => Y
  | (1, 1) => S ⊗ Y
  | (2, 1) => (S ⊗ S) ⊗ Y

/-- The labels in the order of the list of simple objects. -/
def label : Fin 6 → ZMod 3 × ZMod 2 :=
  ![(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)]

omit [Preadditive C] [Linear k C] [TensorCat.IsFusion k C] in
theorem simples_eq_ofFn (S Y : C) : simples S Y = List.ofFn fun i => word S Y (label i) :=
  rfl

theorem label_bijective : Function.Bijective label := by
  decide

/-- A fusion category with the table of multiplicities of the Haagerup subfactor obeys its fusion
rules. -/
theorem hasFusionRules_of_word [HasBinaryBiproducts C] {S Y : C}
    (h : TensorCat.HasFusionRules k fusion (word S Y)) : HasFusionRules S Y := by
  classical
  have := TensorCat.IsLocallyFinite.hasKernels k C
  have := fun X Y : C => TensorCat.IsLocallyFinite.finite_hom (k := k) X Y
  have hprod : ∀ a b c : ZMod 3 × ZMod 2, (∀ x, fusion a b x = if x = c then 1 else 0) →
      Nonempty (word S Y a ⊗ word S Y b ≅ word S Y c) := fun a b c hx =>
    nonempty_iso_of_finrank_eq h fun i => by
      have h1 := h.fusionCoeff_eq a b i
      rw [TensorCat.fusionCoeff] at h1
      rw [h1, hx, h.finrank_hom]
      congr
  refine ⟨?_, ?_, ?_, hprod (1, 0) (2, 0) (0, 0) (by decide), ?_, ?_⟩
  · rw [simples_eq_ofFn]
    intro A hA
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hA
    exact h.simple _
  · rw [simples_eq_ofFn, List.pairwise_ofFn]
    exact fun i j hij => ⟨fun e => hij.ne (label_bijective.1 (h.eq_of_iso e))⟩
  · intro A hA
    obtain ⟨a, ha⟩ := h.exists_iso A
    obtain ⟨i, rfl⟩ := label_bijective.2 a
    rw [simples_eq_ofFn]
    exact ⟨_, (List.mem_ofFn' _ _).2 ⟨i, rfl⟩, ha⟩
  · obtain ⟨e⟩ := hprod (0, 1) (2, 0) (1, 1) (by decide)
    exact ⟨e.symm⟩
  · refine nonempty_iso_of_finrank_eq h fun i => ?_
    have h1 := h.fusionCoeff_eq (0, 1) (0, 1) i
    rw [TensorCat.fusionCoeff] at h1
    have h2 : ∀ a, finrank k (word S Y i ⟶ word S Y a) = if i = a then 1 else 0 := fun a => by
      rw [h.finrank_hom]
      congr
    rw [finrank_hom_biprod, finrank_hom_biprod, finrank_hom_biprod]
    refine h1.trans (Eq.trans ?_ (congrArg₂ _ (h2 (0, 0)) (congrArg₂ _ (h2 (0, 1))
      (congrArg₂ _ (h2 (1, 1)) (h2 (2, 1))))).symm)
    exact (by decide : ∀ i, fusion (0, 1) (0, 1) i = (if i = (0, 0) then 1 else 0) +
      ((if i = (0, 1) then 1 else 0) + ((if i = (1, 1) then 1 else 0) +
        if i = (2, 1) then 1 else 0))) i

omit [Preadditive C] [Linear k C] [TensorCat.IsFusion k C] in
/-- The products of the six words, except those of the form `S ^ i Y S ^ j Y`. -/
theorem nonempty_word_tensor_iso {S Y : C} (e1 : S ⊗ S ⊗ S ≅ 𝟙_ C) (e2 : S ⊗ Y ≅ Y ⊗ S ⊗ S) :
    (∀ i j, Nonempty (word S Y (i, 0) ⊗ word S Y (j, 0) ≅ word S Y (i + j, 0))) ∧
    (∀ i, Nonempty (word S Y (i, 0) ⊗ Y ≅ word S Y (i, 1))) ∧
    (∀ i, Nonempty (Y ⊗ word S Y (i, 0) ≅ word S Y (-i, 0) ⊗ Y)) := by
  -- `S² S² = S`
  have e3 : (S ⊗ S) ⊗ S ⊗ S ≅ S :=
    (α_ (S ⊗ S) S S).symm ≪≫ whiskerRightIso (α_ S S S ≪≫ e1) S ≪≫ λ_ S
  -- `Y S = S² Y`
  have e4 : Y ⊗ S ≅ (S ⊗ S) ⊗ Y :=
    (α_ S S Y ≪≫ whiskerLeftIso S e2 ≪≫ (α_ S Y (S ⊗ S)).symm ≪≫ whiskerRightIso e2 (S ⊗ S) ≪≫
      α_ Y (S ⊗ S) (S ⊗ S) ≪≫ whiskerLeftIso Y e3).symm
  refine ⟨fun i j => ?_, fun i => ?_, fun i => ?_⟩
  · fin_cases i
    · exact ⟨λ_ _ ≪≫ eqToIso (by congr 2; exact (zero_add j).symm)⟩
    · fin_cases j
      exacts [⟨ρ_ _⟩, ⟨Iso.refl _⟩, ⟨e1⟩]
    · fin_cases j
      exacts [⟨ρ_ _⟩, ⟨α_ S S S ≪≫ e1⟩, ⟨e3⟩]
  · fin_cases i
    exacts [⟨λ_ _⟩, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩]
  · fin_cases i
    exacts [⟨ρ_ _ ≪≫ (λ_ _).symm⟩, ⟨e4⟩, ⟨e2.symm⟩]

omit [IsAlgClosed k] [TensorCat.IsFusion k C] in
/-- The tensor product distributes over direct sums, so the dimensions of the spaces of morphisms
add up. -/
theorem finrank_hom_tensor_biprod [HasBinaryBiproducts C] [MonoidalPreadditive C]
    [∀ X Y : C, Module.Finite k (X ⟶ Y)] (W X A B : C) :
    finrank k (W ⟶ X ⊗ (A ⊞ B)) = finrank k (W ⟶ X ⊗ A) + finrank k (W ⟶ X ⊗ B) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts (tensorLeft X)
  rw [← finrank_hom_biprod]
  exact (Linear.homCongr k (Iso.refl W) ((tensorLeft X).mapBiprod A B)).finrank_eq

/-- Two objects of a fusion category that obey the fusion rules of the Haagerup subfactor realise
its table of multiplicities. -/
theorem HasFusionRules.word [HasBinaryBiproducts C] {S Y : C} (h : HasFusionRules S Y) :
    TensorCat.HasFusionRules k fusion (word S Y) := by
  classical
  have := TensorCat.IsLocallyFinite.hasKernels k C
  have := fun X Y : C => TensorCat.IsLocallyFinite.finite_hom (k := k) X Y
  have := TensorCat.IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  obtain ⟨h1, h2, h3, ⟨e1⟩, ⟨e2⟩, ⟨e3⟩⟩ := h
  rw [simples_eq_ofFn] at h1 h2 h3
  obtain ⟨p1, p2, p3⟩ := nonempty_word_tensor_iso e1 e2
  have hs : ∀ a, Simple (Haagerup.word S Y a) := fun a => by
    obtain ⟨i, rfl⟩ := label_bijective.2 a
    exact h1 _ ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩)
  have hinj : ∀ a b, Nonempty (Haagerup.word S Y a ≅ Haagerup.word S Y b) → a = b := by
    intro a b ⟨e⟩
    obtain ⟨i, rfl⟩ := label_bijective.2 a
    obtain ⟨j, rfl⟩ := label_bijective.2 b
    rw [List.pairwise_ofFn] at h2
    rcases lt_trichotomy i j with hij | hij | hij
    · exact ((h2 hij).false e).elim
    · rw [hij]
    · exact ((h2 hij).false e.symm).elim
  have hdim : ∀ a b, finrank k (Haagerup.word S Y a ⟶ Haagerup.word S Y b) =
      if a = b then 1 else 0 := fun a b => by
    have := hs a
    have := hs b
    rw [finrank_hom_simple_simple k (Haagerup.word S Y a) (Haagerup.word S Y b)]
    by_cases hab : a = b
    · subst hab
      rw [if_pos ⟨Iso.refl _⟩, if_pos rfl]
    · rw [if_neg fun e => hab (hinj _ _ e), if_neg hab]
  refine ⟨⟨Iso.refl _⟩, hs, hinj, fun X hX => ?_, ?_⟩
  · obtain ⟨B, hB, e⟩ := h3 X hX
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hB
    exact ⟨_, e⟩
  -- the products of the words
  have q01 : ∀ i j, Nonempty (Haagerup.word S Y (i, 0) ⊗ Haagerup.word S Y (j, 1) ≅
      Haagerup.word S Y (i + j, 1)) := fun i j => by
    obtain ⟨a⟩ := p2 j
    obtain ⟨b⟩ := p1 i j
    obtain ⟨c⟩ := p2 (i + j)
    exact ⟨whiskerLeftIso _ a.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso b Y ≪≫ c⟩
  have q10 : ∀ i j, Nonempty (Haagerup.word S Y (i, 1) ⊗ Haagerup.word S Y (j, 0) ≅
      Haagerup.word S Y (i - j, 1)) := fun i j => by
    obtain ⟨a⟩ := p2 i
    obtain ⟨b⟩ := p3 j
    obtain ⟨c⟩ := p2 (-j)
    obtain ⟨d⟩ := q01 i (-j)
    rw [sub_eq_add_neg]
    exact ⟨whiskerRightIso a.symm _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (b ≪≫ c) ≪≫ d⟩
  have q11 : ∀ i j, Nonempty (Haagerup.word S Y (i, 1) ⊗ Haagerup.word S Y (j, 1) ≅
      Haagerup.word S Y (i - j, 0) ⊗ (𝟙_ C ⊞ Y ⊞ (S ⊗ Y) ⊞ ((S ⊗ S) ⊗ Y))) := fun i j => by
    obtain ⟨a⟩ := p2 j
    obtain ⟨b⟩ := q10 i j
    obtain ⟨c⟩ := p2 (i - j)
    exact ⟨whiskerLeftIso _ a.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (b ≪≫ c.symm) Y ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ e3⟩
  have hiso : ∀ {X : C} {a : ZMod 3 × ZMod 2} (c), Nonempty (X ≅ Haagerup.word S Y a) →
      finrank k (Haagerup.word S Y c ⟶ X) = if c = a then 1 else 0 := fun c ⟨e⟩ => by
    rw [(Linear.homCongr k (Iso.refl _) e).finrank_eq, hdim]
  rintro ⟨i, s⟩ ⟨j, t⟩ c
  rw [TensorCat.fusionCoeff]
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h01 s with rfl | rfl <;> rcases h01 t with rfl | rfl
  · refine (hiso c (p1 i j)).trans ?_
    revert i j c
    decide
  · refine (hiso c (q01 i j)).trans ?_
    revert i j c
    decide
  · refine (hiso c (q10 i j)).trans ?_
    revert i j c
    decide
  · obtain ⟨e⟩ := q11 i j
    refine (Linear.homCongr k (Iso.refl _) e).finrank_eq.trans ?_
    rw [finrank_hom_tensor_biprod, finrank_hom_tensor_biprod, finrank_hom_tensor_biprod]
    refine (congrArg₂ _ (hiso c ⟨ρ_ _⟩) (congrArg₂ _ (hiso c (q01 (i - j) 0)) (congrArg₂ _
      (hiso c (q01 (i - j) 1)) (hiso c (q01 (i - j) 2))))).trans ?_
    clear e
    revert i j c
    decide

/-- Two objects of a fusion category over an algebraically closed field obey the fusion rules of the
Haagerup subfactor exactly when they realise its table of multiplicities. -/
theorem hasFusionRules_iff_word [HasBinaryBiproducts C] {S Y : C} :
    HasFusionRules S Y ↔ TensorCat.HasFusionRules k fusion (word S Y) :=
  ⟨HasFusionRules.word, hasFusionRules_of_word⟩

end Published2.Haagerup
