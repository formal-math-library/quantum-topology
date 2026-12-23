/-
Nested minima and maxima of undotted tangles.
-/
import Canon.Lemmas.FurtherNotions.KirbyHandles.Undotted

/-!
# Bundles of undotted strands

Nested minima and maxima make every bundle its own dual.  The blackboard parallels of a curl are a
full twist of the bundle, with the parallels of the opposite curl as its inverse.

## Main definitions

* `FurtherNotions.KirbyHandles.Undotted.pairing`: the pairing of a bundle with itself.
* `FurtherNotions.KirbyHandles.Undotted.curlInv`: the negative full twist.

## Main results

* `FurtherNotions.KirbyHandles.Undotted.minima_add`, `FurtherNotions.KirbyHandles.Undotted.maxima_add`: the
  nested minima and maxima of two bundles side by side.
* `FurtherNotions.KirbyHandles.Undotted.curlRight_eq_curlLeft`: a curl may change sides.
* `FurtherNotions.KirbyHandles.Undotted.curl_comp_curlInv`: the two full twists are inverse.
-/

open CategoryTheory MonoidalCategory
open CategoryTheory.PROB (Presented)

namespace FurtherNotions.KirbyHandles.Undotted

/-- Strands on both sides in two steps are strands on both sides. -/
theorem whisker_whisker {A B P P' Q Q' P'' Q'' : Undotted} (hP : P' ⊗ P = P'') (hQ : Q ⊗ Q' = Q'')
    (f : A ⟶ B) (h₁ : P' ⊗ ((P ⊗ A) ⊗ Q) ⊗ Q' = (P'' ⊗ A) ⊗ Q'')
    (h₂ : (P'' ⊗ B) ⊗ Q'' = P' ⊗ ((P ⊗ B) ⊗ Q) ⊗ Q') :
    P' ◁ ((P ◁ f) ▷ Q) ▷ Q' = eqToHom h₁ ≫ (P'' ◁ f) ▷ Q'' ≫ eqToHom h₂ := by
  subst hP hQ
  have h : P' ◁ ((P ◁ f) ▷ Q) ▷ Q' =
      (P' ◁ (α_ _ _ _).hom ≫ P' ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ (α_ _ _ _).inv) ≫
        ((P' ⊗ P) ◁ f) ▷ (Q ⊗ Q') ≫
          (α_ _ _ _).hom ≫ (α_ _ _ _).hom ≫ P' ◁ (α_ _ _ _).inv ≫ P' ◁ (α_ _ _ _).inv := by
    monoidal
  rw [h]
  simp only [Presented.associator_eq, eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom, eqToHom_trans]

/-- The nested minima of two bundles: those of the second bundle lie inside. -/
theorem minima_add (a b : ℕ) : minima (a + b) =
    minima a ≫ bundle a ◁ ((λ_ (bundle a)).inv ≫ minima b ▷ bundle a) ≫
      eqToHom (congrArg Presented.mk (show a + (b + b + a) = a + b + (a + b) by omega)) := by
  induction b with
  | zero =>
    change minima a = _
    rw [show minima 0 = 𝟙 _ from rfl, id_whiskerRight, Category.comp_id, Presented.leftUnitor_eq,
      eqToIso.inv, whiskerLeft_eqToHom, eqToHom_trans]
    simp
  | succ b ih =>
    change minima (a + b) ≫ (bundle (a + b) ◁ cupOne) ▷ bundle (a + b) ≫ eqToHom _ =
      minima a ≫ bundle a ◁ ((λ_ (bundle a)).inv ≫ (minima b ≫ (bundle b ◁ cupOne) ▷ bundle b ≫
        eqToHom _) ▷ bundle a) ≫ eqToHom _
    rw [ih]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
      eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans]
    rw [whisker_whisker (P'' := bundle (a + b)) (Q'' := bundle (a + b)) rfl
      (congrArg Presented.mk (Nat.add_comm b a)) cupOne
      (congrArg Presented.mk (show a + (b + 0 + b + a) = a + b + 0 + (a + b) by omega))
      (congrArg Presented.mk (show a + b + 2 + (a + b) = a + (b + 2 + b + a) by omega))]
    simp only [Category.assoc, eqToHom_trans]

/-- The nested maxima of two bundles: those of the second bundle lie inside. -/
theorem maxima_add (a b : ℕ) : maxima (a + b) =
    eqToHom (congrArg Presented.mk (show a + b + (a + b) = a + (b + b + a) by omega)) ≫
      bundle a ◁ (maxima b ▷ bundle a ≫ (λ_ (bundle a)).hom) ≫ maxima a := by
  induction b with
  | zero =>
    change maxima a = _
    have e : maxima 0 ▷ bundle a ≫ (λ_ (bundle a)).hom = (λ_ (bundle a)).hom :=
      (congrArg (· ≫ _) (id_whiskerRight (𝟙_ Undotted) (bundle a))).trans (Category.id_comp _)
    rw [e, Presented.leftUnitor_eq, eqToIso.hom, whiskerLeft_eqToHom, eqToHom_trans_assoc]
    exact (Category.id_comp _).symm
  | succ b ih =>
    change (eqToHom _ ≫ (bundle (a + b) ◁ capOne) ▷ bundle (a + b)) ≫ maxima (a + b) =
      eqToHom _ ≫ bundle a ◁ (((eqToHom _ ≫ (bundle b ◁ capOne) ▷ bundle b) ≫ maxima b) ▷
        bundle a ≫ (λ_ (bundle a)).hom) ≫ maxima a
    rw [ih]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
      eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans_assoc]
    rw [whisker_whisker (P'' := bundle (a + b)) (Q'' := bundle (a + b)) rfl
      (congrArg Presented.mk (Nat.add_comm b a)) capOne
      (congrArg Presented.mk (show a + (b + 2 + b + a) = a + b + 2 + (a + b) by omega))
      (congrArg Presented.mk (show a + b + 0 + (a + b) = a + (b + 0 + b + a) by omega))]
    simp only [Category.assoc, eqToHom_trans_assoc]

/-- The nested minima of one strand are a single minimum. -/
theorem minima_one : minima 1 = cupOne := by
  change 𝟙 _ ≫ (𝟙_ Undotted ◁ cupOne) ▷ 𝟙_ Undotted ≫ eqToHom _ = _
  rw [Category.id_comp, MonoidalCategory.whiskerRight_id, id_whiskerLeft]
  simp only [Presented.leftUnitor_eq, Presented.rightUnitor_eq, eqToIso.hom, eqToIso.inv,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  erw [Category.comp_id, Category.id_comp]

/-- The nested maxima of one strand are a single maximum. -/
theorem maxima_one : maxima 1 = capOne := by
  change (eqToHom _ ≫ (𝟙_ Undotted ◁ capOne) ▷ 𝟙_ Undotted) ≫ 𝟙 _ = _
  rw [Category.comp_id, MonoidalCategory.whiskerRight_id, id_whiskerLeft]
  simp only [Presented.leftUnitor_eq, Presented.rightUnitor_eq, eqToIso.hom, eqToIso.inv,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  erw [Category.comp_id, Category.id_comp]

/-- The pairing of one strand with itself. -/
@[instance_reducible]
def strandPairing : ExactPairing (bundle 1) (bundle 1) where
  coevaluation' := cupOne
  evaluation' := capOne
  coevaluation_evaluation' := by
    have h := Presented.homMk_sound (R := TurnRelation) (.rel .zigzag_right)
    simp only [Presented.associator_eq, Presented.leftUnitor_eq, Presented.rightUnitor_eq,
      eqToIso.hom, eqToIso.inv]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact h
  evaluation_coevaluation' := by
    have h := Presented.homMk_sound (R := TurnRelation) (.rel .zigzag_left)
    simp only [Presented.associator_eq, Presented.leftUnitor_eq, Presented.rightUnitor_eq,
      eqToIso.hom, eqToIso.inv]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact h

/-- Equal numbers of strands have the same nested maxima. -/
theorem maxima_comm {m n : ℕ} (h : m = n) :
    maxima m = eqToHom (by rw [h]) ≫ maxima n := by
  subst h
  simp

/-- The nested minima and maxima of a bundle are the coevaluation and the evaluation of an exact
pairing. -/
theorem exists_pairing (n : ℕ) : ∃ p : ExactPairing (bundle n) (bundle n),
    @ExactPairing.coevaluation _ _ _ (bundle n) (bundle n) p = minima n ∧
      @ExactPairing.evaluation _ _ _ (bundle n) (bundle n) p = maxima n := by
  induction n with
  | zero => exact ⟨exactPairingUnit, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨p, h, h'⟩ := ih
    let := strandPairing
    let i : bundle (n + 1) ≅ bundle 1 ⊗ bundle n :=
      eqToIso (congrArg Presented.mk (Nat.add_comm n 1))
    refine ⟨exactPairingCongrRight (X := bundle n ⊗ bundle 1) i, ?_, ?_⟩
    · change η_ (bundle n ⊗ bundle 1) (bundle 1 ⊗ bundle n) ≫ (bundle n ⊗ bundle 1) ◁ i.inv = _
      have e : η_ (bundle n ⊗ bundle 1) (bundle 1 ⊗ bundle n) = η_ (bundle n) (bundle n) ≫
          bundle n ◁ ((λ_ (bundle n)).inv ≫ η_ (bundle 1) (bundle 1) ▷ bundle n) ≫
            bundle n ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv := by
        rw [ExactPairing.tensor_coevaluation]
        monoidal
      rw [minima_add, minima_one, e, h, show η_ (bundle 1) (bundle 1) = cupOne from rfl]
      simp only [i, Category.assoc, Presented.associator_eq, eqToIso.hom, eqToIso.inv,
        whiskerLeft_eqToHom, eqToHom_trans]
    · change i.hom ▷ (bundle n ⊗ bundle 1) ≫ ε_ (bundle n ⊗ bundle 1) (bundle 1 ⊗ bundle n) = _
      have e : ε_ (bundle n ⊗ bundle 1) (bundle 1 ⊗ bundle n) =
          (α_ (bundle 1) (bundle n) (bundle n ⊗ bundle 1)).hom ≫ bundle 1 ◁ (α_ _ _ _).inv ≫
            bundle 1 ◁ (ε_ (bundle n) (bundle n) ▷ bundle 1 ≫ (λ_ (bundle 1)).hom) ≫
              ε_ (bundle 1) (bundle 1) := by
        rw [ExactPairing.tensor_evaluation]
        monoidal
      rw [maxima_comm (Nat.add_comm n 1), maxima_add, maxima_one, e, h',
        show ε_ (bundle 1) (bundle 1) = capOne from rfl]
      simp only [i, Presented.associator_eq, eqToIso.hom, eqToIso.inv,
        whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans_assoc]

/-- Every bundle is its own dual, by nested minima and maxima. -/
@[instance_reducible]
def pairing (n : ℕ) : ExactPairing (bundle n) (bundle n) where
  coevaluation' := minima n
  evaluation' := maxima n
  coevaluation_evaluation' := by
    obtain ⟨p, h, h'⟩ := exists_pairing n
    rw [← h, ← h']
    exact p.coevaluation_evaluation'
  evaluation_coevaluation' := by
    obtain ⟨p, h, h'⟩ := exists_pairing n
    rw [← h, ← h']
    exact p.evaluation_coevaluation'

attribute [local instance] pairing

/-- A curl may change sides. -/
theorem curlRight_eq_curlLeft : Curl.curlRight (bundle 1) = Curl.curlLeft (bundle 1) := by
  have h := Presented.homMk_sound (R := TurnRelation) (.rel .kink_side)
  have e : Curl.curlRight (bundle 1) = (ρ_ (bundle 1)).inv ≫ bundle 1 ◁ η_ (bundle 1) (bundle 1) ≫
      (α_ _ _ _).inv ≫ (β_ (bundle 1) (bundle 1)).hom ▷ bundle 1 ≫ (α_ _ _ _).hom ≫
        bundle 1 ◁ ε_ (bundle 1) (bundle 1) ≫ (ρ_ (bundle 1)).hom := by
    rw [Curl.curlRight, Curl.curl]
    monoidal
  have e' : Curl.curlLeft (bundle 1) = (λ_ (bundle 1)).inv ≫ η_ (bundle 1) (bundle 1) ▷ bundle 1 ≫
      (α_ _ _ _).hom ≫ bundle 1 ◁ (β_ (bundle 1) (bundle 1)).hom ≫ (α_ _ _ _).inv ≫
        ε_ (bundle 1) (bundle 1) ▷ bundle 1 ≫ (λ_ (bundle 1)).hom := by
    rw [Curl.curlLeft]
    monoidal
  rw [e, e', show η_ (bundle 1) (bundle 1) = cupOne from minima_one,
    show ε_ (bundle 1) (bundle 1) = capOne from maxima_one]
  simp only [Presented.associator_eq, Presented.leftUnitor_eq, Presented.rightUnitor_eq,
    eqToIso.hom, eqToIso.inv]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact h

/-- A curl with its return strand relabelled. -/
theorem curl_transport [BraidedCategory Undotted] {A A' A'' : Undotted} (h : A' = A'')
    (η : 𝟙_ Undotted ⟶ A ⊗ A') (e : A ⊗ A' ⟶ 𝟙_ Undotted) :
    Curl.curl (η ≫ A ◁ eqToHom h) (A ◁ eqToHom h.symm ≫ e) = Curl.curl η e := by
  subst h
  simp

/-- The curl of a bundle and one more strand, for any braiding. -/
theorem curl_succ [BraidedCategory Undotted] (n : ℕ) :
    (Curl.curl (minima (n + 1)) (maxima (n + 1)) : bundle (n + 1) ⟶ bundle (n + 1)) =
      bundle n ◁ Curl.curl (minima 1) (maxima 1) ≫ (β_ (bundle n) (bundle 1)).hom ≫
        bundle 1 ◁ Curl.curl (minima n) (maxima n) ≫ (β_ (bundle 1) (bundle n)).hom := by
  have h := Curl.curl_tensor (minima n) (maxima n) (minima 1) (maxima 1)
  rw [← h, ← curl_transport (show bundle 1 ⊗ bundle n = bundle (n + 1) from
    congrArg Presented.mk (Nat.add_comm 1 n))]
  congr 1
  · rw [minima_add]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, Presented.associator_eq,
      Presented.rightUnitor_eq, Presented.leftUnitor_eq, eqToIso.hom, eqToIso.inv,
      whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans, eqToHom_trans_assoc, whisker_assoc]
  · rw [maxima_add]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, Presented.associator_eq,
      Presented.rightUnitor_eq, Presented.leftUnitor_eq, eqToIso.hom, eqToIso.inv,
      whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans_assoc, whisker_assoc]

/-- The negative full twist of a bundle. -/
def curlInv (n : ℕ) : bundle n ⟶ bundle n :=
  @Curl.curl _ _ _ (reverseBraiding Undotted) _ _ (minima n) (maxima n)

/-- The two curls of one strand are inverse to each other. -/
theorem curl_one_comp_curlInv : curl 1 ≫ curlInv 1 = 𝟙 (bundle 1) := by
  refine (Curl.curl_inverse curlRight_eq_curlLeft (curlInv 1) ?_).1
  exact @Curl.whiskerLeft_curlRight_evaluation _ _ _ (reverseBraiding Undotted) (bundle 1)
    (pairing 1)

/-- The two full twists are inverse to each other. -/
theorem curl_comp_curlInv (n : ℕ) : curl n ≫ curlInv n = 𝟙 (bundle n) := by
  induction n with
  | zero =>
    have h : curl 0 = 𝟙 _ := Curl.curl_unit
    have h' : curlInv 0 = 𝟙 _ := @Curl.curl_unit _ _ _ (reverseBraiding Undotted)
    rw [h, h', Category.comp_id]
  | succ n ih =>
    have h := curl_succ n
    have h' := @curl_succ (reverseBraiding Undotted) n
    change curl (n + 1) = bundle n ◁ curl 1 ≫ _ ≫ bundle 1 ◁ curl n ≫ _ at h
    change curlInv (n + 1) = bundle n ◁ curlInv 1 ≫ (β_ (bundle 1) (bundle n)).inv ≫
      bundle 1 ◁ curlInv n ≫ (β_ (bundle n) (bundle 1)).inv at h'
    rw [h, h']
    simp only [Category.assoc]
    rw [← BraidedCategory.braiding_naturality_left_assoc (curlInv 1), Iso.hom_inv_id_assoc,
      whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ih,
      MonoidalCategory.whiskerLeft_id, Category.id_comp,
      ← BraidedCategory.braiding_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id,
      ← MonoidalCategory.whiskerLeft_comp, curl_one_comp_curlInv, MonoidalCategory.whiskerLeft_id]
    rfl

end FurtherNotions.KirbyHandles.Undotted
