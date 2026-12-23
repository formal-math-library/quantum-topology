import Canon.Kirby.TangleCategory
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Canon.Lemmas.CategoryTheory.Monoidal.SelfDualTurn

/-!
# Bundles of strands in the category of Kirby tangles

Nested maxima and minima make each bundle of strands its own dual, and dotted unknots slide
around them.
-/

open CategoryTheory MonoidalCategory

namespace Kirby.KirbyTangleCat

/-- One strand. -/
abbrev strand : KirbyTangleCat := ⟨1⟩

/-- The dotted unknot around a bundle. -/
def ringAt (A : KirbyTangleCat) : A ⟶ A :=
  homMk (KirbyDiagram.ring A.ends)

/-- The nested maxima of a bundle. -/
def capAt (A : KirbyTangleCat) : A ⊗ A ⟶ 𝟙_ KirbyTangleCat :=
  homMk (KirbyDiagram.nestedCap A.ends)

/-- The nested minima of a bundle. -/
def cupAt (A : KirbyTangleCat) : 𝟙_ KirbyTangleCat ⟶ A ⊗ A :=
  homMk (KirbyDiagram.nestedCup A.ends)

/-- The maximum of one strand. -/
def capOne : strand ⊗ strand ⟶ 𝟙_ KirbyTangleCat :=
  homMk KirbyDiagram.cap

/-- The minimum of one strand. -/
def cupOne : 𝟙_ KirbyTangleCat ⟶ strand ⊗ strand :=
  homMk KirbyDiagram.cup

theorem whiskerLeft_homMk (A : KirbyTangleCat) {b c : ℕ} (f : KirbyDiagram b c) :
    A ◁ homMk f = homMk ((KirbyDiagram.id A.ends).tensor f) :=
  rfl

theorem homMk_whiskerRight {b c : ℕ} (f : KirbyDiagram b c) (A : KirbyTangleCat) :
    homMk f ▷ A = homMk (f.tensor (KirbyDiagram.id A.ends)) :=
  rfl

theorem capAt_succ (n : ℕ) :
    capAt ⟨n + 1⟩ = eqToHom (congrArg mk (show n + 1 + (n + 1) = n + 2 + n by omega)) ≫
      ((KirbyTangleCat.mk n) ◁ capOne) ▷ (KirbyTangleCat.mk n) ≫ capAt ⟨n⟩ := by
  show homMk (KirbyDiagram.nestedCap (n + 1)) = _
  rw [KirbyDiagram.nestedCap, homMk_comp, homMk_comp, homMk_strands]
  rfl

theorem cupAt_succ (n : ℕ) :
    cupAt ⟨n + 1⟩ = cupAt ⟨n⟩ ≫ ((KirbyTangleCat.mk n) ◁ cupOne) ▷ (KirbyTangleCat.mk n) ≫
      eqToHom (congrArg mk (show n + 2 + n = n + 1 + (n + 1) by omega)) := by
  show homMk (KirbyDiagram.nestedCup (n + 1)) = _
  rw [KirbyDiagram.nestedCup, homMk_comp, homMk_comp, homMk_strands, Category.assoc]
  rfl

/-- The pairing of one strand with itself. -/
@[instance_reducible]
def strandPairing : ExactPairing strand strand where
  coevaluation' := cupOne
  evaluation' := capOne
  coevaluation_evaluation' := by
    have h := homMk_sound KirbyDiagram.TwoDeformation.zigzag_right
    simp only [associator_eq, leftUnitor_eq, rightUnitor_eq, eqToIso.hom, eqToIso.inv]
    simp only [capOne, cupOne, whiskerLeft_homMk, homMk_whiskerRight]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact h
  evaluation_coevaluation' := by
    have h := homMk_sound KirbyDiagram.TwoDeformation.zigzag_left
    simp only [associator_eq, leftUnitor_eq, rightUnitor_eq, eqToIso.hom, eqToIso.inv]
    simp only [capOne, cupOne, whiskerLeft_homMk, homMk_whiskerRight]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact h

/-- Composites of heterogeneously equal classes are heterogeneously equal. -/
theorem comp_heq_comp {a b c a' b' c' : KirbyTangleCat} {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'}
    {g' : b' ⟶ c'} (ha : a = a') (hb : b = b') (hc : c = c') (hf : HEq f f') (hg : HEq g g') :
    HEq (f ≫ g) (f' ≫ g') := by
  subst ha hb hc hf hg
  rfl

theorem whiskerLeft_heq {A A' V W V' W' : KirbyTangleCat} {f : V ⟶ W} {f' : V' ⟶ W'} (hA : A = A')
    (hV : V = V') (hW : W = W') (hf : HEq f f') : HEq (A ◁ f) (A' ◁ f') := by
  subst hA hV hW hf
  rfl

theorem whiskerRight_heq {A A' V W V' W' : KirbyTangleCat} {f : V ⟶ W} {f' : V' ⟶ W'}
    (hA : A = A') (hV : V = V') (hW : W = W') (hf : HEq f f') : HEq (f ▷ A) (f' ▷ A') := by
  subst hA hV hW hf
  rfl

theorem unit_whiskerLeft_heq {V W : KirbyTangleCat} (f : V ⟶ W) :
    HEq (𝟙_ KirbyTangleCat ◁ f) f := by
  rw [id_whiskerLeft, leftUnitor_eq, leftUnitor_eq, eqToIso.hom, eqToIso.inv,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]

theorem whiskerRight_unit_heq {V W : KirbyTangleCat} (f : V ⟶ W) :
    HEq (f ▷ 𝟙_ KirbyTangleCat) f := by
  rw [MonoidalCategory.whiskerRight_id, rightUnitor_eq, rightUnitor_eq, eqToIso.hom, eqToIso.inv,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]

theorem tensor_whiskerLeft_heq (A B : KirbyTangleCat) {V W : KirbyTangleCat} (f : V ⟶ W) :
    HEq ((A ⊗ B) ◁ f) (A ◁ (B ◁ f)) := by
  rw [tensor_whiskerLeft, associator_eq, associator_eq, eqToIso.hom, eqToIso.inv,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]

theorem whiskerRight_tensor_heq (A B : KirbyTangleCat) {V W : KirbyTangleCat} (f : V ⟶ W) :
    HEq (f ▷ (A ⊗ B)) (f ▷ A ▷ B) := by
  rw [whiskerRight_tensor, associator_eq, associator_eq, eqToIso.hom, eqToIso.inv,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]

theorem whisker_assoc_heq (A B : KirbyTangleCat) {V W : KirbyTangleCat} (f : V ⟶ W) :
    HEq ((A ◁ f) ▷ B) (A ◁ (f ▷ B)) := by
  rw [whisker_assoc, associator_eq, associator_eq, eqToIso.hom, eqToIso.inv,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]

theorem comp_eqToHom_heq {V W W' : KirbyTangleCat} (f : V ⟶ W) (h : W = W') :
    HEq (f ≫ eqToHom h) f :=
  (comp_eqToHom_heq_iff _ _ _).mpr HEq.rfl

/-- Nested minima, the outer one first. -/
theorem cupAt_succ_outer (n : ℕ) :
    HEq (cupAt ⟨n + 1⟩) (cupOne ≫ strand ◁ ((λ_ strand).inv ≫ cupAt ⟨n⟩ ▷ strand)) := by
  induction n with
  | zero =>
    rw [cupAt_succ, show cupAt (KirbyTangleCat.mk 0) = 𝟙 (𝟙_ KirbyTangleCat) from rfl,
      id_whiskerRight, Category.comp_id, Category.id_comp]
    refine (comp_eqToHom_heq _ _).trans (((whiskerRight_unit_heq _).trans
      (unit_whiskerLeft_heq _)).trans ?_)
    rw [leftUnitor_eq, eqToIso.inv, whiskerLeft_eqToHom]
    exact (comp_eqToHom_heq _ _).symm
  | succ n ih =>
    rw [cupAt_succ (n + 1), ← Category.assoc]
    refine (comp_eqToHom_heq _ _).trans ?_
    nth_rewrite 2 [cupAt_succ n]
    rw [comp_whiskerRight, ← Category.assoc (λ_ strand).inv, MonoidalCategory.whiskerLeft_comp,
      ← Category.assoc cupOne]
    refine comp_heq_comp rfl (congrArg mk (show n + 1 + (n + 1) = 1 + (n + n + 1) by omega))
      (congrArg mk (show n + 1 + 2 + (n + 1) = 1 + (n + 1 + (n + 1) + 1) by omega)) ih ?_
    rw [comp_whiskerRight, eqToHom_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      whiskerLeft_eqToHom]
    refine HEq.trans ?_ (comp_eqToHom_heq _ _).symm
    refine (whiskerRight_heq rfl
      (congrArg mk (show n + 1 + 0 = 1 + n by omega))
      (congrArg mk (show n + 1 + 2 = 1 + (n + 2) by omega))
      ((whiskerLeft_heq (congrArg mk (Nat.add_comm n 1)) rfl rfl HEq.rfl).trans
        (tensor_whiskerLeft_heq strand ⟨n⟩ cupOne))).trans ?_
    refine (whiskerRight_tensor_heq ⟨n⟩ strand _).trans ?_
    refine (whiskerRight_heq rfl ?_ ?_ (whisker_assoc_heq strand ⟨n⟩ _)).trans
      (whisker_assoc_heq strand strand _)
    · exact congrArg mk (show 1 + (n + 0) + n = 1 + (n + 0 + n) by omega)
    · exact congrArg mk (show 1 + (n + 2) + n = 1 + (n + 2 + n) by omega)

/-- An exact pairing transported along an equality of its second object. -/
theorem exists_pairing_transport {A A' B : KirbyTangleCat} (h : A = A') [p : ExactPairing A B] :
    ∃ q : ExactPairing A' B, @ExactPairing.coevaluation _ _ _ A' B q =
        η_ A B ≫ eqToHom h ▷ B ∧
      @ExactPairing.evaluation _ _ _ A' B q = B ◁ eqToHom h.symm ≫ ε_ A B := by
  subst h
  exact ⟨p, by simp, by simp⟩

theorem exists_exactPairing_bundle : ∀ n : ℕ,
    ∃ p : ExactPairing (KirbyTangleCat.mk n) ⟨n⟩,
      @ExactPairing.coevaluation _ _ _ (KirbyTangleCat.mk n) ⟨n⟩ p = cupAt ⟨n⟩ ∧
        @ExactPairing.evaluation _ _ _ (KirbyTangleCat.mk n) ⟨n⟩ p = capAt ⟨n⟩ := by
  intro n
  induction n with
  | zero =>
    refine ⟨(inferInstance : ExactPairing (𝟙_ KirbyTangleCat) (𝟙_ KirbyTangleCat)), ?_, ?_⟩
    · rfl
    · rfl
  | succ n ih =>
    obtain ⟨p, hη, hε⟩ := ih
    let := p
    let := strandPairing
    let : ExactPairing (strand ⊗ (KirbyTangleCat.mk n)) ((KirbyTangleCat.mk n) ⊗ strand) :=
        ExactPairing.tensor
    obtain ⟨q, h₁, h₂⟩ := exists_pairing_transport (A := strand ⊗ (KirbyTangleCat.mk n))
      (B := (KirbyTangleCat.mk n) ⊗ strand) (A' := (KirbyTangleCat.mk (n + 1)))
      (congrArg mk (Nat.add_comm 1 n))
    refine ⟨q, h₁.trans ?_, h₂.trans ?_⟩
    · rw [ExactPairing.tensor_coevaluation, hη,
        show η_ strand strand = cupOne from rfl]
      simp only [monoidalComp, MonoidalCoherence.iso]
      simp [associator_eq, rightUnitor_eq]
      erw [Category.id_comp]
      refine eq_of_heq (HEq.trans ?_ (cupAt_succ_outer n).symm)
      refine comp_heq_comp rfl rfl (congrArg mk (show n + 1 + n + 1 = 1 + (n + n + 1) by omega))
        HEq.rfl ?_
      rw [MonoidalCategory.whiskerLeft_comp, leftUnitor_eq, eqToIso.inv, whiskerLeft_eqToHom]
      refine HEq.trans ?_ ((eqToHom_comp_heq_iff _ _ _).mpr HEq.rfl).symm
      repeat erw [Category.id_comp]
      erw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
      erw [Category.comp_id, eqToHom_trans]
      exact comp_eqToHom_heq _ _
    · rw [ExactPairing.tensor_evaluation, capAt_succ, hε,
        show ε_ strand strand = capOne from rfl]
      simp only [monoidalComp, MonoidalCoherence.iso]
      simp [associator_eq, leftUnitor_eq, whiskerLeft_eqToHom]

/-- The self-duality of a bundle by nested maxima and minima. -/
@[instance_reducible]
noncomputable def bundlePairing (A : KirbyTangleCat) : ExactPairing A A :=
  (exists_exactPairing_bundle A.ends).choose

theorem bundlePairing_coevaluation (A : KirbyTangleCat) :
    @ExactPairing.coevaluation _ _ _ A A (bundlePairing A) = cupAt A :=
  (exists_exactPairing_bundle A.ends).choose_spec.1

theorem bundlePairing_evaluation (A : KirbyTangleCat) :
    @ExactPairing.evaluation _ _ _ A A (bundlePairing A) = capAt A :=
  (exists_exactPairing_bundle A.ends).choose_spec.2

/-- A dotted unknot slides around nested maxima. -/
theorem ringAt_turn (A : KirbyTangleCat) :
    ringAt A ▷ A ≫ capAt A = A ◁ ringAt A ≫ capAt A :=
  homMk_sound (KirbyDiagram.TwoDeformation.ring_turn A.ends)

/-- A dotted unknot slides around nested minima. -/
theorem ringAt_turn_cup (A : KirbyTangleCat) :
    cupAt A ≫ ringAt A ▷ A = cupAt A ≫ A ◁ ringAt A := by
  let := bundlePairing A
  rw [← bundlePairing_coevaluation]
  have h : ringAt A ▷ A ≫ ε_ A A = A ◁ ringAt A ≫ ε_ A A := by
    rw [bundlePairing_evaluation]
    exact ringAt_turn A
  exact ExactPairing.coevaluation_turn _ _ h

end Kirby.KirbyTangleCat
