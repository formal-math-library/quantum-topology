/-
The normal form of a diagram of a Kirby tangle.
-/
import Canon.Lemmas.FurtherNotions.KirbyHandles.Handled
import Canon.Lemmas.FurtherNotions.KirbyLocal.Moves

/-!
# Normal forms of diagrams

Every diagram of a Kirby tangle has a normal form: each dotted unknot becomes a standing handle.
The normal form does not change under local moves.

## Main definitions

* `FurtherNotions.KirbyHandles.Handled.interp`: the class of the normal forms of a diagram.

## Main results

* `FurtherNotions.KirbyHandles.Handled.interp_congr`: it is invariant under local moves.
-/

open CategoryTheory MonoidalCategory
open CategoryTheory.PROB (Presented Word Congr)

namespace FurtherNotions.KirbyHandles.Handled

open AdjoinedStates Undotted NormalForm Extended KirbyLocal Kirby

/-- Some strands, as an object of the category with standing handles. -/
abbrev ends (n : ℕ) : Handled :=
  .mk (bundle n)

/-- The class of the normal forms of a diagram, given as a word in elementary pieces. -/
def interp : {a b : ℕ} → Word Piece a b → (ends a ⟶ ends b)
  | _, _, .op .cup => plain cupOne
  | _, _, .op .cap => plain capOne
  | _, _, .op (.ring n) => ring (ends n)
  | _, _, .id _ => 𝟙 _
  | _, _, .comp f g => interp f ≫ interp g
  | _, _, .tensor f g => interp f ⊗ₘ interp g
  | _, _, .braid a b => (β_ (ends a) (ends b)).hom
  | _, _, .braidInv a b => (β_ (ends a) (ends b)).inv

/-- The normal form of the identity between equal numbers of strands is the identity. -/
theorem interp_cast {a b : ℕ} (h : a = b) :
    interp (Word.cast h) = plain (eqToHom (congrArg Presented.mk h)) := by
  subst h
  rfl

/-- The normal form of the diagram of parallel strands is the identity. -/
theorem interp_strands {a b : ℕ} (h : a = b) :
    interp (word (KirbyDiagram.strands h)) = plain (eqToHom (congrArg Presented.mk h)) := by
  subst h
  rfl

/-- Undotted tangles side by side stay side by side among tangles with standing handles. -/
theorem plain_tensorHom {A B A' B' : Undotted} (f : A ⟶ B) (g : A' ⟶ B') :
    (plain f : (.mk A : Handled) ⟶ .mk B) ⊗ₘ (plain g : (.mk A' : Handled) ⟶ .mk B') =
      plain (f ⊗ₘ g) := by
  rw [tensorHom_def, tensorHom_def, plain_comp, plain_whiskerLeft, plain_whiskerRight]

/-- The normal form of nested minima has no handles. -/
theorem interp_nestedCup (n : ℕ) : interp (word (KirbyDiagram.nestedCup n)) = plain (minima n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [KirbyDiagram.nestedCup, word, interp, interp_strands, ih, tensorHom_id, id_tensorHom]
    rw [minima, plain_comp, plain_comp, plain_whiskerRight, plain_whiskerLeft, Category.assoc]

/-- The normal form of nested maxima has no handles. -/
theorem interp_nestedCap (n : ℕ) : interp (word (KirbyDiagram.nestedCap n)) = plain (maxima n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [KirbyDiagram.nestedCap, word, interp, interp_strands, ih, tensorHom_id, id_tensorHom]
    rw [maxima, innerCap, plain_comp, plain_comp, plain_whiskerRight, plain_whiskerLeft,
      Category.assoc]

/-- The curl of a bundle, written without unitors. -/
theorem curl_strict [BraidedCategory Undotted] (n : ℕ) :
    (Curl.curl (minima n) (maxima n) : bundle n ⟶ bundle n) =
      (bundle n ◁ minima n ≫ (α_ _ _ _).inv) ≫ (β_ (bundle n) (bundle n)).hom ▷ bundle n ≫
        (α_ _ _ _).hom ≫ bundle n ◁ maxima n := by
  rw [curl_eq]
  refine (Category.id_comp _).trans ?_
  simp only [Category.assoc]
  refine congrArg (_ ≫ _ ≫ _ ≫ _ ≫ ·) (Category.comp_id _)

/-- The normal form of a kink of a bundle is the positive or the negative full twist. -/
theorem interp_bundleKink (b : Bool) (n : ℕ) : interp (word (KirbyDiagram.bundleKink b n)) =
    plain (if b then curl n else curlInv n) := by
  simp only [KirbyDiagram.bundleKink, word, interp, interp_strands, interp_nestedCup,
    interp_nestedCap, tensorHom_id, id_tensorHom]
  cases b
  · rw [if_neg Bool.false_ne_true, curlInv, @curl_strict (reverseBraiding Undotted)]
    simp only [plain_comp, plain_whiskerLeft, plain_whiskerRight]
    rfl
  · rw [if_pos rfl, curl, curl_strict]
    simp only [plain_comp, plain_whiskerLeft, plain_whiskerRight]
    rfl

/-- The first strand closed up, written with associators and unitors. -/
theorem circle_explicit {C : Type*} [Category* C] [MonoidalCategory C] {S A B : C}
    [ExactPairing S S] (f : S ⊗ A ⟶ S ⊗ B) : Feet.circle f =
      (λ_ A).inv ≫ (η_ S S ▷ A ≫ (α_ S S A).hom ≫ S ◁ f ≫ (α_ S S B).inv ≫ ε_ S S ▷ B) ≫
        (λ_ B).hom := by
  rw [Feet.circle]
  monoidal

/-- Diagrams which differ by a local move have the same normal forms. -/
theorem interp_localMove {a b : ℕ} {f g : KirbyDiagram a b} (h : LocalMove f g) :
    interp (word f) = interp (word g) := by
  cases h with
  | zigzag_left =>
    exact (congrArg₂ (· ≫ ·) (plain_tensorHom cupOne (𝟙 (bundle 1)))
      (plain_tensorHom (𝟙 (bundle 1)) capOne)).trans
        (congrArg plain (Presented.homMk_sound (R := TurnRelation) (.rel .zigzag_left)))
  | zigzag_right =>
    exact (congrArg₂ (· ≫ ·) (plain_tensorHom (𝟙 (bundle 1)) cupOne)
      (plain_tensorHom capOne (𝟙 (bundle 1)))).trans
        (congrArg plain (Presented.homMk_sound (R := TurnRelation) (.rel .zigzag_right)))
  | kink_side =>
    rw [interp_bundleKink, if_pos rfl]
    let := pairing 1
    have e : Curl.curlLeft (bundle 1) =
        cupOne ▷ bundle 1 ≫ bundle 1 ◁ (β_ (bundle 1) (bundle 1)).hom ≫ capOne ▷ bundle 1 := by
      rw [curlLeft_explicit, show η_ (bundle 1) (bundle 1) = cupOne from minima_one,
        show ε_ (bundle 1) (bundle 1) = capOne from maxima_one]
      simp only [Presented.associator_eq, Presented.leftUnitor_eq, eqToIso.hom, eqToIso.inv]
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [show curl 1 = Curl.curlRight (bundle 1) from rfl, Undotted.curlRight_eq_curlLeft, e]
    simp only [plain_comp, plain_whiskerLeft, plain_whiskerRight]
    simp only [KirbyDiagram.kinkLeft, word, interp, tensorHom_id, id_tensorHom]
    rfl
  | ring_crossing a b =>
    have h := ring_comp_plain ((𝟙 (bundle a) ⊗ₘ (β_ (bundle 1) (bundle 1)).hom) ⊗ₘ 𝟙 (bundle b))
    rw [← plain_tensorHom, ← plain_tensorHom] at h
    simp only [word, interp]
    exact h
  | ring_turn n =>
    simp only [word, interp, interp_nestedCap, tensorHom_id, id_tensorHom]
    exact ring_turn (ends n)
  | ring_push_cap a b =>
    have h := ring_comp_plain ((𝟙 (bundle a) ⊗ₘ capOne) ⊗ₘ 𝟙 (bundle b))
    rw [← plain_tensorHom, ← plain_tensorHom] at h
    simp only [word, interp]
    exact h
  | ring_push_cup a b =>
    have h := ring_comp_plain ((𝟙 (bundle a) ⊗ₘ cupOne) ⊗ₘ 𝟙 (bundle b))
    rw [← plain_tensorHom, ← plain_tensorHom] at h
    simp only [word, interp]
    exact h.symm
  | erase n =>
    simp only [smallCircle, word, interp, interp_strands, tensorHom_id, id_tensorHom]
    have h := circle_ring (ends n)
    rw [circle_explicit, Iso.inv_comp_eq, Category.comp_id] at h
    have h' := (cancel_mono (λ_ (ends n)).hom).1 (h.trans (Category.id_comp _).symm)
    rw [show η_ (ends 1) (ends 1) = plain cupOne from congrArg plain minima_one,
      show ε_ (ends 1) (ends 1) = plain capOne from congrArg plain maxima_one] at h'
    exact h'
  | pass n =>
    simp only [word, interp, id_tensorHom]
    exact ring_pass (ends n)
  | turn c =>
    simp only [word, interp, interp_bundleKink]
    cases c
    · exact ring_comp_curlInv a
    · exact ring_comp_curl a
  | slideOff m n =>
    simp only [word, interp, id_tensorHom]
    exact ring_slideOff (ends m) (ends n)

/-- The normal form does not change under local moves. -/
theorem interp_congr {a b : ℕ} {f g : Word Piece a b} (h : Congr Relation f g) :
    interp f = interp g := by
  induction h with
  | rel h =>
    obtain ⟨h⟩ := h
    exact interp_localMove h
  | refl f => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp_congr _ _ ih ih' => exact congrArg₂ (· ≫ ·) ih ih'
  | tensor_congr _ _ ih ih' => exact congrArg₂ (· ⊗ₘ ·) ih ih'
  | id_comp f => exact Category.id_comp _
  | comp_id f => exact Category.comp_id _
  | assoc f g h => exact Category.assoc _ _ _
  | tensor_id a b => exact id_tensorHom_id _ _
  | tensor_comp f g f' g' => exact (tensorHom_comp_tensorHom _ _ _ _).symm
  | tensor_assoc f g h =>
    simp only [interp, interp_cast]
    exact associator_naturality _ _ _
  | zero_tensor f =>
    simp only [interp, interp_cast]
    exact (congrArg (· ≫ _) (id_tensorHom _ _)).trans (leftUnitor_naturality _)
  | @tensor_zero a b f =>
    have h := (tensorHom_id (interp f) (𝟙_ Handled) ▸ rightUnitor_naturality (interp f))
    exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))
  | braid_inv a b => exact Iso.hom_inv_id _
  | inv_braid a b => exact Iso.inv_hom_id _
  | braid_natural f g => exact BraidedCategory.braiding_naturality _ _
  | braid_add_right a b c =>
    simp only [interp, interp_cast, tensorHom_id, id_tensorHom]
    exact BraidedCategory.braiding_tensor_right_hom (ends a) (ends b) (ends c)
  | braid_add_left a b c =>
    simp only [interp, interp_cast, tensorHom_id, id_tensorHom]
    exact BraidedCategory.braiding_tensor_left_hom (ends a) (ends b) (ends c)

end FurtherNotions.KirbyHandles.Handled
