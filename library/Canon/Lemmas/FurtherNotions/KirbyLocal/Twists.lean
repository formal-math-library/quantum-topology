/-
Full twists of bundles up to local moves.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.ActionAlgebra
import Canon.Lemmas.CategoryTheory.Monoidal.Curl
import Canon.Lemmas.FurtherNotions.KirbyLocal.Rings

/-!
# Full twists of bundles

The blackboard parallels of a curl are a full twist of the bundle.  It is multiplicative up to the
double crossing, and a maximum takes up the twist of its two strands.

## Main results

* `FurtherNotions.KirbyLocal.Local.bundleTwist_tensor`: the twist of two bundles side by side.
* `FurtherNotions.KirbyLocal.Local.capBeside_bundleTwist`: twists pass a maximum.
-/

open CategoryTheory MonoidalCategory

namespace FurtherNotions.KirbyLocal.Local

open Kirby PROB PROB.Presented

/-- The nested maxima of a bundle. -/
def capAt (A : Local) : A ⊗ A ⟶ 𝟙_ Local :=
  classOf (KirbyDiagram.nestedCap A.rank)

/-- The nested minima of a bundle. -/
def cupAt (A : Local) : 𝟙_ Local ⟶ A ⊗ A :=
  classOf (KirbyDiagram.nestedCup A.rank)

/-- The nested maxima of `n + 1` strands are one maximum inside the nested maxima of `n` strands. -/
theorem capAt_succ (n : ℕ) :
    capAt (mk (n + 1)) = eqToHom (congrArg mk (show n + 1 + (n + 1) = n + 2 + n by omega)) ≫
      ((mk n : Local) ◁ capOne) ▷ (mk n) ≫ capAt (mk n) := by
  show classOf (KirbyDiagram.nestedCap (n + 1)) = _
  rw [KirbyDiagram.nestedCap, classOf_comp, classOf_comp, classOf_strands]
  rfl

/-- The nested minima of `n + 1` strands are one minimum inside the nested minima of `n` strands. -/
theorem cupAt_succ (n : ℕ) :
    cupAt (mk (n + 1)) = cupAt (mk n) ≫ ((mk n : Local) ◁ cupOne) ▷ (mk n) ≫
      eqToHom (congrArg mk (show n + 2 + n = n + 1 + (n + 1) by omega)) := by
  show classOf (KirbyDiagram.nestedCup (n + 1)) = _
  rw [KirbyDiagram.nestedCup, classOf_comp, classOf_comp, classOf_strands, Category.assoc]
  rfl

/-- A morphism with an empty bundle added on its left is the same morphism. -/
theorem eq_of_heq_unit {V W : Local} (f : V ⟶ W) :
    HEq (𝟙_ Local ◁ f) f := by
  rw [id_whiskerLeft, leftUnitor_eq, leftUnitor_eq, eqToIso.hom, eqToIso.inv,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]

/-- A morphism with an empty bundle added on its right is the same morphism. -/
theorem whiskerRight_unit_heq {V W : Local} (f : V ⟶ W) :
    HEq (f ▷ 𝟙_ Local) f := by
  rw [MonoidalCategory.whiskerRight_id, rightUnitor_eq, rightUnitor_eq, eqToIso.hom, eqToIso.inv,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]

/-- The nested maxima of a single strand are its maximum. -/
theorem capAt_strand : capAt strand = capOne := by
  refine (capAt_succ 0).trans ?_
  rw [show capAt (mk 0) = 𝟙 (𝟙_ Local) from rfl]
  erw [Category.id_comp, Category.comp_id]
  exact eq_of_heq ((whiskerRight_unit_heq _).trans (eq_of_heq_unit capOne))

/-- The nested minima of a single strand are its minimum. -/
theorem cupAt_strand : cupAt strand = cupOne := by
  refine (cupAt_succ 0).trans ?_
  rw [show cupAt (mk 0) = 𝟙 (𝟙_ Local) from rfl]
  erw [Category.id_comp, Category.comp_id]
  exact eq_of_heq ((whiskerRight_unit_heq _).trans (eq_of_heq_unit cupOne))

/-- The braiding whose crossings have the given sign. -/
@[instance_reducible]
def signedBraiding (b : Bool) : BraidedCategory Local :=
  if b then inferInstance else reverseBraiding Local

/-- The class of a crossing of two bundles is the braiding whose crossings have the same sign. -/
theorem classOf_bundleCrossing (b : Bool) (m n : ℕ) :
    classOf (KirbyDiagram.bundleCrossing b m n) =
      (@BraidedCategory.braiding _ _ _ (signedBraiding b) (mk m) (mk n)).hom := by
  cases b <;> rfl

/-- The curl of a bundle with the given sign. -/
def bundleTwist (b : Bool) (A : Local) : A ⟶ A :=
  classOf (KirbyDiagram.bundleKink b A.rank)

/-- The curl of a bundle is made from its nested minima, a crossing of the same sign and its nested
maxima. -/
theorem bundleTwist_eq_curl (b : Bool) (A : Local) :
    bundleTwist b A = @Curl.curl _ _ _ (signedBraiding b) A A (cupAt A) (capAt A) := by
  simp only [Curl.curl, monoidalComp, MonoidalCoherence.iso]
  simp only [associator_eq, rightUnitor_eq]
  simp
  rw [bundleTwist, KirbyDiagram.bundleKink, classOf_comp, classOf_comp, classOf_comp, classOf_comp,
    classOf_strands, classOf_strands]
  change ((A ◁ cupAt A) ≫ _) ≫ (classOf (KirbyDiagram.bundleCrossing b A.rank A.rank) ▷ A ≫ _ ≫
    A ◁ capAt A) = _
  rw [classOf_bundleCrossing]
  repeat erw [Category.comp_id]
  simp only [Category.assoc]

/-- The curl of an empty bundle is the identity. -/
theorem bundleTwist_unit (b : Bool) : bundleTwist b (𝟙_ Local) = 𝟙 _ := by
  rw [bundleTwist_eq_curl]
  let := signedBraiding b
  rw [show cupAt (𝟙_ Local) = (λ_ (𝟙_ Local)).inv from rfl,
    show capAt (𝟙_ Local) = (λ_ (𝟙_ Local)).hom from rfl]
  exact Curl.curl_unit

/-- A curl does not change when the second of the two paired bundles is replaced by an equal one. -/
theorem curl_transport {A A' A'' : Local} [BraidedCategory Local] (h : A' = A'')
    (η : 𝟙_ Local ⟶ A ⊗ A') (e : A ⊗ A' ⟶ 𝟙_ Local) :
    Curl.curl (η ≫ A ◁ eqToHom h) (A ◁ eqToHom h.symm ≫ e) = Curl.curl η e := by
  subst h
  simp

/-- The curl of a bundle with one strand more is that of the bundle beside that of the strand,
followed by a double crossing. -/
theorem bundleTwist_succ (b : Bool) (n : ℕ) :
    letI := signedBraiding b
    bundleTwist b ((mk n : Local) ⊗ strand) =
      (bundleTwist b (mk n) ⊗ₘ bundleTwist b strand) ≫ (β_ (mk n : Local) strand).hom ≫
        (β_ strand (mk n : Local)).hom := by
  let := signedBraiding b
  have h := Curl.curl_tensor (cupAt (mk n)) (capAt (mk n)) cupOne capOne
  rw [← curl_transport (show strand ⊗ (mk n : Local) = mk (n + 1) from
    congrArg mk (Nat.add_comm 1 n))] at h
  rw [tensorHom_def', Category.assoc, BraidedCategory.braiding_naturality_left_assoc]
  rw [bundleTwist_eq_curl, bundleTwist_eq_curl, bundleTwist_eq_curl]
  change @Curl.curl _ _ _ (signedBraiding b) (mk (n + 1)) (mk (n + 1)) (cupAt (mk (n + 1)))
    (capAt (mk (n + 1))) = _
  rw [cupAt_strand, capAt_strand]
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
    · rw [cupAt_succ]
      simp only [associator_eq, rightUnitor_eq, eqToIso.hom, eqToIso.inv]
      simp
    · rw [capAt_succ]
      simp only [associator_eq, rightUnitor_eq, eqToIso.hom, eqToIso.inv]
      simp
  · simp

/-- The double crossing undone by the opposite sign. -/
theorem signedBraiding_omega (b : Bool) (A B : Local) :
    letI := signedBraiding b
    (β_ A B).hom ≫ (β_ B A).hom = @ActionAlgebra.omega _ _ _ (signedBraiding (!b)) A B := by
  cases b <;> rfl

/-- The curl of two bundles side by side. -/
theorem bundleTwist_tensor (b : Bool) (A B : Local) :
    bundleTwist b (A ⊗ B) = (bundleTwist b A ⊗ₘ bundleTwist b B) ≫
      @ActionAlgebra.omega _ _ _ (signedBraiding (!b)) A B := by
  let := signedBraiding (!b)
  obtain ⟨n⟩ := B
  induction n with
  | zero =>
    change bundleTwist b (A ⊗ 𝟙_ Local) =
      (bundleTwist b A ⊗ₘ bundleTwist b (𝟙_ Local)) ≫ ActionAlgebra.omega A (𝟙_ Local)
    rw [bundleTwist_unit, tensorHom_id, MonoidalCategory.whiskerRight_id]
    simp [ActionAlgebra.omega]
    obtain ⟨m⟩ := A
    rw [rightUnitor_eq]
    simp
    erw [Category.id_comp]
    rfl
  | succ n ih =>
    have e : bundleTwist b (A ⊗ ((mk n : Local) ⊗ strand)) =
        (α_ A (mk n) strand).inv ≫ bundleTwist b ((A ⊗ (mk n)) ⊗ strand) ≫
          (α_ A (mk n) strand).hom := by
      have h : ∀ {P Q : Local} (h : P = Q),
          bundleTwist b Q = eqToHom h.symm ≫ bundleTwist b P ≫ eqToHom h := by
        intro P Q h
        subst h
        simp
      rw [associator_eq]
      exact h (congrArg mk (Nat.add_assoc _ _ _))
    change bundleTwist b (A ⊗ ((mk n : Local) ⊗ strand)) = (bundleTwist b A ⊗ₘ
      bundleTwist b ((mk n : Local) ⊗ strand)) ≫ ActionAlgebra.omega A (mk n ⊗ strand)
    have hs : ∀ m, bundleTwist b ((mk m : Local) ⊗ strand) =
        (bundleTwist b (mk m) ⊗ₘ bundleTwist b strand) ≫
          ActionAlgebra.omega (mk m : Local) strand := by
      intro m
      rw [bundleTwist_succ, signedBraiding_omega]
    rw [e, hs n, show bundleTwist b ((A ⊗ (mk n)) ⊗ strand) =
      (bundleTwist b (A ⊗ (mk n)) ⊗ₘ bundleTwist b strand) ≫
        ActionAlgebra.omega (A ⊗ (mk n)) strand from hs _, ih]
    have h1 : ∀ (x : A ⊗ (mk n) ⟶ A ⊗ (mk n)) (y : A ⊗ (mk n) ⟶ A ⊗ (mk n)) (z : strand ⟶ strand),
        ((x ≫ y) ⊗ₘ z) = (x ⊗ₘ z) ≫ y ▷ strand := fun x y z => by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    have h2 : ∀ (x : A ⟶ A) (y : (mk n : Local) ⊗ strand ⟶ mk n ⊗ strand)
        (z : (mk n : Local) ⊗ strand ⟶ mk n ⊗ strand),
        (x ⊗ₘ y ≫ z) = (x ⊗ₘ y) ≫ A ◁ z := fun x y z => by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
    rw [h1, h2]
    simp only [Category.assoc]
    rw [reassoc_of% (ActionAlgebra.omega_cocycle A (mk n : Local) strand)]
    simp only [Iso.inv_hom_id, Category.comp_id]
    rw [← associator_inv_naturality_assoc, Iso.inv_hom_id_assoc, ← id_tensorHom A
      (ActionAlgebra.omega (mk n : Local) strand), ActionAlgebra.omega_natural]

attribute [local instance] strandPairing

/-- The curl of one strand with a given sign is the curl on its right for crossings of this sign. -/
theorem bundleTwist_strand (b : Bool) :
    bundleTwist b strand = @Curl.curlRight _ _ _ (signedBraiding b) strand strandPairing := by
  rw [bundleTwist_eq_curl, cupAt_strand, capAt_strand]
  rfl

/-- The positive curl changes sides. -/
theorem curlRight_eq_curlLeft : Curl.curlRight strand = Curl.curlLeft strand := by
  refine (bundleTwist_strand true).symm.trans ((classOf_sound .kink_side).trans ?_)
  simp only [Curl.curlLeft, monoidalComp, MonoidalCoherence.iso]
  simp [associator_eq, leftUnitor_eq]
  rw [KirbyDiagram.kinkLeft, classOf_comp, classOf_comp]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  rfl

/-- The curls of one strand with opposite signs are inverse to each other. -/
theorem bundleTwist_strand_comp (b : Bool) :
    bundleTwist b strand ≫ bundleTwist (!b) strand = 𝟙 strand := by
  have hK : strand ◁ bundleTwist false strand ≫ ε_ strand strand =
      (β_ strand strand).hom ≫ ε_ strand strand := by
    rw [bundleTwist_strand]
    exact @Curl.whiskerLeft_curlRight_evaluation _ _ _ (signedBraiding false) strand strandPairing
  have h := Curl.curl_inverse curlRight_eq_curlLeft _ hK
  have ht : bundleTwist true strand = Curl.curlRight strand := bundleTwist_strand true
  cases b
  · rw [Bool.not_false, ht]
    exact h.2
  · rw [Bool.not_true, ht]
    exact h.1

/-- The two signs are inverse. -/
theorem bundleTwist_pair_comp (b : Bool) :
    bundleTwist b (strand ⊗ strand) ≫ bundleTwist (!b) (strand ⊗ strand) = 𝟙 _ := by
  rw [bundleTwist_tensor, bundleTwist_tensor, Bool.not_not]
  simp only [Category.assoc]
  rw [← reassoc_of% (@ActionAlgebra.omega_natural _ _ _ (signedBraiding (!b)) _ _ _ _
    (bundleTwist (!b) strand) (bundleTwist (!b) strand)),
    tensorHom_comp_tensorHom_assoc, bundleTwist_strand_comp, id_tensorHom_id,
    Category.id_comp]
  rw [← signedBraiding_omega b]
  exact @ActionAlgebra.braiding_omega _ _ _ (signedBraiding b) _ _

/-- A maximum takes up the full twist of its two strands. -/
theorem bundleTwist_pair_cap (b : Bool) : bundleTwist b (strand ⊗ strand) ≫ capOne = capOne := by
  have ht : bundleTwist true (strand ⊗ strand) ≫ capOne = capOne := by
    have h : (β_ strand strand).hom ≫ Curl.curlRight strand ▷ strand ≫ capOne = capOne :=
      Curl.braiding_curl_evaluation curlRight_eq_curlLeft
    have e : bundleTwist true strand = Curl.curlRight strand := bundleTwist_strand true
    rw [bundleTwist_tensor, e, Category.assoc]
    change _ ≫ ((β_ strand strand).hom ≫ (β_ strand strand).hom) ≫ capOne = capOne
    rw [tensorHom_def', Category.assoc, Category.assoc,
      BraidedCategory.braiding_naturality_left_assoc,
      BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_right_assoc, h, h]
  cases b
  · have h := bundleTwist_pair_comp false
    rw [Bool.not_false] at h
    nth_rewrite 1 [← ht]
    rw [reassoc_of% h]
  · exact ht

/-- The double crossing of the opposite sign is trivial on the unit. -/
theorem omega_unit (b : Bool) (A : Local) :
    @ActionAlgebra.omega _ _ _ (signedBraiding b) (𝟙_ Local) A = 𝟙 _ := by
  let := signedBraiding b
  simp [ActionAlgebra.omega]

/-- The maximum of a pair of strands in front of a bundle. -/
def capBeside (A : Local) : (strand ⊗ strand) ⊗ A ⟶ A :=
  capOne ▷ A ≫ (λ_ A).hom

/-- Curls pass a maximum. -/
theorem capBeside_bundleTwist (b : Bool) (A : Local) :
    capBeside A ≫ bundleTwist b A = bundleTwist b _ ≫ capBeside A := by
  have h := @ActionAlgebra.omega_natural _ _ _ (signedBraiding (!b)) _ _ _ _ capOne (𝟙 A)
  rw [omega_unit, Category.comp_id, tensorHom_id] at h
  rw [bundleTwist_tensor]
  simp only [capBeside, Category.assoc]
  rw [← reassoc_of% h, tensorHom_def', Category.assoc, ← comp_whiskerRight_assoc,
    bundleTwist_pair_cap, whisker_exchange_assoc]
  simp

end FurtherNotions.KirbyLocal.Local
