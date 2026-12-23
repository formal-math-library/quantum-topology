/-
Standing handles in the category of Kirby tangles.
-/
import Canon.Lemmas.FurtherNotions.KirbyHandles.NormalForm
import Canon.Lemmas.FurtherNotions.KirbyHandles.RingNaturality

/-!
# Standing handles

A standing handle is a row of nested minima through a dotted unknot.  Tangles can be pushed through
it, full twists of the strands on a foot disappear, the strands on a foot may pass over or under
other strands, a circle which runs once through the handle cancels it, and the handle slides off the
strands of another one.

## Main results

* `FurtherNotions.KirbyHandles.cupAt_tensor`: the nested minima of two bundles side by side.
* `FurtherNotions.KirbyHandles.standing_push`: tangles are pushed through a standing handle.
* `FurtherNotions.KirbyHandles.standing_erase`: a circle through the handle cancels it.
* `FurtherNotions.KirbyHandles.standing_slideOff`: the handle slides off the strands of another one.
-/

open CategoryTheory MonoidalCategory

namespace FurtherNotions.KirbyHandles

open NormalForm Kirby Kirby.KirbyTangleCat

/-- To put `n + m` strands on both sides of a tangle is to put `m` strands there, and then `n`
more. -/
theorem whisker_add_heq (n m : ℕ) {V W : KirbyTangleCat} (f : V ⟶ W) :
    HEq ((KirbyTangleCat.mk (n + m) ◁ f) ▷ KirbyTangleCat.mk (n + m))
      (KirbyTangleCat.mk n ◁ ((KirbyTangleCat.mk m ◁ f) ▷ KirbyTangleCat.mk m) ▷
        KirbyTangleCat.mk n) := by
  have e (v : ℕ) : n + m + v = n + (m + v) := Nat.add_assoc _ _ _
  have e' (v : ℕ) : n + (m + v) + m = n + (m + v + m) := Nat.add_assoc _ _ _
  refine (whiskerRight_heq (congrArg mk (Nat.add_comm n m)) (congrArg mk (e _)) (congrArg mk (e _))
    (tensor_whiskerLeft_heq (KirbyTangleCat.mk n) (KirbyTangleCat.mk m) f)).trans ?_
  refine (whiskerRight_tensor_heq (KirbyTangleCat.mk m) (KirbyTangleCat.mk n) _).trans ?_
  refine (whiskerRight_heq rfl (congrArg mk (e' _)) (congrArg mk (e' _))
    (whisker_assoc_heq (KirbyTangleCat.mk n) (KirbyTangleCat.mk m) _)).trans ?_
  exact whisker_assoc_heq _ _ _

/-- The nested minima of `n + m` strands are those of `m` strands inside those of `n` strands. -/
theorem cupAt_tensor_heq (n m : ℕ) : HEq (cupAt (KirbyTangleCat.mk (n + m)))
    (cupAt (KirbyTangleCat.mk n) ≫ KirbyTangleCat.mk n ◁ ((λ_ (KirbyTangleCat.mk n)).inv ≫
      cupAt (KirbyTangleCat.mk m) ▷ KirbyTangleCat.mk n)) := by
  induction m with
  | zero =>
    rw [show cupAt (KirbyTangleCat.mk 0) = 𝟙 (𝟙_ KirbyTangleCat) from rfl, id_whiskerRight,
      Category.comp_id, leftUnitor_eq, eqToIso.inv, whiskerLeft_eqToHom]
    exact (KirbyTangleCat.comp_eqToHom_heq _ _).symm
  | succ m ih =>
    change HEq (cupAt (KirbyTangleCat.mk (n + m + 1))) _
    rw [cupAt_succ, cupAt_succ, ← Category.assoc]
    refine (KirbyTangleCat.comp_eqToHom_heq _ _).trans ?_
    rw [comp_whiskerRight, comp_whiskerRight, eqToHom_whiskerRight,
      ← Category.assoc (λ_ (KirbyTangleCat.mk n)).inv, ← Category.assoc _ _ (eqToHom _),
      MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToHom, ← Category.assoc]
    refine HEq.trans ?_ (KirbyTangleCat.comp_eqToHom_heq _ _).symm
    rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc]
    have e : n + m + (n + m) = n + (m + m + n) := by omega
    have e' : n + m + 2 + (n + m) = n + (m + 2 + m + n) := by omega
    exact comp_heq_comp rfl (congrArg mk e) (congrArg mk e') ih (whisker_add_heq n m cupOne)

/-- The nested minima of two bundles side by side. -/
theorem cupAt_tensor (A B : KirbyTangleCat) (h : A ⊗ B = B ⊗ A) :
    cupAt (A ⊗ B) ≫ (A ⊗ B) ◁ eqToHom h =
      cupAt A ≫ A ◁ ((λ_ A).inv ≫ cupAt B ▷ A ≫ (α_ B B A).hom) ≫ (α_ A B (B ⊗ A)).inv := by
  rw [← Category.assoc (λ_ A).inv, MonoidalCategory.whiskerLeft_comp _ _ (α_ B B A).hom,
    associator_eq, associator_eq, eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom,
    whiskerLeft_eqToHom, Category.assoc, eqToHom_trans, ← Category.assoc]
  exact eq_of_heq ((KirbyTangleCat.comp_eqToHom_heq _ _).trans
    ((cupAt_tensor_heq A.ends B.ends).trans (KirbyTangleCat.comp_eqToHom_heq _ _).symm))

/-- The innermost pair of ends is joined by a maximum. -/
theorem innerCap_eq (A : KirbyTangleCat) (h : A ⊗ strand = strand ⊗ A)
    (h' : (A ⊗ strand) ⊗ (A ⊗ strand) = (A ⊗ (strand ⊗ strand)) ⊗ A) :
    eqToHom h' ≫ (A ◁ capOne) ▷ A = (A ⊗ strand) ◁ eqToHom h ≫ (α_ A strand (strand ⊗ A)).hom ≫
      A ◁ ((α_ strand strand A).inv ≫ capOne ▷ A ≫ (λ_ A).hom) := by
  have e : (A ◁ capOne) ▷ A = (α_ A (strand ⊗ strand) A).hom ≫ A ◁ (capOne ▷ A ≫ (λ_ A).hom) := by
    have e' : (A ◁ capOne) ▷ A ≫ (ρ_ A).hom ▷ A =
        (α_ A (strand ⊗ strand) A).hom ≫ A ◁ (capOne ▷ A ≫ (λ_ A).hom) := by monoidal
    rw [rightUnitor_eq, eqToIso.hom, eqToHom_whiskerRight] at e'
    exact (Category.comp_id _).symm.trans e'
  rw [e, MonoidalCategory.whiskerLeft_comp _ (α_ strand strand A).inv]
  simp only [← Category.assoc]
  congr 1
  rw [whiskerLeft_eqToHom, associator_eq, associator_eq, associator_eq, eqToIso.hom, eqToIso.hom,
    eqToIso.inv, whiskerLeft_eqToHom]
  simp only [eqToHom_trans]

/-- The zigzag of nested minima and nested maxima of a bundle is straight. -/
theorem cupAt_capAt (A : KirbyTangleCat) :
    A ◁ cupAt A ≫ (α_ A A A).inv ≫ capAt A ▷ A = (ρ_ A).hom ≫ (λ_ A).inv := by
  let := bundlePairing A
  have h := ExactPairing.coevaluation_evaluation A A
  rwa [bundlePairing_coevaluation, bundlePairing_evaluation] at h

/-- Strands which fill a dotted unknot may pass over other strands or under them. -/
theorem ringAt_whiskerRight_comp_braiding (A P : KirbyTangleCat) :
    ringAt A ▷ P ≫ (β_ A P).hom = ringAt A ▷ P ≫ (β_ P A).inv := by
  rw [← cancel_mono (β_ P A).hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    BraidedCategory.braiding_naturality_left_assoc, ringAt_comp_braiding,
    BraidedCategory.braiding_inv_naturality_right, Iso.hom_inv_id_assoc]

/-- A dotted unknot around a bundle and further strands slides off the bundle over a dotted unknot
above it which the bundle fills. -/
theorem ringAt_tensor_comp_whiskerRight (A B : KirbyTangleCat) :
    ringAt (A ⊗ B) ≫ ringAt A ▷ B = (ringAt A ⊗ₘ ringAt B) := by
  rw [← cancel_mono (β_ A B).hom, Category.assoc, BraidedCategory.braiding_naturality_left,
    reassoc_of% (ringAt_naturality (β_ A B).hom), ringAt_tensor_comp_ringAt,
    BraidedCategory.braiding_naturality]

/-- In a standing handle the dotted unknot may be put round the strands of the other foot. -/
theorem standing_eq (A : KirbyTangleCat) : standing A = cupAt A ≫ ringAt A ▷ A :=
  (ringAt_turn_cup A).symm

/-- A tangle is pushed through a standing handle. -/
theorem standing_push {A B : KirbyTangleCat} (f : A ⟶ B) (g : B ⟶ A)
    (h : cupAt A ≫ A ◁ f = cupAt B ≫ g ▷ B) : standing A ≫ A ◁ f = standing B ≫ g ▷ B := by
  rw [standing, standing, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ringAt_naturality, MonoidalCategory.whiskerLeft_comp, reassoc_of% h, whisker_exchange]

/-- A full twist of the strands on a foot disappears. -/
theorem standing_turn (b : Bool) (A : KirbyTangleCat) :
    standing A ≫ A ◁ bundleTwist b A = standing A := by
  rw [standing, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ringAt_comp_bundleTwist]

/-- An arc beside a standing handle may pass over the strands on the near foot or under them. -/
theorem standing_passLeft {P : KirbyTangleCat} (c : 𝟙_ KirbyTangleCat ⟶ P ⊗ P)
    (A : KirbyTangleCat) :
    (c ≫ (ρ_ (P ⊗ P)).inv ≫ (P ⊗ P) ◁ standing A) ≫ (α_ P P (A ⊗ A)).hom ≫
        P ◁ ((α_ P A A).inv ≫ (β_ P A).hom ▷ A) =
      (c ≫ (ρ_ (P ⊗ P)).inv ≫ (P ⊗ P) ◁ standing A) ≫ (α_ P P (A ⊗ A)).hom ≫
        P ◁ ((α_ P A A).inv ≫ (β_ A P).inv ▷ A) := by
  have h (g : P ⊗ A ⟶ A ⊗ P) : (c ≫ (ρ_ (P ⊗ P)).inv ≫ (P ⊗ P) ◁ standing A) ≫
      (α_ P P (A ⊗ A)).hom ≫ P ◁ ((α_ P A A).inv ≫ g ▷ A) =
        c ≫ P ◁ ((ρ_ P).inv ≫ P ◁ cupAt A ≫ (α_ P A A).inv ≫ (P ◁ ringAt A ≫ g) ▷ A) := by
    rw [standing_eq]
    monoidal
  rw [h, h, ringAt_comp_braiding]

/-- The strands on the near foot of a standing handle may pass over an arc beside it or under it. -/
theorem standing_passRight {P : KirbyTangleCat} (c : 𝟙_ KirbyTangleCat ⟶ P ⊗ P)
    (A : KirbyTangleCat) :
    (standing A ≫ (ρ_ (A ⊗ A)).inv ≫ (A ⊗ A) ◁ c) ≫ (α_ A A (P ⊗ P)).hom ≫
        A ◁ ((α_ A P P).inv ≫ (β_ A P).hom ▷ P) =
      (standing A ≫ (ρ_ (A ⊗ A)).inv ≫ (A ⊗ A) ◁ c) ≫ (α_ A A (P ⊗ P)).hom ≫
        A ◁ ((α_ A P P).inv ≫ (β_ P A).inv ▷ P) := by
  have h (g : A ⊗ P ⟶ P ⊗ A) : (standing A ≫ (ρ_ (A ⊗ A)).inv ≫ (A ⊗ A) ◁ c) ≫
      (α_ A A (P ⊗ P)).hom ≫ A ◁ ((α_ A P P).inv ≫ g ▷ P) =
        cupAt A ≫ (ρ_ (A ⊗ A)).inv ≫ (A ⊗ A) ◁ c ≫ (α_ A A (P ⊗ P)).hom ≫
          A ◁ ((α_ A P P).inv ≫ (ringAt A ▷ P ≫ g) ▷ P) := by
    calc _ = cupAt A ≫ (ρ_ (A ⊗ A)).inv ≫ (((A ◁ ringAt A) ▷ 𝟙_ KirbyTangleCat ≫ (A ⊗ A) ◁ c) ≫
          (α_ A A (P ⊗ P)).hom ≫ A ◁ ((α_ A P P).inv ≫ g ▷ P)) := by
          rw [standing]
          monoidal
      _ = _ := by
          rw [← whisker_exchange]
          monoidal
  rw [h, h, ringAt_whiskerRight_comp_braiding]

/-- A standing handle through which a circle runs once goes away with the circle. -/
theorem standing_erase (A : KirbyTangleCat) (h : A ⊗ strand = strand ⊗ A) :
    standing (A ⊗ strand) ≫ (A ⊗ strand) ◁ eqToHom h ≫ (α_ A strand (strand ⊗ A)).hom ≫
      A ◁ ((α_ strand strand A).inv ≫ capOne ▷ A ≫ (λ_ A).hom) = cupAt A := by
  have e : standing (A ⊗ strand) ≫ (A ⊗ strand) ◁ eqToHom h =
      (cupAt (A ⊗ strand) ≫ (A ⊗ strand) ◁ eqToHom h) ≫ (A ⊗ strand) ◁ ringAt (strand ⊗ A) := by
    rw [standing, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, ringAt_naturality]
  rw [reassoc_of% e, reassoc_of% (cupAt_tensor A strand h), nestedCup_strand]
  calc _ = cupAt A ≫ A ◁ ((λ_ A).inv ≫ cupOne ▷ A ≫ (α_ strand strand A).hom ≫
        strand ◁ ringAt (strand ⊗ A) ≫ (α_ strand strand A).inv ≫ capOne ▷ A ≫ (λ_ A).hom) := by
        monoidal
    _ = cupAt A ≫ A ◁ ((λ_ A).inv ≫ cupOne ▷ A ≫ action A) := rfl
    _ = _ := by
        rw [cupOne_action, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- The maxima from a bundle to the first strands of a handle. -/
theorem ringAt_comp_slide (A B : KirbyTangleCat) (h : A ⊗ B = B ⊗ A) :
    ringAt A ≫ (ρ_ A).inv ≫ A ◁ (standing (A ⊗ B) ≫ (A ⊗ B) ◁ eqToHom h) ≫
      (α_ A (A ⊗ B) (B ⊗ A)).inv ≫
        ((α_ A A B).inv ≫ capAt A ▷ B ≫ (λ_ B).hom) ▷ (B ⊗ A) =
      ringAt A ≫ (λ_ A).inv ≫ standing B ▷ A ≫ (α_ B B A).hom := by
  have e : standing (A ⊗ B) ≫ (A ⊗ B) ◁ eqToHom h =
      (cupAt (A ⊗ B) ≫ (A ⊗ B) ◁ eqToHom h) ≫ ringAt (A ⊗ B) ▷ (B ⊗ A) := by
    rw [standing_eq, Category.assoc, Category.assoc, whisker_exchange]
  rw [e, cupAt_tensor A B h]
  have key : ringAt A ▷ (A ⊗ B) ≫ A ◁ ringAt (A ⊗ B) ≫ (α_ A A B).inv ≫ capAt A ▷ B =
      ringAt A ▷ (A ⊗ B) ≫ A ◁ A ◁ ringAt B ≫ (α_ A A B).inv ≫ capAt A ▷ B := by
    calc _ = A ◁ ringAt (A ⊗ B) ≫ (α_ A A B).inv ≫ (ringAt A ▷ A ≫ capAt A) ▷ B := by
          rw [← whisker_exchange_assoc]
          monoidal
      _ = A ◁ (ringAt (A ⊗ B) ≫ ringAt A ▷ B) ≫ (α_ A A B).inv ≫ capAt A ▷ B := by
          rw [ringAt_turn]
          monoidal
      _ = A ◁ A ◁ ringAt B ≫ (α_ A A B).inv ≫ (A ◁ ringAt A ≫ capAt A) ▷ B := by
          rw [ringAt_tensor_comp_whiskerRight, tensorHom_def']
          monoidal
      _ = _ := by
          rw [← ringAt_turn, ← whisker_exchange_assoc]
          monoidal
  set X : A ⟶ B ⊗ (B ⊗ A) := (λ_ A).inv ≫ cupAt B ▷ A ≫ (α_ B B A).hom with hX
  calc _ = (ρ_ A).inv ≫ (ringAt A ▷ 𝟙_ KirbyTangleCat ≫ A ◁ (cupAt A ≫ A ◁ X ≫
        (α_ A B (B ⊗ A)).inv)) ≫ A ◁ ringAt (A ⊗ B) ▷ (B ⊗ A) ≫ (α_ A (A ⊗ B) (B ⊗ A)).inv ≫
          ((α_ A A B).inv ≫ capAt A ▷ B ≫ (λ_ B).hom) ▷ (B ⊗ A) := by monoidal
    _ = (ρ_ A).inv ≫ A ◁ (cupAt A ≫ A ◁ X ≫ (α_ A B (B ⊗ A)).inv) ≫
        (α_ A (A ⊗ B) (B ⊗ A)).inv ≫ (ringAt A ▷ (A ⊗ B) ≫ A ◁ ringAt (A ⊗ B) ≫
          (α_ A A B).inv ≫ capAt A ▷ B) ▷ (B ⊗ A) ≫ (λ_ B).hom ▷ (B ⊗ A) := by
        rw [← whisker_exchange]
        monoidal
    _ = (ρ_ A).inv ≫ (A ◁ (cupAt A ≫ A ◁ X ≫ (α_ A B (B ⊗ A)).inv) ≫
        ringAt A ▷ ((A ⊗ B) ⊗ (B ⊗ A))) ≫ (α_ A (A ⊗ B) (B ⊗ A)).inv ≫
          (A ◁ A ◁ ringAt B ≫ (α_ A A B).inv ≫ capAt A ▷ B) ▷ (B ⊗ A) ≫
            (λ_ B).hom ▷ (B ⊗ A) := by
        rw [key]
        monoidal
    _ = ringAt A ≫ (ρ_ A).inv ≫ A ◁ cupAt A ≫ (α_ A A A).inv ≫
        ((A ⊗ A) ◁ (X ≫ ringAt B ▷ (B ⊗ A)) ≫ capAt A ▷ (B ⊗ (B ⊗ A))) ≫
          (λ_ (B ⊗ (B ⊗ A))).hom := by
        rw [whisker_exchange]
        monoidal
    _ = ringAt A ≫ (ρ_ A).inv ≫ (A ◁ cupAt A ≫ (α_ A A A).inv ≫ capAt A ▷ A) ≫ (λ_ A).hom ≫
        X ≫ ringAt B ▷ (B ⊗ A) := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [cupAt_capAt, standing_eq, hX]
        monoidal

/-- A standing handle slides off the strands of another one. -/
theorem standing_slideOff (A B : KirbyTangleCat) (h : A ⊗ B = B ⊗ A) :
    (standing A ≫ (ρ_ (A ⊗ A)).inv ≫ (A ⊗ A) ◁ standing (A ⊗ B)) ≫
        (α_ A A ((A ⊗ B) ⊗ (A ⊗ B))).hom ≫ A ◁ ((α_ A (A ⊗ B) (A ⊗ B)).inv ≫
          ((α_ A A B).inv ≫ capAt A ▷ B ≫ (λ_ B).hom) ▷ (A ⊗ B)) =
      (standing A ≫ (ρ_ (A ⊗ A)).inv ≫ (A ⊗ A) ◁ standing B) ≫ (α_ A A (B ⊗ B)).hom ≫
        A ◁ ((β_ A (B ⊗ B)).hom ≫ (α_ B B A).hom ≫ B ◁ eqToHom h.symm) := by
  rw [← cancel_mono (A ◁ B ◁ eqToHom h)]
  calc _ = cupAt A ≫ A ◁ (ringAt A ≫ (ρ_ A).inv ≫ A ◁ standing (A ⊗ B) ≫
        (α_ A (A ⊗ B) (A ⊗ B)).inv ≫ ((α_ A A B).inv ≫ capAt A ▷ B ≫ (λ_ B).hom) ▷ (A ⊗ B) ≫
          B ◁ eqToHom h) := by
        rw [standing]
        monoidal
    _ = cupAt A ≫ A ◁ (ringAt A ≫ (ρ_ A).inv ≫ A ◁ (standing (A ⊗ B) ≫ (A ⊗ B) ◁ eqToHom h) ≫
        (α_ A (A ⊗ B) (B ⊗ A)).inv ≫
          ((α_ A A B).inv ≫ capAt A ▷ B ≫ (λ_ B).hom) ▷ (B ⊗ A)) := by
        rw [← whisker_exchange]
        monoidal
    _ = cupAt A ≫ A ◁ (ringAt A ≫ (ρ_ A).inv ≫ (A ◁ standing B ≫ (β_ A (B ⊗ B)).hom) ≫
        (α_ B B A).hom) := by
        rw [ringAt_comp_slide, BraidedCategory.braiding_naturality_right,
          braiding_tensorUnit_right]
        simp
    _ = cupAt A ≫ A ◁ (ringAt A ≫ (ρ_ A).inv ≫ (A ◁ standing B ≫ (β_ A (B ⊗ B)).hom) ≫
        (α_ B B A).hom ≫ B ◁ (eqToHom h.symm ≫ eqToHom h)) := by
        rw [eqToHom_trans, eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    _ = _ := by
        rw [show standing A = cupAt A ≫ A ◁ ringAt A from rfl]
        monoidal

end FurtherNotions.KirbyHandles
