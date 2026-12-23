/-
The value of a framed tangle in an enlargement of the category of Kirby tangles.
-/
import Canon.Lemmas.Autonomous.ListTensorCongr
import Canon.Lemmas.FurtherNotions.KirbyPlug.Row
import Canon.Lemmas.FurtherNotions.KirbyValue.TangleValue
import Canon.Lemmas.StatementNotions.RelativeCobordism.Reads

/-!
# The value of a framed tangle in an enlargement of the category of Kirby tangles

A framed tangle is read as a class of Kirby tangles without dotted unknots
(`StatementNotions.KirbyReading.IsReadAs`).  In an enlargement of the category of Kirby tangles
(`FurtherNotions.KirbyPlug.Enlargement`) a ribbon diagram without coupons, all of whose ribbons are
coloured by one strand, has this class as its value.  As the objects of both are rows of ends with
different names, the statements are heterogeneous equalities.

## Main definitions

* `readClass f`: the class of Kirby tangles read from a class of framed tangles.

## Main results

* `classVal_heq`: the value of a class of framed tangles is the class read from it.
* `presentedVal_heq_of_isReadAs`: the value of a diagram of strands.
-/

open CategoryTheory MonoidalCategory Autonomous TangleB TangleB.RibbonCat
open Kirby Kirby.KirbyTangleCat
open StatementNotions StatementNotions.KirbyReading

universe w

noncomputable section

namespace FurtherNotions.KirbyValue

attribute [local instance] rightRigidCategory Kirby.KirbyTangleCat.strandPairing

variable {u v w z : List Bool}

/-! ### The class read from a class of framed tangles -/

/-- The class of Kirby tangles read from a class of framed tangles. -/
def readClass (f : FramedHom v w) : KirbyTangleCat.mk v.length ⟶ KirbyTangleCat.mk w.length :=
  reading.map (FT.wordHom (v := ofList v) (w := ofList w) f)

/-- The class of a morphism of the presented ribbon category is read as the image of the
morphism. -/
theorem readClass_real (m : ofList v ⟶ ofList w) :
    readClass (FramedHom.stacking.real m) = reading.map m :=
  congrArg reading.map (FT.wordHom_classFunctor_map m)

/-- Vertical strands are read as an identity. -/
theorem readClass_strands (v : List Bool) : readClass (FramedHom.strands v) = 𝟙 _ := by
  have h := readClass_real (𝟙 (ofList v))
  rw [FramedHom.stacking.real_id] at h
  exact h.trans (reading.map_id _)

/-- Classes are read piece by piece when framed tangles are put on top of each other. -/
theorem readClass_comp (f : FramedHom u v) (g : FramedHom v w) :
    readClass (FramedHom.comp f g) = readClass f ≫ readClass g :=
  (congrArg reading.map (FramedHom.wordHom_comp f g)).trans (reading.map_comp _ _)

/-- Classes are read piece by piece when framed tangles are put side by side. -/
theorem readClass_tensor (f : FramedHom u v) (g : FramedHom w z) :
    HEq (readClass (FramedHom.tensor f g)) (readClass f ⊗ₘ readClass g) :=
  (heq_of_eq (congrArg reading.map (FramedHom.wordHom_tensor f g))).trans (reading_tensorHom _ _)

/-- The positive crossing of two strands is read as the braiding, whatever their directions. -/
theorem readClass_crossing_true (s t : Bool) :
    readClass (FramedHom.crossing true s t) = (β_ strand strand).hom := by
  rw [← FramedHom.stacking.real_X_hom s t]
  exact (readClass_real _).trans (reading_X_hom s t)

/-- The negative crossing of two strands is read as the inverse of the braiding. -/
theorem readClass_crossing_false (s t : Bool) :
    readClass (FramedHom.crossing false s t) = (β_ strand strand).inv := by
  rw [← FramedHom.stacking.real_X_inv t s]
  exact (readClass_real _).trans (reading_X_inv t s)

/-- A minimum is read as the minimum of Kirby tangles, in both directions. -/
theorem readClass_cup (s : Bool) : readClass (FramedHom.cup s) = cupOne := by
  rw [← FramedHom.stacking.real_cup s]
  exact (readClass_real _).trans (reading_cup s)

/-- A maximum is read as the maximum of Kirby tangles, in both directions. -/
theorem readClass_cap (s : Bool) : readClass (FramedHom.cap s) = capOne := by
  rw [← FramedHom.stacking.real_cap s]
  exact (readClass_real _).trans (reading_cap s)

open FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement

variable {E : Enlargement.{w} kirbyRings}

/-! ### Changes of names in an enlargement -/

/-- Morphisms that differ by the names of their ends do so in an enlargement too. -/
theorem incl_heq {A A' B B' : KirbyTangleCat} {f : A ⟶ B} {f' : A' ⟶ B'} (hA : A = A')
    (hB : B = B') (h : HEq f f') :
    HEq (incl f : (⟨A⟩ : E.Obj) ⟶ ⟨B⟩) (incl f' : (⟨A'⟩ : E.Obj) ⟶ ⟨B'⟩) := by
  subst hA hB
  rw [eq_of_heq h]

/-- A strand has the same colour in both directions, as it is its own dual. -/
theorem valuationObj_strand (s : Bool) : valuationObj (⟨strand⟩ : E.Obj) s = ⟨strand⟩ := by
  cases s <;> rfl

/-- A row of strands in any directions has the bundle of that many strands as its colour. -/
theorem listObj_strand (v : List Bool) :
    listObj (valuationObj (⟨strand⟩ : E.Obj)) v = ⟨KirbyTangleCat.mk v.length⟩ := by
  induction v with
  | nil => rfl
  | cons s v ih =>
    rw [listObj, ih, valuationObj_strand]
    exact congrArg (fun n => (⟨KirbyTangleCat.mk n⟩ : E.Obj)) (Nat.add_comm 1 v.length)

/-- In an enlargement the right unitor is the identity between equal objects. -/
theorem rightUnitor_hom_eq (A : E.Obj) : (ρ_ A).hom = eqToHom (rfl : A ⊗ 𝟙_ E.Obj = A) := by
  obtain ⟨h, e⟩ := IsStrict.exists_rightUnitor_eq A
  rw [e, eqToIso.hom]

/-- In an enlargement the inverse of the right unitor is the identity between equal objects. -/
theorem rightUnitor_inv_eq (A : E.Obj) : (ρ_ A).inv = eqToHom (rfl : A = A ⊗ 𝟙_ E.Obj) := by
  obtain ⟨h, e⟩ := IsStrict.exists_rightUnitor_eq A
  rw [e, eqToIso.inv]

/-! ### The values of the generators -/

/-- The value of a crossing of two strands is the class read from it. -/
theorem classVal_crossing_heq (p s t : Bool) :
    HEq (classVal (E.isRibbon_twistIso isRibbon_twist) (⟨strand⟩ : E.Obj)
      (FramedHom.crossing p s t))
    (incl (readClass (FramedHom.crossing p s t)) : (⟨_⟩ : E.Obj) ⟶ ⟨_⟩) := by
  have h (f : (⟨strand⟩ : E.Obj) ⊗ ⟨strand⟩ ⟶ (⟨strand⟩ : E.Obj) ⊗ ⟨strand⟩) :
      HEq ((⟨strand⟩ : E.Obj) ◁ (ρ_ (⟨strand⟩ : E.Obj)).hom ≫ f ≫
        (⟨strand⟩ : E.Obj) ◁ (ρ_ (⟨strand⟩ : E.Obj)).inv) f := by
    rw [rightUnitor_hom_eq, rightUnitor_inv_eq, whiskerLeft_eqToHom]
    exact (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl)
  rw [classVal_crossing]
  cases p
  · rw [readClass_crossing_false, valuation_map_cross_false]
    cases s <;> cases t <;> exact h (β_ (⟨strand⟩ : E.Obj) ⟨strand⟩).inv
  · rw [readClass_crossing_true, valuation_map_cross_true]
    cases s <;> cases t <;> exact h (β_ (⟨strand⟩ : E.Obj) ⟨strand⟩).hom

/-- In an enlargement the coevaluation of a strand is the minimum. -/
theorem coevaluation_strand : η_ (⟨strand⟩ : E.Obj) (⟨strand⟩ : E.Obj)ᘁ = incl cupOne :=
  congrArg E.of ((bundlePairing_coevaluation strand).trans nestedCup_strand)

/-- In an enlargement the evaluation of a strand is the maximum. -/
theorem evaluation_strand : ε_ (⟨strand⟩ : E.Obj) (⟨strand⟩ : E.Obj)ᘁ = incl capOne :=
  congrArg E.of ((bundlePairing_evaluation strand).trans nestedCap_strand)

/-- The minimum with a crossing and a curl is the minimum. -/
theorem cupOne_turn : (cupOne ≫ (β_ strand strand).inv) ≫ strand ◁ bundleTwist false strand =
    cupOne := by
  have h : cupOne ≫ (β_ strand strand).hom ≫ bundleTwist true strand ▷ strand = cupOne := by
    rw [bundleTwist_true_strand]
    exact Curl.coevaluation_braiding_curl curlRight_eq_curlLeft
  nth_rewrite 1 [← h]
  simp only [Category.assoc]
  rw [BraidedCategory.braiding_inv_naturality_left_assoc, ← MonoidalCategory.whiskerLeft_comp,
    show bundleTwist true strand ≫ bundleTwist false strand = 𝟙 _ from bundleTwist_comp true strand,
    MonoidalCategory.whiskerLeft_id, Category.comp_id, Iso.hom_inv_id, Category.comp_id]

/-- The maximum with a crossing and a curl is the maximum. -/
theorem capOne_turn : bundleTwist true strand ▷ strand ≫ (β_ strand strand).hom ≫ capOne =
    capOne := by
  have h : (β_ strand strand).hom ≫ bundleTwist true strand ▷ strand ≫ capOne = capOne := by
    rw [bundleTwist_true_strand]
    exact Curl.braiding_curl_evaluation curlRight_eq_curlLeft
  have h' : bundleTwist true strand ▷ strand ≫ capOne =
      strand ◁ bundleTwist true strand ≫ capOne := by
    rw [bundleTwist_true_strand]
    exact Curl.curl_turn curlRight_eq_curlLeft
  rw [BraidedCategory.braiding_naturality_left_assoc, ← h', h]

/-- The minimum in the other direction is the minimum. -/
theorem twistedPairing_coevaluation_strand :
    @ExactPairing.coevaluation E.Obj _ _ (⟨strand⟩ᘁ : E.Obj) ⟨strand⟩
      (TensorCat.twistedPairing E.twistIso ⟨strand⟩) = incl cupOne := by
  refine (Pivotal.twistedSwap_coevaluation _ _ _).trans (Eq.trans ?_ (congrArg incl cupOne_turn))
  rw [coevaluation_strand]
  exact (congrArg (_ ≫ ·) (whiskerLeft_incl _ _)).trans
    ((congrArg (· ≫ _) (incl_comp _ _)).trans (incl_comp _ _))

/-- The maximum in the other direction is the maximum. -/
theorem twistedPairing_evaluation_strand :
    @ExactPairing.evaluation E.Obj _ _ (⟨strand⟩ᘁ : E.Obj) ⟨strand⟩
      (TensorCat.twistedPairing E.twistIso ⟨strand⟩) = incl capOne := by
  refine (Pivotal.twistedSwap_evaluation _ _ _).trans (Eq.trans ?_ (congrArg incl capOne_turn))
  rw [Pivotal.swapEvaluation, evaluation_strand]
  exact (congrArg (· ≫ _) (incl_whiskerRight _ _)).trans
    ((congrArg (_ ≫ ·) (incl_comp _ _)).trans (incl_comp _ _))

/-- The value of a minimum is the class read from it. -/
theorem classVal_cup_heq (s : Bool) :
    HEq (classVal (E.isRibbon_twistIso isRibbon_twist) (⟨strand⟩ : E.Obj) (FramedHom.cup s))
      (incl (readClass (FramedHom.cup s)) : (⟨_⟩ : E.Obj) ⟶ ⟨_⟩) := by
  rw [classVal_cup, readClass_cup]
  cases s
  · rw [valuation_map_cup_false, twistedPairing_coevaluation_strand, rightUnitor_inv_eq,
      whiskerLeft_eqToHom]
    exact (comp_eqToHom_heq_iff _ _ _).2 HEq.rfl
  · rw [valuation_map_cup_true, coevaluation_strand, rightUnitor_inv_eq, whiskerLeft_eqToHom]
    exact (comp_eqToHom_heq_iff _ _ _).2 HEq.rfl

/-- The value of a maximum is the class read from it. -/
theorem classVal_cap_heq (s : Bool) :
    HEq (classVal (E.isRibbon_twistIso isRibbon_twist) (⟨strand⟩ : E.Obj) (FramedHom.cap s))
      (incl (readClass (FramedHom.cap s)) : (⟨_⟩ : E.Obj) ⟶ ⟨_⟩) := by
  rw [classVal_cap, readClass_cap]
  cases s
  · rw [valuation_map_cap_false, twistedPairing_evaluation_strand, rightUnitor_hom_eq,
      whiskerLeft_eqToHom]
    exact (eqToHom_comp_heq_iff _ _ _).2 HEq.rfl
  · rw [valuation_map_cap_true, evaluation_strand, rightUnitor_hom_eq, whiskerLeft_eqToHom]
    exact (eqToHom_comp_heq_iff _ _ _).2 HEq.rfl

/-! ### The values of classes and of diagrams -/

/-- The comparison of the strands of a concatenation with those of its two parts is a change of
names. -/
theorem exists_appIso_eq (v w : List Bool) :
    ∃ h, appIso (valuationObj (⟨strand⟩ : E.Obj)) v w = eqToIso h := by
  induction v with
  | nil =>
    obtain ⟨h, e⟩ := IsStrict.exists_leftUnitor_eq (listObj (valuationObj (⟨strand⟩ : E.Obj)) w)
    exact ⟨h.symm, congrArg Iso.symm e⟩
  | cons s v ih =>
    obtain ⟨h, e⟩ := ih
    obtain ⟨h', e'⟩ := IsStrict.exists_associator_eq (valuationObj (⟨strand⟩ : E.Obj) s)
      (listObj (valuationObj (⟨strand⟩ : E.Obj)) v) (listObj (valuationObj (⟨strand⟩ : E.Obj)) w)
    rw [appIso_cons, e, e']
    refine ⟨(congrArg (_ ⊗ ·) h).trans h'.symm, ?_⟩
    ext
    rw [Iso.trans_hom, whiskerLeftIso_hom, eqToIso.hom, whiskerLeft_eqToHom]
    exact eqToHom_trans _ h'.symm

/-- **The value of a class of framed tangles is the class of Kirby tangles read from it.** -/
theorem classVal_heq (f : FramedHom v w) :
    HEq (classVal (E.isRibbon_twistIso isRibbon_twist) (⟨strand⟩ : E.Obj) f)
      (incl (readClass f) : (⟨_⟩ : E.Obj) ⟶ ⟨_⟩) := by
  have h := FramedHom.isGenerated f
  have hc {A A' B B' D D' : E.Obj} (hA : A = A') (hB : B = B') (hD : D = D') {f : A ⟶ B}
      {g : B ⟶ D} {f' : A' ⟶ B'} {g' : B' ⟶ D'} (hf : HEq f f') (hg : HEq g g') :
      HEq (f ≫ g) (f' ≫ g') := by
    subst hA hB hD hf hg
    rfl
  induction h with
  | strands v =>
    rw [classVal_strands, readClass_strands, listObj_strand]
    exact HEq.rfl
  | crossing p s t => exact classVal_crossing_heq p s t
  | cup s => exact classVal_cup_heq s
  | cap s => exact classVal_cap_heq s
  | comp _ _ hf hg =>
    rw [classVal_comp, readClass_comp]
    exact (hc (listObj_strand _) (listObj_strand _) (listObj_strand _) hf hg).trans
      (heq_of_eq (incl_comp _ _))
  | @tensor u v w z f g _ _ hf hg =>
    obtain ⟨h, e⟩ := exists_appIso_eq (E := E) u w
    obtain ⟨h', e'⟩ := exists_appIso_eq (E := E) v z
    rw [classVal_tensor, e, e', eqToIso.hom, eqToIso.inv]
    refine ((eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl)).trans
      ((MonoidalCategory.tensorHom_heq (listObj_strand _) (listObj_strand _) (listObj_strand _)
        (listObj_strand _) hf hg).trans ?_)
    refine (heq_of_eq (incl_tensorHom _ _)).trans (incl_heq ?_ ?_ (readClass_tensor f g).symm)
    · exact congrArg KirbyTangleCat.mk List.length_append.symm
    · exact congrArg KirbyTangleCat.mk List.length_append.symm

/-- The comparison of the two tensor products of a list is a change of names. -/
theorem exists_tensorListIso_eq {S : Type*} (o : S → E.Obj) (l : List S) :
    ∃ h, RibbonGraphB.tensorListIso o l = eqToIso h := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons x l ih =>
    obtain ⟨h, e⟩ := ih
    have hc : ∃ h, RibbonGraphB.tensorListCons (o x) (l.map o) = eqToIso h := by
      cases l with
      | nil =>
        obtain ⟨h, e⟩ := IsStrict.exists_rightUnitor_eq (o x)
        exact ⟨h.symm, congrArg Iso.symm e⟩
      | cons y l => exact ⟨rfl, rfl⟩
    obtain ⟨h', e'⟩ := hc
    refine ⟨h'.trans (congrArg (o x ⊗ ·) h), ?_⟩
    ext
    rw [RibbonGraphB.tensorListIso_cons_hom, e, e', eqToIso.hom, eqToIso.hom, whiskerLeft_eqToHom]
    exact eqToHom_trans _ _

/-- **The value of a diagram of strands** is the class of Kirby tangles read from it. -/
theorem IsDrawnBy.presentedVal_heq {A B : RibbonGraphB.Boundary E.Obj} {f : FramedHom v w}
    {D : RibbonGraphB.Diagram A B} (hD : IsDrawnBy ⟨strand⟩ f D) (hA : A.IsCentred)
    (hB : B.IsCentred) : HEq (D.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA hB)
      (incl (readClass f) : (⟨_⟩ : E.Obj) ⟶ ⟨_⟩) := by
  obtain ⟨ha, hb⟩ := hD.colWord_eq hA hB
  have key {P : RibbonGraphB.Boundary E.Obj} {u : List Bool}
      (h : P.colWord = u.map (Prod.mk (⟨strand⟩ : E.Obj))) :
      ∃ e, wordIso (⟨strand⟩ : E.Obj) h = eqToIso e := by
    obtain ⟨h', e⟩ := exists_tensorListIso_eq (TangleB.RibbonCat.signedObj (C := E.Obj)) P.colWord
    exact ⟨_, by rw [wordIso, RibbonGraphB.Boundary.evalObjIso, e, eqToIso_trans, eqToIso_trans]⟩
  obtain ⟨h₁, e₁⟩ := key ha
  obtain ⟨h₂, e₂⟩ := key hb
  rw [hD.presentedVal_eq_classVal (E.isRibbon_twistIso isRibbon_twist) hA hB ha hb, e₁, e₂,
    eqToIso.hom, eqToIso.inv]
  exact ((eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl)).trans
    (classVal_heq f)

/-- The value of a diagram of strands without coupons is the class of Kirby tangles read from its
framed tangle. -/
theorem presentedVal_heq_of_isReadAs {A B : RibbonGraphB.Boundary E.Obj}
    {D : RibbonGraphB.Diagram A B} (h0 : D.graph.coupons = 0) (hX : IsColoured ⟨strand⟩ D)
    (hA : A.IsCentred) (hB : B.IsCentred) {n c s t : ℕ} {S : FramedTangleB n c}
    (hS : D.IsTangle S) {x : KirbyTangleCat.mk s ⟶ ⟨t⟩} (hx : IsReadAs S x) :
    HEq (D.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA hB)
      (incl x : (⟨_⟩ : E.Obj) ⟶ ⟨_⟩) := by
  obtain ⟨v, w, m, rfl, rfl, hm, e⟩ := hx
  rw [← eq_of_heq e, ← readClass_real]
  exact IsDrawnBy.presentedVal_heq ⟨h0, hX, n, c, S, hS, hm⟩ hA hB

end FurtherNotions.KirbyValue

end
