import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.SupportLifts

/-!
# Sections with support in one closed part, restricted to another one

Let a map start at the restriction of a complex to a closed part. Then the restriction to the
intersection with another closed part maps to sections with support in the first one, of the
restriction to the other one. Smaller closed parts give commutative squares.

## Main definitions

* `FurtherNotions.WebsterWilliamson.IsUnion V₀ V V'`: an open part is the union of two others.
* `FurtherNotions.WebsterWilliamson.IsUnion.closedPair`: the restriction to two closed parts.
* `FurtherNotions.WebsterWilliamson.IsUnion.closedLift`: the map to the sections with support.
* `FurtherNotions.WebsterWilliamson.closedRestrict`, `FurtherNotions.WebsterWilliamson.sectionsRestrict`:
  the restrictions to smaller closed parts.

## Main results

* `FurtherNotions.WebsterWilliamson.IsUnion.isIso_closedLift`: the map is an isomorphism, if two others
  are.
* `FurtherNotions.WebsterWilliamson.closedLift_comp_sectionsRestrict`,
  `FurtherNotions.WebsterWilliamson.closedLift_comp_sectionsRestrict_of_comp`: the squares.
-/

open CategoryTheory DerivedCategory Functor Limits WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {V V' V₀ : OpenPart S}
  {K L M M₁ M₂ : Plus (WeilSheaf S F R)}

/-- An open part is the union of two others. -/
structure IsUnion (V₀ V V' : OpenPart S) : Prop where
  left_le : V.1 ≤ V₀.1
  right_le : V'.1 ≤ V₀.1
  mem_or_mem (E : Type) [Field E] [Algebra k E] (x : S.Points E) :
    x ∈ V₀.1 E → x ∈ V.1 E ∨ x ∈ V'.1 E

namespace IsUnion

variable (h : IsUnion V₀ V V')

include h

omit [Fintype k] in
theorem symm : IsUnion V₀ V' V :=
  ⟨h.right_le, h.left_le, fun E _ _ x hx ↦ (h.mem_or_mem E x hx).symm⟩

/-- A sheaf vanishes on a union, if it vanishes on both parts. -/
theorem isZero_restriction {Y : WeilSheaf S F R} (hY : IsZero ((restriction F R V).obj Y))
    (hY' : IsZero ((restriction F R V').obj Y)) : IsZero ((restriction F R V₀).obj Y) :=
  isZero_restriction_of_cover (T := {V, V'}) (fun E _ _ x hx ↦ by simpa using h.mem_or_mem E x hx)
    (by simpa using ⟨hY, hY'⟩)

/-- The restriction to two closed parts vanishes on both open parts. -/
theorem isZero_closedPart_closedPart (M : Plus (WeilSheaf S F R)) : IsZero ((extension F R V₀
    false).obj ((closedPart F R V false).obj ((closedPart F R V' false).obj M))) :=
  (isZero_extension_false_iff _).2 fun n ↦ h.isZero_restriction
    (isZero_restriction_homology_closedPart _ n) (isZero_restriction_closedPart_false
      (isZero_restriction_homology_closedPart M n))

variable (F R M) in
/-- The restriction to the intersection of two closed parts maps to the restriction to one after the
other. -/
def closedPair : (closedPart F R V₀ false).obj M ⟶
    (closedPart F R V false).obj ((closedPart F R V' false).obj M) :=
  closedDesc (h.isZero_closedPart_closedPart M) (toClosedPair F R V V' M)

/-- If both complexes vanish on `V'`, then an isomorphism of the sections with support outside `V₀`
is one on those with support outside `V`. -/
theorem isIso_closedPart_map
    (hK : ∀ n, IsZero ((restriction F R V').obj ((Plus.homologyFunctor _ n).obj K)))
    (hL : ∀ n, IsZero ((restriction F R V').obj ((Plus.homologyFunctor _ n).obj L))) {a : K ⟶ L}
    (ha : IsIso ((closedPart F R V₀ true).map a)) : IsIso ((closedPart F R V true).map a) := by
  have key {X : Plus (WeilSheaf S F R)}
      (hX : ∀ n, IsZero ((restriction F R V').obj ((Plus.homologyFunctor _ n).obj X))) :
      IsIso ((fromSupport F R V₀).app ((closedPart F R V true).obj X)) :=
    isIso_fromSupport_app ((isZero_extension_true_iff _).2 fun n ↦ h.isZero_restriction
      ((isZero_extension_true_iff _).1 ((isLocalisation_fromSupport F R V).2.2 X) n)
        (isZero_restriction_closedPart hX n))
  have := key hK
  have := key hL
  have := isIso_closedPart_map_fromSupport (F := F) (R := R) h.left_le K
  have := isIso_closedPart_map_fromSupport (F := F) (R := R) h.left_le L
  have h₁ : IsIso ((closedPart F R V₀ true).map ((closedPart F R V true).map a)) := by
    refine IsIso.of_isIso_fac_right (f := (closedPart F R V₀ true).map ((fromSupport F R V).app L))
      (h := (closedPart F R V₀ true).map ((fromSupport F R V).app K) ≫
        (closedPart F R V₀ true).map a) ?_
    exact ((closedPart F R V₀ true).map_comp _ _).symm.trans ((congrArg (closedPart F R V₀ true).map
      ((fromSupport F R V).naturality a)).trans ((closedPart F R V₀ true).map_comp _ _))
  exact IsIso.of_isIso_fac_left (f := (fromSupport F R V₀).app ((closedPart F R V true).obj K))
    ((fromSupport F R V₀).naturality ((closedPart F R V true).map a)).symm

/-- The restriction to the intersection has support outside `V`. -/
theorem isZero_extension_closedPart (M : Plus (WeilSheaf S F R)) :
    IsZero ((extension F R V true).obj ((closedPart F R V₀ false).obj M)) :=
  (isZero_extension_true_iff _).2 fun n ↦ isZero_sheafRestriction_of_le h.left_le
    (isZero_restriction_homology_closedPart M n)

/-- A map from the restriction to a closed part gives a map from the restriction to an intersection
to the sections with support of the restriction to the other closed part. -/
def closedLift (x : (closedPart F R V false).obj M ⟶ M₁) : (closedPart F R V₀ false).obj M ⟶
    (closedPart F R V true).obj ((closedPart F R V' false).obj M₁) :=
  supportLift (h.isZero_extension_closedPart M)
    (h.symm.closedPair F R M ≫ (closedPart F R V' false).map x)

/-- The projection to the restriction to the intersection. -/
@[reassoc]
theorem toClosed_comp_closedPair :
    (toClosed F R V₀).app M ≫ h.closedPair F R M = toClosedPair F R V V' M :=
  toClosed_comp_closedDesc ..

/-- The map to the restriction to two closed parts is natural. -/
theorem map_comp_closedPair (x : M ⟶ M₁) : (closedPart F R V₀ false).map x ≫ h.closedPair F R M₁ =
    h.closedPair F R M ≫ (closedPart F R V false).map ((closedPart F R V' false).map x) := by
  refine hom_ext_toClosed (h.isZero_closedPart_closedPart M₁) ?_
  have h₁ := (toClosed F R V₀).naturality_assoc x (h.closedPair F R M₁)
  refine h₁.symm.trans ((congrArg (x ≫ ·) h.toClosed_comp_closedPair).trans (Eq.trans ?_
    (h.toClosed_comp_closedPair_assoc _).symm))
  have h₂ := (toClosed F R V').naturality x
  have h₃ := (toClosed F R V).naturality ((closedPart F R V' false).map x)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans
    ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)))
  exact congrArg (_ ≫ ·) h₃

/-- The map to the restriction of the other closed part. -/
@[reassoc]
theorem closedLift_comp (x : (closedPart F R V false).obj M ⟶ M₁) :
    h.closedLift x ≫ (fromSupport F R V).app _ =
      h.symm.closedPair F R M ≫ (closedPart F R V' false).map x :=
  supportLift_comp ..

/-- The map to the sections with support is natural. -/
theorem closedLift_comp_map {L₁ : Plus (WeilSheaf S F R)} {x : (closedPart F R V false).obj M ⟶ M₁}
    {x' : (closedPart F R V false).obj L ⟶ L₁} {u : M ⟶ L} {v : M₁ ⟶ L₁}
    (hx : (closedPart F R V false).map u ≫ x' = x ≫ v) :
    h.closedLift x ≫ (closedPart F R V true).map ((closedPart F R V' false).map v) =
      (closedPart F R V₀ false).map u ≫ h.closedLift x' := by
  refine hom_ext_fromSupport (h.isZero_extension_closedPart M) ?_
  have h₁ := (fromSupport F R V).naturality ((closedPart F R V' false).map v)
  have h₂ := h.symm.map_comp_closedPair u
  rw [Category.assoc, Category.assoc, h.closedLift_comp, h₁, h.closedLift_comp_assoc,
    reassoc_of% h₂, ← Functor.map_comp, hx, Functor.map_comp]
  rfl

/-- The map is an isomorphism, if two others are. -/
theorem isIso_closedLift {x : (closedPart F R V false).obj M ⟶ M₁}
    {x' : (closedPart F R V' false).obj M₁ ⟶ M₂}
    (hx : IsIso ((closedPart F R V' true).map x')) (hy : IsIso ((closedPart F R V₀ true).map
      (h.symm.closedPair F R M ≫ (closedPart F R V' false).map x ≫ x'))) :
    IsIso (h.closedLift x) := by
  refine isIso_supportLift _ (h.isIso_closedPart_map (fun n ↦ ?_) (fun n ↦ ?_) ?_)
  · exact isZero_sheafRestriction_of_le h.right_le (isZero_restriction_homology_closedPart M n)
  · exact isZero_restriction_homology_closedPart M₁ n
  have := isIso_closedPart_map_of_le h.right_le hx
  refine IsIso.of_isIso_fac_right (f := (closedPart F R V₀ true).map x')
    (h := (closedPart F R V₀ true).map (h.symm.closedPair F R M ≫
      (closedPart F R V' false).map x ≫ x')) ?_
  exact ((closedPart F R V₀ true).map_comp _ _).symm.trans (congrArg (closedPart F R V₀ true).map
    (Category.assoc _ _ _))

end IsUnion

section Restrict

variable {W W' W₀ : OpenPart S}

/-- The restriction to a closed part vanishes on a smaller open part. -/
theorem isZero_extension_closedPart_of_le (h : V.1 ≤ W.1) (M : Plus (WeilSheaf S F R)) :
    IsZero ((extension F R V false).obj ((closedPart F R W false).obj M)) :=
  (isZero_extension_false_iff _).2 fun n ↦
    isZero_sheafRestriction_of_le h (isZero_restriction_homology_closedPart M n)

variable (F R M) in
/-- The restriction to a smaller closed part. -/
def closedRestrict (h : V.1 ≤ W.1) :
    (closedPart F R V false).obj M ⟶ (closedPart F R W false).obj M :=
  closedDesc (isZero_extension_closedPart_of_le h M) ((toClosed F R W).app M)

/-- The projection to the restriction to a smaller closed part. -/
@[reassoc]
theorem toClosed_comp_closedRestrict (h : V.1 ≤ W.1) :
    (toClosed F R V).app M ≫ closedRestrict F R M h = (toClosed F R W).app M :=
  toClosed_comp_closedDesc ..

/-- The restriction to a smaller closed part is natural. -/
@[reassoc]
theorem map_comp_closedRestrict (h : V.1 ≤ W.1) (x : M ⟶ M₁) :
    (closedPart F R V false).map x ≫ closedRestrict F R M₁ h =
      closedRestrict F R M h ≫ (closedPart F R W false).map x := by
  refine hom_ext_toClosed (isZero_extension_closedPart_of_le h M₁) ?_
  have h₁ := (toClosed F R V).naturality_assoc x (closedRestrict F R M₁ h)
  refine h₁.symm.trans ((congrArg (x ≫ ·) (toClosed_comp_closedRestrict h)).trans
    (((toClosed F R W).naturality x).trans ?_))
  exact (congrArg (· ≫ _) (toClosed_comp_closedRestrict h)).symm.trans (Category.assoc _ _ _)

/-- A complex that vanishes on an open part vanishes on the smaller ones. -/
theorem isZero_extension_of_le (h : V.1 ≤ W.1) (hK : IsZero ((extension F R W false).obj K)) :
    IsZero ((extension F R V false).obj K) :=
  (isZero_extension_false_iff _).2 fun n ↦
    isZero_sheafRestriction_of_le h ((isZero_extension_false_iff _).1 hK n)

variable (F R M) in
/-- The sections with support in a closed part have support in a larger one, also after the
restriction to a smaller closed part. -/
def sectionsRestrict (hV : W.1 ≤ V.1) (hV' : V'.1 ≤ W'.1) :
    (closedPart F R V true).obj ((closedPart F R V' false).obj M) ⟶
      (closedPart F R W true).obj ((closedPart F R W' false).obj M) :=
  supportLift ((isZero_extension_true_iff _).2 fun n ↦ isZero_sheafRestriction_of_le hV
    ((isZero_extension_true_iff _).1 ((isLocalisation_fromSupport F R V).2.2 _) n))
    ((fromSupport F R V).app _ ≫ closedRestrict F R M hV')

/-- The inclusion of the sections with support in the larger closed part. -/
@[reassoc]
theorem sectionsRestrict_comp (hV : W.1 ≤ V.1) (hV' : V'.1 ≤ W'.1) :
    sectionsRestrict F R M hV hV' ≫ (fromSupport F R W).app _ =
      (fromSupport F R V).app _ ≫ closedRestrict F R M hV' :=
  supportLift_comp ..

/-- Restrictions to two smaller closed parts. -/
theorem closedPair_comp_closedRestrict (h : IsUnion V₀ V V') (h' : IsUnion W₀ W W')
    (hV : V.1 ≤ W.1) (hV' : V'.1 ≤ W'.1) (h₀ : V₀.1 ≤ W₀.1) :
    h.closedPair F R M ≫ closedRestrict F R _ hV ≫ (closedPart F R W false).map
        (closedRestrict F R M hV') = closedRestrict F R M h₀ ≫ h'.closedPair F R M := by
  refine hom_ext_toClosed (isZero_extension_of_le h₀ (h'.isZero_closedPart_closedPart M)) ?_
  refine (h.toClosed_comp_closedPair_assoc _).trans (Eq.trans ?_
    ((toClosed_comp_closedRestrict_assoc h₀ _).trans h'.toClosed_comp_closedPair).symm)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (toClosed_comp_closedRestrict_assoc hV _)).trans ?_)
  refine (congrArg (_ ≫ ·) ((toClosed F R W).naturality (closedRestrict F R M hV')).symm).trans ?_
  exact toClosed_comp_closedRestrict_assoc hV' _

variable (h : IsUnion V₀ V V') (h' : IsUnion W₀ W W') (hW : W.1 ≤ V.1) (hV' : V'.1 ≤ W'.1)

/-- A map from the restriction to a closed part, and two other closed parts. -/
theorem closedLift_comp_sectionsRestrict (hV : V.1 ≤ W.1) (h₀ : V₀.1 ≤ W₀.1)
    {x : (closedPart F R V false).obj M ⟶ M₁} {x' : (closedPart F R W false).obj M ⟶ M₁}
    (hx : closedRestrict F R M hV ≫ x' = x) :
    h.closedLift x ≫ sectionsRestrict F R M₁ hW hV' =
      closedRestrict F R M h₀ ≫ h'.closedLift x' := by
  refine hom_ext_fromSupport ((isZero_extension_true_iff _).2 fun n ↦ isZero_sheafRestriction_of_le
    (hW.trans h.left_le) (isZero_restriction_homology_closedPart M n)) ?_
  have h₂ := closedPair_comp_closedRestrict (F := F) (R := R) (M := M) h.symm h'.symm hV' hV h₀
  rw [Category.assoc, Category.assoc, h'.closedLift_comp, sectionsRestrict_comp,
    h.closedLift_comp_assoc, map_comp_closedRestrict, ← reassoc_of% h₂, ← hx, Functor.map_comp]

variable {Q : OpenPart S} (hQ : IsUnion V W Q) (h₀ : IsUnion V₀ W₀ Q)

/-- The restriction to three closed parts. -/
theorem closedPair_comp_map_closedPair :
    h.symm.closedPair F R M ≫ (closedPart F R V' false).map (hQ.closedPair F R M) ≫
        closedRestrict F R _ hV' = h₀.closedPair F R M ≫ h'.symm.closedPair F R _ := by
  refine hom_ext_toClosed ?_ ?_
  · refine (isZero_extension_false_iff _).2 fun n ↦ h₀.isZero_restriction
      ((isZero_extension_false_iff _).1 (h'.symm.isZero_closedPart_closedPart _) n) ?_
    exact isZero_restriction_closedPart_false (isZero_restriction_closedPart_false
      (isZero_restriction_homology_closedPart M n))
  refine (h.symm.toClosed_comp_closedPair_assoc _).trans (Eq.trans ?_
    (h₀.toClosed_comp_closedPair_assoc _).symm)
  have h₁ := (toClosed F R V').naturality_assoc (hQ.closedPair F R M) (closedRestrict F R _ hV')
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁.symm).trans ?_)
  refine (hQ.toClosed_comp_closedPair_assoc _).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) (Eq.trans ?_ h'.symm.toClosed_comp_closedPair.symm)
  exact congrArg (_ ≫ ·) (toClosed_comp_closedRestrict hV')

/-- A map from the restriction to a closed part that is a composite. -/
theorem closedLift_comp_sectionsRestrict_of_comp {x : (closedPart F R V false).obj M ⟶ M₂}
    {y : (closedPart F R Q false).obj M ⟶ M₁} {x' : (closedPart F R W false).obj M₁ ⟶ M₂}
    (hx : hQ.closedPair F R M ≫ (closedPart F R W false).map y ≫ x' = x) :
    h.closedLift x ≫ sectionsRestrict F R M₂ hQ.left_le hV' =
      h₀.closedPair F R M ≫ (closedPart F R W₀ false).map y ≫ h'.closedLift x' := by
  refine hom_ext_fromSupport ((isZero_extension_true_iff _).2 fun n ↦ isZero_sheafRestriction_of_le
    (hQ.left_le.trans h.left_le) (isZero_restriction_homology_closedPart M n)) ?_
  have h₂ := closedPair_comp_map_closedPair (F := F) (R := R) (M := M) h h' hV' hQ h₀
  have h₃ := h'.symm.map_comp_closedPair y
  simp only [Category.assoc]
  rw [h'.closedLift_comp, sectionsRestrict_comp, h.closedLift_comp_assoc, ← hx, Functor.map_comp,
    Functor.map_comp, reassoc_of% h₃, ← reassoc_of% h₂, Category.assoc, Category.assoc,
    map_comp_closedRestrict, map_comp_closedRestrict_assoc]

end Restrict

end FurtherNotions.WebsterWilliamson
