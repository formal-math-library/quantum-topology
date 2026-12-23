/-
Framed tangles are the ribbon graphs in the cube without coupons.
-/
import Canon.Lemmas.FurtherNotions.CouponGraphs.Expressions
import Canon.Lemmas.FurtherNotions.CouponGraphs.Proofs.ElementaryClasses
import Canon.Lemmas.FurtherNotions.KirbyValue.OneColour

/-!
# Framed tangles among the ribbon graphs in the cube

A ribbon graph in the cube without coupons is a framed tangle, and as a morphism of the category of
ribbon graphs (`FurtherNotions.CouponGraphs.IsGraphOf`) it is this framed tangle.

## Main results

* `FurtherNotions.CouponGraphs.isGraphOf_of_isTangleClass`: the statement above.
* `FurtherNotions.CouponGraphs.exists_isTangleClass`: every framed tangle is a ribbon graph in the cube,
  between all rows with its signs.
-/

open CategoryTheory MonoidalCategory RibbonGraphB RibbonDiagramB TangleB TensorCat
open TensorCat.WithCoupons Published2.RibbonTangle Published2.Links.RibbonTangle

noncomputable section

universe w

namespace FurtherNotions.CouponGraphs

variable {ι : Type w} {X Y Z X' Y' : FreeMonoidalCategory (Plain ι × Bool)}

/-! ### The graph and the class of an expression -/

/-- The framed tangle `f` is both the graph and the class of the expression `T`. -/
def IsRead (T : RibbonDiagramB (Plain ι) X Y)
    (f : ends (signs (Multiset ι) X) ⟶ ends (signs (Multiset ι) Y)) : Prop :=
  (Plain.labelling ι).graphOf T = inclusion.map f ∧ Reads T f

variable (ι) in
/-- The framed tangle `f` is both the graph and the class of an expression. -/
def IsTangleGraph {a b : FT} (f : a ⟶ b) : Prop :=
  ∃ (X Y : FreeMonoidalCategory (Plain ι × Bool)) (T : RibbonDiagramB (Plain ι) X Y)
    (hX : ends (signs (Multiset ι) X) = a) (hY : ends (signs (Multiset ι) Y) = b),
    IsRead T (eqToHom hX ≫ f ≫ eqToHom hY.symm)

theorem IsRead.isTangleGraph {T : RibbonDiagramB (Plain ι) X Y}
    {f : ends (signs (Multiset ι) X) ⟶ ends (signs (Multiset ι) Y)} (h : IsRead T f) :
    IsTangleGraph ι f :=
  ⟨X, Y, T, rfl, rfl, by simpa using h⟩

theorem IsTangleGraph.exists_isRead
    {f : ends (signs (Multiset ι) X) ⟶ ends (signs (Multiset ι) Y)} (h : IsTangleGraph ι f) :
    ∃ T : RibbonDiagramB (Plain ι) X Y, IsRead T f := by
  obtain ⟨X', Y', T, hX, hY, hT, h⟩ := h
  have hs : signs (Multiset ι) X = signs (Multiset ι) X' := hX.symm
  have ht : signs (Multiset ι) Y' = signs (Multiset ι) Y := hY
  obtain ⟨s⟩ := nonempty_hom_of_signs_eq hs
  obtain ⟨t⟩ := nonempty_hom_of_signs_eq ht
  obtain ⟨_, e⟩ := exists_signsFunctor_map_eq (K := Multiset ι) s
  obtain ⟨_, e'⟩ := exists_signsFunctor_map_eq (K := Multiset ι) t
  refine ⟨.comp (.struct s) (.comp T (.struct t)), ?_, ?_⟩
  · have key : ∀ {a b a' b' : FT} (f : a ⟶ b) (ha : a' = a) (hb : b' = b)
        (ha' : (inclusion.obj a : AllGraphs (Multiset ι)) = inclusion.obj a')
        (hb' : (inclusion.obj b' : AllGraphs (Multiset ι)) = inclusion.obj b),
        eqToHom ha' ≫ inclusion.map (eqToHom ha ≫ f ≫ eqToHom hb.symm) ≫ eqToHom hb' =
          inclusion.map f := by
      rintro a b _ _ f rfl rfl _ _
      simp
    refine Eq.trans ?_ (key f hX hY hs ht)
    rw [← hT]
    exact congrArg₂ (fun k l => k ≫ (Plain.labelling ι).graphOf T ≫ l) e e'
  · have key : ∀ {a b a' b' : FT} (f : a ⟶ b) (ha : a' = a) (hb : b' = b),
        Reads T (eqToHom ha ≫ f ≫ eqToHom hb.symm) → Reads T f := by
      rintro a b _ _ f rfl rfl h
      simpa using h
    have h' := (reads_struct s (ends_signs X).symm).comp
      ((key f hX hY h).comp (reads_struct t ((ends_signs (K := Multiset ι) Y').symm.trans hY)))
    exact (congrArg (Reads _) ((FramedHom.strands_comp _).trans (FramedHom.comp_strands f))).mp h'

theorem IsRead.comp {T : RibbonDiagramB (Plain ι) X Y} {T' : RibbonDiagramB (Plain ι) Y Z}
    {f : ends (signs (Multiset ι) X) ⟶ ends (signs (Multiset ι) Y)}
    {g : ends (signs (Multiset ι) Y) ⟶ ends (signs (Multiset ι) Z)} (h : IsRead T f)
    (h' : IsRead T' g) : IsRead (T.comp T') (f ≫ g) :=
  ⟨(congrArg₂ (· ≫ ·) h.1 h'.1).trans (inclusion.map_comp f g).symm, h.2.comp h'.2⟩

theorem IsRead.tensor {T : RibbonDiagramB (Plain ι) X Y} {T' : RibbonDiagramB (Plain ι) X' Y'}
    {f : ends (signs (Multiset ι) X) ⟶ ends (signs (Multiset ι) Y)}
    {g : ends (signs (Multiset ι) X') ⟶ ends (signs (Multiset ι) Y')} (h : IsRead T f)
    (h' : IsRead T' g) : IsRead (T.tensor T') (f ⊗ₘ g) :=
  ⟨(congrArg₂ (· ⊗ₘ ·) h.1 h'.1).trans (of_tensorHom f g), h.2.tensor h'.2⟩

variable (ι) in
/-- Every framed tangle is both the graph and the class of an expression. -/
theorem isTangleGraph {a b : FT} (f : a ⟶ b) : IsTangleGraph ι f := by
  let V : Plain ι := .ribbon
  have hrow (a : FT) : ∃ X : FreeMonoidalCategory (Plain ι × Bool),
      ends (signs (Multiset ι) X) = a :=
    (exists_endSigns_eq a).imp fun X h => (ends_signs X).trans h
  induction f using FT.hom_induction with
  | id a =>
    obtain ⟨X, rfl⟩ := hrow a
    exact IsRead.isTangleGraph (T := .id X) ⟨rfl,
      (reads_struct (𝟙 X) (ends_signs X).symm).of_isotopicB (.struct_id X)⟩
  | braiding s t =>
    have h := FT.classFunctor_mapIso_X s t
    have h₁ : Reads (.crossing (.of (V, !s)) (.of (V, !t))) (β_ (FT.of [s]) (FT.of [t])).hom :=
      (congrArg (Reads _) ((congrArg Iso.hom h).symm.trans
        (FramedHom.stacking.real_X_hom s t))).mpr (reads_crossing V V s t)
    have h₂ : Reads (.crossingInv (.of (V, !s)) (.of (V, !t))) (β_ (FT.of [s]) (FT.of [t])).inv :=
      (congrArg (Reads _) ((congrArg Iso.inv h).symm.trans
        (FramedHom.stacking.real_X_inv s t))).mpr (reads_crossingInv V V s t)
    cases s <;> cases t <;> exact ⟨IsRead.isTangleGraph ⟨rfl, h₁⟩, IsRead.isTangleGraph ⟨rfl, h₂⟩⟩
  | twist =>
    have h := (congrArg FT.classFunctor.map (RibbonCat.twistApp_pt false)).symm.trans
      (FT.preservesTwist_classFunctor (RibbonCat.pt false))
    exact IsRead.isTangleGraph (T := .twist (.of (V, true)))
      ⟨rfl, (congrArg (Reads _) h).mp (reads_twist V)⟩
  | cup => exact IsRead.isTangleGraph ⟨rfl, reads_cup V⟩
  | cap => exact IsRead.isTangleGraph ⟨rfl, reads_cap V⟩
  | @comp a b c f g hf hg =>
    obtain ⟨X, rfl⟩ := hrow a
    obtain ⟨Y, rfl⟩ := hrow b
    obtain ⟨Z, rfl⟩ := hrow c
    obtain ⟨T, h⟩ := hf.exists_isRead
    obtain ⟨T', h'⟩ := hg.exists_isRead
    exact (h.comp h').isTangleGraph
  | tensor hf hg =>
    obtain ⟨X, Y, T, rfl, rfl, h⟩ := hf
    obtain ⟨X', Y', T', rfl, rfl, h'⟩ := hg
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h h'
    exact (h.tensor h').isTangleGraph

/-! ### Ribbon graphs without coupons -/

/-- Ribbon graphs that are the same framed tangle can be deformed into each other. -/
theorem isDeformableTo_of_isTangleClass {G G' : Diagram (boundary X) (boundary Y)} {s t : List Bool}
    {f : FramedHom s t} (h : IsTangleClass G f) (h' : IsTangleClass G' f) :
    G.IsDeformableTo G' := by
  have hX := isCentred_boundary X
  have hY := isCentred_boundary Y
  have h0 := coupons_eq_zero_of_isTangleClass h
  have h0' := coupons_eq_zero_of_isTangleClass h'
  obtain ⟨a, c, T, hT, hT'⟩ := (isTangleClass_iff h0 hX hY).1 h
  have e := hT'.eq (IsReverse.isClassOf ((isTangleClass_iff h0' hX hY).1 h') hT)
  have hG := G.isTangle_tangle h0 hX hY
  have hG' := G'.isTangle_tangle h0' hX hY
  obtain ⟨E, hE, hE'⟩ := KirbyValue.IsDrawnBy.exists_isomorphic (X := .ribbon)
    ⟨h0, fun _ _ => Subsingleton.elim _ _, _, _, _, hG, hG.isClassOf h0 hX hY⟩
    ⟨h0', fun _ _ => Subsingleton.elim _ _, _, _, _, hG', e ▸ hG'.isClassOf h0' hX hY⟩ hX hY
  exact (RibbonIsotopy.isDeformableTo_of_isomorphic hE).trans
    (Diagram.isDeformableTo_of_figure_eq hE')

variable {dom cod : ι → FT} {A B : FT}

/-- **Every framed tangle is a ribbon graph**, between all rows with its signs. -/
theorem exists_isTangleClass (f : A ⟶ B) (hA : endSigns X = A) (hB : endSigns Y = B) :
    ∃ G : Diagram (boundary X) (boundary Y), IsTangleClass G f := by
  obtain rfl : ends (signs (Multiset ι) X) = A := (ends_signs X).trans hA
  obtain rfl : ends (signs (Multiset ι) Y) = B := (ends_signs Y).trans hB
  obtain ⟨-, -, G, -, h⟩ := (isTangleGraph ι f).exists_isRead
  exact ⟨G, h⟩

/-- **A ribbon graph without coupons is the morphism of its framed tangle.** -/
theorem isGraphOf_of_isTangleClass {f : A ⟶ B} {G : Diagram (boundary X) (boundary Y)}
    (h : IsTangleClass G f) : ∃ (hA : endSigns X = A) (hB : endSigns Y = B), IsGraphOf dom cod G
      (eqToHom (congrArg inclusion.obj ((ends_signs X).trans hA)) ≫ inclusion.map f ≫
        eqToHom (congrArg inclusion.obj ((ends_signs Y).trans hB)).symm) := by
  have h0 := coupons_eq_zero_of_isTangleClass h
  have hX := isCentred_boundary X
  have hY := isCentred_boundary Y
  have hrow (Z : FreeMonoidalCategory (Plain ι × Bool)) :
      (boundary Z).signs.map (!·) = endSigns Z :=
    (congrArg _ (signs_boundary Z)).trans List.map_map
  obtain ⟨a, c, S, ⟨⟨hS, hS'⟩, -⟩, h₁⟩ := id h
  have hA : endSigns X = A := (hrow X).symm.trans ((botWord_eq h0 hX hY h₁).symm.trans hS)
  have hB : endSigns Y = B := (hrow Y).symm.trans ((topWord_eq h0 hX hY h₁).symm.trans hS')
  refine ⟨hA, hB, ?_⟩
  obtain rfl : ends (signs (Multiset ι) X) = A := (ends_signs X).trans hA
  obtain rfl : ends (signs (Multiset ι) Y) = B := (ends_signs Y).trans hB
  obtain ⟨T, hT, E, hE, h'⟩ := (isTangleGraph ι f).exists_isRead
  exact isGraphOf_rfl.2 ⟨T, E, congrArg (part dom cod) hT, hE, isDeformableTo_of_isTangleClass h h'⟩

end FurtherNotions.CouponGraphs
