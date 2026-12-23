/-
The value of a ribbon diagram without coupons all of whose ribbons have one colour.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.OneColour
import Canon.Lemmas.RibbonGraph.EvalLaws.JuxtaposeValue
import Canon.Lemmas.Tangle.Coloured.ValueTensor

/-!
# The value of a tangle of one colour

The value of a ribbon diagram without coupons all of whose ribbons have the colour `X` is the
image of the class of its tangle under the ribbon functor that sends a strand to `X`.

## Main definitions

* `classVal hθ X f`: the image of a class `f` of framed tangles under that functor.
* `wordIso X h`: the value of a boundary of the colour `X` is the product of its word.

## Main results

* `classVal_comp`, `classVal_tensor`, `classVal_crossing`, `classVal_cup`, `classVal_cap`:
  composites, juxtapositions and generators.
* `IsDrawnBy.presentedVal_eq_classVal`: the value of a diagram is the value of its class.
-/

universe v u

open CategoryTheory MonoidalCategory RibbonGraphB RibbonDiagramB TangleB TangleB.RibbonCat
open Autonomous Set

noncomputable section

namespace FurtherNotions.KirbyValue

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-! ### The evaluation of a boundary of one colour -/

/-- The product of the objects of a word of one colour. -/
theorem listObj_map_mk (X : V) (v : List Bool) :
    listObj TangleB.RibbonCat.signedObj (v.map (Prod.mk X)) = listObj (valuationObj X) v :=
  listObj_eq_of_map_eq (by rw [List.map_map]; rfl)

/-- The evaluation of a boundary whose points have the colour `X` and the directions `v`. -/
def wordIso (X : V) {A : Boundary V} {v : List Bool} (h : A.colWord = v.map (Prod.mk X)) :
    A.evalObj ≅ listObj (valuationObj X) v :=
  A.evalObjIso ≪≫ eqToIso ((congrArg (listObj TangleB.RibbonCat.signedObj) h).trans
    (listObj_map_mk X v))

/-- The identification of the value of a boundary with the product of its word respects
juxtaposition. -/
theorem wordIso_tensor {X : V} {A A' : Boundary V} {v v' : List Bool}
    (h : A.colWord = v.map (Prod.mk X)) (h' : A'.colWord = v'.map (Prod.mk X))
    (h'' : (A.tensor A').colWord = (v ++ v').map (Prod.mk X)) :
    (Boundary.evalObjTensor A A').hom ≫ (wordIso X h'').hom ≫ (appIso (valuationObj X) v v').hom =
      (wordIso X h).hom ⊗ₘ (wordIso X h').hom := by
  have T := Boundary.evalObjIso_tensor A A'
  have e := (congrArg (listObj TangleB.RibbonCat.signedObj) h).trans (listObj_map_mk X v)
  have e' := (congrArg (listObj TangleB.RibbonCat.signedObj) h').trans (listObj_map_mk X v')
  have e'' := (congrArg (listObj TangleB.RibbonCat.signedObj) h'').trans
    (listObj_map_mk X (v ++ v'))
  have key : eqToHom e'' ≫ (appIso (valuationObj X) v v').hom =
      (castIso TangleB.RibbonCat.signedObj (Boundary.colWord_tensor A A')).hom ≫
        (appIso TangleB.RibbonCat.signedObj A.colWord A'.colWord).hom ≫
          (eqToHom e ⊗ₘ eqToHom e') := by
    have hc : ∀ {P Q Q' R R' : V} (f : P ⟶ Q ⊗ R) (h : Q = Q') (h' : R = R'),
        HEq (f ≫ (eqToHom h ⊗ₘ eqToHom h')) f := by
      rintro P Q _ R _ f rfl rfl
      simp
    rw [castIso, eqToIso.hom]
    refine eq_of_heq ((eqToHom_comp_heq _ _).trans (HEq.trans ?_ ((eqToHom_comp_heq _ _).trans
      (hc _ e e')).symm))
    refine appIso_hom_heq ?_ ?_
    · rw [h, List.map_map]
      rfl
    · rw [h', List.map_map]
      rfl
  simp only [wordIso, Iso.trans_hom, eqToIso.hom, Category.assoc, key]
  rw [reassoc_of% T, tensorHom_comp_tensorHom]

/-! ### The value of a class -/

section ClassVal

variable [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ) (X : V)
  {u v w z : List Bool}

/-- **The value of a class of framed tangles of one colour**: its image under the ribbon functor
that sends a strand to `X`. -/
def classVal (f : FramedHom v w) : listObj (valuationObj X) v ⟶ listObj (valuationObj X) w :=
  (TangleB.RibbonCat.eval hθ X).map (FT.wordHom (v := ofList v) (w := ofList w) f)

/-- The class given by a morphism of the presented category has the image of this morphism under the
ribbon functor as its value. -/
theorem classVal_real (m : ofList v ⟶ ofList w) :
    classVal hθ X (FramedHom.stacking.real m) = (TangleB.RibbonCat.eval hθ X).map m :=
  congrArg (TangleB.RibbonCat.eval hθ X).map (FT.wordHom_classFunctor_map m)

/-- The value of vertical strands is the identity. -/
theorem classVal_strands (v : List Bool) : classVal hθ X (FramedHom.strands v) = 𝟙 _ := by
  have h := classVal_real hθ X (𝟙 (ofList v))
  rw [FramedHom.stacking.real_id] at h
  exact h.trans ((TangleB.RibbonCat.eval hθ X).map_id _)

/-- The value of a composite is the composite of the values. -/
theorem classVal_comp (f : FramedHom u v) (g : FramedHom v w) :
    classVal hθ X (FramedHom.comp f g) = classVal hθ X f ≫ classVal hθ X g :=
  (congrArg (TangleB.RibbonCat.eval hθ X).map (FramedHom.wordHom_comp f g)).trans
    ((TangleB.RibbonCat.eval hθ X).map_comp _ _)

/-- The value of a juxtaposition is the tensor product of the values. -/
theorem classVal_tensor (f : FramedHom u v) (g : FramedHom w z) :
    classVal hθ X (FramedHom.tensor f g) = (appIso (valuationObj X) u w).hom ≫
      (classVal hθ X f ⊗ₘ classVal hθ X g) ≫ (appIso (valuationObj X) v z).inv :=
  (congrArg (TangleB.RibbonCat.eval hθ X).map (FramedHom.wordHom_tensor f g)).trans
    (Functor.Monoidal.map_tensor (TangleB.RibbonCat.eval hθ X) _ _)

/-- The class given by a formal diagram has the value of this diagram. -/
theorem classVal_eval {A B : Diag} (m : A ⟶ B) :
    classVal hθ X (FramedHom.stacking.eval m) = (valuation θ X).functor.map m :=
  classVal_real hθ X (TangleB.RibbonCat.proj.map m)

/-- The value of a crossing. -/
theorem classVal_crossing (p s t : Bool) : classVal hθ X (FramedHom.crossing p s t) =
    (valuation θ X).functor.map (Diag.cross p s t) :=
  (congrArg (classVal hθ X) (FramedHom.stacking.eval_cross p s t)).symm.trans (classVal_eval hθ X _)

/-- The value of a cup. -/
theorem classVal_cup (s : Bool) : classVal hθ X (FramedHom.cup s) =
    (valuation θ X).functor.map (Diag.cup s) :=
  (congrArg (classVal hθ X) (FramedHom.stacking.eval_cup s)).symm.trans (classVal_eval hθ X _)

/-- The value of a cap. -/
theorem classVal_cap (s : Bool) : classVal hθ X (FramedHom.cap s) =
    (valuation θ X).functor.map (Diag.cap s) :=
  (congrArg (classVal hθ X) (FramedHom.stacking.eval_cap s)).symm.trans (classVal_eval hθ X _)

end ClassVal

/-! ### The values -/

variable [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ)

/-- Isomorphic diagrams have the same value. -/
theorem presentedVal_eq_of_isomorphic {A B : Boundary V} {D D' : Diagram A B}
    (h : D.Isomorphic D') (hA : A.IsCentred) (hB : B.IsCentred) :
    D.presentedVal hθ hA hB = D'.presentedVal hθ hA hB := by
  induction h with
  | rel _ _ h => exact h.presentedVal_eq hθ hA hB
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Diagrams of one class and one colour have the same value. -/
theorem IsDrawnBy.presentedVal_eq {X : V} {A B : Boundary V} {v w : List Bool}
    {f : FramedHom v w} {D D' : Diagram A B} (hD : IsDrawnBy X f D) (hD' : IsDrawnBy X f D')
    (hA : A.IsCentred) (hB : B.IsCentred) :
    D.presentedVal hθ hA hB = D'.presentedVal hθ hA hB := by
  obtain ⟨E, hE, hfig⟩ := hD.exists_isomorphic hD' hA hB
  exact (presentedVal_eq_of_isomorphic hθ hE hA hB).trans
    (Diagram.presentedVal_eq_of_figure_eq hθ hA hB hfig)

/-- Ribbons that rise in the plane of the centres draw vertical strands and have the identity as
value. -/
theorem exists_strands {X : V} {A B : Boundary V} {v : List Bool} (hA : A.IsCentred)
    (hB : B.IsCentred) (ha : A.colWord = v.map (Prod.mk X)) (hb : B.colWord = v.map (Prod.mk X)) :
    ∃ D : Diagram A B, IsDrawnBy X (FramedHom.strands v) D ∧
      D.presentedVal hθ hA hB = (wordIso X ha).hom ≫ (wordIso X hb).inv := by
  obtain ⟨D, h0, hD, hX⟩ := exists_isMonotone hA hB (ha.trans hb.symm) (X := X) (by
    rw [ha]
    intro q hq
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hq
    rfl)
  have hv : v = A.signs := by rw [hA.signs_eq, ha, map_snd_map_mk]
  refine ⟨D, ⟨h0, hX, _, _, _, D.isTangle_tangle h0 hA hB, ?_⟩, ?_⟩
  · rw [hv]
    exact hD.isClassOf_strands h0 hA hB _ _
  · have hp : A.pointList.map Boundary.ptObj = B.pointList.map Boundary.ptObj := by
      rw [A.map_ptObj_pointList, B.map_ptObj_pointList, ha, hb]
    rw [Diagram.presentedVal_eq_val hθ hA hB hD.annular_eq_false, hD.val_eq hθ h0 hA hB hp,
      ← Boundary.evalObjIso_hom_castIso_inv (ha.trans hb.symm)]
    simp [wordIso, castIso]

/-- The class `f` is drawn in the colour `X` between all boundaries, and the drawing has the value
of the class. -/
def IsValued (X : V) {v w : List Bool} (f : FramedHom v w) : Prop :=
  ∀ ⦃A B : Boundary V⦄ (hA : A.IsCentred) (hB : B.IsCentred) (ha : A.colWord = v.map (Prod.mk X))
    (hb : B.colWord = w.map (Prod.mk X)), ∃ D : Diagram A B, IsDrawnBy X f D ∧
      D.presentedVal hθ hA hB = (wordIso X ha).hom ≫ classVal hθ X f ≫ (wordIso X hb).inv

variable {X : V} {u v w z : List Bool}

/-- Vertical strands are drawn with their value between all boundaries. -/
theorem isValued_strands (v : List Bool) : IsValued hθ X (FramedHom.strands v) := by
  intro A B hA hB ha hb
  obtain ⟨D, hD, hv⟩ := exists_strands hθ hA hB ha hb
  refine ⟨D, hD, ?_⟩
  rw [hv, classVal_strands, Category.id_comp]

/-- Composites of valued classes are valued. -/
theorem IsValued.comp {f : FramedHom u v} {g : FramedHom v w} (hf : IsValued hθ X f)
    (hg : IsValued hθ X g) : IsValued hθ X (FramedHom.comp f g) := by
  intro A B hA hB ha hb
  obtain ⟨E, hE, he⟩ := exists_boundary X v
  obtain ⟨D, hD, hDv⟩ := hf hA hE ha he
  obtain ⟨D', hD', hDv'⟩ := hg hE hB he hb
  obtain ⟨H, hH, hHd⟩ := hD.comp hD' hA hE hB
  refine ⟨H, hHd, ?_⟩
  rw [hH.presentedVal_eq hθ hA hE hB, hDv, hDv', classVal_comp]
  simp

/-- A class that is drawn with its value between one pair of boundaries is valued. -/
theorem isValued_of_exists {f : FramedHom v w} {A B : Boundary V} (hA : A.IsCentred)
    (hB : B.IsCentred) (ha : A.colWord = v.map (Prod.mk X)) (hb : B.colWord = w.map (Prod.mk X))
    {D : Diagram A B} (hD : IsDrawnBy X f D)
    (hv : D.presentedVal hθ hA hB =
      (wordIso X ha).hom ≫ classVal hθ X f ≫ (wordIso X hb).inv) : IsValued hθ X f := by
  intro A' B' hA' hB' ha' hb'
  obtain ⟨M, hM, hMv⟩ := exists_strands hθ hA' hA ha' ha
  obtain ⟨N, hN, hNv⟩ := exists_strands hθ hB hB' hb hb'
  obtain ⟨H, hH, hHd⟩ := hM.comp hD hA' hA hB
  obtain ⟨K, hK, hKd⟩ := hHd.comp hN hA' hB hB'
  refine ⟨K, ?_, ?_⟩
  · rwa [FramedHom.comp_strands, FramedHom.strands_comp] at hKd
  · rw [hK.presentedVal_eq hθ hA' hB hB', hH.presentedVal_eq hθ hA' hA hB, hMv, hNv, hv]
    simp

/-- Juxtapositions of valued classes are valued. -/
theorem IsValued.tensor {f : FramedHom u v} {g : FramedHom w z} (hf : IsValued hθ X f)
    (hg : IsValued hθ X g) : IsValued hθ X (FramedHom.tensor f g) := by
  obtain ⟨A, hA, ha⟩ := exists_boundary X u
  obtain ⟨B, hB, hb⟩ := exists_boundary X v
  obtain ⟨A', hA', ha'⟩ := exists_boundary X w
  obtain ⟨B', hB', hb'⟩ := exists_boundary X z
  obtain ⟨D, hD, hDv⟩ := hf hA hB ha hb
  obtain ⟨D', hD', hDv'⟩ := hg hA' hB' ha' hb'
  obtain ⟨H, hH, hHd⟩ := hD.tensor hD' hA hB hA' hB'
  have : MonoidalLinear ℤ V :=
    ⟨fun X _ _ r f => (tensorLeft X).map_zsmul, fun r _ _ f X => (tensorRight X).map_zsmul⟩
  have ha₂ : (A.tensor A').colWord = (u ++ w).map (Prod.mk X) := by
    rw [Boundary.colWord_tensor, ha, ha', List.map_append]
  have hb₂ : (B.tensor B').colWord = (v ++ z).map (Prod.mk X) := by
    rw [Boundary.colWord_tensor, hb, hb', List.map_append]
  refine isValued_of_exists hθ (hA.tensor hA') (hB.tensor hB') ha₂ hb₂ hHd ?_
  have T := wordIso_tensor ha ha' ha₂
  have T' := wordIso_tensor hb hb' hb₂
  rw [hH.presentedVal_eq ℤ hθ hA hB hA' hB', hDv, hDv', classVal_tensor]
  exact (Diagram.tensorHom_of_conj (Boundary.evalObjTensor A A') (Boundary.evalObjTensor B B')
    (wordIso X ha₂) (wordIso X hb₂) (wordIso X ha) (wordIso X ha') (wordIso X hb)
    (wordIso X hb') (appIso (valuationObj X) u w) (appIso (valuationObj X) v z) _ _ _ T T' rfl).symm

/-- A class without closed components whose coloured value is its value is valued. -/
theorem isValued_of_cval {f : FramedHom v w} (hc : f.NoCircles)
    (h : HEq (f.cval hθ (v.map (Prod.mk X)) (w.map (Prod.mk X))) (classVal hθ X f)) :
    IsValued hθ X f := by
  obtain ⟨T, E, -, h0, n, c, S, hS, hf⟩ := isRealised (V := X) f (listRow (v.map (Prod.mk X)))
    (listRow (w.map (Prod.mk X))) (ends_listRow _) (ends_listRow _)
  have hP := isCentred_boundary (listRow (v.map (Prod.mk X)))
  have hQ := isCentred_boundary (listRow (w.map (Prod.mk X)))
  have ha := (colWord_boundary _).trans (ends_listRow (v.map (Prod.mk X)))
  have hb := (colWord_boundary _).trans (ends_listRow (w.map (Prod.mk X)))
  have hcl : (E.tangleClass h0 hP hQ).IsClassOf S := hS.isClassOf h0 hP hQ
  have key : ∀ {v' w' : List Bool} {g : FramedHom v' w'}, g.IsClassOf S →
      (∀ {a b : ℕ} {U : FramedTangleB a b}, g.IsClassOf U → f.IsClassOf U) ∧
        ∀ {vb vt : List (V × Bool)} (eb : vb = v.map (Prod.mk X)) (et : vt = w.map (Prod.mk X)),
          g.cval hθ vb vt = eqToHom (congrArg (listObj TangleB.RibbonCat.signedObj) eb) ≫
            f.cval hθ (v.map (Prod.mk X)) (w.map (Prod.mk X)) ≫
              eqToHom (congrArg (listObj TangleB.RibbonCat.signedObj) et.symm) := by
    intro v' w' g hg
    obtain rfl : v' = v := hg.1.1.symm.trans hf.1.1
    obtain rfl : w' = w := hg.1.2.symm.trans hf.1.2
    obtain rfl := hg.eq hf
    refine ⟨fun h => h, ?_⟩
    rintro _ _ rfl rfl
    simp
  obtain ⟨key₁, key₂⟩ := key hcl
  have hann : ∀ r, E.graph.annular r = false :=
    E.annular_eq_false_of_isClassOf h0 hP hQ
      (key₁ ((E.isTangle_tangle h0 hP hQ).isClassOf h0 hP hQ)) hc
  refine isValued_of_exists hθ hP hQ ha hb
    ⟨h0, isColoured_of_annular_eq_false h0 hann ha hb, n, c, S, hS, hf⟩ ?_
  rw [Diagram.presentedVal_eq_val hθ hP hQ hann, Diagram.val_eq_freeVal hθ h0 hP hQ,
    Diagram.freeVal_eq, key₂ ha hb,
    (conj_eqToHom_iff_heq _ _ (listObj_map_mk X v) (listObj_map_mk X w)).2 h]
  simp [wordIso]

/-! ### The generators -/

/-- A crossing is drawn with its value between all boundaries. -/
theorem isValued_crossing (p s t : Bool) : IsValued hθ X (FramedHom.crossing p s t) := by
  refine isValued_of_cval hθ ⟨_, _, FramedHom.isClassOf_mk _ _⟩ (heq_of_eq ?_)
  rw [classVal_crossing]
  cases p
  · exact (FramedHom.cval_of_isClassOf_crossing_false hθ (FramedHom.isClassOf_mk _ _) X X).trans
      (valuation_map_cross_false θ X s t).symm
  · exact (FramedHom.cval_of_isClassOf_crossing_true hθ (FramedHom.isClassOf_mk _ _) X X).trans
      (valuation_map_cross_true θ X s t).symm

/-- A cup is drawn with its value between all boundaries. -/
theorem isValued_cup (s : Bool) : IsValued hθ X (FramedHom.cup s) := by
  refine isValued_of_cval hθ ⟨_, _, FramedHom.isClassOf_mk _ _⟩ (heq_of_eq ?_)
  rw [classVal_cup]
  exact (FramedHom.cval_cup hθ s X).trans ((valuation θ X).functor_map_genHom _).symm

/-- A cap is drawn with its value between all boundaries. -/
theorem isValued_cap (s : Bool) : IsValued hθ X (FramedHom.cap s) := by
  refine isValued_of_cval hθ ⟨_, _, FramedHom.isClassOf_mk _ _⟩ (heq_of_eq ?_)
  rw [classVal_cap]
  exact (FramedHom.cval_cap hθ s X).trans ((valuation θ X).functor_map_genHom _).symm

/-- Every class is drawn with its value. -/
theorem isValued (f : FramedHom v w) : IsValued hθ X f := by
  have h := FramedHom.isGenerated f
  induction h with
  | strands v => exact isValued_strands hθ v
  | crossing p s t => exact isValued_crossing hθ p s t
  | cup s => exact isValued_cup hθ s
  | cap s => exact isValued_cap hθ s
  | comp _ _ hf hg => exact hf.comp hθ hg
  | tensor _ _ hf hg => exact hf.tensor hθ hg

/-- **The value of a diagram of one colour.** -/
theorem IsDrawnBy.presentedVal_eq_classVal {f : FramedHom v w} {A B : Boundary V}
    {D : Diagram A B} (hD : IsDrawnBy X f D) (hA : A.IsCentred) (hB : B.IsCentred)
    (ha : A.colWord = v.map (Prod.mk X)) (hb : B.colWord = w.map (Prod.mk X)) :
    D.presentedVal hθ hA hB = (wordIso X ha).hom ≫ classVal hθ X f ≫ (wordIso X hb).inv := by
  obtain ⟨D', hD', hv⟩ := isValued hθ f hA hB ha hb
  rw [hD.presentedVal_eq hθ hD' hA hB, hv]

end FurtherNotions.KirbyValue

end
