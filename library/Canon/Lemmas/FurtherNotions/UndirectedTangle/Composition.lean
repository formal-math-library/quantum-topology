/-
Stacking and juxtaposition of framed tangles without directions.
-/
import Canon.Lemmas.FurtherNotions.UndirectedTangle.Classes
import Canon.Lemmas.FurtherNotions.UndirectedTangle.Directions

/-!
# The operations on framed tangles without directions

Two framed tangles without directions have exactly one composite, when the first has as many ends at
the top as the second at the bottom, and exactly one juxtaposition.  Composition is associative and
has the vertical strands as units.

## Main definitions

* `FurtherNotions.UndirectedTangle.comp`: the second tangle on top of the first one.
* `FurtherNotions.UndirectedTangle.strands`: vertical strands.
* `FurtherNotions.UndirectedTangle.tensor`: the second tangle on the right of the first one.

## Main results

* `FurtherNotions.UndirectedTangle.existsUnique_isComp`: exactly one composite.
* `FurtherNotions.UndirectedTangle.comp_assoc`, `FurtherNotions.UndirectedTangle.strands_comp`,
  `FurtherNotions.UndirectedTangle.comp_strands`: the laws of a category.
* `FurtherNotions.UndirectedTangle.existsUnique_isTensor`: exactly one juxtaposition.
-/

open Autonomous.WordCat (Slab IsPath isPath_append_iff)
open FurtherTheory.CylinderValues (slabPicture hasSameFraming_wordClass)
open Supplements
open TangleB (FramedHom)
open TangleB.FramedHom (stacking)
open TangleB.RibbonCat (sig)

noncomputable section

namespace FurtherNotions.UndirectedTangle

variable {k l m n m' n' : ℕ}

/-! ### Stacking -/

/-- Words of slabs with the same pictures give the same framed tangle without directions. -/
theorem ofClass_wordClass_eq {u v u' v' : List Bool} {W W' : List (Slab sig)}
    (e : W.map slabPicture = W'.map slabPicture) (h : IsPath u W v) (h' : IsPath u' W' v')
    (hu : u.length = m) (hv : v.length = n) (hu' : u'.length = m) (hv' : v'.length = n) :
    ofClass (stacking.wordClass W h) hu hv = ofClass (stacking.wordClass W' h') hu' hv' :=
  ofClass_eq_iff.2 (hasSameFraming_wordClass e (hu.trans hu'.symm) h h')

/-- Framed tangles without directions that can be stacked are given by classes that can be
stacked. -/
theorem exists_ofClass_stack (f : UndirectedTangle k l) (g : UndirectedTangle l m)
    (h : UndirectedTangle m n) : ∃ (u v w z : List Bool) (F : FramedHom u v) (G : FramedHom v w)
      (H : FramedHom w z) (hu : u.length = k) (hv : v.length = l) (hw : w.length = m)
      (hz : z.length = n), f = ofClass F hu hv ∧ g = ofClass G hv hw ∧ h = ofClass H hw hz := by
  obtain ⟨u, v, F, rfl, hv, rfl⟩ := exists_ofClass f
  obtain ⟨v', w, G, rfl, hw, rfl⟩ := exists_ofClass g
  obtain ⟨w', z, H, rfl, rfl, rfl⟩ := exists_ofClass h
  obtain ⟨W₁, h₁, rfl⟩ := stacking.exists_wordClass_eq F
  obtain ⟨W₂, h₂, rfl⟩ := stacking.exists_wordClass_eq G
  obtain ⟨W₃, h₃, rfl⟩ := stacking.exists_wordClass_eq H
  obtain ⟨_, _, V, hV, e, hu, hl⟩ := exists_directions h₁ h₂ hv
  obtain ⟨u, z, V', hV', e', hu', hz⟩ := exists_directions hV h₃ (hl.trans hw)
  rw [List.map_append, e, List.map_append] at e'
  obtain ⟨V', V₃, rfl, e', e₃⟩ := List.map_eq_append_iff.1 e'
  obtain ⟨V₁, V₂, rfl, e₁, e₂⟩ := List.map_eq_append_iff.1 e'
  obtain ⟨w, hV', p₃⟩ := isPath_append_iff.1 hV'
  obtain ⟨v, p₁, p₂⟩ := isPath_append_iff.1 hV'
  have hu := hu'.trans hu
  have hv := (length_eq_of_map_eq p₁ h₁ hu e₁).trans hv
  have hw := (length_eq_of_map_eq p₂ h₂ hv e₂).trans hw
  exact ⟨u, v, w, z, _, _, _, hu, hv, hw, hz, ofClass_wordClass_eq e₁.symm h₁ p₁ _ _ _ _,
    ofClass_wordClass_eq e₂.symm h₂ p₂ _ _ _ _, ofClass_wordClass_eq e₃.symm h₃ p₃ _ _ _ _⟩

/-- Only the tangle of the composite of two classes is a composite of their tangles. -/
theorem isComp_ofClass_iff {u v w : List Bool} {F : FramedHom u v} {G : FramedHom v w}
    {hu : u.length = k} {hv : v.length = m} {hw : w.length = n} {x : UndirectedTangle k n} :
    IsComp (ofClass F hu hv) (ofClass G hv hw) x ↔ x = ofClass (FramedHom.comp F G) hu hw := by
  constructor
  · rintro ⟨a₁, c₁, a₂, c₂, a, c, S, T, U, hS, hT, hU, eS, eT, rfl, h⟩
    rw [← ofClass_eq_mk (FramedHom.isClassOf_mk S ⟨rfl, rfl⟩) hS.1 hS.2.1 hS] at eS
    rw [← ofClass_eq_mk (FramedHom.isClassOf_mk T ⟨h.1.botWord_eq_topWord, rfl⟩)
      hS.2.1 hT.2.1 hT] at eT
    have hE : U.HasEnds S.botWord T.topWord := h.hasEnds ⟨rfl, rfl⟩ ⟨h.1.botWord_eq_topWord, rfl⟩
    rw [← ofClass_eq_mk (FramedHom.isClassOf_mk U hE) hS.1 hT.2.1 hU,
      ← FramedHom.comp_mk ⟨rfl, rfl⟩ ⟨h.1.botWord_eq_topWord, rfl⟩ h hE]
    exact ofClass_eq_iff.2 ((ofClass_eq_iff.1 eS.symm).comp (ofClass_eq_iff.1 eT.symm))
  · rintro rfl
    obtain ⟨a₁, c₁, a₂, c₂, a, c, S, T, U, hF, hG, hS, hT, h⟩ :=
      exists_isProduct_meetsFaces F G hu hv hw
    have hE := h.hasEnds hF.1 hG.1
    refine ⟨a₁, c₁, a₂, c₂, a, c, S, T, U, hS, hT, hS.isProduct hT h, ofClass_eq_mk hF _ _ _,
      ofClass_eq_mk hG _ _ _, ?_, h⟩
    rw [← ofClass_eq_mk (FramedHom.isClassOf_mk U hE) hu hw, ← FramedHom.comp_mk hF.1 hG.1 h hE,
      ← hF.2, ← hG.2]

/-- The tangle of `n` vertical strands, with the framing towards the reader. -/
def strands (n : ℕ) : UndirectedTangle n n :=
  mk (FramedTangleB.strands (.replicate n true)) (meetsFaces_strands List.length_replicate)

/-- The class of vertical strands gives vertical strands. -/
theorem ofClass_strands {v : List Bool} (h : v.length = n) :
    ofClass (FramedHom.strands v) h h = strands n :=
  (ofClass_eq_iff.2 (FramedHom.hasSameFraming_strands (by rw [h, List.length_replicate]))).trans
    (ofClass_eq_mk ⟨FramedTangleB.strands_hasEnds _, FramedHom.strands_eq_mk (.replicate n true)⟩
      List.length_replicate List.length_replicate _)

/-- **Two framed tangles without directions have exactly one composite.** -/
theorem existsUnique_isComp (f : UndirectedTangle k m) (g : UndirectedTangle m n) :
    ∃! h, IsComp f g h := by
  obtain ⟨u, v, w, -, F, G, -, hu, hv, hw, -, rfl, rfl, -⟩ := exists_ofClass_stack f g (strands n)
  exact ⟨_, isComp_ofClass_iff.2 rfl, fun _ h => isComp_ofClass_iff.1 h⟩

/-- The composite of two framed tangles without directions: the second one on top of the first. -/
def comp (f : UndirectedTangle k m) (g : UndirectedTangle m n) : UndirectedTangle k n :=
  (existsUnique_isComp f g).choose

/-- The composite is the only composite. -/
theorem isComp_iff {f : UndirectedTangle k m} {g : UndirectedTangle m n}
    {h : UndirectedTangle k n} : IsComp f g h ↔ h = comp f g :=
  ⟨(existsUnique_isComp f g).choose_spec.2 h, fun e => e ▸ (existsUnique_isComp f g).choose_spec.1⟩

/-- The composite of the tangles of two classes is that of the composite of the classes. -/
theorem comp_ofClass {u v w : List Bool} (F : FramedHom u v) (G : FramedHom v w)
    (hu : u.length = k) (hv : v.length = m) (hw : w.length = n) :
    comp (ofClass F hu hv) (ofClass G hv hw) = ofClass (FramedHom.comp F G) hu hw :=
  (isComp_iff.1 (isComp_ofClass_iff.2 rfl)).symm

/-- Composition is associative. -/
theorem comp_assoc (f : UndirectedTangle k l) (g : UndirectedTangle l m)
    (h : UndirectedTangle m n) : comp (comp f g) h = comp f (comp g h) := by
  obtain ⟨u, v, w, z, F, G, H, hu, hv, hw, hz, rfl, rfl, rfl⟩ := exists_ofClass_stack f g h
  simp only [comp_ofClass, FramedHom.comp_assoc]

/-- Vertical strands below a tangle may be left out. -/
theorem strands_comp (f : UndirectedTangle m n) : comp (strands m) f = f := by
  obtain ⟨u, v, F, hu, hv, rfl⟩ := exists_ofClass f
  rw [← ofClass_strands hu, comp_ofClass, FramedHom.strands_comp]

/-- Vertical strands above a tangle may be left out. -/
theorem comp_strands (f : UndirectedTangle m n) : comp f (strands n) = f := by
  obtain ⟨u, v, F, hu, hv, rfl⟩ := exists_ofClass f
  rw [← ofClass_strands hv, comp_ofClass, FramedHom.comp_strands]

/-! ### Juxtaposition -/

/-- The tensor product of two classes gives a juxtaposition of their tangles. -/
theorem isTensor_ofClass {u v u' v' : List Bool} (F : FramedHom u v) (G : FramedHom u' v')
    (hu : u.length = m) (hv : v.length = n) (hu' : u'.length = m') (hv' : v'.length = n')
    (hl : (u ++ u').length = m + m') (hl' : (v ++ v').length = n + n') :
    ∃ (a₁ c₁ a₂ c₂ a c : ℕ) (S : FramedTangleB a₁ c₁) (T : FramedTangleB a₂ c₂)
      (U : FramedTangleB a c) (hS : _) (hT : _) (hU : _), ofClass F hu hv = mk S hS ∧
        ofClass G hu' hv' = mk T hT ∧ ofClass (FramedHom.tensor F G) hl hl' = mk U hU ∧
          S.IsTensor T U := by
  obtain ⟨a₁, c₁, S, hF, hS, hS₁⟩ := exists_meetsFaces_height_eq_one F hu hv
  obtain ⟨a₂, c₂, T, hG, hT, hT₁⟩ := exists_meetsFaces_height_eq_one G hu' hv'
  have h := FramedTangleB.isTensor_tensor S T (hS₁.trans hT₁.symm)
  have hE := h.hasEnds hF.1 hG.1
  refine ⟨a₁, c₁, a₂, c₂, _, _, S, T, _, hS, hT, hS.isTensor hT h, ofClass_eq_mk hF _ _ _,
    ofClass_eq_mk hG _ _ _, ?_, h⟩
  rw [← ofClass_eq_mk (FramedHom.isClassOf_mk _ hE) hl hl', ← FramedHom.tensor_mk hF.1 hG.1 h hE,
    ← hF.2, ← hG.2]

/-- **Two framed tangles without directions have exactly one juxtaposition**: some member of the
second, placed on the right of some member of the first, is a member of it. -/
theorem existsUnique_isTensor (f : UndirectedTangle m n) (g : UndirectedTangle m' n') :
    ∃! h : UndirectedTangle (m + m') (n + n'), ∃ (a₁ c₁ a₂ c₂ a c : ℕ) (S : FramedTangleB a₁ c₁)
      (T : FramedTangleB a₂ c₂) (U : FramedTangleB a c) (hS : _) (hT : _) (hU : _),
      f = mk S hS ∧ g = mk T hT ∧ h = mk U hU ∧ S.IsTensor T U := by
  obtain ⟨u, v, F, hu, hv, rfl⟩ := exists_ofClass f
  obtain ⟨u', v', G, hu', hv', rfl⟩ := exists_ofClass g
  have hl : (u ++ u').length = m + m' := by rw [List.length_append, hu, hu']
  have hl' : (v ++ v').length = n + n' := by rw [List.length_append, hv, hv']
  refine ⟨ofClass (FramedHom.tensor F G) hl hl', isTensor_ofClass F G hu hv hu' hv' hl hl', ?_⟩
  rintro _ ⟨a₁, c₁, a₂, c₂, a, c, S, T, U, hS, hT, hU, eS, eT, rfl, h⟩
  rw [← ofClass_eq_mk (FramedHom.isClassOf_mk S ⟨rfl, rfl⟩) hS.1 hS.2.1 hS] at eS
  rw [← ofClass_eq_mk (FramedHom.isClassOf_mk T ⟨rfl, rfl⟩) hT.1 hT.2.1 hT] at eT
  have hE := h.hasEnds (u := S.botWord) (v := S.topWord) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  rw [← ofClass_eq_mk (FramedHom.isClassOf_mk U hE)
      (by rw [List.length_append, hS.1, hT.1]) (by rw [List.length_append, hS.2.1, hT.2.1]) hU,
    ← FramedHom.tensor_mk ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ h hE]
  exact ofClass_eq_iff.2 ((ofClass_eq_iff.1 eS.symm).tensor (ofClass_eq_iff.1 eT.symm))

/-- The juxtaposition of two framed tangles without directions: the second one on the right of the
first. -/
def tensor (f : UndirectedTangle m n) (g : UndirectedTangle m' n') :
    UndirectedTangle (m + m') (n + n') :=
  (existsUnique_isTensor f g).choose

/-- The juxtaposition of the tangles of two classes is that of the tensor product of the classes. -/
theorem tensor_ofClass {u v u' v' : List Bool} (F : FramedHom u v) (G : FramedHom u' v')
    (hu : u.length = m) (hv : v.length = n) (hu' : u'.length = m') (hv' : v'.length = n') :
    tensor (ofClass F hu hv) (ofClass G hu' hv') = ofClass (FramedHom.tensor F G)
      (List.length_append.trans (congrArg₂ (· + ·) hu hu'))
      (List.length_append.trans (congrArg₂ (· + ·) hv hv')) := by
  exact ((existsUnique_isTensor _ _).choose_spec.2 _
    (isTensor_ofClass F G hu hv hu' hv' _ _)).symm

end FurtherNotions.UndirectedTangle
