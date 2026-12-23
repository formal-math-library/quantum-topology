import Canon.Lemmas.DouglasReutter.Reorder.Rotation.Tetrahedron
import Canon.Published2.PivotalTwoCategory.TetrahedronRotation

/-!
# Rotations of triangles and tetrahedra

When the last vertex of a tetrahedron is counted first, the proofs about the Douglas–Reutter
invariant carry the negative associator space to the positive one of the new labels.  This is the
official rotation of a tetrahedron in a pivotal 2-category.

## Main statements

* `Published2.Links.DouglasReutter.existsUnique_toRotation_eq`: the rotations of a triangle.
* `Published2.Links.DouglasReutter.rotNeg_eq`: the rotation of a tetrahedron.
-/

noncomputable section

namespace Published2.Links.DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal Word _root_.DouglasReutter
open _root_.DouglasReutter.Reorder
open Published2.PivotalTwoCategory

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (S : Pivotal P)

omit [Bicategory.Strict B] in
/-- Isomorphisms between equal pairs of 1-morphisms. -/
def isoEquiv {a a' b b' : B} (ha : a = a') (hb : b = b') {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    (hf : HEq f f') (hg : HEq g g') : (f ≅ g) ≃ (f' ≅ g') := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  exact Equiv.refl _

omit [Bicategory.Strict B] in
/-- The image of an isomorphism under `isoEquiv` is equal to it. -/
theorem isoEquiv_hom_heq {a a' b b' : B} (ha : a = a') (hb : b = b') {f g : a ⟶ b}
    {f' g' : a' ⟶ b'} (hf : HEq f f') (hg : HEq g g') (c : f ≅ g) :
    HEq (isoEquiv ha hb hf hg c).hom c.hom := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rfl

section Triangle

variable {A X Y : B} {f : M.tensorObj A X ⟶ Y} {g : M.tensorObj (S.dualObj Y) A ⟶ S.dualObj X}

/-- The 1-morphism of the bend on the right of a triangle. -/
theorem eval_bendR_tri_heq (g : M.tensorObj (S.dualObj Y) A ⟶ S.dualObj X) :
    HEq (bendR S (tri g)).eval ((bendRight S (M.tensorObj (S.dualObj Y) A) X).obj g) :=
  (eval_bendR_heq S (tri g)).trans (comp_heq_comp rfl rfl rfl
    (M.tensorRight_obj_congr rfl rfl rfl (eval_tri_heq g)) HEq.rfl)

/-- The 1-morphism of the bend on the left of a triangle. -/
theorem eval_bendL_tri_heq (f : M.tensorObj A X ⟶ Y) :
    HEq (bendL S (tri f)).eval ((bendLeft S (M.tensorObj A X) Y).obj f) :=
  (eval_bendL_heq S (tri f)).trans (comp_heq_comp rfl rfl rfl
    (M.tensorLeft_obj_congr rfl rfl rfl (eval_tri_heq f)) HEq.rfl)

/-- An isomorphism of bends, as the proofs have it on a triangle, is a rotation. -/
def toRotation (c : RotIso S f g) : Rotation S f where
  hom := g
  iso := isoEquiv (M.tensorObj_assoc (S.dualObj Y) A X).symm rfl (eval_bendR_tri_heq S g)
    ((eval_bendL_tri_heq S f).trans (eqToHom_comp_hom_heq _ _).symm) c

/-- The isomorphism of that rotation is the given one. -/
theorem toRotation_iso_hom_heq (c : RotIso S f g) : HEq (toRotation S c).iso.hom c.hom :=
  isoEquiv_hom_heq ..

/-- **Rotations of triangles.**  Every official rotation `r` of a 1-morphism `f : A ⊠ X ⟶ Y` is
given by exactly one isomorphism of bends as the proofs have it. -/
theorem existsUnique_toRotation_eq (r : Rotation S f) :
    ∃! c : RotIso S f r.hom, toRotation S c = r := by
  obtain ⟨g, i⟩ := r
  obtain ⟨c, hc, hu⟩ := (isoEquiv (M.tensorObj_assoc (S.dualObj Y) A X).symm rfl
    (eval_bendR_tri_heq S g)
    ((eval_bendL_tri_heq S f).trans (eqToHom_comp_hom_heq _ _).symm)).bijective.existsUnique i
  refine ⟨c, congrArg (Rotation.mk g) hc, fun c' hc' => hu c' ?_⟩
  injection hc'

end Triangle

section Tetrahedron

variable {A X C D E F : B} {t₀₁₂ : M.tensorObj A X ⟶ D} {t₀₂₃ : M.tensorObj D C ⟶ F}
  {t₁₂₃ : M.tensorObj X C ⟶ E} {t₀₁₃ : M.tensorObj A E ⟶ F}
  {g₀₁₃ : M.tensorObj (S.dualObj F) A ⟶ S.dualObj E}
  {g₀₂₃ : M.tensorObj (S.dualObj F) D ⟶ S.dualObj C}
  {g₁₂₃ : M.tensorObj (S.dualObj E) X ⟶ S.dualObj C}

/-- The rotations of `[(012)3]`. -/
theorem rotRightIso_heq (t₀₁₂ : M.tensorObj A X ⟶ D) (c₀₂₃ : RotIso S t₀₂₃ g₀₂₃) :
    HEq (rotRightIso S t₀₁₂ c₀₂₃).hom ((toRotation S c₀₂₃).assocLeft t₀₁₂).iso.hom := by
  refine (Cell.pre_heq _ _).trans ?_
  simp only [Rotation.assocLeft, Iso.trans_hom, eqToIso.hom, whiskerLeftIso_hom]
  refine HEq.trans ?_ (eqToHom_conj_cell_heq _ _ _).symm
  refine whiskerLeft_cell_heq ?_ (M.tensorObj_assoc (S.dualObj F) D C).symm rfl ?_
    (eval_bendR_tri_heq S g₀₂₃)
    ((eval_bendL_tri_heq S t₀₂₃).trans (eqToHom_comp_hom_heq _ _).symm)
    (toRotation_iso_hom_heq S c₀₂₃).symm
  · exact ((M.tensorObj_assoc (S.dualObj F) (M.tensorObj A X) C).trans
      (congrArg (M.tensorObj (S.dualObj F)) (M.tensorObj_assoc A X C))).symm
  · refine (eval_tensL_heq [S.dualObj F] _).trans ?_
    refine HEq.trans ?_ (M.tensorLeft_tensorRight_obj (S.dualObj F) C t₀₁₂)
    exact M.tensorLeft_obj_congr rfl (M.tensorObj_assoc A X C).symm rfl
      ((eval_tensR_heq _ [C]).trans (M.tensorRight_obj_congr rfl rfl rfl (eval_tri_heq t₀₁₂)))

/-- The bend on the left of a 1-morphism `A ⊠ X ⊠ C ⟶ F`. -/
theorem eval_bendL_word_heq {q : M.Word [A, X, C] [F]}
    {f : M.tensorObj A (M.tensorObj X C) ⟶ F} (hq : q.eval = f) :
    HEq (bendL S q).eval ((bendLeft S (M.tensorObj (M.tensorObj A X) C) F).obj
      (eqToHom (M.tensorObj_assoc A X C) ≫ f)) := by
  subst hq
  exact (eval_bendL_heq S q).trans (comp_heq_comp
    (congrArg (M.tensorObj (S.dualObj F)) (M.tensorObj_assoc A X C).symm) rfl rfl
    (M.tensorLeft_obj_congr rfl (M.tensorObj_assoc A X C).symm rfl
      (eqToHom_comp_hom_heq _ _).symm) HEq.rfl)

/-- Two equalities in front of a 1-morphism. -/
theorem eqToHom_eqToHom_comp_heq {a b c d : B} (e : a = b) (e' : b = c) (f : c ⟶ d) :
    HEq ((eqToHom e ≫ eqToHom e') ≫ f) f := by
  subst e e'
  exact heq_of_eq ((congrArg (· ≫ f) (Strict.id_comp _)).trans (Strict.id_comp f))

/-- Two equalities in front of a 2-morphism. -/
theorem eqToHom_eqToHom_whiskerLeft_heq {a b c d : B} (e : a = b) (e' : b = c) {f g : c ⟶ d}
    (α : f ⟶ g) : HEq ((eqToHom e ≫ eqToHom e') ◁ α) α :=
  (comp_whiskerLeft_heq _ _ _).trans
    ((eqToHom_whiskerLeft_heq _ _).trans (eqToHom_whiskerLeft_heq _ _))

/-- The rotations of `[0(123)]`. -/
theorem rotLeftIso_heq (c₀₁₃ : RotIso S t₀₁₃ g₀₁₃) (c₁₂₃ : RotIso S t₁₂₃ g₁₂₃) :
    HEq (rotLeftIso S c₀₁₃ c₁₂₃).hom
      ((toRotation S c₀₁₃).assocRight (toRotation S c₁₂₃)).iso.hom := by
  have hA : M.tensorObj (M.tensorObj (S.dualObj F) (M.tensorObj A X)) C =
      M.tensorList [S.dualObj F, A, X, C] :=
    (M.tensorObj_assoc (S.dualObj F) (M.tensorObj A X) C).trans
      (congrArg (M.tensorObj (S.dualObj F)) (M.tensorObj_assoc A X C))
  have hE : M.tensorObj (M.tensorObj (S.dualObj E) X) C = M.tensorList [S.dualObj E, X, C] :=
    M.tensorObj_assoc (S.dualObj E) X C
  have hF : M.tensorObj (M.tensorObj (S.dualObj F) A) E = M.tensorList [S.dualObj F, A, E] :=
    M.tensorObj_assoc (S.dualObj F) A E
  simp only [Rotation.assocRight, rotLeftIso, Iso.trans_hom, eqToIso.hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom]
  have w₁ (e : M.tensorObj (M.tensorObj (S.dualObj F) (M.tensorObj A X)) C =
      M.tensorObj (M.tensorObj (M.tensorObj (S.dualObj F) A) X) C) :
      HEq (eqToHom e ≫ (M.tensorRight C).obj ((M.tensorRight X).obj g₀₁₃))
        ((tri g₀₁₃).tensR [X, C]).eval :=
    (eqToHom_comp_hom_heq _ _).trans (((M.tensorRight_tensorRight_obj X C g₀₁₃).trans
      (M.tensorRight_obj_congr rfl rfl rfl (eval_tri_heq g₀₁₃).symm)).trans
        (eval_tensR_heq (tri g₀₁₃) [X, C]).symm)
  have w₃ : HEq ((M.tensorLeft (M.tensorObj (S.dualObj F) A)).obj t₁₂₃)
        ((tri t₁₂₃).tensL [S.dualObj F, A]).eval :=
    (M.tensorLeft_obj_congr rfl rfl rfl (eval_tri_heq t₁₂₃).symm).trans
      (eval_tensL_heq [S.dualObj F, A] (tri t₁₂₃)).symm
  have s₁ : HEq ((M.tensorRight (M.tensorObj X C)).obj g₀₁₃ ≫ (M.tensorLeft (S.dualObj E)).obj t₁₂₃)
      (slideTarget (tri g₀₁₃) (tri t₁₂₃)).eval :=
    (comp_heq_comp rfl rfl rfl (M.tensorRight_obj_congr rfl rfl rfl (eval_tri_heq g₀₁₃).symm)
      (M.tensorLeft_obj_congr rfl rfl rfl (eval_tri_heq t₁₂₃).symm)).trans
        (eval_slideTarget_heq (tri g₀₁₃) (tri t₁₂₃)).symm
  have s₂ : HEq ((M.tensorLeft (M.tensorObj (S.dualObj F) A)).obj t₁₂₃ ≫ (M.tensorRight E).obj g₀₁₃)
      (slideSource (tri g₀₁₃) (tri t₁₂₃)).eval :=
    (comp_heq_comp rfl rfl rfl (M.tensorLeft_obj_congr rfl rfl rfl (eval_tri_heq t₁₂₃).symm)
      (M.tensorRight_obj_congr rfl rfl rfl (eval_tri_heq g₀₁₃).symm)).trans
        (eval_slideSource_heq (tri g₀₁₃) (tri t₁₂₃)).symm
  have hi : HEq (M.interchange g₀₁₃ t₁₂₃).inv (slideIso (tri g₀₁₃) (tri t₁₂₃)).inv :=
    inv_cell_heq (M.tensorObj_assoc _ _ _) rfl s₂ s₁
      ((interchange_heq_congr rfl rfl rfl rfl (eval_tri_heq g₀₁₃) (eval_tri_heq t₁₂₃)).symm.trans
        (slide_heq (tri g₀₁₃) (tri t₁₂₃)).symm)
  have e₁ := eval_bendR_tri_heq S g₁₂₃
  have e₂ (e : M.tensorObj (M.tensorObj (S.dualObj E) X) C =
      M.tensorObj (S.dualObj E) (M.tensorObj X C)) :=
    (eqToHom_comp_hom_heq e _).trans (eval_bendL_tri_heq S t₁₂₃).symm
  have e₃ := eval_bendR_tri_heq S g₀₁₃
  have e₄ (e : M.tensorObj (M.tensorObj (S.dualObj F) A) E =
      M.tensorObj (S.dualObj F) (M.tensorObj A E)) :=
    (eqToHom_comp_hom_heq e _).trans (eval_bendL_tri_heq S t₀₁₃).symm
  have hf := (eval_dualFold_heq S E).symm
  have h3 (e : M.tensorObj (M.tensorObj (S.dualObj F) (M.tensorObj A X)) C =
      M.tensorObj (S.dualObj F) (M.tensorObj (M.tensorObj A X) C)) :=
    (eqToHom_comp_hom_heq e _).trans (eval_bendL_word_heq S (eval_rightWord t₁₂₃ t₀₁₃)).symm
  refine (conj_cons_cell_heq hA rfl _ ?h1 ?h2 (h3 _) ?h4 (conj_cons_cell_heq hA rfl _ ?h5 ?h6
    (h3 _) ?h8 ((eqToHom_conj_cell_heq _ _ _).trans ?h9))).symm
  case h1 =>
    exact (comp_heq_comp hA hE rfl (w₁ _) e₁.symm).trans (heq_of_eq (eval_append _ _).symm)
  case h2 =>
    exact (comp_heq_comp hA hE rfl (w₁ _) (e₂ _)).trans (heq_of_eq (eval_append _ _).symm)
  case h4 =>
    exact (whiskerLeft_cell_heq hA hE rfl (w₁ _) e₁.symm (e₂ _)
      (toRotation_iso_hom_heq S c₁₂₃)).trans (Cell.pre_heq _ _).symm
  case h5 =>
    exact (eqToHom_eqToHom_comp_heq _ _ _).trans
      ((comp_heq_comp (M.tensorObj_assoc _ _ _) rfl rfl s₁ hf).trans
        (heq_of_eq (eval_append _ _).symm))
  case h6 =>
    exact (eqToHom_eqToHom_comp_heq _ _ _).trans
      ((comp_heq_comp (M.tensorObj_assoc _ _ _) rfl rfl s₂ hf).trans
        (heq_of_eq (eval_append _ _).symm))
  case h8 =>
    exact (eqToHom_eqToHom_whiskerLeft_heq _ _ _).trans
      ((whiskerRight_cell_heq (M.tensorObj_assoc _ _ _) rfl rfl s₁ s₂ hi hf).trans
        (Cell.post_heq _ _).symm)
  case h9 =>
    exact (whiskerLeft_cell_heq hA hF rfl ((eqToHom_eqToHom_comp_heq _ _ _).trans w₃) e₃.symm (e₄ _)
      (toRotation_iso_hom_heq S c₀₁₃)).trans (Cell.pre_heq _ _).symm

variable [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)]
  (h : M.IsPrefusion k)

/-- **Rotations of tetrahedra.**  The map of the proofs from the negative associator space of a
tetrahedron to the positive one of the rotated tetrahedron is the official rotation, for all labels
of the faces and all rotations of the three faces at the last vertex. -/
theorem rotNeg_eq (t₀₁₂ : M.tensorObj A X ⟶ D) (c₀₁₃ : RotIso S t₀₁₃ g₀₁₃)
    (c₀₂₃ : RotIso S t₀₂₃ g₀₂₃) (c₁₂₃ : RotIso S t₁₂₃ g₁₂₃)
    (β : assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃) :
    rotNeg S h t₀₁₂ c₀₁₃ c₀₂₃ c₁₂₃ β = tetrahedronRotation t₀₁₂ (toRotation S c₀₂₃)
      (toRotation S c₀₁₃) (toRotation S c₁₂₃) β := by
  have : (bendRight S (M.tensorObj (S.dualObj F) (M.tensorObj A X)) C).IsEquivalence :=
    S.isEquivalence_bendDual _ C
  refine (bendRight S (M.tensorObj (S.dualObj F) (M.tensorObj A X)) C).map_injective
    (eq_of_heq ?_)
  refine HEq.trans ?_ (heq_of_eq (Rotation.bendRight_map_homEquiv
    ((toRotation S c₀₁₃).assocRight (toRotation S c₁₂₃)) ((toRotation S c₀₂₃).assocLeft t₀₁₂)
    (eqToHom (M.tensorObj_assoc A X C) ◁ β)).symm)
  obtain ⟨β, rfl⟩ := (negCellEquiv k t₀₁₂ t₀₂₃ t₁₂₃ t₀₁₃).surjective β
  simp only [rotNeg, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  have hA : M.tensorObj (M.tensorObj (S.dualObj F) (M.tensorObj A X)) C =
      M.tensorList [S.dualObj F, A, X, C] :=
    (M.tensorObj_assoc (S.dualObj F) (M.tensorObj A X) C).trans
      (congrArg (M.tensorObj (S.dualObj F)) (M.tensorObj_assoc A X C))
  have hR {q : M.Word [S.dualObj F, A, X] [S.dualObj C]}
      {f : M.tensorObj (S.dualObj F) (M.tensorObj A X) ⟶ S.dualObj C} (hq : q.eval = f) :
      HEq (bendR S q).eval
        ((bendRight S (M.tensorObj (S.dualObj F) (M.tensorObj A X)) C).obj f) := by
    subst hq
    exact eval_bendR_heq S q
  have hL {q : M.Word [A, X, C] [F]} {f : M.tensorObj A (M.tensorObj X C) ⟶ F} (hq : q.eval = f)
      (e : M.tensorObj (M.tensorObj (S.dualObj F) (M.tensorObj A X)) C =
        M.tensorObj (S.dualObj F) (M.tensorObj (M.tensorObj A X) C)) :=
    (eval_bendL_word_heq S hq).trans (eqToHom_comp_hom_heq e _).symm
  refine HEq.trans ?_ ((heq_of_eq (bendRCell_rotNegCell S h c₀₁₃ c₀₂₃ c₁₂₃ β)).trans
    (comp_cell_heq hA.symm rfl (hR (eval_leftWord g₀₁₃ g₁₂₃)) (hL (eval_rightWord t₁₂₃ t₀₁₃) _)
      (hR (eval_rightWord t₀₁₂ g₀₂₃)) (rotLeftIso_heq S c₀₁₃ c₁₂₃)
      (comp_cell_heq hA.symm rfl (hL (eval_rightWord t₁₂₃ t₀₁₃) _) (hL (eval_leftWord t₀₁₂ t₀₂₃) _)
        (hR (eval_rightWord t₀₁₂ g₀₂₃)) ?_ (inv_cell_heq hA.symm rfl
          (hR (eval_rightWord t₀₁₂ g₀₂₃)) (hL (eval_leftWord t₀₁₂ t₀₂₃) _)
          (rotRightIso_heq S t₀₁₂ c₀₂₃)))))
  · exact HEq.trans (whiskerRight_cell_heq rfl rfl rfl
      (M.tensorRight_obj_congr rfl rfl rfl (heq_of_eq (eval_leftWord g₀₁₃ g₁₂₃).symm))
      (M.tensorRight_obj_congr rfl rfl rfl (heq_of_eq (eval_rightWord t₀₁₂ g₀₂₃).symm))
      (M.tensorRight_map_congr rfl rfl rfl (heq_of_eq (eval_leftWord g₀₁₃ g₁₂₃).symm)
        (heq_of_eq (eval_rightWord t₀₁₂ g₀₂₃).symm) (cellEquiv_heq k rfl rfl _ _ _)) HEq.rfl)
      (bendRCell_heq S (rotNegCell S h t₀₁₂ c₀₁₃ c₀₂₃ c₁₂₃ β)).symm
  · have ha := (M.tensorObj_assoc A X C).symm
    have hr := (heq_of_eq (eval_rightWord t₁₂₃ t₀₁₃)).trans (eqToHom_comp_hom_heq ha.symm _).symm
    have hl := (heq_of_eq (eval_leftWord t₀₁₂ t₀₂₃)).trans (eqToHom_comp_hom_heq ha.symm _).symm
    refine (bendLCell_heq S β).trans (HEq.trans ?_ (eqToHom_whiskerLeft_heq _ _).symm)
    exact whiskerRight_cell_heq (congrArg (M.tensorObj (S.dualObj F)) ha) rfl rfl
      (M.tensorLeft_obj_congr rfl ha rfl hr) (M.tensorLeft_obj_congr rfl ha rfl hl)
      (M.tensorLeft_map_congr rfl ha rfl hr hl ((cellEquiv_heq k rfl rfl _ _ β).symm.trans
        (eqToHom_whiskerLeft_heq _ _).symm)) HEq.rfl

end Tetrahedron

end Published2.Links.DouglasReutter

end
