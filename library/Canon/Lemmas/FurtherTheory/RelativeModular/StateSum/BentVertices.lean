/-
Trivalent vertices bent into morphisms between their edges, and the numbers read off from them.
-/
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.TrivalentInvariance
import Canon.RelativeModular.Spherical.StateSum

/-!
# Bent vertices

A vector `x : 𝟙 ⟶ A ⊗ (B ⊗ D)` is a splitting vertex `Pivotal.splitLast D' x : D' ⟶ A ⊗ B`, and
a vector `x : 𝟙 ⟶ Z ⊗ (B' ⊗ A')` is a merging vertex `mergeVertex x : A ⊗ B ⟶ Z`. Both
correspondences are linear and bijective, and bending a further leg rotates the vector.

## Main results

* `SpineCalculus.cutEnd_thetaGraph`: the cut theta graph is a splitting vertex followed by a
  merging one.
* `SpineCalculus.weightedScalar_split_merge_comm`: the two roles can be exchanged.
* `SpineCalculus.modifiedSixJ_eq_tetraComp`: the modified 6j-symbol is the weighted scalar of the
  composite of two splitting and two merging vertices.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w v u

namespace SpineCalculus

open PivotalCategoryB ModifiedTrace TensorCat FurtherTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Merge

variable {A B Z : C} (A' B' : C) [ExactPairing A A'] [ExactPairing B B']

/-- The vector of a vertex with legs `Z`, `B'`, `A'` bent into a morphism `A ⊗ B ⟶ Z`. -/
def mergeVertex (x : 𝟙_ C ⟶ Z ⊗ (B' ⊗ A')) : A ⊗ B ⟶ Z :=
  (tensorRightHomEquiv A B B' Z).symm (Pivotal.splitLast A x)

/-- Raising the right input of a merging vertex gives the splitting vertex of the same vector. -/
theorem raiseRight_mergeVertex (x : 𝟙_ C ⟶ Z ⊗ (B' ⊗ A')) :
    tensorRightHomEquiv A B B' Z (mergeVertex A' B' x) = Pivotal.splitLast A x :=
  Equiv.apply_symm_apply _ _

end Merge

section Bends

variable {A B D : C} (A' D' : C) [ExactPairing A A'] [ExactPairing A' A] [ExactPairing D' D]

/-- Lowering the left output of a splitting vertex gives the merging vertex of the rotated
vector. -/
theorem lowerLeft_splitLast (x : 𝟙_ C ⟶ A ⊗ (B ⊗ D)) :
    (tensorLeftHomEquiv D' A A' B).symm (Pivotal.splitLast D' x) =
      mergeVertex A D (Pivotal.rotateFirst A' x) :=
  Pivotal.lower_splitLast A' D' x

/-- Raising the left input of the merging vertex of a rotated vector gives the splitting vertex. -/
theorem raiseLeft_mergeVertex (x : 𝟙_ C ⟶ A ⊗ (B ⊗ D)) :
    tensorLeftHomEquiv D' A A' B (mergeVertex A D (Pivotal.rotateFirst A' x)) =
      Pivotal.splitLast D' x := by
  rw [← lowerLeft_splitLast A' D' x, Equiv.apply_symm_apply]

/-- Lowering the left output of the first leg bent on the left gives the merging vertex of the
vector rotated twice. -/
theorem lowerLeft_splitFirst (B' : C) [ExactPairing B B'] [ExactPairing B' B]
    (x : 𝟙_ C ⟶ A ⊗ (B ⊗ D)) :
    (tensorLeftHomEquiv A' B B' D).symm (Pivotal.splitFirst A' x) =
      mergeVertex B A (Pivotal.rotateFirst B' (Pivotal.rotateFirst A' x)) := by
  rw [← Pivotal.splitLast_rotateFirst A' x, lowerLeft_splitLast]

end Bends

section Linear

variable {A B D : C} (D' : C) [ExactPairing D' D] [Preadditive C] [MonoidalPreadditive C]
  {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Bending the last leg down is bijective. -/
theorem bijective_splitLast :
    Function.Bijective (Pivotal.splitLast D' : (𝟙_ C ⟶ A ⊗ (B ⊗ D)) → (D' ⟶ A ⊗ B)) := by
  have h : (Pivotal.splitLast D' : (𝟙_ C ⟶ A ⊗ (B ⊗ D)) → (D' ⟶ A ⊗ B)) =
      ((λ_ D').homFromEquiv ∘ (tensorRightHomEquiv (𝟙_ C) D' D (A ⊗ B)).symm ∘
        (α_ A B D).symm.homToEquiv) := by
    funext x
    simp [Pivotal.splitLast, tensorRightHomEquiv]
  rw [h]
  exact (Iso.homFromEquiv _).bijective.comp ((Equiv.bijective _).comp (Equiv.bijective _))

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Every morphism `A ⊗ B ⟶ Z` is the merging vertex of exactly one vector. -/
theorem bijective_mergeVertex {Z : C} (A' B' : C) [ExactPairing A A'] [ExactPairing B B'] :
    Function.Bijective (mergeVertex A' B' : (𝟙_ C ⟶ Z ⊗ (B' ⊗ A')) → (A ⊗ B ⟶ Z)) :=
  (Equiv.bijective _).comp (bijective_splitLast A)

/-- Bending the last leg down, as a linear map. -/
def splitLastLinearMap : (𝟙_ C ⟶ A ⊗ (B ⊗ D)) →ₗ[k] (D' ⟶ A ⊗ B) where
  toFun := Pivotal.splitLast D'
  map_add' x y := by simp [Pivotal.splitLast]
  map_smul' c x := by simp [Pivotal.splitLast]

/-- The merging vertex, as a linear map. -/
def mergeVertexLinearMap {Z : C} (A' B' : C) [ExactPairing A A'] [ExactPairing B B'] :
    (𝟙_ C ⟶ Z ⊗ (B' ⊗ A')) →ₗ[k] (A ⊗ B ⟶ Z) where
  toFun := mergeVertex A' B'
  map_add' x y := by simp [mergeVertex, Pivotal.splitLast, tensorRightHomEquiv]
  map_smul' c x := by simp [mergeVertex, Pivotal.splitLast, tensorRightHomEquiv]

end Linear

variable [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [MonoidalPreadditive C]
  {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C] {I₀ : ObjectProperty C} {d : C → k}

attribute [local instance] leftDualPairing

/-- The value of an endomorphism of a member is `d` times its scalar. -/
theorem value_eq_endScalar (h : IsTrivalentAmbidextrous k I₀ d) {V : C} (hV : I₀ V) (f : V ⟶ V) :
    h.value hV f = d V * endScalar k f :=
  rfl

section Exchange

variable {X Y Z : C} (X' Y' Z' : C) [ExactPairing X X'] [ExactPairing Y Y'] [ExactPairing Y' Y]
  [ExactPairing Z Z']

/-- A splitting vertex followed by a merging one gives the same number when the vectors exchange
their roles, the cut moving from `Z` to `X`. -/
theorem weightedScalar_split_merge_comm (h : IsTrivalentAmbidextrous k I₀ d)
    (hY' : Pivotal.MatesAgree Y Y' Y (Yᘁ : C) (𝟙 Y)) (hX : I₀ X) (hY : I₀ Y) (hZ : I₀ Z)
    (x : 𝟙_ C ⟶ Z ⊗ (Y' ⊗ X')) (y : 𝟙_ C ⟶ X ⊗ (Y ⊗ Z')) :
    d Z * endScalar k (Pivotal.splitLast Z y ≫ mergeVertex X' Y' x) =
      d X * endScalar k (Pivotal.splitLast X x ≫ mergeVertex Z' Y y) := by
  rw [h.mul_endScalar_bendRight hX hY hZ _ _ Y' hY', raiseRight_mergeVertex]
  rfl

end Exchange

section Mirror

variable {i j e l m n : C} (i' : C) [ExactPairing i i'] [ExactPairing i' i]

/-- The composite with the mirror bracketing is the tetrahedral composite cut at `n`. -/
theorem weightedScalar_tetraCompMirror (h : IsTrivalentAmbidextrous k I₀ d)
    (hi' : Pivotal.MatesAgree i i' i (iᘁ : C) (𝟙 i)) (hi : I₀ i) (hm : I₀ m) (hn : I₀ n)
    (g₁ : m ⟶ i ⊗ n) (g₂ : n ⟶ j ⊗ l) (g₃ : i ⊗ j ⟶ e) (g₄ : e ⊗ l ⟶ m) :
    d m * endScalar k (tetraCompMirror g₁ g₂ g₃ g₄) =
      d n * endScalar k (tetraComp g₂ (tensorLeftHomEquiv j i' i e g₃) g₄
        ((tensorLeftHomEquiv m i i' n).symm g₁)) := by
  rw [tetraCompMirror, h.mul_endScalar_bendLeft hi hn hm _ g₁ i' hi', Pivotal.raiseLeft_slide i']
  simp [tetraComp]

end Mirror

section ThetaRows

variable {Z A B : C} (Z' A' B' : C) [ExactPairing Z Z'] [ExactPairing A A'] [ExactPairing B B']

omit [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [MonoidalPreadditive C] in
/-- The rows of the theta graph, closed round the first end, are a splitting vertex followed by a
merging one. -/
theorem thetaRows_eq (x : 𝟙_ C ⟶ Z ⊗ (B' ⊗ A')) (y : 𝟙_ C ⟶ A ⊗ (B ⊗ Z')) :
    (λ_ Z).inv ≫
        (Pivotal.rowLayer [] [] (a := []) (b := [Z, B', A']) x ≫
          Pivotal.rowLayer [Z, B', A'] [] (a := []) (b := [A, B, Z']) y ≫
          Pivotal.rowLayer [Z, B'] [B, Z'] (a := [A', A]) (b := []) (ε_ A A') ≫
          Pivotal.rowLayer [Z] [Z'] (a := [B', B]) (b := []) (ε_ B B')) ▷ Z ≫
        (α_ Z Z' Z).hom ≫ Z ◁ ε_ Z Z' ≫ (ρ_ Z).hom =
      Pivotal.splitLast Z y ≫ mergeVertex A' B' x := by
  simp only [Pivotal.rowLayer, rowAppend, rowObj, List.cons_append, List.nil_append,
    Pivotal.splitLast, mergeVertex, tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
  dsimp only [rowAppend, rowObj, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.refl_hom, Iso.refl_inv, MonoidalCategory.whiskerLeftIso, Equiv.coe_fn_mk]
  calc
    _ = 𝟙 _ ⊗≫ x ▷ Z ⊗≫ (Z ⊗ (B' ⊗ A')) ◁ (y ▷ Z) ⊗≫
          ((Z ◁ (B' ◁ (ε_ A A' ▷ B) ⊗≫ ε_ B B') ⊗≫ 𝟙 Z) ▷ (Z' ⊗ Z) ≫
            Z ◁ ε_ Z Z') ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (x ▷ (𝟙_ C ⊗ Z) ≫ (Z ⊗ (B' ⊗ A')) ◁ (y ▷ Z ⊗≫ (A ⊗ B) ◁ ε_ Z Z')) ⊗≫
          Z ◁ (B' ◁ (ε_ A A' ▷ B)) ⊗≫ Z ◁ ε_ B B' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [← whisker_exchange]; monoidal

end ThetaRows

section TraceUnit

omit [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [MonoidalPreadditive C] in
/-- The left partial trace over the unit object does nothing. -/
theorem leftTrace_unit {Y : C} (f : Y ⟶ Y) :
    Pivotal.leftPartialTrace (𝟙_ C) (𝟙_ C) ((λ_ Y).hom ≫ f ≫ (λ_ Y).inv) = f := by
  dsimp only [Pivotal.leftPartialTrace]
  change (λ_ Y).inv ≫ (ρ_ (𝟙_ C)).inv ▷ Y ≫ (α_ (𝟙_ C) (𝟙_ C) Y).hom ≫
    𝟙_ C ◁ ((λ_ Y).hom ≫ f ≫ (λ_ Y).inv) ≫ (α_ (𝟙_ C) (𝟙_ C) Y).inv ≫
      (ρ_ (𝟙_ C)).hom ▷ Y ≫ (λ_ Y).hom = f
  monoidal

omit [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [MonoidalPreadditive C] in
/-- The right partial trace of a cap followed by `low` bends one end of `low` down. -/
theorem rightTrace_cap_comp {P N : C} [ExactPairing P N] [ExactPairing N P]
    (low : 𝟙_ C ⟶ P ⊗ N) :
    Pivotal.rightPartialTrace N P (ε_ N P ≫ low : P ⊗ N ⟶ P ⊗ N) =
      (λ_ P).inv ≫ low ▷ P ≫ (α_ P N P).hom ≫ P ◁ ε_ P N ≫ (ρ_ P).hom := by
  dsimp only [Pivotal.rightPartialTrace]
  calc
    _ = 𝟙 _ ⊗≫ (P ◁ η_ N P ⊗≫ ε_ N P ▷ P) ⊗≫ low ▷ P ⊗≫ P ◁ ε_ P N ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

end TraceUnit

section Theta

attribute [local instance 2000] RightRigidCategory.rightDual

variable (e₁ e₂ e₃ : C × Bool)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The theta graph cut open at its first edge. -/
theorem cutEnd_thetaGraph (x : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃]))
    (y : 𝟙_ C ⟶ rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁])) :
    (thetaGraph e₁ e₂ e₃ x y).cutEnd =
      (letI := endPairing (e := e₁) (e' := flipEnd e₁) rfl
       letI := endPairing (e := flipEnd e₃) (e' := e₃) (by simp [flipEnd])
       letI := endPairing (e := flipEnd e₂) (e' := e₂) (by simp [flipEnd])
       Pivotal.splitLast (D := signedEnd id (flipEnd e₁)) (signedEnd id e₁) y ≫
        mergeVertex (signedEnd id e₃) (signedEnd id e₂) x) := by
  let := endPairing (e := e₁) (e' := flipEnd e₁) rfl
  let := endPairing (e := flipEnd e₁) (e' := e₁) (by simp [flipEnd])
  let := endPairing (e := flipEnd e₂) (e' := e₂) (by simp [flipEnd])
  let := endPairing (e := flipEnd e₃) (e' := e₃) (by simp [flipEnd])
  have hlow : (denote (graphCoupons C)).map (thetaGraph e₁ e₂ e₃ x y).lower =
      Pivotal.rowLayer [] [] (a := []) (b := endRow id [e₁, e₂, e₃]) x ≫
      Pivotal.rowLayer (endRow id [e₁, e₂, e₃]) [] (a := [])
        (b := endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁]) y ≫
      Pivotal.rowLayer [signedEnd id e₁, signedEnd id e₂]
        [signedEnd id (flipEnd e₂), signedEnd id (flipEnd e₁)]
        (a := [signedEnd id e₃, signedEnd id (flipEnd e₃)]) (b := [])
        (ε_ (signedEnd id (flipEnd e₃)) (signedEnd id e₃)) ≫
      Pivotal.rowLayer [signedEnd id e₁] [signedEnd id (flipEnd e₁)]
        (a := [signedEnd id e₂, signedEnd id (flipEnd e₂)]) (b := [])
        (ε_ (signedEnd id (flipEnd e₂)) (signedEnd id e₂)) := by
    dsimp only [thetaGraph]
    erw [Functor.map_comp, Functor.map_comp, Functor.map_comp,
      denote_map_vertexAmong [] [] _ _ _ x rfl rfl rfl rfl,
      denote_map_vertexAmong [e₁, e₂, e₃] [] _ _ _ y rfl rfl rfl rfl,
      denote_map_capLayer (e := e₃) (e' := flipEnd e₃) rfl (by simp [flipEnd]) _ _ _ _ _ _
        rfl rfl,
      denote_map_capLayer (e := e₂) (e' := flipEnd e₂) rfl (by simp [flipEnd]) _ _ _ _ _ _
        rfl rfl]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  have hup : (denote (graphCoupons C)).map (thetaGraph e₁ e₂ e₃ x y).upper =
      ε_ (signedEnd id (flipEnd e₁)) (signedEnd id e₁) := by
    refine Eq.trans (b := 𝟙 _ ≫ Pivotal.rowLayer [] []
      (a := [signedEnd id e₁, signedEnd id (flipEnd e₁)]) (b := [])
      (ε_ (signedEnd id (flipEnd e₁)) (signedEnd id e₁)) ≫ 𝟙 _) ?_ ?_
    · exact denote_map_capLayer (e := e₁) (e' := flipEnd e₁) rfl (by simp [flipEnd])
        [] [] _ _ rfl rfl rfl rfl
    refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
    simp only [Pivotal.rowLayer]
    dsimp only [rowAppend, rowObj, endRow, List.map_nil, List.nil_append, List.cons_append,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
      MonoidalCategory.whiskerLeftIso]
    monoidal
  have hRow : ∀ f : signedEnd id e₁ ⊗ signedEnd id (flipEnd e₁) ⟶
      signedEnd id e₁ ⊗ signedEnd id (flipEnd e₁),
      TensorCat.partialTraceMinus pivotalNatIso
        ((thetaGraph e₁ e₂ e₃ x y).rowIso.inv ≫ f ≫ (thetaGraph e₁ e₂ e₃ x y).rowIso.hom) =
          f := by
    intro f
    have hi : (thetaGraph e₁ e₂ e₃ x y).rowIso =
        (λ_ (signedEnd id e₁ ⊗ signedEnd id (flipEnd e₁))).symm :=
      Iso.ext (show 𝟙 _ ≫ (λ_ _).inv ≫ 𝟙_ C ◁ 𝟙 _ = (λ_ _).inv by simp)
    rw [hi, partialTraceMinus_eq_ptrLeft]
    refine (Pivotal.leftPartialTrace_eq_of_matesAgree (𝟙_ C) (𝟙_ C) _
      matesAgree_id_unit _).symm.trans (leftTrace_unit f)
  dsimp only [MarkedDrawing.cutEnd]
  rw [hlow, hup]
  erw [hRow, partialTracePlus_eq_ptrRight]
  refine (Pivotal.rightPartialTrace_eq_of_matesAgree (signedEnd id (flipEnd e₁))
    (signedEnd id e₁) _ (endPairing_compatible (e := flipEnd e₁) (e' := e₁)
      (by simp [flipEnd]) rfl) _).symm.trans ?_
  refine (rightTrace_cap_comp _).trans ?_
  exact thetaRows_eq (signedEnd id (flipEnd e₁)) (signedEnd id e₃) (signedEnd id e₂) x y

end Theta

section Tetrahedron

attribute [local instance] TetrahedralLabelling.edgePairing

open TetrahedralLabelling

variable (L : TetrahedralLabelling C) (x : ∀ τ, L.multiplicitySpace τ)

/-- The composite of two splitting and two merging vertices of a labelled tetrahedron. -/
def tetraVertices : L.edgeObj 2 0 (vertex_ne rfl) ⟶ L.edgeObj 2 0 (vertex_ne rfl) :=
  tetraComp (i := L.edgeObj 1 2 (vertex_ne rfl)) (j := L.edgeObj 1 3 (vertex_ne rfl))
    (k := L.edgeObj 0 1 (vertex_ne rfl)) (l := L.edgeObj 0 3 (vertex_ne rfl))
    (n := L.edgeObj 3 2 (vertex_ne rfl))
    (Pivotal.splitLast (D := L.edgeObj 0 2 (vertex_ne rfl)) (L.edgeObj 2 0 (vertex_ne rfl))
      (x (frame 0)))
    (Pivotal.splitLast (D := L.edgeObj 1 0 (vertex_ne rfl)) (L.edgeObj 0 1 (vertex_ne rfl))
      (x (frame 1)))
    (mergeVertex (L.edgeObj 3 1 (vertex_ne rfl)) (L.edgeObj 3 0 (vertex_ne rfl))
      (x (frame 3 * turn * turn)))
    (mergeVertex (L.edgeObj 2 1 (vertex_ne rfl)) (L.edgeObj 2 3 (vertex_ne rfl))
      (x (frame 2)))

omit [Preadditive C] [MonoidalPreadditive C] in
/-- For symmetrised vectors the tetrahedral graph cut open is the composite of the bent
vertices. -/
theorem cutEnd_eq_tetraVertices (hx : L.IsSymmetrized x) :
    (L.tetrahedralGraph x).cutEnd = tetraVertices L x := by
  rw [L.cutEnd_tetrahedralGraph x]
  have h : x (frame 3 * turn * turn) =
      Pivotal.rotateFirst (A := L.edgeObj 3 1 (vertex_ne rfl))
        (B := L.edgeObj 3 2 (vertex_ne rfl)) (D := L.edgeObj 3 0 (vertex_ne rfl))
        (L.edgeObj 1 3 (vertex_ne rfl))
        (Pivotal.rotateFirst (A := L.edgeObj 3 0 (vertex_ne rfl))
          (B := L.edgeObj 3 1 (vertex_ne rfl)) (D := L.edgeObj 3 2 (vertex_ne rfl))
          (L.edgeObj 0 3 (vertex_ne rfl)) (x (frame 3))) := by
    rw [hx (frame 3 * turn), hx (frame 3), L.cyclicMap_eq, L.cyclicMap_eq]
    rfl
  rw [tetraVertices, h]
  erw [← lowerLeft_splitFirst]
  rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The modified 6j-symbol of symmetrised vectors is the weighted scalar of the composite of the
bent vertices, when the edge from `2` to `0` has its colour in the family. -/
theorem modifiedSixJ_eq_tetraComp {I₀ : ObjectProperty C}
    (hA : I₀ (L.edgeEnd 2 0 (vertex_ne rfl)).1) (d : C → k) (hx : L.IsSymmetrized x) :
    L.modifiedSixJ k I₀ d x =
      d (L.edgeEnd 2 0 (vertex_ne rfl)).1 * endScalar k (tetraVertices L x) := by
  rw [L.modifiedSixJ_eq_cutValue hA, MarkedDrawing.cutValue, cutEnd_eq_tetraVertices L x hx]
  rfl

/-- The composite with the mirror bracketing of two splitting and two merging vertices of a
labelled tetrahedron. -/
def mirrorVertices : L.edgeObj 3 2 (vertex_ne rfl) ⟶ L.edgeObj 3 2 (vertex_ne rfl) :=
  tetraCompMirror (i := L.edgeObj 2 1 (vertex_ne rfl)) (j := L.edgeObj 0 1 (vertex_ne rfl))
    (k := L.edgeObj 1 3 (vertex_ne rfl)) (l := L.edgeObj 0 3 (vertex_ne rfl))
    (n := L.edgeObj 2 0 (vertex_ne rfl))
    (Pivotal.splitLast (D := L.edgeObj 2 3 (vertex_ne rfl)) (L.edgeObj 3 2 (vertex_ne rfl))
      (x (frame 2 * turn * turn)))
    (Pivotal.splitLast (D := L.edgeObj 0 2 (vertex_ne rfl)) (L.edgeObj 2 0 (vertex_ne rfl))
      (x (frame 0)))
    (mergeVertex (L.edgeObj 1 2 (vertex_ne rfl)) (L.edgeObj 1 0 (vertex_ne rfl))
      (x (frame 1 * turn)))
    (mergeVertex (L.edgeObj 3 1 (vertex_ne rfl)) (L.edgeObj 3 0 (vertex_ne rfl))
      (x (frame 3 * turn * turn)))

include k in
/-- For symmetrised vectors the modified 6j-symbol is also the weighted scalar of the composite
with the mirror bracketing, cut at the edge between `3` and `2`. -/
theorem modifiedSixJ_eq_mirrorVertices {I₀ : ObjectProperty C} {d : C → k}
    (h : IsTrivalentAmbidextrous k I₀ d)
    (hI : ∀ (a b : Fin 4) (hab : a ≠ b), I₀ (L.edgeEnd a b hab).1) (hx : L.IsSymmetrized x) :
    L.modifiedSixJ k I₀ d x =
      d (L.edgeEnd 3 2 (vertex_ne rfl)).1 * endScalar k (mirrorVertices L x) := by
  have hmem : ∀ (a b : Fin 4) (hab : a ≠ b), I₀ (L.edgeObj a b hab) ∧
      d (L.edgeObj a b hab) = d (L.edgeEnd a b hab).1 := fun a b hab => h.signedEnd (hI a b hab)
  have h₁ : x (frame 2) = Pivotal.rotateFirst (A := L.edgeObj 2 1 (vertex_ne rfl))
      (B := L.edgeObj 2 0 (vertex_ne rfl)) (D := L.edgeObj 2 3 (vertex_ne rfl))
      (L.edgeObj 1 2 (vertex_ne rfl)) (x (frame 2 * turn * turn)) := by
    have e : frame 2 * turn * turn * turn = frame 2 := by decide +kernel
    rw [L.vector_congr e.symm x, hx (frame 2 * turn * turn), L.cyclicMap_eq]
    exact Category.comp_id _
  have h₃ : x (frame 1 * turn) = Pivotal.rotateFirst (A := L.edgeObj 1 2 (vertex_ne rfl))
      (B := L.edgeObj 1 3 (vertex_ne rfl)) (D := L.edgeObj 1 0 (vertex_ne rfl))
      (L.edgeObj 2 1 (vertex_ne rfl)) (x (frame 1)) := by
    rw [hx (frame 1), L.cyclicMap_eq]
    rfl
  rw [modifiedSixJ_eq_tetraComp L x (hI 2 0 _) d hx, ← (hmem 2 0 _).2, ← (hmem 3 2 _).2,
    mirrorVertices, weightedScalar_tetraCompMirror (L.edgeObj 1 2 (vertex_ne rfl)) h
      (L.edgePairing_compatible 2 1 (vertex_ne rfl)) (hmem 2 1 _).1 (hmem 3 2 _).1 (hmem 2 0 _).1,
    h₃]
  erw [lowerLeft_splitLast, ← h₁, raiseLeft_mergeVertex]
  rfl

end Tetrahedron

end SpineCalculus
