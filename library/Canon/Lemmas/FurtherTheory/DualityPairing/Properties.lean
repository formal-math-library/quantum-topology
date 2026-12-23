/-
Properties of the duality pairing of a pivotal category.
-/
import Canon.Lemmas.FurtherTheory.DualityPairing
import Canon.Lemmas.StringNet.PairingCompose
import Canon.Lemmas.StringNet.PairingTurn
import Canon.Lemmas.TensorCat.Shadow.Perfect
import Canon.TensorCat.HomPairing

/-!
# Properties of the duality pairing

The nested evaluations identify the row opposite to a row of legs with the dual of its product, so
that the duality pairing is the pairing of morphisms with morphisms between the duals.  It is
perfect in a fusion category, and compatible with cyclic permutations in a spherical one.  For two
legs it is a trace.

## Main results

* `FurtherTheory.DualityPairing.rowDualIso`: the opposite row is the dual of the row.
* `FurtherTheory.DualityPairing.dualityPairing_eq_homPairing`
* `FurtherTheory.DualityPairing.exists_isPerfPair`: bilinear and perfect.
* `FurtherTheory.DualityPairing.dualityPairing_comm`: symmetry.
* `FurtherTheory.DualityPairing.dualityPairing_rotateLast`: cyclic permutations.
* `FurtherTheory.DualityPairing.dualityPairing_two`: the pairing for two legs.
* `FurtherTheory.DualityPairing.dualityPairing_composeAlong`,
  `FurtherTheory.DualityPairing.rightTrace_smul_composeAlong`: composition with simple objects.
-/

noncomputable section

open CategoryTheory MonoidalCategory PivotalCategoryB StringDiagram TensorCat StringNet

universe w v u

namespace FurtherTheory.DualityPairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A vector against a coevaluation inside another cap. -/
theorem nestCap_coevaluation {A A' P : C} (c : A ⊗ A' ⟶ 𝟙_ C) (χ : 𝟙_ C ⟶ A ⊗ (Pᘁ : C))
    (g : (Pᘁ : C) ⟶ A') :
    (λ_ (𝟙_ C)).inv ≫ (χ ⊗ₘ (η_ P (Pᘁ : C) ≫ P ◁ g)) ≫ Shadow.nestCap c (ε_ P (Pᘁ : C)) =
      χ ≫ A ◁ g ≫ c := by
  rw [MonoidalCategory.tensorHom_def, Shadow.nestCap]
  calc
    _ = 𝟙 _ ⊗≫ χ ⊗≫ A ◁ ((Pᘁ : C) ◁ η_ P (Pᘁ : C) ⊗≫
          (((Pᘁ : C) ⊗ P) ◁ g ≫ ε_ P (Pᘁ : C) ▷ A')) ⊗≫ c := by
      monoidal
    _ = 𝟙 _ ⊗≫ χ ⊗≫ A ◁ (((Pᘁ : C) ◁ η_ P (Pᘁ : C) ⊗≫
          ε_ P (Pᘁ : C) ▷ (Pᘁ : C)) ⊗≫ g) ⊗≫ c := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']
      monoidal

variable [PivotalCategoryB C]

/-- The vectors of two morphisms against two nested evaluations. -/
theorem nestCap_eq_rightTrace {A B : C} (φ : B ⟶ A) (ψ : A ⟶ B) :
    (λ_ (𝟙_ C)).inv ≫ ((η_ B (Bᘁ : C) ≫ φ ▷ (Bᘁ : C)) ⊗ₘ (η_ A (Aᘁ : C) ≫ ψ ▷ (Aᘁ : C))) ≫
      Shadow.nestCap (pivotalEvaluation A) (ε_ B (Bᘁ : C)) = rightTrace (φ ≫ ψ) := by
  rw [← coevaluation_comp_rightAdjointMate ψ, nestCap_coevaluation,
    ← whiskerRight_comp_pivotalEvaluation', rightTrace, pivotalEvaluation]
  simp

/-- The rotation is adjoint to itself for nested exact caps, in a spherical category. -/
theorem rotateLast_nestCap [IsSpherical C] {W W' Z Z' : C} {cW : W ⊗ W' ⟶ 𝟙_ C}
    {cZ : Z ⊗ Z' ⟶ 𝟙_ C} (hW : Shadow.IsExactCap cW) (hZ : Shadow.IsExactCap cZ)
    (f : 𝟙_ C ⟶ W ⊗ Z) (g : 𝟙_ C ⟶ W' ⊗ Z') :
    (λ_ (𝟙_ C)).inv ≫ (rotateLast W Z f ⊗ₘ g) ≫ StringNet.nestCap cW cZ =
      (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ rotateLast W' Z' g) ≫ StringNet.nestCap cZ cW := by
  obtain ⟨p, rfl⟩ := hW
  obtain ⟨q, rfl⟩ := hZ
  have h := nestCap_pairing_turnEquiv (P := Z') (R := W') f (rotateLast W' Z' g)
  rw [turnEquiv_eq_rotateLast, turnEquiv_eq_rotateLast, rotateLast_rotateLast] at h
  exact h

/-- A morphism before the pivotal evaluation passes to the other side as its dual. -/
theorem tensorHom_comp_pivotalEvaluation {X Y A B : C} (u : X ⟶ Y) (v : A ⟶ B)
    (w : B ⟶ (Yᘁ : C)) : (u ⊗ₘ v) ≫ Y ◁ w ≫ pivotalEvaluation Y =
      X ◁ (v ≫ w ≫ rightAdjointMate u) ≫ pivotalEvaluation X := by
  rw [tensorHom_def', Category.assoc, ← whisker_exchange_assoc,
    whiskerRight_comp_pivotalEvaluation']
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

variable {ι : Type*} (V : ι → C)

/-- The nested evaluations, the first leg outside. -/
theorem nestedCap_cons (x : ι × Bool) (l : List (ι × Bool)) :
    nestedCap V (x :: l) = ((rowAppend [legObj V x] (legRow V l)).hom ⊗ₘ
        (rowAppend (oppositeRow V l) [legObj V (negLeg x)]).hom) ≫
          StringNet.nestCap (nestedCap V l) (legCap V x) := by
  rw [nestedCap, StringNet.nestCap]
  congr 1
  monoidal

/-- A leg turned round is the dual of the leg. -/
def legDualIso : ∀ x : ι × Bool, legObj V (negLeg x) ≅ ((legObj V x)ᘁ : C)
  | (i, true) => Iso.refl ((V i)ᘁ : C)
  | (i, false) => pivotalIso (V i)

/-- The evaluation of a leg is the pivotal evaluation, by the identification with the dual. -/
theorem legCap_eq : ∀ x : ι × Bool,
    legCap V x = legObj V x ◁ (legDualIso V x).hom ≫ pivotalEvaluation (legObj V x)
  | (i, true) => ((congrArg (· ≫ pivotalEvaluation (V i))
      (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.id_comp _)).symm
  | (i, false) => by
    change ε_ (V i) ((V i)ᘁ : C) =
      ((V i)ᘁ : C) ◁ (pivotalIso (V i)).hom ≫ pivotalEvaluation ((V i)ᘁ : C)
    rw [pivotalEvaluation, pivotalIso_rightDual_hom_eq, rightAdjointMate_comp_evaluation,
      ← whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The dual of an isomorphism. -/
def dualIso {X Y : C} (u : X ≅ Y) : (Yᘁ : C) ≅ (Xᘁ : C) where
  hom := rightAdjointMate u.hom
  inv := rightAdjointMate u.inv
  hom_inv_id := by rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]
  inv_hom_id := by rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id]

/-- **The row opposite to a row of legs is the dual of its product**: the unit is dual to itself,
and the dual of a product is the product of the duals in the opposite order. -/
def rowDualIso : ∀ l : List (ι × Bool),
    rowObj (oppositeRow V l) ≅ ((rowObj (legRow V l))ᘁ : C)
  | [] => (unitDualIso C).symm
  | x :: l => rowAppend (oppositeRow V l) [legObj V (negLeg x)] ≪≫
      (rowDualIso l ⊗ᵢ legDualIso V x) ≪≫
      (rightDualTensorIso (legObj V x) (rowObj (legRow V l))).symm ≪≫
      dualIso (rowAppend [legObj V x] (legRow V l))

/-- The nested evaluations are the pivotal evaluation, by the identification with the dual. -/
theorem nestedCap_eq : ∀ l : List (ι × Bool), nestedCap V l =
    rowObj (legRow V l) ◁ (rowDualIso V l).hom ≫ pivotalEvaluation (rowObj (legRow V l))
  | [] => by
    change (λ_ (𝟙_ C)).hom = 𝟙_ C ◁ (unitDualIso C).inv ≫ pivotalEvaluation (𝟙_ C)
    rw [pivotalEvaluation_unit, leftUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  | x :: l => by
    have h := tensorHom_nestCap (rowDualIso V l).hom (legDualIso V x).hom
      (𝟙 (rowObj (legRow V l))) (𝟙 (legObj V x)) (pivotalEvaluation (rowObj (legRow V l)))
      (pivotalEvaluation (legObj V x))
    have hL : (legObj V x ⊗ rowObj (legRow V l)) ◁
          (rightDualTensorIso (legObj V x) (rowObj (legRow V l))).inv ≫
        pivotalEvaluation (legObj V x ⊗ rowObj (legRow V l)) =
        StringNet.nestCap (pivotalEvaluation (rowObj (legRow V l)))
          (pivotalEvaluation (legObj V x)) :=
      leftDualPairing_tensor_evaluation (legObj V x) (rowObj (legRow V l))
    simp only [id_tensorHom, tensorHom_id, id_whiskerRight] at h
    rw [nestedCap_cons, nestedCap_eq l, legCap_eq V x, ← h, ← hL,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    refine (tensorHom_comp_pivotalEvaluation (rowAppend [legObj V x] (legRow V l)).hom
      (rowAppend (oppositeRow V l) [legObj V (negLeg x)]).hom _).trans ?_
    simp only [Category.assoc]
    rfl

/-- The nested evaluations are the evaluation of a duality. -/
theorem isExactCap_nestedCap (l : List (ι × Bool)) : Shadow.IsExactCap (nestedCap V l) := by
  rw [nestedCap_eq]
  exact Shadow.IsExactCap.whiskerLeft_comp ⟨leftDualPairing _, rfl⟩ (rowDualIso V l)

/-- The nested evaluations of three legs, the last leg split off. -/
theorem nestedCap_three_last (x y z : ι × Bool) :
    nestedCap V [x, y, z] = (α_ (legObj V x) (legObj V y) (legObj V z)).inv ▷ _ ≫
      StringNet.nestCap (legCap V z) (nestedCap V [x, y]) := by
  rw [nestedCap_three, nestedCap_two]
  simp only [Shadow.tripleCap, Shadow.nestCap, StringNet.nestCap]
  monoidal

/-- The nested evaluations of three legs, the first leg split off. -/
theorem nestedCap_three_first (x y z : ι × Bool) :
    nestedCap V [z, x, y] =
      _ ◁ (α_ (legObj V (negLeg y)) (legObj V (negLeg x)) (legObj V (negLeg z))).inv ≫
        StringNet.nestCap (nestedCap V [x, y]) (legCap V z) := by
  rw [nestedCap_three, nestedCap_two]
  simp only [Shadow.tripleCap, Shadow.nestCap, StringNet.nestCap]
  monoidal

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- The duality pairing is the pairing of morphisms with morphisms between the duals, by an
identification of the opposite row with the dual that gives the nested evaluations. -/
theorem dualityPairing_eq_homPairing_of {l : List (ι × Bool)}
    {e : rowObj (oppositeRow V l) ⟶ ((rowObj (legRow V l))ᘁ : C)}
    (he : nestedCap V l = rowObj (legRow V l) ◁ e ≫ pivotalEvaluation (rowObj (legRow V l)))
    (f : 𝟙_ C ⟶ rowObj (legRow V l)) (g : 𝟙_ C ⟶ rowObj (oppositeRow V l)) :
    dualityPairing k V l f g = homPairing k f ((unitDualIso C).hom ≫ g ≫ e) := by
  rw [dualityPairing, he, homPairing]
  congr 1
  have h1 : f ⊗ₘ ((unitDualIso C).hom ≫ g ≫ e) =
      𝟙_ C ◁ (unitDualIso C).hom ≫ (f ⊗ₘ g) ≫ rowObj (legRow V l) ◁ e := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp]
  rw [h1, unitors_inv_equal, ← coevaluation_comp_unitDualIso_hom]
  simp only [Category.assoc]
  rfl

/-- **The duality pairing is the pairing of morphisms with morphisms between the duals**, for
morphisms from the unit. -/
theorem dualityPairing_eq_homPairing (l : List (ι × Bool)) (f : 𝟙_ C ⟶ rowObj (legRow V l))
    (g : 𝟙_ C ⟶ rowObj (oppositeRow V l)) :
    dualityPairing k V l f g =
      homPairing k f ((unitDualIso C).hom ≫ g ≫ (rowDualIso V l).hom) :=
  dualityPairing_eq_homPairing_of V k (nestedCap_eq V l) f g

/-- For two factors the identification with the dual is that of the dual of a product. -/
theorem dualityPairing_pair_eq_homPairing (x y : ι) (f : 𝟙_ C ⟶ V x ⊗ V y)
    (g : 𝟙_ C ⟶ ((V y)ᘁ : C) ⊗ ((V x)ᘁ : C)) :
    dualityPairing k V [(x, true), (y, true)] f g =
      homPairing k f ((unitDualIso C).hom ≫ g ≫ (rightDualTensorIso (V x) (V y)).inv) := by
  refine dualityPairing_eq_homPairing_of V k (l := [(x, true), (y, true)]) ?_ f g
  refine Eq.trans ?_ (leftDualPairing_tensor_evaluation (V x) (V y)).symm
  rw [nestedCap_two]
  rfl

/-- **The duality pairing is bilinear and perfect** in a fusion category. -/
theorem exists_isPerfPair [IsFusion k C] (l : List (ι × Bool)) :
    ∃ B : (𝟙_ C ⟶ rowObj (legRow V l)) →ₗ[k] (𝟙_ C ⟶ rowObj (oppositeRow V l)) →ₗ[k] k,
      B.IsPerfPair ∧ ∀ f g, B f g = dualityPairing k V l f g := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsLocallyFinite.finite_hom (k := k) (𝟙_ C) (rowObj (legRow V l))
  have := IsLocallyFinite.finite_hom (k := k) (𝟙_ C) (rowObj (oppositeRow V l))
  exact ⟨Shadow.pairForm k (nestedCap V l), LinearMap.IsPerfPair.of_bijective _
    ((isExactCap_nestedCap V l).bijective_pairForm k), fun _ _ => rfl⟩

/-- **The duality pairing does not depend on the order of the two morphisms**, for three legs in a
fusion category. -/
theorem dualityPairing_comm [IsFusion k C] {x y z : ι}
    (f : 𝟙_ C ⟶ V x ⊗ (V y ⊗ V z))
    (g : 𝟙_ C ⟶ ((V z)ᘁ : C) ⊗ (((V y)ᘁ : C) ⊗ ((V x)ᘁ : C))) :
    dualityPairing k V [(z, false), (y, false), (x, false)] g f =
      dualityPairing k V [(x, true), (y, true), (z, true)] f g := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have h := fun i => (isMatchedPair_signed (V i)).1
  have h3 := ((h x).nest ((h y).nest (h z))).congr (Iso.refl (V x ⊗ (V y ⊗ V z)))
    (α_ ((V z)ᘁ : C) ((V y)ᘁ : C) ((V x)ᘁ : C)).symm
  have h4 := h3.pairing_eq (IsTensor.unit_end (k := k) (C := C)) g f
  refine congrArg (endScalar k) ?_
  rw [nestedCap_three, nestedCap_three]
  simp only [Iso.symm_hom, Iso.refl_hom, tensorHom_id, id_tensorHom] at h4
  refine Eq.trans ?_ (h4.trans ?_) <;>
  · congr 2
    simp only [Shadow.tripleCap, Shadow.nestCap, StringNet.nestCap]
    monoidal

/-- **The duality pairing is compatible with cyclic permutations** in a spherical category. -/
theorem dualityPairing_rotateLast [IsSpherical C] {x y z : ι × Bool}
    (f : 𝟙_ C ⟶ legObj V x ⊗ (legObj V y ⊗ legObj V z))
    (g : 𝟙_ C ⟶ legObj V (negLeg y) ⊗ (legObj V (negLeg x) ⊗ legObj V (negLeg z))) :
    dualityPairing k V [z, x, y] (rotateLast _ _ (f ≫ (α_ _ _ _).inv)) g =
      dualityPairing k V [x, y, z] f (rotateLast _ _ (g ≫ (α_ _ _ _).inv)) := by
  have h := rotateLast_nestCap (isExactCap_nestedCap V [x, y])
    (nestedCap_one V z ▸ isExactCap_nestedCap V [z]) (f ≫ (α_ _ _ _).inv) (g ≫ (α_ _ _ _).inv)
  have hl {A A' B D : C} (a : 𝟙_ C ⟶ A) (b : 𝟙_ C ⟶ B) (u : A ⟶ A') (c : A' ⊗ B ⟶ D) :
      (a ⊗ₘ b) ≫ u ▷ B ≫ c = (a ≫ u ⊗ₘ b) ≫ c := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  have hr {A B B' D : C} (a : 𝟙_ C ⟶ A) (b : 𝟙_ C ⟶ B) (u : B ⟶ B') (c : A ⊗ B' ⟶ D) :
      (a ⊗ₘ b) ≫ A ◁ u ≫ c = (a ⊗ₘ b ≫ u) ≫ c := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  refine congrArg (endScalar k) ?_
  rw [nestedCap_three_last V x y z, nestedCap_three_first V x y z]
  exact (congrArg (_ ≫ ·) (hr _ _ _ _)).trans (h.trans (congrArg (_ ≫ ·) (hl _ _ _ _)).symm)

/-- **Two legs**: the duality pairing of the vectors of two morphisms is the trace of their
composite. -/
theorem dualityPairing_two {i j : ι} (φ : V j ⟶ V i) (ψ : V i ⟶ V j) :
    dualityPairing k V [(i, true), (j, false)] (η_ (V j) ((V j)ᘁ : C) ≫ φ ▷ ((V j)ᘁ : C))
        (η_ (V i) ((V i)ᘁ : C) ≫ ψ ▷ ((V i)ᘁ : C)) =
      endScalar k (rightTrace (φ ≫ ψ)) := by
  refine congrArg (endScalar k) ?_
  rw [nestedCap_two]
  exact nestCap_eq_rightTrace φ ψ

/-- **Composition along a simple object** multiplies pairings, up to the dimension. -/
theorem dualityPairing_composeAlong [IsFusion k C] {a b x : ι}
    (hx : ∀ u : V x ⟶ V x, ∃ s : k, s • 𝟙 (V x) = u) (φ : 𝟙_ C ⟶ V a ⊗ V x)
    (ψ : 𝟙_ C ⟶ ((V x)ᘁ : C) ⊗ V b) (ψ' : 𝟙_ C ⟶ ((V b)ᘁ : C) ⊗ V x)
    (φ' : 𝟙_ C ⟶ ((V x)ᘁ : C) ⊗ ((V a)ᘁ : C)) :
    endScalar k (dim (V x)) *
        dualityPairing k V [(a, true), (b, true)] (composeAlong φ ψ) (composeAlong ψ' φ') =
      dualityPairing k V [(a, true), (x, true)] φ φ' *
        dualityPairing k V [(x, false), (b, true)] ψ ψ' := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hunit := IsTensor.unit_end (k := k) (C := C)
  let := leftDualPairing (V a)
  let := leftDualPairing (V b)
  have h := congrArg (endScalar k) (dim_comp_nestCap_compose hx ψ' ψ φ' φ)
  rw [endScalar_comp hunit, endScalar_comp hunit] at h
  unfold dualityPairing
  rw [nestedCap_two, nestedCap_two, nestedCap_two]
  exact h.trans (mul_comm _ _)

/-- **Two vertices joined along an object**, with a simple object at both ends, are a multiple of
the coevaluation: their pairing divided by the dimension. -/
theorem rightTrace_smul_composeAlong [IsFusion k C] {a x : ι}
    (hx : ∀ u : V x ⟶ V x, ∃ s : k, s • 𝟙 (V x) = u) (φ : 𝟙_ C ⟶ V x ⊗ V a)
    (φ' : 𝟙_ C ⟶ ((V a)ᘁ : C) ⊗ ((V x)ᘁ : C)) :
    endScalar k (rightTrace (𝟙 (V x))) • composeAlong φ φ' =
      dualityPairing k V [(x, true), (a, true)] φ φ' • η_ (V x) ((V x)ᘁ : C) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hunit := IsTensor.unit_end (k := k) (C := C)
  obtain ⟨g, hg⟩ := ExactPairing.exists_coevaluation_comp_whiskerLeft_eq (W' := ((V x)ᘁ : C))
    (composeAlong φ φ')
  obtain ⟨u, rfl⟩ := rightAdjointMate_surjective g
  obtain ⟨s, rfl⟩ := hx u
  have h1 : composeAlong φ φ' = s • η_ (V x) ((V x)ᘁ : C) := by
    rw [← hg, coevaluation_comp_rightAdjointMate, MonoidalLinear.smul_whiskerRight,
      Linear.comp_smul, id_whiskerRight, Category.comp_id]
  have h2 : dualityPairing k V [(x, true), (a, true)] φ φ' =
      endScalar k (composeAlong φ φ' ≫ pivotalEvaluation (V x)) := by
    refine congrArg (endScalar k) ?_
    rw [nestedCap_two]
    change (λ_ (𝟙_ C)).inv ≫ (φ ⊗ₘ φ') ≫ Shadow.nestCap (pivotalEvaluation (V x))
      (pivotalEvaluation (V a)) = _
    simp only [composeAlong, MonoidalCategory.tensorHom_def, Shadow.nestCap]
    monoidal
  have h3 : η_ (V x) ((V x)ᘁ : C) ≫ pivotalEvaluation (V x) = rightTrace (𝟙 (V x)) := by
    rw [rightTrace, Category.id_comp]
    rfl
  rw [h2, h1, Linear.smul_comp, endScalar_smul hunit, h3, smul_smul, mul_comm]

end FurtherTheory.DualityPairing
