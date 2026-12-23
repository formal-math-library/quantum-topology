import Canon.Lemmas.HigherFusion.FusionTwo.UnitEnd
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Monoidal
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Duals of central endomorphisms

If the endomorphisms of the units of a linear Gray category have right adjoints, these are
central for a central endomorphism, the half-braiding being the conjugate of the inverse of the
given one.  So the central endomorphisms form a rigid category.

## Main results

* `mateEquiv_swapRight`, `mateEquiv_swapLeft`: the mate of the exchange of an endomorphism of the
  unit with a 1-morphism is the exchange of its adjoint.
* `CentralEnd.dual`: the dual of a central endomorphism.
* `CentralEnd.nonempty_rigidCategory`: the central endomorphisms form a rigid category.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j l : ι}

open ShortProofs.HigherFusion.WittBimodule

section Counit

variable {B : Type*} [Bicategory B] {a b : B} {l l' : a ⟶ b} {r r' : b ⟶ a}

/-- 2-morphisms into a right adjoint are determined by their composites with the counit. -/
theorem ext_of_counit (adj : Bicategory.Adjunction l r) {g : b ⟶ a} {u v : g ⟶ r}
    (h : u ▷ l ≫ adj.counit = v ▷ l ≫ adj.counit) : u = v := by
  rw [← cancel_mono (λ_ r).inv]
  apply adj.homEquiv₂.symm.injective
  simpa [Adjunction.homEquiv₂_symm_apply] using h

/-- The composite of a conjugate with the counit. -/
theorem conjugateEquiv_counit (adj : Bicategory.Adjunction l r) (adj' : Bicategory.Adjunction l' r')
    (α : l' ⟶ l) :
    Bicategory.conjugateEquiv adj adj' α ▷ l' ≫ adj'.counit = r ◁ α ≫ adj.counit := by
  have h := adj'.homEquiv₂.left_inv (r ◁ α ≫ adj.counit)
  simp only [Adjunction.homEquiv₂] at h
  simp only [Bicategory.conjugateEquiv_apply']
  simpa using h

/-- The composite of the unit with a conjugate. -/
theorem unit_conjugateEquiv (adj : Bicategory.Adjunction l r) (adj' : Bicategory.Adjunction l' r')
    (α : l' ⟶ l) :
    adj.unit ≫ l ◁ Bicategory.conjugateEquiv adj adj' α = adj'.unit ≫ α ▷ r' := by
  have h := adj.homEquiv₁.left_inv (adj'.unit ≫ α ▷ r')
  simp only [Adjunction.homEquiv₁] at h
  simp only [Bicategory.conjugateEquiv_apply']
  simpa using h

end Counit

/-- An identity may be dropped at the start of a composite. -/
theorem id_vcomp {B : Type*} [Bicategory B] {p : Quiver.Total B} {A : Cell B}
    (h : arr A.dom = p) : vcomp (idCell p) A = A := by
  obtain ⟨a, b, p, q, α⟩ := A
  subst h
  exact (cell_comp_eq (𝟙 p) α).symm.trans (congrArg cell (Category.id_comp α))

/-- The source of a left whiskering. -/
theorem arr_dom_lwhisker {B : Type*} [Bicategory B] {p : Quiver.Total B} {A : Cell B}
    (h : p.right = A.src) : arr (lwhisker p A).dom = hcomp p (arr A.dom) := by
  obtain ⟨a, b, q, r, α⟩ := A
  obtain ⟨x, y, p⟩ := p
  cases h
  rw [← cell_whiskerLeft_eq, arr_comp_eq]

/-- The right action preserves identities. -/
theorem actRight_obj_id (x : D.hom i j) : (D.actRight x).obj (𝟙 (D.unit i)) = 𝟙 x :=
  eq_of_arr (by simp [D.unit_tensor])

/-- The left action preserves identities. -/
theorem actLeft_obj_id (x : D.hom i j) : (D.actLeft x).obj (𝟙 (D.unit j)) = 𝟙 x :=
  eq_of_arr (by simp [D.tensor_unit])

/-- The image of an adjunction under the right action. -/
def actRightAdj (x : D.hom i j) {z y : D.EndUnit i} (h : Bicategory.Adjunction z y) :
    Bicategory.Adjunction ((D.actRight x).obj z) ((D.actRight x).obj y) where
  unit := eqToHom (actRight_obj_id x).symm ≫ (D.actRight x).map h.unit ≫
    eqToHom (D.actRight_comp x z y)
  counit := eqToHom (D.actRight_comp x y z).symm ≫ (D.actRight x).map h.counit ≫
    eqToHom (actRight_obj_id x)
  left_triangle := by
    have h' := congrArg (fun θ => cell ((D.actRight x).map θ)) h.left_triangle
    simp [-cell_actRight, bicategoricalComp, leftZigzag, actRight_map_whiskerRight,
      actRight_map_whiskerLeft, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
      Strict.associator_eqToIso, eqToHom_map] at h'
    apply eq_of_cell
    simpa [bicategoricalComp, leftZigzag, Strict.leftUnitor_eqToIso,
      Strict.rightUnitor_eqToIso] using h'
  right_triangle := by
    have h' := congrArg (fun θ => cell ((D.actRight x).map θ)) h.right_triangle
    simp [-cell_actRight, bicategoricalComp, rightZigzag, actRight_map_whiskerRight,
      actRight_map_whiskerLeft, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
      Strict.associator_eqToIso, eqToHom_map] at h'
    apply eq_of_cell
    simpa [bicategoricalComp, rightZigzag, Strict.leftUnitor_eqToIso,
      Strict.rightUnitor_eqToIso] using h'

/-- The image of an adjunction under the left action. -/
def actLeftAdj (x : D.hom i j) {z y : D.EndUnit j} (h : Bicategory.Adjunction z y) :
    Bicategory.Adjunction ((D.actLeft x).obj z) ((D.actLeft x).obj y) where
  unit := eqToHom (actLeft_obj_id x).symm ≫ (D.actLeft x).map h.unit ≫
    eqToHom (D.actLeft_comp x z y)
  counit := eqToHom (D.actLeft_comp x y z).symm ≫ (D.actLeft x).map h.counit ≫
    eqToHom (actLeft_obj_id x)
  left_triangle := by
    have h' := congrArg (fun θ => cell ((D.actLeft x).map θ)) h.left_triangle
    simp [-cell_actLeft, bicategoricalComp, leftZigzag, actLeft_map_whiskerRight,
      actLeft_map_whiskerLeft, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
      Strict.associator_eqToIso, eqToHom_map] at h'
    apply eq_of_cell
    simpa [bicategoricalComp, leftZigzag, Strict.leftUnitor_eqToIso,
      Strict.rightUnitor_eqToIso] using h'
  right_triangle := by
    have h' := congrArg (fun θ => cell ((D.actLeft x).map θ)) h.right_triangle
    simp [-cell_actLeft, bicategoricalComp, rightZigzag, actLeft_map_whiskerRight,
      actLeft_map_whiskerLeft, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
      Strict.associator_eqToIso, eqToHom_map] at h'
    apply eq_of_cell
    simpa [bicategoricalComp, rightZigzag, Strict.leftUnitor_eqToIso,
      Strict.rightUnitor_eqToIso] using h'

/-- The mate of an exchange with the right action is the exchange of the adjoint. -/
theorem mateEquiv_swapRight {z y : D.EndUnit i} (h : Bicategory.Adjunction z y) {x x' : D.hom i j}
    (f : x ⟶ x') : mateEquiv (actRightAdj x h) (actRightAdj x' h) (D.swapRight z f).inv =
      (D.swapRight y f).hom := by
  rw [mateEquiv_eq_iff, Adjunction.homEquiv₂_apply, Adjunction.homEquiv₁_symm_apply]
  rw [← cancel_mono (α_ _ _ _).inv, ← cancel_mono ((D.swapRight z f).hom ▷ _)]
  have h' := congrArg cell (D.interchange_natural_left h.unit f)
  simp [cross_comp_left] at h'
  apply eq_of_cell
  simp [actRightAdj, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, h']
  exact id_vcomp ((arr_dom_lwhisker (D.unit_tensor x').symm).trans (by simp))

/-- The mate of an exchange with the left action is the exchange of the adjoint. -/
theorem mateEquiv_swapLeft {z y : D.EndUnit j} (h : Bicategory.Adjunction z y) {x x' : D.hom i j}
    (f : x ⟶ x') : mateEquiv (actLeftAdj x h) (actLeftAdj x' h) (D.swapLeft z f).inv =
      (D.swapLeft y f).hom := by
  rw [mateEquiv_eq_iff, Adjunction.homEquiv₂_apply, Adjunction.homEquiv₁_symm_apply]
  rw [← cancel_mono (α_ _ _ _).inv, ← cancel_mono ((D.swapLeft z f).hom ▷ _)]
  have h' : _ ≫ _ = _ ≫ _ := legsComm_swapLeft D h.unit f
  replace h' := congrArg cell h'
  simp [crossInv_comp_right] at h'
  apply eq_of_cell
  simp [actLeftAdj, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, h']
  exact id_vcomp ((arr_dom_lwhisker (D.tensor_unit x').symm).trans (by simp))

namespace CentralEnd

variable (z : D.CentralEnd) {y : ∀ i, D.EndUnit i} (h : ∀ i, Bicategory.Adjunction (z.app i) (y i))

/-- The half-braiding of a dual. -/
def dualBraiding (x : D.hom i j) : (D.actRight x).obj (y i) ≅ (D.actLeft x).obj (y j) :=
  conjugateIsoEquiv (actRightAdj x (h i)) (actLeftAdj x (h j)) (z.halfBraiding x).symm

/-- The half-braiding of a dual is natural. -/
theorem dualBraiding_natural {x x' : D.hom i j} (f : x ⟶ x') :
    (dualBraiding z h x).hom ▷ f ≫ (D.swapLeft (y j) f).hom =
      (D.swapRight (y i) f).hom ≫ f ◁ (dualBraiding z h x').hom := by
  rw [← mateEquiv_swapLeft (h j), ← mateEquiv_swapRight (h i)]
  refine (Bicategory.conjugateEquiv_mateEquiv_vcomp _ _ _ _ _).symm.trans
    ((congrArg (Bicategory.mateEquiv _ _) ?_).trans
      (Bicategory.mateEquiv_conjugateEquiv_vcomp _ _ _ _ _))
  change (D.swapLeft (z.app j) f).inv ≫ (z.halfBraiding x).inv ▷ f =
    f ◁ (z.halfBraiding x').inv ≫ (D.swapRight (z.app i) f).inv
  rw [Iso.inv_comp_eq, ← cancel_epi ((z.halfBraiding x).hom ▷ f), hom_inv_whiskerRight,
    reassoc_of% (z.natural f), whiskerLeft_hom_inv_assoc, Iso.hom_inv_id]

/-- The half-braiding of a dual is determined by the counits. -/
theorem dualBraiding_counit (x : D.hom i j) :
    (dualBraiding z h x).hom ▷ _ ≫ (actLeftAdj x (h j)).counit =
      _ ◁ (z.halfBraiding x).inv ≫ (actRightAdj x (h i)).counit :=
  conjugateEquiv_counit _ _ _

/-- The half-braiding of a dual past a tensor product, on the first factor. -/
theorem map_right_dualBraiding_counit (x : D.hom i j) (x' : D.hom j l) :
    (eqToHom (D.actRight_tensor x x' _) ≫ ((D.right x').map x x).map (dualBraiding z h x).hom ≫
        eqToHom (D.act_middle x x' _)) ▷ _ ≫
      eqToHom ((D.left x).map_comp _ _).symm ≫
        ((D.left x).map x' x').map (actRightAdj x' (h j)).counit ≫ eqToHom ((D.left x).map_id x') =
      _ ◁ (eqToHom (D.act_middle x x' _).symm ≫
        ((D.right x').map x x).map (z.halfBraiding x).inv ≫
          eqToHom (D.actRight_tensor x x' _).symm) ≫
            (actRightAdj (D.tensor x x') (h i)).counit := by
  have h' := congrArg (fun θ => cell (((D.right x').map x x).map θ)) (dualBraiding_counit z h x)
  simp [actLeftAdj, actRightAdj, LinearTwoFun.map_whiskerLeft, LinearTwoFun.map_whiskerRight,
    eqToHom_map] at h'
  apply eq_of_cell
  simpa [actRightAdj, eqToHom_map, leftCell_rightCell, leftArr_rightArr] using h'

/-- The half-braiding of a dual past a tensor product, on the second factor. -/
theorem map_left_dualBraiding_counit (x : D.hom i j) (x' : D.hom j l) :
    (((D.left x).map x' x').map (dualBraiding z h x').hom ≫
        eqToHom (D.actLeft_tensor x x' _).symm) ▷ _ ≫ (actLeftAdj (D.tensor x x') (h l)).counit =
      _ ◁ (eqToHom (D.actLeft_tensor x x' _) ≫
        ((D.left x).map x' x').map (z.halfBraiding x').inv) ≫
      eqToHom ((D.left x).map_comp _ _).symm ≫
        ((D.left x).map x' x').map (actRightAdj x' (h j)).counit ≫
          eqToHom ((D.left x).map_id x') := by
  have h' := congrArg (fun θ => cell (((D.left x).map x' x').map θ)) (dualBraiding_counit z h x')
  simp [actLeftAdj, actRightAdj, LinearTwoFun.map_whiskerLeft, LinearTwoFun.map_whiskerRight,
    eqToHom_map] at h'
  apply eq_of_cell
  simpa [actLeftAdj, actRightAdj, eqToHom_map] using h'

/-- The half-braiding of a dual past a tensor product. -/
theorem dualBraiding_tensor (x : D.hom i j) (x' : D.hom j l) :
    (dualBraiding z h (D.tensor x x')).hom = eqToHom (D.actRight_tensor x x' _) ≫
      ((D.right x').map x x).map (dualBraiding z h x).hom ≫ eqToHom (D.act_middle x x' _) ≫
      ((D.left x).map x' x').map (dualBraiding z h x').hom ≫
      eqToHom (D.actLeft_tensor x x' _).symm := by
  apply ext_of_counit (actLeftAdj (D.tensor x x') (h l))
  have hinv : (z.halfBraiding (D.tensor x x')).inv =
      (eqToHom (D.actLeft_tensor x x' _) ≫ ((D.left x).map x' x').map (z.halfBraiding x').inv) ≫
        eqToHom (D.act_middle x x' _).symm ≫
        ((D.right x').map x x).map (z.halfBraiding x).inv ≫
          eqToHom (D.actRight_tensor x x' _).symm := by
    rw [← cancel_epi (z.halfBraiding (D.tensor x x')).hom, Iso.hom_inv_id, z.tensor]
    simp [← Functor.map_comp_assoc]
  have h₁ := map_right_dualBraiding_counit z h x x'
  have h₂ := map_left_dualBraiding_counit z h x x'
  rw [dualBraiding_counit, hinv, whiskerLeft_comp_assoc, ← h₁, whisker_exchange_assoc, ← h₂,
    ← comp_whiskerRight_assoc]
  simp only [Category.assoc]

/-- The dual of a central endomorphism. -/
def dual : D.CentralEnd where
  app := y
  halfBraiding := dualBraiding z h
  natural := dualBraiding_natural z h
  tensor := dualBraiding_tensor z h

/-- The coevaluation of a dual. -/
def coevaluation : unit D ⟶ comp z (dual z h) where
  app i := (h i).unit
  comm {i j} x := by
    have h' : (actRightAdj x (h i)).unit ≫ (z.halfBraiding x).hom ▷ _ ≫
        _ ◁ (dualBraiding z h x).hom = (actLeftAdj x (h j)).unit := by
      rw [← whisker_exchange]
      refine (reassoc_of% unit_conjugateEquiv (actRightAdj x (h i)) (actLeftAdj x (h j))
        (z.halfBraiding x).inv) _ |>.trans ?_
      simp
    replace h' := congrArg cell h'
    simp [actRightAdj, actLeftAdj] at h'
    apply eq_of_cell
    simpa [comp, compBraiding, unit, dual] using h'

/-- The evaluation of a dual. -/
def evaluation : comp (dual z h) z ⟶ unit D where
  app i := (h i).counit
  comm {i j} x := by
    have h' : (dualBraiding z h x).hom ▷ _ ≫ _ ◁ (z.halfBraiding x).hom ≫
        (actLeftAdj x (h j)).counit = (actRightAdj x (h i)).counit := by
      rw [← whisker_exchange_assoc, dualBraiding_counit, whiskerLeft_hom_inv_assoc]
    replace h' := congrArg cell h'
    simp [actRightAdj, actLeftAdj] at h'
    apply eq_of_cell
    simpa [comp, compBraiding, unit, dual] using h'.symm

/-- A central endomorphism with its dual. -/
@[reducible]
def exactPairing : ExactPairing z (dual z h) where
  coevaluation' := coevaluation z h
  evaluation' := evaluation z h
  coevaluation_evaluation' := hom_ext fun i =>
    (exactPairingEnd (h i)).coevaluation_evaluation'
  evaluation_coevaluation' := hom_ext fun i =>
    (exactPairingEnd (h i)).evaluation_coevaluation'

/-- The central endomorphisms are rigid if the endomorphisms of the units have right adjoints. -/
theorem nonempty_rigidCategory
    (h : ∀ i (z : D.EndUnit i), ∃ y : D.EndUnit i, Nonempty (Bicategory.Adjunction z y)) :
    Nonempty (RigidCategory D.CentralEnd) := by
  choose y h using h
  have : RightRigidCategory D.CentralEnd :=
    { rightDual := fun z =>
        { rightDual := dual z fun i => (h i (z.app i)).some
          exact := exactPairing z fun i => (h i (z.app i)).some } }
  exact ⟨BraidedCategory.rigidCategoryOfRightRigidCategory⟩

end CentralEnd

end FurtherProofs.MultifusionClassification
