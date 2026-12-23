import Canon.Lemmas.FurtherNotions.CentralEnd.UnitHalfBraiding

/-!
# Endomorphisms of the unit of the centre of a linear Gray category

An endomorphism of the unit of a linear Gray category is one in the Drinfeld centre when it has
cells past every object.  Since the unit passes an object by an identity, these cells are
half-braidings, and they are natural, monoidal and compatible with 2-morphisms in the sense of the
centre exactly when the half-braidings are in the sense of central endomorphisms.

## Main results

* `FurtherNotions.CentralEnd.cellNatural_iff`, `FurtherNotions.CentralEnd.cellMonoidal_iff`.
* `FurtherNotions.CentralEnd.cellCompatible_iff`: 2-morphisms of the centre.
* `FurtherNotions.CentralEnd.cell_compCell`: composites.
-/

universe w u

open CategoryTheory Bicategory
open HigherFusion hiding idCell
open LinearTwoCat FurtherProofs.MultifusionClassification AdditionalLemmas.EndUnit
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherNotions.CentralEnd

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι) (i : ι)

/-! ### Tensor products of squares -/

/-- The interchange of the tensor product is that of the linear Gray category. -/
theorem cell_tensorInterchange {a a' b b' : D.hom i i} (f : a ⟶ a') (g : b ⟶ b') :
    cell ((D.monoidalBicategory i).tensorInterchange f g).hom = cross D (arr f) (arr g) := by
  refine (cell_comp_of_left _ (exists_inv_eqToHom (exists_mapComp D i f (𝟙 a') (𝟙 b) g
    (Or.inl rfl)))).trans ((cell_comp_of_left _ (exists_tensor_eqToHom D i
      (exists_comp_eqToHom (exists_unitors D i f).1 (exists_inv_eqToHom (exists_unitors D i f).2))
      (exists_comp_eqToHom (exists_unitors D i g).2
        (exists_inv_eqToHom (exists_unitors D i g).1)))).trans
      ((cell_mapComp D i (𝟙 a) f g (𝟙 b')).trans ?_))
  simp

/-- A tensor product of 2-morphisms whose second factor is an equality. -/
theorem cell_map₂_left {a a' b b' : D.hom i i} {f f' : a ⟶ a'} {g g' : b ⟶ b'} (η : f ⟶ f')
    {θ : g ⟶ g'} (h : ∃ e, θ = eqToHom e) (hg : arr g = idArr b) :
    cell ((D.monoidalBicategory i).tensor.map₂ (f := f ×ₘ g) (g := f' ×ₘ g') (η ×ₘ θ)) =
      rightCell D b (cell η) := by
  refine (cell_comp_of_right (((D.right b).map a a').map η ▷ ((D.left a').map b b').obj g)
    (θ := ((D.right b).map a a').obj f' ◁ ((D.left a').map b b').map θ)
    (exists_whiskerLeft_eqToHom _ ?_)).trans ((cell_whiskerRight_eq _ _).trans ?_)
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, ((D.left a').map b b').map_id g⟩
  · rw [arr_map, mapArr_left, hg, leftArr_id, rwhisker_id]
    rfl

/-- A tensor product of 2-morphisms whose first factor is an equality. -/
theorem cell_map₂_right {a a' b b' : D.hom i i} {f f' : a ⟶ a'} {g g' : b ⟶ b'} {η : f ⟶ f'}
    (θ : g ⟶ g') (h : ∃ e, η = eqToHom e) (hf : arr f' = idArr a') :
    cell ((D.monoidalBicategory i).tensor.map₂ (f := f ×ₘ g) (g := f' ×ₘ g') (η ×ₘ θ)) =
      leftCell D a' (cell θ) := by
  refine (cell_comp_of_left (η := ((D.right b).map a a').map η ▷ ((D.left a').map b b').obj g)
    (((D.right b).map a a').obj f' ◁ ((D.left a').map b b').map θ)
    (exists_whiskerRight_eqToHom _ ?_)).trans ((cell_whiskerLeft_eq _ _).trans ?_)
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, ((D.right b).map a a').map_id f⟩
  · rw [arr_map, mapArr_right, hf, rightArr_id, lwhisker_id]
    rfl

/-- The square of an identity is an equality. -/
theorem exists_idNat (a : D.hom i i) : ∃ e, (idNat (𝟙 a)).hom = eqToHom e :=
  exists_comp_eqToHom (exists_unitors D i (𝟙 a)).1 (exists_inv_eqToHom (exists_unitors D i (𝟙 a)).2)

/-- The composite of two identities is an identity. -/
theorem arr_id_comp_id (a : D.hom i i) : arr (𝟙 a ≫ 𝟙 a) = idArr a :=
  congrArg arr (Strict.comp_id (𝟙 a))

variable {a b a' b' : D.hom i i} {u : a ⟶ a'} {u' : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'}

/-- The tensor product of a square with an object on the right. -/
theorem cell_tensorNat_id (σ : u ≫ x' ≅ x ≫ u') (c : D.hom i i) :
    cell ((D.monoidalBicategory i).tensorNat σ (idNat (𝟙 c))).hom = rightCell D c (cell σ.hom) :=
  (cell_comp_of_left _ (exists_inv_eqToHom (exists_mapComp D i u x' (𝟙 c) (𝟙 c)
    (Or.inr rfl)))).trans ((cell_comp_of_right _ (exists_mapComp D i x u' (𝟙 c) (𝟙 c)
      (Or.inr rfl))).trans (cell_map₂_left D i σ.hom (exists_idNat D i c) (arr_id_comp_id D i c)))

/-- The tensor product of a square with an object on the left. -/
theorem cell_id_tensorNat (c : D.hom i i) (σ : u ≫ x' ≅ x ≫ u') :
    cell ((D.monoidalBicategory i).tensorNat (idNat (𝟙 c)) σ).hom = leftCell D c (cell σ.hom) :=
  (cell_comp_of_left _ (exists_inv_eqToHom (exists_mapComp D i (𝟙 c) (𝟙 c) u x'
    (Or.inl rfl)))).trans ((cell_comp_of_right _ (exists_mapComp D i (𝟙 c) (𝟙 c) x u'
      (Or.inl rfl))).trans (cell_map₂_right D i σ.hom (exists_idNat D i c) (arr_id_comp_id D i c)))

/-! ### Cells over an endomorphism of the unit -/

/-- The cells over an endomorphism of the unit that make it one in the centre. -/
abbrev UnitCells (f : D.EndUnit i) :=
  CellOver (D.monoidalBicategory i).toTensorAssociator (unitBraid (D.monoidalBicategory i)).app
    (unitBraid (D.monoidalBicategory i)).app f

/-- The source of a cell is that of a half-braiding. -/
theorem arr_comp_unitBraid (f : D.EndUnit i) (x : D.hom i i) :
    arr ((D.monoidalBicategory i).tensorHom f (𝟙 x) ≫ (unitBraid (D.monoidalBicategory i)).app x) =
      arr ((D.actRight x).obj f) :=
  (arr_comp_eq _ _).trans ((congrArg₂ hcomp (arr_tensorHom_id D i f x)
    (arr_unitBraid D i x)).trans ((hcomp_id _ _).trans (arr_actRight D x f).symm))

/-- The target of a cell is that of a half-braiding. -/
theorem arr_unitBraid_comp (f : D.EndUnit i) (x : D.hom i i) :
    arr ((unitBraid (D.monoidalBicategory i)).app x ≫ (D.monoidalBicategory i).tensorHom (𝟙 x) f) =
      arr ((D.actLeft x).obj f) := by
  have h {p : Quiver.Total (D.hom i i)} (hp : p.left = x) : hcomp (idArr x) p = p := by
    subst hp
    rw [← arr_id, ← arr_comp_eq, Strict.id_comp]
  exact (arr_comp_eq _ _).trans ((congrArg₂ hcomp (arr_unitBraid D i x)
    (arr_id_tensorHom D i x f)).trans ((h (D.tensor_unit x)).trans (arr_actLeft D x f).symm))

/-- The half-braiding past an object, read from the cell there. -/
def toHalfBraiding {f : D.EndUnit i} (γ : UnitCells D i f) (x : D.hom i i) :
    (D.actRight x).obj f ≅ (D.actLeft x).obj f :=
  castIso (γ x) (arr_comp_unitBraid D i f x) (arr_unitBraid_comp D i f x)

/-- The cell at an object, read from the half-braiding past it. -/
def ofHalfBraiding {f : D.EndUnit i}
    (γ : ∀ x : D.hom i i, (D.actRight x).obj f ≅ (D.actLeft x).obj f) : UnitCells D i f := fun x =>
  castIso (γ x) (arr_comp_unitBraid D i f x).symm (arr_unitBraid_comp D i f x).symm

variable {D i} {f g : D.EndUnit i} (γ : UnitCells D i f) (δ : UnitCells D i g)

/-- A half-braiding and its cell differ only in the names of their ends. -/
theorem cell_toHalfBraiding (x : D.hom i i) : cell (toHalfBraiding D i γ x).hom = cell (γ x).hom :=
  cell_castIso_hom _ _ _

/-- A half-braiding is read from the cell that it gives. -/
theorem toHalfBraiding_ofHalfBraiding
    (γ : ∀ x : D.hom i i, (D.actRight x).obj f ≅ (D.actLeft x).obj f) (x : D.hom i i) :
    toHalfBraiding D i (ofHalfBraiding D i γ) x = γ x :=
  Iso.ext (eq_of_cell ((cell_toHalfBraiding _ x).trans (cell_castIso_hom _ _ _)))

/-- **Naturality**: cells over an endomorphism of the unit are natural in the sense of the centre
when the half-braidings are natural. -/
theorem cellNatural_iff :
    CellNatural (fun g => (unitBraid (D.monoidalBicategory i)).naturality g)
        (fun g => (unitBraid (D.monoidalBicategory i)).naturality g) γ ↔
      ∀ {x y : D.hom i i} (g : x ⟶ y), (toHalfBraiding D i γ x).hom ▷ g ≫ (D.swapLeft f g).hom =
        (D.swapRight f g).hom ≫ g ◁ (toHalfBraiding D i γ y).hom := by
  refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun g => ?_
  let M := D.monoidalBicategory i
  have hx : ∃ d, arr ((unitBraid M).app x) = idArr d := ⟨_, arr_unitBraid D i x⟩
  have hy : ∃ d, arr ((unitBraid M).app y) = idArr d := ⟨_, arr_unitBraid D i y⟩
  have h₁ : cell (M.tensorHom (𝟙 M.tensorUnit.unit) g ◁ (γ y).hom ≫
      (pasteNat ((unitBraid M).naturality g) (M.tensorInterchange g f)).hom) =
      cell (g ◁ (toHalfBraiding D i γ y).hom ≫ (D.swapLeft f g).inv) := by
    refine (cell_comp_eq _ _).trans (Eq.trans (congrArg₂ vcomp ((cell_whiskerLeft_eq _ _).trans
      (congrArg₂ lwhisker ((arr_id_tensorHom D i (D.unit i) g).trans (leftArr_unit D (arr g)))
        (cell_toHalfBraiding γ y).symm)) ((cell_pasteNat_left _ (exists_unitBraid_naturality D i g)
          hx).trans (cell_tensorInterchange D i g f))) ?_)
    simp
  have h₂ : cell ((pasteNat (M.tensorInterchange f g).symm ((unitBraid M).naturality g)).hom ≫
      (γ x).hom ▷ M.tensorHom g (𝟙 M.tensorUnit.unit)) =
      cell ((D.swapRight f g).inv ≫ (toHalfBraiding D i γ x).hom ▷ g) := by
    refine (cell_comp_eq _ _).trans (Eq.trans (congrArg₂ vcomp ((cell_pasteNat_right _
      (exists_unitBraid_naturality D i g) hy).trans (cell_inv (e' := D.interchange f g)
        (cell_tensorInterchange D i f g))) ((cell_whiskerRight_eq _ _).trans (congrArg₂ rwhisker
          (cell_toHalfBraiding γ x).symm ((arr_tensorHom_id D i g (D.unit i)).trans
            (rightArr_unit D (arr g)))))) ?_)
    simp
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩
    ((Iso.inv_comp_eq (D.swapRight f g)).trans
      ((congrArg (_ = ·) (Category.assoc _ _ _).symm).to_iff.trans (Iso.eq_comp_inv _)))
  · exact eq_of_cell (h₂.symm.trans ((congrArg cell h.symm).trans h₁))
  · exact eq_of_cell (h₁.trans ((congrArg cell h.symm).trans h₂.symm))

/-- **Monoidality**: cells over an endomorphism of the unit are monoidal in the sense of the centre
when the half-braidings are compatible with tensor products. -/
theorem cellMonoidal_iff :
    CellMonoidal (unitMonoidality (D.monoidalBicategory i))
        (unitMonoidality (D.monoidalBicategory i)) γ ↔
      ∀ x y : D.hom i i, cell (toHalfBraiding D i γ (D.tensor x y)).hom =
        vcomp (rightCell D y (cell (toHalfBraiding D i γ x).hom))
          (leftCell D x (cell (toHalfBraiding D i γ y).hom)) := by
  refine forall_congr' fun x => forall_congr' fun y => ?_
  rw [cell_toHalfBraiding, cell_toHalfBraiding, cell_toHalfBraiding]
  let M := D.monoidalBicategory i
  have hx : ∃ d, arr (M.tensorHom ((unitBraid M).app x) (𝟙 y)) = idArr d :=
    ⟨_, (arr_tensorHom_id D i _ y).trans ((congrArg (rightArr D y) (arr_unitBraid D i x)).trans
      (rightArr_id D y x))⟩
  have hy : ∃ d, arr (M.tensorHom (𝟙 x) ((unitBraid M).app y)) = idArr d :=
    ⟨_, (arr_id_tensorHom D i x _).trans ((congrArg (leftArr D x) (arr_unitBraid D i y)).trans
      (leftArr_id D x y))⟩
  have h₁ := (cell_comp_of_left (pasteNat (M.tensorNat (γ x) (idNat (𝟙 y)))
      (pasteNat (M.assocNat (𝟙 x) f (𝟙 y)) (M.tensorNat (idNat (𝟙 x)) (γ y)))).hom
    (exists_whiskerLeft_eqToHom (M.tensorHom (M.tensorHom f (𝟙 x)) (𝟙 y))
      (exists_unitMonoidality D i x y))).trans
    ((cell_pasteNat _ _ hx (exists_arr_comp (exists_arr_assocApp D i x _ y) hy)).trans
      (congrArg₂ vcomp (cell_tensorNat_id D i (γ x) y)
        ((cell_pasteNat_left _ (exists_equalityCell _ _ _) (exists_arr_assocApp D i x _ y)).trans
          (cell_id_tensorNat D i x (γ y)))))
  have h₃ : cell (cellAtTensor γ x y).hom = cell (γ (D.tensor x y)).hom :=
    (cell_comp_of_left _ (exists_whiskerRight_eqToHom _ (exists_tensor_eqToHom D i ⟨rfl, rfl⟩
      (D.exists_mapId_eq i (x, y))))).trans (cell_comp_of_right _ (exists_whiskerLeft_eqToHom _
        (exists_tensor_eqToHom D i (exists_inv_eqToHom (D.exists_mapId_eq i (x, y))) ⟨rfl, rfl⟩)))
  have h₂ := (cell_comp_of_right (pasteNat (M.assocNat f (𝟙 x) (𝟙 y))
      (pasteNat (cellAtTensor γ x y) (M.assocNat (𝟙 x) (𝟙 y) f))).hom
    (exists_whiskerRight_eqToHom (M.tensorHom (𝟙 x) (M.tensorHom (𝟙 y) f))
      (exists_unitMonoidality D i x y))).trans
    ((cell_pasteNat_left _ (exists_equalityCell _ _ _) (exists_arr_assocApp D i _ x y)).trans
      ((cell_pasteNat_right _ (exists_equalityCell _ _ _)
        (exists_arr_assocApp D i x y _)).trans h₃))
  exact ⟨fun h => h₂.symm.trans ((congrArg cell h.symm).trans h₁),
    fun h => eq_of_cell (h₁.trans (h.symm.trans h₂.symm))⟩

/-- **2-morphisms** are compatible with cells over endomorphisms of the unit in the sense of the
centre when they commute with the half-braidings. -/
theorem cellCompatible_iff {η : f ⟶ g} :
    CellCompatible γ δ η ↔ ∀ x : D.hom i i,
      (D.actRight x).map η ≫ (toHalfBraiding D i δ x).hom =
        (toHalfBraiding D i γ x).hom ≫ (D.actLeft x).map η := by
  refine forall_congr' fun x => ?_
  let M := D.monoidalBicategory i
  have hx : ∃ d, arr ((unitBraid M).app x) = idArr d := ⟨_, arr_unitBraid D i x⟩
  have h₁ : cell (rightMap₂ (S := M.toTensorAssociator) η x ▷ (unitBraid M).app x ≫ (δ x).hom) =
      cell ((D.actRight x).map η ≫ (toHalfBraiding D i δ x).hom) :=
    (cell_comp_eq _ _).trans ((congrArg₂ vcomp ((cell_whiskerRight_of_id _ hx).trans
      ((cell_map₂_left D i η (θ := 𝟙 (𝟙 x)) ⟨rfl, rfl⟩ rfl).trans (cell_actRight D x η).symm))
      (cell_toHalfBraiding δ x).symm).trans (cell_comp_eq _ _).symm)
  have h₂ : cell ((γ x).hom ≫ (unitBraid M).app x ◁ leftMap₂ (S := M.toTensorAssociator) x η) =
      cell ((toHalfBraiding D i γ x).hom ≫ (D.actLeft x).map η) :=
    (cell_comp_eq _ _).trans ((congrArg₂ vcomp (cell_toHalfBraiding γ x).symm
      ((cell_whiskerLeft_of_id _ hx).trans ((cell_map₂_right D i (η := 𝟙 (𝟙 x)) η ⟨rfl, rfl⟩
        rfl).trans (cell_actLeft D x η).symm))).trans (cell_comp_eq _ _).symm)
  exact ⟨fun h => eq_of_cell (h₁.symm.trans ((congrArg cell h).trans h₂)),
    fun h => eq_of_cell (h₁.trans ((congrArg cell h).trans h₂.symm))⟩

/-- **Composites** in the centre have the half-braidings of composites. -/
theorem cell_compCell (x : D.hom i i) :
    cell (compCell γ δ x).hom =
      vcomp (rwhisker (cell (γ x).hom) (rightArr D x (arr g)))
        (lwhisker (leftArr D x (arr f)) (cell (δ x).hom)) := by
  have h := congrArg cell
    (whisker_exchange (toHalfBraiding D i γ x).hom (toHalfBraiding D i δ x).hom)
  have h₁ : cell (compCell γ δ x).hom = vcomp (lwhisker (rightArr D x (arr f)) (cell (δ x).hom))
      (rwhisker (cell (γ x).hom) (leftArr D x (arr g))) :=
    (cell_comp_of_left _ (exists_whiskerRight_eqToHom _ (exists_rightComp D i f g x))).trans
      ((cell_associator_hom_comp _ _ _ _).trans ((cell_comp_eq _ _).trans (congrArg₂ vcomp
        ((cell_whiskerLeft_eq _ _).trans (congrArg (lwhisker · _) (arr_tensorHom_id D i f x)))
        ((cell_associator_inv_comp _ _ _ _).trans ((cell_comp_of_right _ (exists_comp_eqToHom
          (SameCell.associator_hom _ _ _) (exists_whiskerLeft_eqToHom _ (exists_inv_eqToHom
            (exists_leftComp D i x f g))))).trans ((cell_whiskerRight_eq _ _).trans
              (congrArg (rwhisker _) (arr_id_tensorHom D i x g))))))))
  refine h₁.trans (Eq.trans ?_ (h.trans ?_)) <;> simp [cell_toHalfBraiding]

/-- The cells over the identity of the unit are equalities. -/
theorem exists_idCell (x : D.hom i i) : ∃ e,
    (HigherFusion.idCell (S := (D.monoidalBicategory i).toTensorAssociator)
      (a := (D.monoidalBicategory i).tensorUnit.unit)
      (unitBraid (D.monoidalBicategory i)).app x).hom = eqToHom e :=
  exists_comp_eqToHom (exists_whiskerRight_eqToHom _ (D.exists_mapId_eq i (D.unit i, x)))
    (exists_comp_eqToHom (exists_unitors D i _).2 (exists_comp_eqToHom
      (exists_inv_eqToHom (exists_unitors D i _).1) (exists_whiskerLeft_eqToHom _
        (exists_inv_eqToHom (D.exists_mapId_eq i (x, D.unit i))))))

end FurtherNotions.CentralEnd
