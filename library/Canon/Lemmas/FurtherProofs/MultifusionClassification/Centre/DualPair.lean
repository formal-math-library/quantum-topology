import Canon.HigherFusion.FusionTwo.Classification.WeakEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Universal

/-!
# Universal natural families and duals

A universal natural family tensored with an object that has a dual is universal.

## Main results

* `dualIso`: an endomorphism of an object is regained from its 1-morphism to the unit.
* `IsUniversal.tensorFamily`: a universal natural family tensored with an object is universal.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat ShortProofs.HigherFusion.WittBimodule

namespace FurtherProofs.MultifusionClassification

/-- A 2-morphism is regained from its images under a pair of 1-morphisms that compose to the
identity. -/
theorem comp_eq_of_zigzag {B : Type*} [Bicategory B] {X W : B} {P B₀ J : X ⟶ X} {Q B₁ : W ⟶ W}
    {c : X ⟶ W} {e : W ⟶ X} (ζ : c ≫ e ≅ 𝟙 X) {κ : P ≫ c ≅ c ≫ Q} {κ' : B₀ ≫ c ≅ c ≫ B₁}
    {σ : B₁ ≫ e ≅ e ≫ B₀} {V : P ⟶ B₀} {V' : Q ⟶ B₁} {Θ : Q ≫ e ⟶ e ≫ J} {U : J ⟶ B₀}
    (h₁ : V ▷ c ≫ κ'.hom = κ.hom ≫ c ◁ V')
    (h₂ : B₀ ◁ ζ.hom ≫ (ρ_ B₀).hom ≫ (λ_ B₀).inv = (pasteNat κ' σ).hom ≫ ζ.hom ▷ B₀)
    (h₃ : V' ▷ e ≫ σ.hom = Θ ≫ e ◁ U) :
    ((ρ_ P).inv ≫ P ◁ ζ.inv ≫ (α_ P c e).inv ≫ κ.hom ▷ e ≫ (α_ c Q e).hom ≫ c ◁ Θ ≫
      (α_ c e J).inv ≫ ζ.hom ▷ J ≫ (λ_ J).hom) ≫ U = V := by
  calc
    _ = 𝟙 _ ⊗≫ P ◁ ζ.inv ⊗≫ κ.hom ▷ e ⊗≫ c ◁ Θ ⊗≫ (ζ.hom ▷ J ≫ 𝟙 X ◁ U) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ P ◁ ζ.inv ⊗≫ κ.hom ▷ e ⊗≫ c ◁ (Θ ≫ e ◁ U) ⊗≫ ζ.hom ▷ B₀ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ P ◁ ζ.inv ⊗≫ (κ.hom ≫ c ◁ V') ▷ e ⊗≫ c ◁ σ.hom ⊗≫ ζ.hom ▷ B₀ ⊗≫ 𝟙 _ := by
      rw [← h₃]; bicategory
    _ = 𝟙 _ ⊗≫ (P ◁ ζ.inv ≫ V ▷ (c ≫ e)) ⊗≫ ((pasteNat κ' σ).hom ≫ ζ.hom ▷ B₀) ⊗≫ 𝟙 _ := by
      rw [← h₁]; simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
        whiskerLeftIso_hom]; bicategory
    _ = 𝟙 _ ⊗≫ V ▷ 𝟙 X ⊗≫ B₀ ◁ (ζ.inv ≫ ζ.hom) ⊗≫ 𝟙 _ := by
      rw [← h₂, whisker_exchange]; bicategory
    _ = V := by
      rw [Iso.inv_hom_id]; bicategory

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j l m : ι}
  {b : D.EndUnit l}

/-- The image of a 1-morphism tensored on the left. -/
theorem arr_left (a : D.hom m i) {y z : D.hom i j} (p : y ⟶ z) :
    arr (((D.left a).map y z).obj p) = leftArr D a (arr p) := rfl

/-- A natural family tensored with an object on the left. -/
def tensorFamily (a : D.hom m i) {y : D.hom i j} {p : y ⟶ y} (v : families b p) {z : D.hom m j}
    {q : z ⟶ z} (h : arr q = leftArr D a (arr p)) : families b q :=
  have hz : z = D.tensor a y := congrArg Quiver.Total.left h
  ⟨fun x => castCell (((D.left a).map _ _).map (v.1 x)) (by simp [h, leftArr_rightArr])
      (by simp [hz, D.tensor_assoc]), fun x x' f => by
    have hv := congrArg (fun t => cell (((D.left a).map _ _).map t)) (v.2 x x' f)
    apply eq_of_cell
    simpa [LinearTwoFun.map_whiskerLeft, LinearTwoFun.map_whiskerRight, h, hz, D.tensor_assoc]
      using hv⟩

@[simp]
theorem cell_tensorFamily (a : D.hom m i) {y : D.hom i j} {p : y ⟶ y} (v : families b p)
    {z : D.hom m j} {q : z ⟶ z} (h : arr q = leftArr D a (arr p)) (x : D.hom j l) :
    cell ((tensorFamily a v h).1 x) = leftCell D a (cell (v.1 x)) := by
  simp [tensorFamily]

section Dual

variable {y : D.hom i j} {y' : D.hom j i} (ev : D.tensor y' y ⟶ D.unit j)
  (coev : D.unit i ⟶ D.tensor y y')

/-- The coevaluation tensored with `y`. -/
def coevLeft : y ⟶ D.tensor y (D.tensor y' y) :=
  castArr (((D.right y).map _ _).obj coev) (D.unit_tensor y) (D.tensor_assoc y y' y)

/-- The evaluation tensored with `y`. -/
def evRight : D.tensor y (D.tensor y' y) ⟶ y :=
  castArr (((D.left y).map _ _).obj ev) rfl (D.tensor_unit y)

@[simp]
theorem arr_coevLeft : arr (coevLeft coev) = rightArr D y (arr coev) :=
  arr_castArr _ _ _

@[simp]
theorem arr_evRight : arr (evRight ev) = leftArr D y (arr ev) :=
  arr_castArr _ _ _

/-- The exchange of an endomorphism of `y` with the coevaluation. -/
def coevExchange (p : y ⟶ y) : p ≫ coevLeft coev ≅
    coevLeft coev ≫ ((D.left y).map _ _).obj (((D.left y').map y y).obj p) :=
  castIso (D.interchange coev p).symm (by simp) (by simp)

@[simp]
theorem cell_coevExchange_hom (p : y ⟶ y) :
    cell (coevExchange coev p).hom = crossInv D (arr coev) (arr p) :=
  cell_castIso_hom _ _ _

/-- The exchange with the coevaluation is natural. -/
theorem coevExchange_natural {p p' : y ⟶ y} (θ : p ⟶ p') :
    θ ▷ coevLeft coev ≫ (coevExchange coev p').hom = (coevExchange coev p).hom ≫
      coevLeft coev ◁ ((D.left y).map _ _).map (((D.left y').map y y).map θ) := by
  have h := D.interchange_natural_right coev θ
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at h
  apply eq_of_cell
  simpa using (congrArg cell h).symm

/-- The endomorphisms of `y` as 1-morphisms from `y' ⊗ y` to the unit. -/
def toDual : (y ⟶ y) ⥤ (D.tensor y' y ⟶ D.unit j) :=
  (D.left y').map y y ⋙ postcomp _ ev

/-- The 1-morphisms from `y' ⊗ y` to the unit as endomorphisms of `y`. -/
def ofDual : (D.tensor y' y ⟶ D.unit j) ⥤ (y ⟶ y) :=
  (D.left y).map _ _ ⋙ castHom rfl (D.tensor_unit y) ⋙ precomp _ (coevLeft coev)

@[simp]
theorem arr_toDual (p : y ⟶ y) :
    arr ((toDual ev).obj p) = hcomp (leftArr D y' (arr p)) (arr ev) :=
  arr_comp_eq _ _

@[simp]
theorem cell_toDual {p p' : y ⟶ y} (θ : p ⟶ p') :
    cell ((toDual ev).map θ) = rwhisker (leftCell D y' (cell θ)) (arr ev) :=
  cell_whiskerRight_eq _ _

@[simp]
theorem arr_ofDual (r : D.tensor y' y ⟶ D.unit j) :
    arr ((ofDual coev).obj r) = hcomp (rightArr D y (arr coev)) (leftArr D y (arr r)) :=
  (arr_comp_eq _ _).trans (congrArg₂ _ (arr_coevLeft coev) (arr_castHom _ _ _))

@[simp]
theorem cell_ofDual {r r' : D.tensor y' y ⟶ D.unit j} (θ : r ⟶ r') :
    cell ((ofDual coev).map θ) = lwhisker (rightArr D y (arr coev)) (leftCell D y (cell θ)) :=
  (cell_whiskerLeft_eq _ _).trans (congrArg₂ _ (arr_coevLeft coev) (cell_castHom _ _ _))

/-- The image of an endomorphism of `y` and back is a composite. -/
theorem ofDual_toDual (p : y ⟶ y) : coevLeft coev ≫
    ((D.left y).map _ _).obj (((D.left y').map y y).obj p) ≫ evRight ev =
      (ofDual coev).obj ((toDual ev).obj p) := by
  have h := congrArg arr ((D.left y).map_comp (((D.left y').map y y).obj p) ev)
  apply eq_of_arr
  simp only [arr_comp_eq, arr_map, mapArr_left] at h
  simp [h]

/-- An endomorphism of `y` is regained from its 1-morphism to the unit. -/
def dualIso (ζ : coevLeft coev ≫ evRight ev ≅ 𝟙 y) : 𝟭 (y ⟶ y) ≅ toDual ev ⋙ ofDual coev :=
  NatIso.ofComponents (fun p => (ρ_ p).symm ≪≫ whiskerLeftIso p ζ.symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (coevExchange coev p) _ ≪≫ α_ _ _ _ ≪≫ eqToIso (ofDual_toDual ev coev p))
    fun {p p'} θ => by
    have h : θ ≫ (ρ_ p').inv ≫ p' ◁ ζ.inv ≫ (α_ _ _ _).inv ≫
        (coevExchange coev p').hom ▷ evRight ev = (ρ_ p).inv ≫ p ◁ ζ.inv ≫ (α_ _ _ _).inv ≫
        (coevExchange coev p).hom ▷ evRight ev ≫ (α_ _ _ _).hom ≫ coevLeft coev ◁
          (((D.left y).map _ _).map (((D.left y').map y y).map θ) ▷ evRight ev) ≫
            (α_ _ _ _).inv := by
      rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, whiskerRight_comp]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← comp_whiskerRight, coevExchange_natural]
      simp
    apply eq_of_cell
    have h' := congrArg cell h
    simp at h'
    simp [h', leftCell_rwhisker D y (A := leftCell D y' (cell θ)) (p := arr ev) rfl]

/-- 2-morphisms between endomorphisms of `y` are determined by their images under the dual. -/
theorem eq_of_dual (ζ : coevLeft coev ≫ evRight ev ≅ 𝟙 y) {p p' : y ⟶ y} {θ θ' : p ⟶ p'}
    (h : ((D.left y').map y y).map θ ▷ ev = ((D.left y').map y y).map θ' ▷ ev) : θ = θ' :=
  (Functor.Faithful.of_comp_iso (dualIso ev coev ζ).symm).map_injective h

/-- The exchange with `b` commutes with the squares of the interchange. -/
theorem legsComm_swapLeft_interchange {w z : D.hom i j} (e : w ⟶ z) {x x' : D.hom j l}
    (f : x ⟶ x') : LegsComm
      (sqVPaste (D.swapLeft b (((D.left w).map x x').obj f)) (D.interchange e f))
      (sqVPaste (D.interchange e f) (D.swapLeft b (((D.left z).map x x').obj f)))
      (D.swapLeft b (((D.right x).map w z).obj e)).hom
      (D.swapLeft b (((D.right x').map w z).obj e)).hom := by
  have h := (swapLeft_laws D b).1 (D.interchange e f).hom
  rw [← (swapLeft_laws D b).2, ← (swapLeft_laws D b).2] at h
  unfold SquareComm at h
  unfold LegsComm
  simp only [pasteNat, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc] at h ⊢
  rw [← cancel_epi (α_ _ _ _).inv, ← cancel_mono (α_ _ _ _).inv]
  simpa using h.symm

/-- Natural families factor through the universal family tensored with `y`. -/
theorem exists_comp_tensorFamily (ζ : coevLeft coev ≫ evRight ev ≅ 𝟙 y)
    {e' : D.unit j ⟶ D.tensor y' y} (adj : ev ⊣ e') {J : D.EndUnit j} {u : families b J}
    (hu : IsUniversal u) {p : y ⟶ y} (v : families b p) : ∃ θ : p ⟶ (D.actLeft y).obj J,
      precompFamilies b _ _ θ (tensorFamily y u (by simp)) = v := by
  let V : families b (((D.left y').map y y).obj p) := tensorFamily y' v (arr_left _ _)
  obtain ⟨θ₂, hθ₂⟩ := hu.exists_comp adj (r := ((D.left y').map y y).obj p ≫ ev)
    (fun x => eqToHom ((D.right x).map_comp _ ev) ≫ V.1 x ▷ _ ≫
      (D.swapLeft b (((D.right x).map _ _).obj ev)).hom) (fun x x' f => by
        have h := ((V.2 x x' f).sqVPaste (LegsComm.refl (D.interchange ev f))).comp
          (legsComm_swapLeft_interchange ev f)
        refine legsComm_of_cell h rfl rfl ?_ rfl ?_ ?_
        · simpa [sqVPaste] using (cross_comp_left D (((D.left y').map y y).obj p) ev f).symm
        · simp
        · simp)
  let Θ : ((D.left y).map _ _).obj (((D.left y').map y y).obj p) ≫ evRight ev ⟶
      evRight ev ≫ (D.actLeft y).obj J :=
    castCell (((D.left y).map _ _).map θ₂)
      (by simpa using leftArr_hcomp D y (((D.left y').map y y).obj p) ev)
      (by simp [leftArr_hcomp])
  refine ⟨(ρ_ p).inv ≫ p ◁ ζ.inv ≫ (α_ _ _ _).inv ≫ (coevExchange coev p).hom ▷ _ ≫
    (α_ _ _ _).hom ≫ coevLeft coev ◁ Θ ≫ (α_ _ _ _).inv ≫ ζ.hom ▷ _ ≫ (λ_ _).hom,
    Subtype.ext (funext fun x => ?_)⟩
  have hR {a₁ a₂ a₃ : D.hom i j} (f : a₁ ⟶ a₂) (g : a₂ ⟶ a₃) :=
    congrArg arr ((D.right x).map_comp f g)
  have h := comp_eq_of_zigzag (V := v.1 x)
    (V' := (tensorFamily y V (q := ((D.left y).map _ _).obj (((D.left y').map y y).obj p))
      (arr_left _ _)).1 x)
    (U := (tensorFamily y u (q := (D.actLeft y).obj J) (by simp)).1 x)
    (c := ((D.right x).map _ _).obj (coevLeft coev)) (e := ((D.right x).map _ _).obj (evRight ev))
    (castIso (((D.right x).map _ _).mapIso ζ) (hR _ _) (congrArg arr ((D.right x).map_id y)))
    (κ := castIso (((D.right x).map _ _).mapIso (coevExchange coev p)) (hR _ _) (hR _ _))
    (κ' := D.swapLeft b _) (σ := D.swapLeft b _)
    (Θ := castCell (((D.right x).map _ _).map Θ) (hR _ _) (hR _ _)) ?_ ?_ ?_
  · apply eq_of_cell
    simpa [precompFamilies, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
      Strict.associator_eqToIso, eqToHom_map, LinearTwoFun.map_whiskerLeft,
      LinearTwoFun.map_whiskerRight] using congrArg cell h
  · have h := D.interchange_natural_right coev (v.1 x)
    rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at h
    apply eq_of_cell
    simpa [V, crossInv_middle] using (congrArg cell h).symm
  · have h := (swapLeft_laws D b).1 (castIso (((D.right x).map _ _).mapIso ζ) (hR _ _)
      (congrArg arr ((D.right x).map_id y))).hom
    rw [(swapLeft_laws D b).2]
    unfold SquareComm at h
    apply eq_of_cell
    simpa [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso] using congrArg cell h
  · have h := congrArg (fun t => cell (((D.left y).map _ _).map t)) (hθ₂ x)
    apply eq_of_cell
    simpa [Θ, V, LinearTwoFun.map_whiskerLeft, LinearTwoFun.map_whiskerRight, eqToHom_map,
      leftArr_rightArr, leftCell_rightCell] using h.symm

/-- 2-morphisms to `y ⊗ J` are determined by their families. -/
theorem eq_of_comp_tensorFamily (ζ : coevLeft coev ≫ evRight ev ≅ 𝟙 y)
    {e' : D.unit j ⟶ D.tensor y' y} (adj : ev ⊣ e') {J : D.EndUnit j} {u : families b J}
    (hu : IsUniversal u) {p : y ⟶ y} {θ θ' : p ⟶ (D.actLeft y).obj J}
    (h : precompFamilies b _ _ θ (tensorFamily y u (by simp)) =
      precompFamilies b _ _ θ' (tensorFamily y u (by simp))) : θ = θ' := by
  let X : ((D.left y').map y y).obj ((D.actLeft y).obj J) ≫ ev ≅ ev ≫ J :=
    castIso (D.swapLeft J ev) (by simp) (by simp)
  refine eq_of_dual ev coev ζ ((cancel_mono X.hom).1 (hu.eq_of_comp adj fun x => ?_))
  have hx := congrFun (congrArg Subtype.val h) x
  let E : D.tensor y' (D.tensor y x) ⟶ D.tensor (D.unit j) x :=
    castArr (((D.right x).map _ _).obj ev) (D.tensor_assoc _ _ _) rfl
  let C : ((D.left y').map _ _).obj ((D.actLeft (D.tensor y x)).obj b) ≫ E ≅
      E ≫ (D.actLeft (D.tensor (D.unit j) x)).obj b :=
    castIso (D.swapLeft b (((D.right x).map _ _).obj ev)) (by simp [E, D.tensor_assoc])
      (by simp [E])
  have hn := D.interchange_natural_right ev (u.1 x)
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at hn
  have hn' := congrArg cell hn
  have h' := congrArg (fun t => cell (((D.left y').map _ _).map t ▷ E ≫ C.hom)) hx
  simp only [cell_comp_eq, cell_interchange_inv, cell_whiskerLeft_eq, cell_whiskerRight_eq, arr_map,
    mapArr_right, cell_map, mapCell_left, leftCell_unit, arr_actLeft, D.unit_tensor] at hn'
  apply eq_of_cell
  simpa [precompFamilies, E, C, X, D.unit_tensor, crossInv_middle, LinearTwoFun.map_whiskerRight,
    leftCell_rightCell, hn'] using h'

/-- **The universal family tensored with an object is universal.** -/
theorem IsUniversal.tensorFamily (hy : ∃ y', D.IsDualPair y y')
    (hj : IsFiniteSemisimpleTwoCategory (D.hom j j).Obj k) {J : D.EndUnit j} {u : families b J}
    (hu : IsUniversal u) :
    IsUniversal (tensorFamily (q := (D.actLeft y).obj J) y u (by simp)) := by
  obtain ⟨y', ev, coev, ⟨e⟩, -⟩ := hy
  obtain ⟨e', ⟨adj⟩⟩ := (hj.hasAdjoints ev).1
  let ζ : coevLeft coev ≫ evRight ev ≅ 𝟙 y := castIso e (by simp) rfl
  exact fun p => ⟨fun θ θ' h => eq_of_comp_tensorFamily ev coev ζ adj hu h,
    fun v => exists_comp_tensorFamily ev coev ζ adj hu v⟩

end Dual

end FurtherProofs.MultifusionClassification
