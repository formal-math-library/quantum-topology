import Canon.Lemmas.LatticeConjectures.Skein.Lanes.LabelledLanes

/-!
# Drawings with other colours

An expression with other colours, even in another category, is drawn by the same ribbons and coupons
with other colours.

## Main definitions

* `DGGPR.recolour`: a figure with other colours.
* `DGGPR.mapRow`: a row with other colours.

## Main results

* `DGGPR.recolour_comp`, `DGGPR.recolour_tensor`, `DGGPR.recolour_coupon` and others: the drawings
  of expressions with other colours.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open LatticeConjectures.Skein.LabelledLanes (labelRow)
open RibbonDiagramB (boundary places ends rowIso obj legFigure)

universe v' u' v u

noncomputable section

namespace DGGPR

/-- A union over the members of the image of a list. -/
theorem iSup_mem_map {α β L : Type*} [CompleteLattice L] (f : α → β) (l : List α) (F : β → L) :
    ⨆ z ∈ l.map f, F z = ⨆ z ∈ l, F (f z) := by
  simp only [List.mem_map, iSup_exists, iSup_and, iSup_comm (ι := β), iSup_iSup_eq_right]

variable {C' : Type u'} {C : Type u} (φ : C' → C)

/-- A row with other colours. -/
abbrev mapRow : FreeMonoidalCategory (C' × Bool) → FreeMonoidalCategory (C × Bool) :=
  labelRow fun a => (φ a.1, a.2)

theorem places_mapRow : ∀ X : FreeMonoidalCategory (C' × Bool), places (mapRow φ X) = places X
  | .of _ => rfl
  | .unit => rfl
  | .tensor X Y => congrArg₂ (fun l l' => l.map Block.lHalf.comp ++ l'.map Block.rHalf.comp)
      (places_mapRow X) (places_mapRow Y)

theorem ends_mapRow : ∀ X : FreeMonoidalCategory (C' × Bool),
    ends (mapRow φ X) = (ends X).map fun a => (φ a.1, a.2)
  | .of _ => rfl
  | .unit => rfl
  | .tensor X Y => (congrArg₂ (· ++ ·) (ends_mapRow X) (ends_mapRow Y)).trans
      List.map_append.symm

theorem pts_mapRow (X : FreeMonoidalCategory (C' × Bool)) : (boundary (mapRow φ X)).pts =
    (fun a => (a.1, a.2.1, φ a.2.2.1, a.2.2.2)) '' (boundary X).pts := by
  induction X with
  | of a => exact (image_singleton (f := fun a : (ℝ × ℝ) × (ℝ × ℝ) × C' × Bool =>
      (a.1, a.2.1, φ a.2.2.1, a.2.2.2)) (a := ((1 / 2, 1 / 2), (1, 0), a.1, a.2))).symm
  | unit => exact (image_empty _).symm
  | tensor X Y ihX ihY =>
    change (Boundary.tensor (boundary (mapRow φ X)) (boundary (mapRow φ Y))).pts = _
    simp only [boundary, Boundary.tensor, ihX, ihY, image_union, image_image]
    rfl

variable [Category.{v'} C'] [Category.{v} C] (ψ : Arrow C' → Arrow C)

/-- A figure with other colours. -/
def recolour (T : Figure C') : Figure C :=
  ((fun z => (z.1, z.2.1, z.2.2.1, φ z.2.2.2)) '' T.1, (fun κ => (κ.1, ψ κ.2)) '' T.2)

theorem recolour_map (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T : Figure C') :
    recolour φ ψ (T.map h) = (recolour φ ψ T).map h := by
  simp only [recolour, Figure.map, image_image]

theorem recolour_sup (T U : Figure C') :
    recolour φ ψ (T ⊔ U) = recolour φ ψ T ⊔ recolour φ ψ U :=
  Prod.ext (image_union _ _ _) (image_union _ _ _)

theorem recolour_iSup {ι : Sort*} (T : ι → Figure C') :
    recolour φ ψ (⨆ j, T j) = ⨆ j, recolour φ ψ (T j) := by
  refine Prod.ext ?_ ?_
  · simp only [recolour, Prod.fst_iSup, iSup_eq_iUnion, image_iUnion]
  · simp only [recolour, Prod.snd_iSup, iSup_eq_iUnion, image_iUnion]

theorem recolour_tubeFigure {B : Boundary C} {B' : Boundary C'}
    (h : B.pts = (fun a => (a.1, a.2.1, φ a.2.2.1, a.2.2.2)) '' B'.pts) (P : ℝ → Block) :
    B.tubeFigure P = recolour φ ψ (B'.tubeFigure P) := by
  rw [Boundary.tubeFigure, Boundary.tubeFigure, recolour_map]
  congr 1
  refine Prod.ext ?_ (image_empty _).symm
  ext z
  constructor
  · rintro ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
    rw [h] at ha
    obtain ⟨a, ha, rfl⟩ := ha
    exact ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    have ha' : (a.1, a.2.1, φ a.2.2.1, a.2.2.2) ∈ B.pts := h ▸ ⟨a, ha, rfl⟩
    exact ⟨_, ha', t, ht, x, hx, y, hy, w, rfl⟩

/-! ### Expressions -/

variable [MonoidalCategory C'] [RightRigidCategory C'] [MonoidalCategory C] [RightRigidCategory C]

section

variable {φ ψ} {X Y Z W : FreeMonoidalCategory (C × Bool)}
  {X' Y' Z' W' : FreeMonoidalCategory (C' × Bool)} {f : RibbonDiagramB C X Y}
  {f' : RibbonDiagramB C' X' Y'}

theorem recolour_comp {g : RibbonDiagramB C Y Z} {g' : RibbonDiagramB C' Y' Z'}
    (hf : f.figure = recolour φ ψ f'.figure) (hg : g.figure = recolour φ ψ g'.figure) :
    (f.comp g).figure = recolour φ ψ (f'.comp g').figure := by
  rw [RibbonDiagramB.figure, RibbonDiagramB.figure, recolour_sup, recolour_map, recolour_map, hf,
    hg]

theorem recolour_tensor {g : RibbonDiagramB C Z W} {g' : RibbonDiagramB C' Z' W'}
    (hf : f.figure = recolour φ ψ f'.figure) (hg : g.figure = recolour φ ψ g'.figure) :
    (f.tensor g).figure = recolour φ ψ (f'.tensor g').figure := by
  rw [RibbonDiagramB.figure, RibbonDiagramB.figure, recolour_sup, recolour_map, recolour_map, hf,
    hg]

theorem recolour_struct_of_eq (hX : X = mapRow φ X') (hY : Y = mapRow φ Y') (s : X ⟶ Y)
    (s' : X' ⟶ Y') : (RibbonDiagramB.struct s : RibbonDiagramB C _ _).figure =
      recolour φ ψ (RibbonDiagramB.struct s' : RibbonDiagramB C' _ _).figure := by
  simp only [RibbonDiagramB.figure, recolour_iSup]
  rw [hX, hY, places_mapRow, places_mapRow, ends_mapRow, List.zip_map_right, iSup_mem_map]
  exact iSup_congr fun z => iSup_congr fun _ => recolour_tubeFigure φ ψ (pts_mapRow φ (.of z.2)) _

end

theorem recolour_struct {X Y : FreeMonoidalCategory (C' × Bool)} (s : mapRow φ X ⟶ mapRow φ Y)
    (s' : X ⟶ Y) : (RibbonDiagramB.struct s : RibbonDiagramB C _ _).figure =
      recolour φ ψ (RibbonDiagramB.struct s' : RibbonDiagramB C' _ _).figure :=
  recolour_struct_of_eq rfl rfl s s'

variable (X Y : FreeMonoidalCategory (C' × Bool))

theorem recolour_id : (RibbonDiagramB.id (mapRow φ X) : RibbonDiagramB C _ _).figure =
    recolour φ ψ (RibbonDiagramB.id X : RibbonDiagramB C' _ _).figure := by
  have h := recolour_tubeFigure φ ψ (pts_mapRow φ X) fun _ => Block.one
  rwa [Boundary.tubeFigure_one, Boundary.tubeFigure_one] at h

theorem recolour_crossing :
    (RibbonDiagramB.crossing (mapRow φ X) (mapRow φ Y) : RibbonDiagramB C _ _).figure =
      recolour φ ψ (RibbonDiagramB.crossing X Y : RibbonDiagramB C' _ _).figure := by
  rw [RibbonDiagramB.figure, RibbonDiagramB.figure, Boundary.braidFigure, Boundary.braidFigure,
    recolour_sup, recolour_tubeFigure φ ψ (pts_mapRow φ X),
    recolour_tubeFigure φ ψ (pts_mapRow φ Y)]

theorem recolour_crossingInv :
    (RibbonDiagramB.crossingInv (mapRow φ X) (mapRow φ Y) : RibbonDiagramB C _ _).figure =
      recolour φ ψ (RibbonDiagramB.crossingInv X Y : RibbonDiagramB C' _ _).figure := by
  rw [RibbonDiagramB.figure, RibbonDiagramB.figure, recolour_sup,
    recolour_tubeFigure φ ψ (pts_mapRow φ X), recolour_tubeFigure φ ψ (pts_mapRow φ Y)]

theorem recolour_twistInv :
    (RibbonDiagramB.twistInv (mapRow φ X) : RibbonDiagramB C _ _).figure =
      recolour φ ψ (RibbonDiagramB.twistInv X : RibbonDiagramB C' _ _).figure := by
  rw [RibbonDiagramB.figure, RibbonDiagramB.figure, recolour_tubeFigure φ ψ (pts_mapRow φ X)]

theorem recolour_cup (V : C') : (RibbonDiagramB.cup (φ V)).figure =
    recolour φ ψ (RibbonDiagramB.cup V).figure := by
  rw [RibbonDiagramB.figure, RibbonDiagramB.figure, RibbonDiagramB.arcsFigure_point,
    RibbonDiagramB.arcsFigure_point]
  refine Prod.ext ?_ (image_empty _).symm
  ext z
  constructor
  · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
    exact ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
    exact ⟨s, hs, a, ha, b, hb, e, rfl⟩

theorem recolour_nestedCup (V : C') :
    (RibbonDiagramB.nestedCup (.of (φ V, false))).figure =
      recolour φ ψ (RibbonDiagramB.nestedCup (.of (V, false))).figure :=
  recolour_comp (recolour_comp (recolour_cup φ ψ V) (recolour_crossingInv φ ψ (.of (V, false))
    (.of (V, true)))) (recolour_tensor (recolour_id φ ψ (.of (V, false)))
      (recolour_twistInv φ ψ (.of (V, true))))

/-- A full twist with other colours. -/
theorem recolour_twist (X : FreeMonoidalCategory (C' × Bool)) :
    (RibbonDiagramB.twist (mapRow φ X) : RibbonDiagramB C _ _).figure =
      recolour φ ψ (RibbonDiagramB.twist X : RibbonDiagramB C' _ _).figure := by
  rw [RibbonDiagramB.figure, RibbonDiagramB.figure, recolour_tubeFigure φ ψ (pts_mapRow φ X)]

/-- An arc with another colour. -/
theorem recolour_cap (V : C') : (RibbonDiagramB.cap (φ V)).figure =
    recolour φ ψ (RibbonDiagramB.cap V).figure := by
  rw [RibbonDiagramB.figure, RibbonDiagramB.figure, RibbonDiagramB.arcsFigure_point,
    RibbonDiagramB.arcsFigure_point]
  refine Prod.ext ?_ (image_empty _).symm
  ext z
  constructor
  · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
    exact ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
    exact ⟨s, hs, a, ha, b, hb, e, rfl⟩

variable {X Y} in
theorem recolour_coupon {f : obj (mapRow φ X) ⟶ obj (mapRow φ Y)} {f' : obj X ⟶ obj Y}
    (h : Arrow.mk ((rowIso (mapRow φ X)).hom ≫ f ≫ (rowIso (mapRow φ Y)).inv) =
      ψ (Arrow.mk ((rowIso X).hom ≫ f' ≫ (rowIso Y).inv))) :
    (RibbonDiagramB.coupon (mapRow φ X) (mapRow φ Y) f).figure =
      recolour φ ψ (RibbonDiagramB.coupon X Y f').figure := by
  have hleg : ∀ (top : Bool) (m : Block) (a : C' × Bool),
      legFigure top m (φ a.1, a.2) = recolour φ ψ (legFigure top m a) := by
    intro top m a
    refine Prod.ext ?_ (image_empty _).symm
    ext z
    constructor
    · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
      exact ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
      exact ⟨s, hs, a, ha, b, hb, e, rfl⟩
  simp only [RibbonDiagramB.figure, recolour_sup, recolour_iSup, ← hleg]
  rw [places_mapRow, places_mapRow, ends_mapRow, ends_mapRow, List.zip_map_right,
    List.zip_map_right, iSup_mem_map, iSup_mem_map, h]
  congr 1
  simp [recolour]

end DGGPR

end
