/-
Cells over a 1-morphism between half-braidings are determined by those at objects that cover.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Lift
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.TensorCover
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.ImageCells

/-!
# Cells from objects that cover

Let `X` and `X'` be half-braided objects of a linear monoidal 2-category all of whose objects are
covered by the objects of a family. Cells over a 1-morphism `X ⟶ X'` at the objects of the family
which commute with all 1-morphisms between them extend to natural cells at all objects. These are
monoidal if the cells pasted from those at two objects of the family correspond to the given ones
along an equivalence from the tensor product to an object of the family.

* `FurtherProofs.EmergentFermions.exists_cells_of_cover`: the extension.
* `FurtherProofs.EmergentFermions.cellCompatible_of_points`: 2-morphisms are compatible with
  natural cells if they are so at the objects of the family. At one object `z`, those with nonzero
  1-morphisms to `z` are enough: `FurtherProofs.EmergentFermions.compatible_of_cover`.
* `FurtherProofs.EmergentFermions.CellsPaste.whiskerLeft_eq`: the law of pasted cells passes along
  1-morphisms.
-/

universe w w₁ v₁ u₁

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion Limits
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

variable {D : Type u₁} [Bicategory.{w₁, v₁} D] {MD : MonoidalBicategory D}
  [∀ a b : D, Preadditive (a ⟶ b)] (k : Type w) [Field k] [∀ a b : D, Linear k (a ⟶ b)]

variable {k} in
/-- A cover splits after the tensor product with an object. -/
theorem ObjectCover.Splits.tensorLeftBy (hD : MD.IsLinear k) {ι : Type*} {R : ι → D} {x : D}
    {c : ObjectCover R x} (hc : ∑ i, c.part i = 𝟙 (𝟙 x)) (a : D) :
    c.Splits (tensorLeftBy MD.toTensorAssociator a) :=
  (map_sum (AddMonoidHom.mk' (fun t : 𝟙 x ⟶ 𝟙 x => MD.tensorHom₂ (𝟙 (𝟙 a)) t)
    fun x y => by simpa using hD.map₂_add_smul_right (𝟙 (𝟙 a)) x y 1) _ _).symm.trans
    ((congrArg (MD.tensorHom₂ (𝟙 (𝟙 a))) hc).trans (MD.tensor.map₂_id _))

variable {k} in
/-- The tensor product with a zero 1-morphism, before another 1-morphism, is zero. -/
theorem isZero_tensorHom_comp (hD : MD.IsLinear k) {x y : D} {f : x ⟶ y} (hf : IsZero f) (a : D)
    {z : D} (g : MD.tensorObj a y ⟶ z) : IsZero (MD.tensorHom (𝟙 a) f ≫ g) := by
  have := hD.toLocallyLinear
  have h : 𝟙 (MD.tensorHom (𝟙 a) f) = 0 := by
    have h₁ := hD.map₂_add_smul_right (𝟙 (𝟙 a)) (0 : f ⟶ f) 0 1
    rw [one_smul, add_zero, one_smul, left_eq_add, ← (IsZero.iff_id_eq_zero f).1 hf] at h₁
    exact (MD.tensor.map₂_id _).symm.trans h₁
  have h₂ := LocallyLinear.smul_whiskerRight (0 : k) (𝟙 (MD.tensorHom (𝟙 a) f)) g
  rw [zero_smul, zero_smul] at h₂
  rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, h, h₂]

section Paste

variable {a a' : D} {h : BraidFamily MD.toTensorAssociator a}
  {h' : BraidFamily MD.toTensorAssociator a'}
  {R : ∀ x y, MonoidalityCell MD.toTensorAssociator h x y}
  {R' : ∀ x y, MonoidalityCell MD.toTensorAssociator h' x y} {f : a ⟶ a'}

omit [∀ a b : D, Preadditive (a ⟶ b)] in
/-- The law of pasted cells passes along 1-morphisms. -/
theorem CellsPaste.whiskerLeft_eq {x x' y y' : D} {n : FamilySquares MD.toTensorAssociator h}
    {n' : FamilySquares MD.toTensorAssociator h'} {g : x ⟶ x'} {g' : y ⟶ y'}
    (hR : SquareComm
      (pasteNat (MD.assocNat (𝟙 a) g g')
        (pasteNat (n (MD.tensorHom g g')) (MD.assocNat g g' (𝟙 a))))
      (pasteNat (MD.tensorNat (n g) (idNat g'))
        (pasteNat (MD.assocNat g (𝟙 a) g') (MD.tensorNat (idNat g) (n g'))))
      (R x y).hom (R x' y').hom)
    (hR' : SquareComm
      (pasteNat (MD.assocNat (𝟙 a') g g')
        (pasteNat (n' (MD.tensorHom g g')) (MD.assocNat g g' (𝟙 a'))))
      (pasteNat (MD.tensorNat (n' g) (idNat g'))
        (pasteNat (MD.assocNat g (𝟙 a') g') (MD.tensorNat (idNat g) (n' g'))))
      (R' x y).hom (R' x' y').hom)
    {γ : CellAt h h' f x} {γ' : CellAt h h' f x'} {δ : CellAt h h' f y} {δ' : CellAt h h' f y'}
    {ε : CellAt h h' f (MD.tensorObj x y)} {ε' : CellAt h h' f (MD.tensorObj x' y')}
    (hγ : CellsCommute n n' g γ γ') (hδ : CellsCommute n n' g' δ δ')
    (hε : CellsCommute n n' (MD.tensorHom g g') ε ε') (H : CellsPaste R R' γ δ ε) :
    MD.tensorHom (MD.tensorHom (𝟙 a) g) g' ◁
        (MD.tensorHom (MD.tensorHom f (𝟙 x')) (𝟙 y') ◁ (R' x' y').hom ≫
          (pasteNat (MD.tensorNat γ' (idNat (𝟙 y')))
            (pasteNat (MD.assocNat (𝟙 x') f (𝟙 y')) (MD.tensorNat (idNat (𝟙 x')) δ'))).hom) =
      MD.tensorHom (MD.tensorHom (𝟙 a) g) g' ◁
        ((pasteNat (MD.assocNat f (𝟙 x') (𝟙 y'))
            (pasteNat (whiskerRightIso (MD.tensorHomIso (Iso.refl f) (MD.tensorIdIso x' y')) _ ≪≫
                ε' ≪≫ whiskerLeftIso _ (MD.tensorHomIso (MD.tensorIdIso x' y').symm (Iso.refl f)))
              (MD.assocNat (𝟙 x') (𝟙 y') f))).hom ≫
          (R x' y').hom ▷ MD.tensorHom (𝟙 x') (MD.tensorHom (𝟙 y') f)) := by
  have h₁ := (SquareComm.whiskerLeft (MD.tensorNat (MD.tensorInterchange f g).symm (idNat g'))
    hR').comp (squareComm_pasted hγ hδ)
  have h₂ := (squareComm_atTensor hε).comp (SquareComm.whiskerRight hR
    (MD.tensorNat (idNat g) (MD.tensorInterchange g' f)))
  exact (cancel_mono _).1 (h₁.trans ((congrArg (fun t => _ ≫ t ▷ _) H).trans h₂.symm))

end Paste

variable {X X' : HalfBraided MD} (hD : MD.IsLinear k) {ι : Type*} {R : ι → D}
  (hR : ∀ z : D, ∃ c : ObjectCover R z, ∑ i, c.part i = 𝟙 (𝟙 z))

include hD hR in
/-- **Natural and monoidal cells from those at objects that cover.** -/
theorem exists_cells_of_cover {T : ι → ι → ι} (p : ∀ a b, MD.tensorObj (R a) (R b) ⟶ R (T a b))
    (hp : ∀ a b, Bicategory.IsEquivalence (p a b)) {s : X.obj ⟶ X'.obj}
    (q : ∀ c, CellAt X.braiding.app X'.braiding.app s (R c))
    (hn : ∀ {c c' : ι} (f : R c ⟶ R c'),
      CellsCommute X.braiding.squares X'.braiding.squares f (q c) (q c'))
    (hm : ∀ (a b : ι) (r : CellAt X.braiding.app X'.braiding.app s (MD.tensorObj (R a) (R b))),
      CellsPaste X.braiding.monoidality X'.braiding.monoidality (q a) (q b) r →
        CellsCommute X.braiding.squares X'.braiding.squares (p a b) r (q (T a b))) :
    ∃ γ : CellOver MD.toTensorAssociator X.braiding.app X'.braiding.app s,
      CellNatural X.braiding.squares X'.braiding.squares γ ∧
        CellMonoidal X.braiding.monoidality X'.braiding.monoidality γ ∧ ∀ c, γ (R c) = q c := by
  have := hD.toLocallyLinear
  obtain ⟨γ, hγ, hq⟩ := exists_isoFamily_of_cover k
    (fun z => (hR z).imp fun c hc => ObjectCover.Splits.tensorLeftBy hD hc X.obj)
    (θ := tensorEndLeft (MC := MD) s ≫ X'.braiding.braid)
    (θ' := X.braiding.braid ≫ tensorEndRight (MC := MD) s) q
    fun f => (cellsCommute_iff_naturality f _ _).1 (hn f)
  have hγ' {x x' : D} (g : x ⟶ x') :
      CellsCommute X.braiding.squares X'.braiding.squares g (γ x) (γ x') :=
    (cellsCommute_iff_naturality g _ _).2 (hγ g)
  have hp' (a b : ι) : CellsPaste X.braiding.monoidality X'.braiding.monoidality (γ (R a)) (γ (R b))
      (γ (MD.tensorObj (R a) (R b))) := by
    obtain ⟨r, hr⟩ := exists_cellsPaste X.braiding.monoidality X'.braiding.monoidality (q a) (q b)
    have hr' : r = γ (MD.tensorObj (R a) (R b)) := Iso.ext <|
      Pseudofunctor.StrongTrans.eq_of_commutes_source
        (θ := tensorEndLeft (MC := MD) s ≫ X'.braiding.braid)
        (θ' := X.braiding.braid ≫ tensorEndRight (MC := MD) s) (hp a b)
        ((cellsCommute_iff_naturality _ _ _).1 (hm a b r hr)) (by rw [← hq]; exact hγ _)
    rwa [hr', ← hq, ← hq] at hr
  refine ⟨γ, hγ', fun x y => ?_, hq⟩
  obtain ⟨c, hc⟩ := hR x
  obtain ⟨d, hd⟩ := hR y
  have hd' : d.Splits (Pseudofunctor.id D) := hd
  exact (c.prod d).hom_ext
    (F := ((tensorLeftBy MD.toTensorAssociator X.obj).prod (Pseudofunctor.id D)).comp MD.tensor) k
    ((ObjectCover.Splits.tensorLeftBy hD hc X.obj).tensor hD hd') fun i =>
      (hp' (c.obj i.1) (d.obj i.2)).whiskerLeft_eq (X.braiding.monoidality_naturality _ _)
        (X'.braiding.monoidality_naturality _ _) (hγ' (c.point i.1)) (hγ' (d.point i.2)) (hγ' _)

section Compatible

variable {f g : X.obj ⟶ X'.obj}
  {γ : CellOver MD.toTensorAssociator X.braiding.app X'.braiding.app f}
  {δ : CellOver MD.toTensorAssociator X.braiding.app X'.braiding.app g}
  (hγ : CellNatural X.braiding.squares X'.braiding.squares γ)
  (hδ : CellNatural X.braiding.squares X'.braiding.squares δ) {η : f ⟶ g}

include hD hR hγ hδ

variable {k} in
/-- A 2-morphism is compatible with natural cells at an object if it is so at the objects of the
family with nonzero 1-morphisms to it. -/
theorem compatible_of_cover {z : D}
    (h : ∀ (c : ι) (x : R c ⟶ z), ¬ IsZero x →
      rightMap₂ η (R c) ▷ X'.braiding.app (R c) ≫ (δ (R c)).hom =
        (γ (R c)).hom ≫ X.braiding.app (R c) ◁ leftMap₂ (R c) η) :
    rightMap₂ η z ▷ X'.braiding.app z ≫ (δ z).hom =
      (γ z).hom ≫ X.braiding.app z ◁ leftMap₂ z η := by
  have := hD.toLocallyLinear
  obtain ⟨c, hc⟩ := hR z
  refine c.hom_ext (F := tensorLeftBy MD.toTensorAssociator X.obj) k
    (ObjectCover.Splits.tensorLeftBy hD hc X.obj) fun i => ?_
  by_cases hx : IsZero (c.point i)
  · exact (isZero_tensorHom_comp hD hx _ _).eq_of_src _ _
  · exact Related.whiskerLeft_of_map hγ hδ (c.point i) (h (c.obj i) _ hx)

/-- **A 2-morphism is compatible with natural cells if it is at objects that cover.** -/
theorem cellCompatible_of_points
    (h : ∀ c, rightMap₂ η (R c) ▷ X'.braiding.app (R c) ≫ (δ (R c)).hom =
      (γ (R c)).hom ≫ X.braiding.app (R c) ◁ leftMap₂ (R c) η) :
    CellCompatible γ δ η :=
  fun _ => compatible_of_cover hD hR hγ hδ fun c _ _ => h c

end Compatible

end FurtherProofs.EmergentFermions
