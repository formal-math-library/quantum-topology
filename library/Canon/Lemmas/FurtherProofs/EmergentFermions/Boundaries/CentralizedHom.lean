import Canon.Lemmas.Bicategory.EquivalenceCancellation
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.ModificationAt
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.Centralizes
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.NaturalPassages
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CrossHexagon
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CoveredCells

/-!
# 1-morphisms between objects that centralize a central homomorphism

Let `X` and `Y` be half-braided objects that centralize a central homomorphism `K`, and let
`s : X ⟶ Y` be a 1-morphism of the underlying objects. The half-braidings of the images of `K` have
squares at `s`, and the inverses of these are cells over `s` at the images. If the images of `K`
cover all objects and every 1-morphism between images is a retract of an image, then the cells
extend to all objects. So `s` is a 1-morphism of the centre.

## Main results

* `FurtherProofs.EmergentFermions.CentralizesBy.exists_hom`
* `FurtherProofs.EmergentFermions.cellsCommute_of_inverse`: cells inverse to squares of
  half-braidings are natural.
* `FurtherProofs.EmergentFermions.squareComm_pasted_inverse`: they are monoidal.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory Limits HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

/-- The first of two cubes pasted along a common face is a cube if the second one is. -/
theorem squareComm_of_pasteNat_cube {B : Type*} [Bicategory B]
    {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ d₀ d₁ d₂ : B}
    {a : a₀ ⟶ a₁} {r : a₁ ⟶ a₂} {l : a₀ ⟶ c₀} {n : c₀ ⟶ a₂} {r₂ : a₂ ⟶ b₀}
    {l₂ : c₀ ⟶ d₀} {n₂ : d₀ ⟶ b₀}
    {a' : b₁ ⟶ b₂} {r' : b₂ ⟶ c₁} {l' : b₁ ⟶ c₂} {n' : c₂ ⟶ c₁} {r₂' : c₁ ⟶ d₁}
    {l₂' : c₂ ⟶ d₂} {n₂' : d₂ ⟶ d₁}
    {m : a₀ ⟶ b₁} {m₁ : a₁ ⟶ b₂} {m₂ : a₂ ⟶ c₁} {m₃ : c₀ ⟶ c₂} {k : b₀ ⟶ d₁} {k₂ : d₀ ⟶ d₂}
    {A : m ≫ a' ≅ a ≫ m₁} {R₁ : m₁ ≫ r' ≅ r ≫ m₂} {L₁ : m ≫ l' ≅ l ≫ m₃}
    {N₁ : m₃ ≫ n' ≅ n ≫ m₂} {R₂ : m₂ ≫ r₂' ≅ r₂ ≫ k} {L₂ : m₃ ≫ l₂' ≅ l₂ ≫ k₂}
    {N₂ : k₂ ≫ n₂' ≅ n₂ ≫ k} {w₁ : a ≫ r ≅ l ≫ n} {w₁' : a' ≫ r' ≅ l' ≫ n'}
    {w₂ : n ≫ r₂ ≅ l₂ ≫ n₂} {w₂' : n' ≫ r₂' ≅ l₂' ≫ n₂'} {z : d₁ ⟶ c₁} (η : r₂' ≫ z ≅ 𝟙 c₁)
    (h₂ : SquareComm (pasteNat N₁ R₂) (pasteNat L₂ N₂) w₂.hom w₂'.hom)
    (h : SquareComm (pasteNat A (pasteNat R₁ R₂)) (pasteNat (pasteNat L₁ L₂) N₂)
      (pasteNat w₁ w₂).hom (pasteNat w₁' w₂').hom) :
    SquareComm (pasteNat A R₁) (pasteNat L₁ N₁) w₁.hom w₁'.hom :=
  SquareComm.of_whiskerRight R₂ η <|
    SquareComm.of_comp_right (τ := α_ l n r₂ ≪≫ whiskerLeftIso l w₂ ≪≫ (α_ _ _ _).symm)
      (τ' := α_ l' n' r₂' ≪≫ whiskerLeftIso l' w₂' ≪≫ (α_ _ _ _).symm)
      ((SquareComm.associator_hom _ _ _).comp
        ((h₂.whiskerLeft _).comp (SquareComm.associator_inv _ _ _))) <|
    SquareComm.of_comp_left (σ := (α_ _ _ _).symm) (σ' := (α_ _ _ _).symm)
      (SquareComm.associator_inv _ _ _) h

section Trivial

variable {B : Type*} [Bicategory B] {a b c d : B} {u : a ⟶ b} {x : a ⟶ a} {x' : b ⟶ b}
  {n : u ≫ x' ≅ x ≫ u} {σ : x ⟶ 𝟙 a} {σ' : x' ⟶ 𝟙 b}

/-- Trivialisations are natural if they are so up to unitors. -/
theorem squareComm_idNat (h : n.hom ≫ σ ▷ u ≫ (λ_ u).hom = u ◁ σ' ≫ (ρ_ u).hom) :
    SquareComm n (idNat u) σ σ' := by
  rw [← Category.assoc, ← Iso.eq_comp_inv, Category.assoc] at h
  exact h.symm

/-- Trivialisations commute with two pasted squares if they do with the inverse squares, pasted
along an end. -/
theorem squareComm_pasteNat_idNat {v : c ⟶ d} {f : a ⟶ c} {g : c ⟶ a} {f' : b ⟶ d} {g' : d ⟶ b}
    {N : u ≫ f' ≅ f ≫ v} {N' : v ≫ g' ≅ g ≫ u} {t : f ≫ g ⟶ 𝟙 a} {t' : f' ≫ g' ⟶ 𝟙 b}
    (h : LegsComm (sqVPaste N.symm N'.symm) (unitSquare u) t t') :
    SquareComm (pasteNat N N') (idNat u) t t' := by
  have h₁ := SquareComm.of_legsComm h
  rw [sqVPaste_symm] at h₁
  exact h₁

end Trivial

variable {M : Type u₂} [Bicategory.{w₂, v₂} M] {C : MonoidalBicategory M} {X Y : HalfBraided C}
  {s : X.obj ⟶ Y.obj}

/-- Let `L` be a 1-morphism of half-braided objects over `g`, and let the half-braidings of `X` and
`Y` be inverse to its source and target, naturally along `L`. Then cells inverse to the squares at
`s` commute with `g`. -/
theorem cellsCommute_of_inverse {y y' : M} {k : BraidFamily C.toTensorAssociator y}
    {k' : BraidFamily C.toTensorAssociator y'} {m : FamilySquares C.toTensorAssociator k}
    {m' : FamilySquares C.toTensorAssociator k'} {g : y ⟶ y'}
    {L : CellOver C.toTensorAssociator k k' g} (hL : CellNatural m m' L)
    {tX : X.braiding.app y ≫ k X.obj ≅ 𝟙 _} {tX' : X.braiding.app y' ≫ k' X.obj ≅ 𝟙 _}
    {tY : Y.braiding.app y ≫ k Y.obj ≅ 𝟙 _} {tY' : Y.braiding.app y' ≫ k' Y.obj ≅ 𝟙 _}
    {r : CellAt X.braiding.app Y.braiding.app s y} {r' : CellAt X.braiding.app Y.braiding.app s y'}
    (hX : SquareComm (pasteNat (X.braiding.squares g) (L X.obj)) (idNat _) tX.hom tX'.hom)
    (hY : SquareComm (pasteNat (Y.braiding.squares g) (L Y.obj)) (idNat _) tY.hom tY'.hom)
    (hr : SquareComm (pasteNat r (m s)) (idNat _) tX.hom tY.hom)
    (hr' : SquareComm (pasteNat r' (m' s)) (idNat _) tX'.hom tY'.hom) :
    CellsCommute X.braiding.squares Y.braiding.squares g r r' := by
  let P := (C.tensorInterchange s g).symm
  have h₀ : SquareComm (pasteNat P (idNat _)) (pasteNat (idNat _) P) (idNat _).hom (idNat _).hom :=
    (SquareComm.rightUnitor_hom P).comp (SquareComm.leftUnitor_inv P)
  have h₁ : SquareComm (pasteNat P (pasteNat (Y.braiding.squares g) (L Y.obj)))
      (pasteNat (pasteNat (X.braiding.squares g) (L X.obj)) P) (pasteNat r (m s)).hom
      (pasteNat r' (m' s)).hom :=
    h₀.congr_cube (eR := tY.symm) (eR' := tY'.symm) (eL := tX.symm) (eL' := tX'.symm)
      (SquareComm.inv tY tY' hY) (SquareComm.inv tX tX' hX) (SquareComm.inv tX tY hr)
      (SquareComm.inv tX' tY' hr')
  have h₂ : SquareComm (pasteNat (C.tensorInterchange g s) (L Y.obj)) (pasteNat (L X.obj) P)
      (m s).hom (m' s).hom :=
    SquareComm.inv (m s).symm (m' s).symm (SquareComm.transpose _ _ _ _ _ _ (hL s))
  obtain ⟨E, hE⟩ := Y.braiding.isEquivalence y'
  obtain ⟨z, ⟨η⟩, -⟩ : IsEquivalence (k' Y.obj) :=
    IsEquivalence.of_comp_left (f := Y.braiding.braid.app y')
      (hE ▸ ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩) (.of_iso tY'.symm (.id _))
  exact squareComm_of_pasteNat_cube η.symm h₂ h₁

/-- A cell pasted from cells inverse to two half-braidings is inverse to the composite one. -/
theorem squareComm_pasted_inverse {y z : M} {h : TwoHalfBraiding C y} {k : TwoHalfBraiding C z}
    {q : CellAt X.braiding.app Y.braiding.app s y} {q' : CellAt X.braiding.app Y.braiding.app s z}
    {r : CellAt X.braiding.app Y.braiding.app s (C.tensorObj y z)}
    (hr : CellsPaste X.braiding.monoidality Y.braiding.monoidality q q' r)
    {t : X.braiding.app y ≫ h.app X.obj ≅ 𝟙 _} {t' : X.braiding.app z ≫ k.app X.obj ≅ 𝟙 _}
    {u : Y.braiding.app y ≫ h.app Y.obj ≅ 𝟙 _} {u' : Y.braiding.app z ≫ k.app Y.obj ≅ 𝟙 _}
    (hq : SquareComm (pasteNat q (h.squares s)) (idNat _) t.hom u.hom)
    (hq' : SquareComm (pasteNat q' (k.squares s)) (idNat _) t'.hom u'.hom)
    {T : X.braiding.app (C.tensorObj y z) ≫ tensorFamily h.app k.app X.obj ≅ 𝟙 _}
    {U : Y.braiding.app (C.tensorObj y z) ≫ tensorFamily h.app k.app Y.obj ≅ 𝟙 _}
    (hT : Descent.tensorCell C.toTensorAssociator X.obj y z T =
      Descent.factorsCell (X.braiding.monoidality y z) (hexagonCell h.app k.app X.obj) t t')
    (hU : Descent.tensorCell C.toTensorAssociator Y.obj y z U =
      Descent.factorsCell (Y.braiding.monoidality y z) (hexagonCell h.app k.app Y.obj) u u') :
    SquareComm (pasteNat r (tensorFamilySquares h.squares k.squares s)) (idNat _) T.hom U.hom := by
  let i := C.tensorHomIso (Iso.refl s) (C.tensorIdIso y z)
  let j := C.tensorHomIso (C.tensorIdIso y z) (Iso.refl s)
  have h₁ := squareComm_factorsCell (Q := tensorFamily h.app k.app X.obj)
    (Q' := tensorFamily h.app k.app Y.obj) hr (hexagonCell_squareComm _ _) hq hq'
  rw [← hT, ← hU] at h₁
  refine SquareComm.of_legsComm_iso i i (LegsComm.pasteNat (s := j.hom) ?_ ?_) (LegsComm.idNat _)
    (squareComm_of_tensorCell h₁)
  · show i.hom ▷ _ ≫ r.hom = (i.hom ▷ _ ≫ r.hom ≫ _ ◁ j.inv) ≫ _ ◁ j.hom
    simp
  · exact legsComm_tensorFamilySquares _ _ _

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {k : Type w} [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]

/-- **Every 1-morphism between objects that centralize `K` is one of the centre**, if the images of
`K` cover and every 1-morphism between images is a retract of an image. Its cells at the images are
inverse to the squares there. -/
theorem CentralizesBy.exists_hom {K : CentralHomomorphism Br C} {X Y : HalfBraided C}
    (hC : C.IsLinear k) (hcov : ∀ z : M, ∃ c : ObjectCover K.obj z, ∑ i, c.part i = 𝟙 (𝟙 z))
    (hmor : ∀ {a b : Z} (x : K.obj a ⟶ K.obj b), ∃ f : a ⟶ b, Nonempty (Retract x (K.map f)))
    {tX : ∀ c, X.braiding.app (K.obj c) ≫ (K.halfBraiding c).app X.obj ≅ 𝟙 _}
    {tY : ∀ c, Y.braiding.app (K.obj c) ≫ (K.halfBraiding c).app Y.obj ≅ 𝟙 _}
    (hX : CentralizesBy K X tX) (hY : CentralizesBy K Y tY) (s : X.obj ⟶ Y.obj) :
    ∃ f : X ⟶ Y, TwoHalfBraiding.Hom.hom f = s ∧ ∀ c : Z,
      SquareComm (pasteNat (TwoHalfBraiding.Hom.cell f (K.obj c))
        ((K.halfBraiding c).squares (TwoHalfBraiding.Hom.hom f))) (idNat _) (tX c).hom
        (tY c).hom := by
  have hq (c : Z) : ∃ q : CellAt X.braiding.app Y.braiding.app s (K.obj c),
      SquareComm (pasteNat q ((K.halfBraiding c).squares s)) (idNat _) (tX c).hom (tY c).hom := by
    obtain ⟨E, hE⟩ := (K.halfBraiding c).isEquivalence Y.obj
    obtain ⟨q, hq⟩ := exists_pasteNat_right (y' := (K.halfBraiding c).braid.app Y.obj)
      (hE ▸ ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩) ((K.halfBraiding c).squares s)
      (conjSquare (idNat _) (tX c).symm (tY c).symm)
    exact ⟨q, hq ▸ SquareComm.inv (tX c).symm (tY c).symm (conjSquare_squareComm _ _ _)⟩
  choose q hq using hq
  have hn {c c' : Z} (f : K.obj c ⟶ K.obj c') :
      CellsCommute X.braiding.squares Y.braiding.squares f (q c) (q c') := by
    obtain ⟨g, ⟨r⟩⟩ := hmor f
    have h := cellsCommute_of_inverse (K.cell_natural g) (squareComm_idNat (hX.natural g))
      (squareComm_idNat (hY.natural g)) (hq _) (hq _)
    exact (cellsCommute_iff_naturality _ _ _).2 <|
      Pseudofunctor.StrongTrans.squareComm_of_retract (tensorEndLeft (MC := C) s ≫ Y.braiding.braid)
        (X.braiding.braid ≫ tensorEndRight (MC := C) s) r.i r.r r.retract
          ((cellsCommute_iff_naturality _ _ _).1 h)
  have hm (a b : Z) (r : CellAt X.braiding.app Y.braiding.app s (C.tensorObj (K.obj a) (K.obj b)))
      (hr : CellsPaste X.braiding.monoidality Y.braiding.monoidality (q a) (q b) r) :
      CellsCommute X.braiding.squares Y.braiding.squares ((Descent.hom K).χApp a b) r
        (q (MZ.tensorObj a b)) := by
    obtain ⟨T, hT, hT'⟩ := hX.tensor a b
    obtain ⟨U, hU, hU'⟩ := hY.tensor a b
    exact cellsCommute_of_inverse (K.tensorLift_natural a b) (squareComm_pasteNat_idNat hT)
      (squareComm_pasteNat_idNat hU) (squareComm_pasted_inverse hr (hq a) (hq b) hT' hU') (hq _)
  obtain ⟨γ, h₁, h₂, h₃⟩ := exists_cells_of_cover k hC hcov (T := MZ.tensorObj)
    (fun a b => (Descent.hom K).χApp a b) (fun a b => isEquivalence_app K.χ (a, b)) q hn hm
  obtain rfl : (fun c => γ (K.obj c)) = q := funext h₃
  exact ⟨⟨s, γ, h₁, h₂⟩, rfl, hq⟩

end FurtherProofs.EmergentFermions
