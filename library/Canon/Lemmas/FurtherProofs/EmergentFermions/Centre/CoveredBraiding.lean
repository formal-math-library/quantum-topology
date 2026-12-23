/-
Half-braidings of objects covered by half-braided ones.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.SquareExtension
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.FromUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.PointCommutation
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.TransposedSquares
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.UnitConstraint
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CoveredCells

/-!
# Half-braidings of covered objects

Over a linear monoidal 2-category all of whose objects are retracts of the unit, let an object be
covered by half-braided objects. If the composites of the cover commute with the endomorphisms of
the unit, then the object has a half-braiding for which the 1-morphisms of the cover do.

* `FurtherProofs.EmergentFermions.exists_braiding_of_squares`: half-braidings from their squares
  at the endomorphisms of the unit.
* `FurtherProofs.EmergentFermions.exists_braiding_of_cover`: half-braidings of covered objects.
-/

universe w₀ w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M}

section Squares

variable {a : M} (h : TwoHalfBraiding MC a) (φ : h.app MC.tensorUnit.unit ≅ (passUnit MC).app a)
  (p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit)

/-- The square of a half-braiding agrees with that along the unit constraints. -/
private theorem passUnitSquare_squareComm :
    SquareComm (h.squares p) (passUnitSquare h.squares φ p) φ.hom φ.hom :=
  conjSquare_squareComm (h.squares p) φ φ

variable {p q} in
/-- The squares along the unit constraints are natural in the endomorphism of the unit. -/
private theorem passUnitSquare_natural (η : p ⟶ q) :
    LegsComm (passUnitSquare h.squares φ p) (passUnitSquare h.squares φ q)
      (leftMap₂ (S := MC.toTensorAssociator) a η) (rightMap₂ (S := MC.toTensorAssociator) η a) :=
  LegsComm.congr_ends φ φ (passUnitSquare_squareComm h φ p) (passUnitSquare_squareComm h φ q)
    (h.braid.naturality_naturality η)

/-- The squares along the unit constraints are multiplicative in the endomorphism of the unit. -/
private theorem passUnitSquare_comp :
    LegsComm (sqVPaste (passUnitSquare h.squares φ p) (passUnitSquare h.squares φ q))
      (passUnitSquare h.squares φ (p ≫ q)) (leftComp a p q).inv (rightComp p q a).inv :=
  LegsComm.congr_ends φ φ
    ((passUnitSquare_squareComm h φ p).sqVPaste (passUnitSquare_squareComm h φ q))
    (passUnitSquare_squareComm h φ (p ≫ q)) (h.braid.naturality_sqVPaste p q)

end Squares

/-- **Squares along the unit constraints give a half-braiding** if they are natural and
multiplicative in the endomorphism of the unit. -/
theorem exists_braiding_of_squares (r : ∀ x : M, PointRetraction MC.tensorUnit.unit x)
    (hid : ∀ a b : M, IsIdempotentComplete (a ⟶ b)) {a : M}
    (N : ∀ p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit,
      (tensorEndRight p ≫ passUnit MC).app a ≅ (passUnit MC ≫ tensorEndLeft p).app a)
    (h₂ : ∀ {p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit} (η : p ⟶ q), LegsComm (N p) (N q)
      (leftMap₂ (S := MC.toTensorAssociator) a η) (rightMap₂ (S := MC.toTensorAssociator) η a))
    (h₁ : ∀ p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit,
      LegsComm (sqVPaste (N p) (N q)) (N (p ≫ q)) (leftComp a p q).inv (rightComp p q a).inv) :
    ∃ (u : TwoHalfBraiding MC a) (e : u.app MC.tensorUnit.unit ≅ (passUnit MC).app a),
      ∀ p, passUnitSquare u.squares e p = N p := by
  obtain ⟨u, e, he⟩ := exists_twoHalfBraiding_of_pointTrans r hid
    (PointTrans.ofSquares (F := tensorLeftBy MC.toTensorAssociator a)
      (F' := tensorRightBy MC.toTensorAssociator a) ((passUnit MC).app a) N h₂ h₁)
    ⟨α_ _ _ _ ≪≫ whiskerLeftIso _ (MC.tensorUnit.leftUnitor.counitAppIso a) ≪≫ ρ_ _⟩
  refine ⟨u, e, fun p => Iso.ext ?_⟩
  have h : SquareComm (u.squares p) (N p) e.hom e.hom := he p
  exact (cancel_epi (whiskerLeftIso (MC.tensorHom (𝟙 a) p) e).hom).1
    ((passUnitSquare_squareComm u e p).trans h.symm)

variable {k : Type w₀} [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]

/-- A cover splits after the tensor product with an object on the right. -/
theorem ObjectCover.Splits.tensorRightBy (hM : MC.IsLinear k) {ι : Type*} {R : ι → M} {x : M}
    {c : ObjectCover R x} (hc : ∑ i, c.part i = 𝟙 (𝟙 x)) (a : M) :
    c.Splits (tensorRightBy MC.toTensorAssociator a) :=
  (rightMap₂_sum hM Finset.univ c.part a).symm.trans
    ((congrArg (rightMap₂ · a) hc).trans (MC.tensor.map₂_id _))

/-- **An object covered by half-braided objects has a half-braiding** for which the 1-morphisms of
the cover commute with the endomorphisms of the unit, if their composites do. -/
theorem exists_braiding_of_cover (hM : MC.IsLinear k)
    (r : ∀ x : M, PointRetraction MC.tensorUnit.unit x)
    (hid : ∀ a b : M, IsIdempotentComplete (a ⟶ b)) {ι : Type*} {Z : ι → HalfBraided MC} {x : M}
    (c : ObjectCover (fun i => (Z i).obj) x) (hc : ∑ i, c.part i = 𝟙 (𝟙 x))
    (h : ∀ i j, CommutesWith ⊤ (Z (c.obj i)).braiding.squares (Z (c.obj j)).braiding.squares
      (c.point i ≫ c.back j)) :
    ∃ u : TwoHalfBraiding MC x, ∀ i,
      CommutesWith ⊤ (Z (c.obj i)).braiding.squares u.squares (c.point i) ∧
        CommutesWith ⊤ u.squares (Z (c.obj i)).braiding.squares (c.back i) := by
  have := hM.toLocallyLinear
  let U := MC.tensorUnit.unit
  let φ (i) := (nonempty_iso_passUnit (nonempty_app_lApp_iso (Z i).braiding)).some
  have hc' : c.Splits (tensorRightBy MC.toTensorAssociator U) := .tensorRightBy hM hc U
  have hN (p : U ⟶ U) : ∃ N : (tensorEndRight p ≫ passUnit MC).app x ≅
      (passUnit MC ≫ tensorEndLeft p).app x, ∀ i,
        SquareComm ((tensorEndRight p ≫ passUnit MC).naturality (c.point i))
          ((passUnit MC ≫ tensorEndLeft p).naturality (c.point i))
          (passUnitSquare (Z (c.obj i)).braiding.squares (φ _) p).hom N.hom := by
    obtain ⟨N, hN⟩ := exists_iso_of_points k c hc' (θ := tensorEndRight p ≫ passUnit MC)
      (θ' := passUnit MC ≫ tensorEndLeft p)
      (fun i => passUnitSquare (Z i).braiding.squares (φ i) p)
      fun i j => (commutesWith_iff (φ _) (φ _) _).1 (h i j) p trivial
    exact ⟨N, fun i => hN _ fun j => (commutesWith_iff (φ _) (φ _) _).1 (h i j) p trivial⟩
  choose N hN using hN
  have hN' (p : U ⟶ U) (i : c.index) : SquareComm
      (pasteNat (MC.tensorInterchange (c.point i) p) ((passUnit MC).naturality (c.point i)))
      (pasteNat ((passUnit MC).naturality (c.point i)) (MC.tensorInterchange p (c.point i)).symm)
      (passUnitSquare (Z (c.obj i)).braiding.squares (φ _) p).hom (N p).hom := by
    rw [← tensorEndRight_naturality, ← tensorEndLeft_naturality]
    exact hN p i
  have h₂ {p q : U ⟶ U} (η : p ⟶ q) : LegsComm (N p) (N q)
      (leftMap₂ (S := MC.toTensorAssociator) x η) (rightMap₂ (S := MC.toTensorAssociator) η x) := by
    refine c.hom_ext k hc' fun i => ?_
    have h₁ := ((tensorInterchange_squareComm' (c.point i) η).whiskerRight
      ((passUnit MC).naturality (c.point i))).comp (hN' q i)
    have h₂ := (hN' p i).comp ((tensorInterchange_squareComm (c.point i) η).whiskerLeft
      ((passUnit MC).naturality (c.point i)))
    refine (cancel_mono (pasteNat ((passUnit MC).naturality (c.point i))
      (MC.tensorInterchange q (c.point i)).symm).hom).1 ?_
    exact h₁.trans ((congrArg (_ ≫ · ▷ _)
      (passUnitSquare_natural (Z (c.obj i)).braiding (φ _) η)).trans h₂.symm)
  have h₁ (p q : U ⟶ U) : LegsComm (sqVPaste (N p) (N q)) (N (p ≫ q)) (leftComp x p q).inv
      (rightComp p q x).inv := by
    refine c.hom_ext k hc' fun i => ?_
    have h₁ := ((leftComp_inv_interchange (c.point i) p q).whiskerRight
      ((passUnit MC).naturality (c.point i))).comp (hN' (p ≫ q) i)
    have h₂ := ((SquareComm.associator_hom _ _ _).comp <|
      ((hN' q i).whiskerLeft (MC.tensorInterchange (c.point i) p)).comp <|
      (SquareComm.associator_inv _ _ _).comp <|
      ((hN' p i).whiskerRight (MC.tensorInterchange q (c.point i)).symm).comp <|
      SquareComm.associator_hom _ _ _).comp <|
      ((rightComp_interchange (c.point i) p q).inv _ _).whiskerLeft
        ((passUnit MC).naturality (c.point i))
    refine (cancel_mono (pasteNat ((passUnit MC).naturality (c.point i))
      (MC.tensorInterchange (p ≫ q) (c.point i)).symm).hom).1 ?_
    exact h₁.trans ((congrArg (_ ≫ · ▷ _)
      (passUnitSquare_comp (Z (c.obj i)).braiding (φ _) p q)).trans h₂.symm)
  obtain ⟨u, e, hu⟩ := exists_braiding_of_squares r hid N h₂ h₁
  have hp (i : c.index) (p : U ⟶ U) := hu p ▸ hN p i
  exact ⟨u, fun i => ⟨(commutesWith_iff (φ _) e _).2 fun p _ => hp i p,
    (commutesWith_iff e (φ _) _).2 fun p _ => commutes_of_points k c hc' _ (fun j => hp j p)
      fun j => (commutesWith_iff (φ _) (φ _) _).1 (h j i) p trivial⟩⟩

end FurtherProofs.EmergentFermions

end
