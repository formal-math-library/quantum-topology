/-
Pairings of chain complexes with prescribed values on the vertices.
-/
import Canon.Lemmas.StatementNotions.ChainPairing.Shuffle

/-!
# Pairings with prescribed values on vertices

A chain map out of `X ⊗ Y` restricts, for each element of degree zero of `X`, to a chain map out of
`Y`.  If `X` is the complex of chains of a simplicial set, then the chain map can be changed by a
homotopy so that its restrictions to the vertices are any given maps homotopic to the old ones.

## Main definitions

* `BlobAction.restrictLeft`: the restriction to an element of degree zero.

## Main results

* `BlobAction.exists_homotopy_restrictLeft_eq`: prescribed restrictions to the vertices.
-/

open CategoryTheory Limits MonoidalCategory Simplicial FieldTheoryResults.BlobAction
open StatementNotions.ChainPairing
open scoped TensorProduct

universe u

noncomputable section

namespace BlobAction

variable {R : Type u} [CommRing R] {X Y Z : ChainComplex (ModuleCat.{u} R) ℕ}

/-- The restriction of a pairing to an element of degree zero. -/
def restrictLeft (a : X ⊗ Y ⟶ Z) (x : X.X 0) : Y ⟶ Z where
  f q := ModuleCat.ofHom (pairing a (zero_add q) x)
  comm' q m hqm := by
    obtain rfl : m + 1 = q := hqm
    ext y
    refine (pairing_leibniz a (zero_add (m + 1)) rfl x y).trans ?_
    rw [dif_neg (by omega), zero_add, pow_zero, one_smul, dif_pos (by omega)]
    rfl

/-- The restriction of a pairing on an element. -/
theorem restrictLeft_f (a : X ⊗ Y ⟶ Z) (x : X.X 0) {q : ℕ} (y : Y.X q) :
    (restrictLeft a x).f q y = pairing a (zero_add q) x y := rfl

/-- The bilinear maps that vanish on elements of positive degree of the first factor. -/
def degreeZeroPairing (H : ∀ q m, X.X 0 →ₗ[R] Y.X q →ₗ[R] Z.X m) (p q m : ℕ) :
    X.X p →ₗ[R] Y.X q →ₗ[R] Z.X m :=
  match p with
  | 0 => H q m
  | _ + 1 => 0

/-- The maps out of a tensor product that vanish on elements of positive degree of the first
factor. -/
def degreeZeroMap (H : ∀ q m, X.X 0 →ₗ[R] Y.X q →ₗ[R] Z.X m) (n m : ℕ) : (X ⊗ Y).X n ⟶ Z.X m :=
  HomologicalComplex.mapBifunctorDesc fun p q (_ : p + q = n) =>
    ModuleCat.ofHom (TensorProduct.lift (degreeZeroPairing H p q m))

/-- The value on elements. -/
theorem degreeZeroMap_ι (H : ∀ q m, X.X 0 →ₗ[R] Y.X q →ₗ[R] Z.X m) {p q n : ℕ} (h : p + q = n)
    (m : ℕ) (x : X.X p) (y : Y.X q) : (degreeZeroMap H n m).hom
      ((HomologicalComplex.ιTensorObj X Y p q n h).hom (x ⊗ₜ y)) =
        degreeZeroPairing H p q m x y :=
  congr(ModuleCat.Hom.hom $(HomologicalComplex.ι_mapBifunctorDesc
    (K₁ := X) (K₂ := Y) (F := curriedTensor (ModuleCat.{u} R)) (c := ComplexShape.down ℕ)
    (A := Z.X m) (fun p q (_ : p + q = n) => ModuleCat.ofHom (TensorProduct.lift
      (degreeZeroPairing H p q m))) _ _ h) (x ⊗ₜ[R] y))

/-- A pairing can be changed by a homotopy in degree zero of the first factor. -/
theorem exists_homotopy_degreeZero (a : X ⊗ Y ⟶ Z)
    (H : ∀ q m, X.X 0 →ₗ[R] Y.X q →ₗ[R] Z.X m) :
    ∃ e : X ⊗ Y ⟶ Z, Nonempty (Homotopy e a) ∧
      (∀ x (y : Y.X 0), pairing e (zero_add 0) x y =
        pairing a (zero_add 0) x y + (Z.d 1 0).hom (H 0 1 x y)) ∧
      ∀ q x (y : Y.X (q + 1)), pairing e (zero_add (q + 1)) x y =
        pairing a (zero_add (q + 1)) x y +
          (H q (q + 1) x ((Y.d (q + 1) q).hom y) +
            (Z.d (q + 2) (q + 1)).hom (H (q + 1) (q + 2) x y)) := by
  let N : X ⊗ Y ⟶ Z := Homotopy.nullHomotopicMap' fun n m _ => degreeZeroMap H n m
  refine ⟨a + N, ⟨((Homotopy.refl a).add (Homotopy.nullHomotopy' _)).trans
    (Homotopy.ofEq (add_zero a))⟩, fun x y => ?_, fun q x y => ?_⟩
  · refine congrArg (pairing a (zero_add 0) x y + ·) ?_
    have e : N.f 0 = degreeZeroMap H 0 1 ≫ Z.d 1 0 :=
      Homotopy.nullHomotopicMap'_f_of_not_rel_left
        (show (ComplexShape.down ℕ).Rel 1 0 from rfl) (fun l hl => Nat.succ_ne_zero l hl) _
    exact congr(ModuleCat.Hom.hom $e ((HomologicalComplex.ιTensorObj X Y 0 0 0 rfl).hom
      (x ⊗ₜ[R] y))).trans (congrArg (Z.d 1 0).hom (degreeZeroMap_ι H (zero_add 0) 1 x y))
  · refine congrArg (pairing a (zero_add (q + 1)) x y + ·) ?_
    have e : N.f (q + 1) = (X ⊗ Y).d (q + 1) q ≫ degreeZeroMap H q (q + 1) +
        degreeZeroMap H (q + 1) (q + 2) ≫ Z.d (q + 2) (q + 1) :=
      Homotopy.nullHomotopicMap'_f (show (ComplexShape.down ℕ).Rel (q + 2) (q + 1) from rfl)
        (show (ComplexShape.down ℕ).Rel (q + 1) q from rfl) _
    refine congr(ModuleCat.Hom.hom $e ((HomologicalComplex.ιTensorObj X Y 0 (q + 1) (q + 1)
      (zero_add _)).hom (x ⊗ₜ[R] y))).trans (congrArg₂ (· + ·) ?_
        (congrArg (Z.d (q + 2) (q + 1)).hom (degreeZeroMap_ι H (zero_add (q + 1)) (q + 2) x y)))
    have e' := ι_tensor_d (X := X) (Y := Y) (zero_add (q + 1)) (rfl : q + 1 = q + 1)
    rw [dif_neg (by omega), zero_add, pow_zero, one_smul,
      dif_pos (show 0 + (q + 1 - 1) = q by omega)] at e'
    exact (congrArg (degreeZeroMap H q (q + 1)).hom congr(ModuleCat.Hom.hom $e'
      (x ⊗ₜ[R] y))).trans (degreeZeroMap_ι H (zero_add q) (q + 1) x _)

/-- A pairing with the chains of a simplicial set can be changed by a homotopy so that its
restrictions to the vertices are given maps, homotopic to the old restrictions. -/
theorem exists_homotopy_restrictLeft_eq {K : SSet.{u}}
    (a : K.chainComplex (ModuleCat.of R R) ⊗ Y ⟶ Z) (F : K _⦋0⦌ → (Y ⟶ Z))
    (hF : ∀ v, Nonempty (Homotopy (F v) (restrictLeft a (simplexChain R v)))) :
    ∃ e : K.chainComplex (ModuleCat.of R R) ⊗ Y ⟶ Z, Nonempty (Homotopy e a) ∧
      ∀ v, restrictLeft e (simplexChain R v) = F v := by
  obtain ⟨e, he, h0, hs⟩ := exists_homotopy_degreeZero a fun q m =>
    chainLift R fun v => ((hF v).some.hom q m).hom
  refine ⟨e, he, fun v => ?_⟩
  ext q y
  have key := congr(ModuleCat.Hom.hom $((hF v).some.comm q) y)
  rcases q with _ | q
  · refine (h0 _ y).trans ?_
    rw [chainLift_simplexChain]
    rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex] at key
    rw [key]
    simp [add_comm, restrictLeft_f]
  · refine (hs q _ y).trans ?_
    rw [chainLift_simplexChain, chainLift_simplexChain]
    rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at key
    rw [key]
    simp [add_comm, restrictLeft_f]

end BlobAction

end
