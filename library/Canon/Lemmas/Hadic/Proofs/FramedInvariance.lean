/-
The universal invariant of bottom tangles for a topological ribbon Hopf algebra does not depend on
the diagram.
-/
import Canon.Bridge.Proofs.Hopf.BeadNaturality
import Canon.Lemmas.Hadic.BeadProductLevel
import Canon.Lemmas.Hadic.BottomTangleInvariant
import Canon.Lemmas.Hadic.RibbonInverse
import Canon.Lemmas.Hadic.Truncation.Ribbon
import Canon.Lemmas.Hopf.FramedMoves.Invariance

/-!
# The universal invariant under framed Turaev moves, for topological Hopf algebras

The universal invariant `Hadic.bottomTangleInvariant` of a bottom tangle for a topological ribbon
Hopf algebra `A` over `k⟦X⟧` is computed from a diagram.  Modulo `hᵐ` it is the universal invariant
for the ribbon Hopf algebra `A / hᵐ A` over the truncated power series, so diagrams of the same
framed tangle have the same universal invariant.

## Main results

* `Hadic.bottomTangleInvariant_apply`: the invariant modulo a power of `h`.
* `Hadic.bottomTangleInvariant_eq_of_framedSetoid`: diagrams of the same framed tangle have the same
  universal invariant.
-/

open PowerSeries TensorProduct Diagram Diagram.Sliced
open Canon.BeadCalculus (mapPower mapSquare mapPower_tprod mapSquare_tmul)
open Published3 Published3.UnorientedSlicedTangle

namespace Hadic

namespace Truncation

variable (k : Type*) [CommRing k] (m : ℕ) {A : Type*} [Ring A] [Algebra k⟦X⟧ A] {n : ℕ}

/-- The class of a pure tensor modulo `hᵐ` depends on the classes of its factors only. -/
theorem mk_tprod_congr {a b : Fin n → A} (h : ∀ i, mk k A m (a i) = mk k A m (b i)) :
    mk k (⨂[k⟦X⟧] _ : Fin n, A) m (PiTensorProduct.tprod k⟦X⟧ a) =
      mk k (⨂[k⟦X⟧] _ : Fin n, A) m (PiTensorProduct.tprod k⟦X⟧ b) := by
  have key : ∀ s : Finset (Fin n),
      mk k (⨂[k⟦X⟧] _ : Fin n, A) m (PiTensorProduct.tprod k⟦X⟧ (s.piecewise a b)) =
        mk k (⨂[k⟦X⟧] _ : Fin n, A) m (PiTensorProduct.tprod k⟦X⟧ b) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | insert i s hi ih =>
      obtain ⟨y, hy⟩ := (mk_eq_zero_iff k).1
        (show mk k A m (a i - b i) = 0 by rw [map_sub, h i, sub_self])
      have h1 : a i = s.piecewise a b i + (X ^ m : k⟦X⟧) • y := by
        rw [Finset.piecewise_eq_of_notMem _ _ _ hi, hy]
        abel
      rw [Finset.piecewise_insert, h1, MultilinearMap.map_update_add, Function.update_eq_self,
        MultilinearMap.map_update_smul, map_add, ih, map_smul, pow_smul, add_zero]
  have h2 := key Finset.univ
  rwa [Finset.piecewise_univ] at h2

/-- Representatives of the classes of the factors may be changed one at a time. -/
private theorem mk_tprod_surjInv_update (p : Fin n → Truncation k A m) (i : Fin n) (b : A) :
    mk k (⨂[k⟦X⟧] _ : Fin n, A) m (PiTensorProduct.tprod k⟦X⟧ fun j =>
        Function.surjInv (mk_surjective k A m) (Function.update p i (mk k A m b) j)) =
      mk k (⨂[k⟦X⟧] _ : Fin n, A) m (PiTensorProduct.tprod k⟦X⟧
        (Function.update (fun j => Function.surjInv (mk_surjective k A m) (p j)) i b)) := by
  refine mk_tprod_congr k m fun j => ?_
  refine (Function.surjInv_eq (mk_surjective k A m) _).trans ?_
  rcases eq_or_ne j i with rfl | h
  · rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne h]
    exact (Function.surjInv_eq (mk_surjective k A m) _).symm

/-- The class of `x₁ ⊗ ⋯ ⊗ xₙ` modulo `hᵐ`, as a multilinear map of the classes of the factors. -/
noncomputable def powerClass (n : ℕ) :
    MultilinearMap (TruncatedSeries k m) (fun _ : Fin n => Truncation k A m)
      (Truncation k (⨂[k⟦X⟧] _ : Fin n, A) m) :=
  MultilinearMap.mk' (fun p => mk k _ m (PiTensorProduct.tprod k⟦X⟧ fun i =>
      Function.surjInv (mk_surjective k A m) (p i)))
    (fun p i x y => by
      obtain ⟨a, rfl⟩ := mk_surjective k A m x
      obtain ⟨b, rfl⟩ := mk_surjective k A m y
      rw [← map_add, mk_tprod_surjInv_update, mk_tprod_surjInv_update, mk_tprod_surjInv_update,
        MultilinearMap.map_update_add, map_add])
    (fun p i c x => by
      obtain ⟨r, rfl⟩ := algebraMap_truncatedSeries_surjective k m c
      obtain ⟨a, rfl⟩ := mk_surjective k A m x
      rw [algebraMap_smul, algebraMap_smul, ← map_smul, mk_tprod_surjInv_update,
        mk_tprod_surjInv_update, MultilinearMap.map_update_smul, map_smul])

/-- The map `powerClass` on the classes of `a₁, …, aₙ` is the class of `a₁ ⊗ ⋯ ⊗ aₙ`. -/
theorem powerClass_mk (a : Fin n → A) :
    powerClass k m n (fun i => mk k A m (a i)) =
      mk k (⨂[k⟦X⟧] _ : Fin n, A) m (PiTensorProduct.tprod k⟦X⟧ a) :=
  mk_tprod_congr k m fun _ => Function.surjInv_eq _ _

/-- The class of an element of the tensor power of `A` modulo `hᵐ` is the image of its reduction in
the tensor power of `A / hᵐ A`. -/
theorem lift_powerClass_mapPower (y : ⨂[k⟦X⟧] _ : Fin n, A) :
    PiTensorProduct.lift (powerClass k m n)
        (mapPower (TruncatedSeries k m) (mk k A m).toLinearMap n y) =
      mk k (⨂[k⟦X⟧] _ : Fin n, A) m y := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    rw [map_smul, mapPower_tprod, ← algebraMap_smul (TruncatedSeries k m) r, map_smul,
      PiTensorProduct.lift.tprod, map_smul]
    exact (algebraMap_smul (TruncatedSeries k m) r (powerClass k m n fun i => mk k A m (f i))).trans
      (congrArg (r • ·) (powerClass_mk k m f))
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

/-- The reduction of the completed tensor square modulo `hᵐ`, on the algebraic tensor square. -/
theorem tensorMk_toCompletion (r : A ⊗[k⟦X⟧] A) :
    tensorMk k m A A (toCompletion k (A ⊗[k⟦X⟧] A) r) =
      mapSquare (TruncatedSeries k m) (mk k A m).toLinearMap r := by
  induction r using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b => exact tensorMk_tmul k m a b
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

end Truncation

section Invariance

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- An element of a completion that agrees with the image of `s` modulo `hᵐ` has the class of `s` as
its `m`-th component. -/
theorem completion_apply_eq_of_mk_eq {T : Type*} [Ring T] [Algebra k⟦X⟧ T] {m : ℕ}
    {x : completion k T} {s : T}
    (h : Truncation.mk k (completion k T) m x = Truncation.mk k _ m (toCompletion k T s)) :
    x.1 m = Truncation.mk k T m s := by
  rw [← sub_eq_zero, ← map_sub, Truncation.mk_eq_zero_iff] at h
  obtain ⟨y, hy⟩ := h
  have h1 : x = toCompletion k T s + (X ^ m : k⟦X⟧) • y := by rw [hy]; abel
  have h2 : (X ^ m : k⟦X⟧) • y.1 m = 0 := Truncation.pow_smul k T m (y.1 m)
  rw [h1]
  exact (congrArg (Truncation.mk k T m s + ·) h2).trans (add_zero _)

attribute [local instance] isAdicComplete_tensorProduct_truncatedSeries

/-- A ring homomorphism keeps the inverse of a unit. -/
private theorem map_ringInverse {B B' F : Type*} [Ring B] [Ring B'] [FunLike F B B']
    [RingHomClass F B B'] (f : F) {b : B} (hb : IsUnit b) :
    f (Ring.inverse b) = Ring.inverse (f b) := by
  obtain ⟨u, rfl⟩ := hb
  rw [Ring.inverse_unit]
  exact (Ring.inverse_unit (Units.map (f : B →* B') u)).symm

/-- The reduction of the completed tensor square modulo `hᵐ` on an element that is that of `r`
modulo `hᵐ`. -/
private theorem tensorMk_eq_mapSquare {m : ℕ} {z y : completedTensor k A A} {r : A ⊗[k⟦X⟧] A}
    (h : z = toCompletion k (A ⊗[k⟦X⟧] A) r + (X ^ m : k⟦X⟧) • y) :
    Truncation.tensorMk k m A A z =
      mapSquare (TruncatedSeries k m) (Truncation.mk k A m).toLinearMap r := by
  rw [h, map_add, map_smul, pow_smul_eq_zero_of_isScalarTower, add_zero,
    Truncation.tensorMk_toCompletion]

variable [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
  {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {v : A}

/-- **The universal invariant modulo a power of `h`.**  For a topological ribbon Hopf algebra `A`
the `m`-th component of the universal invariant of a bottom tangle is the universal invariant for
the ribbon Hopf algebra `A / hᵐ A` over the truncated power series. -/
theorem bottomTangleInvariant_apply (h : IsAntipode k Δ ε S) (hv : IsRibbonElement k Δ ε S R v)
    (w : List (List Elementary)) (n m : ℕ) :
    letI := Truncation.hopfAlgebra k m h
    (bottomTangleInvariant k S R (drinfeldElement k S R * Ring.inverse v) w n).1 m =
      PiTensorProduct.lift (Truncation.powerClass k m n)
        (Hopf.universalInvariant (TruncatedSeries k m) (Truncation.tensorMk k m A A R)
          (Truncation.mk k A m v) w n) := by
  let _ := Truncation.hopfAlgebra k m h
  by_cases hw : IsBottomTangle w n
  · have hu : IsUnit v := RibbonInverse.isUnit h hv
    have hR : IsUnit R := hv.toIsUniversalRMatrix.isUnit
    have hg : IsUnit (drinfeldElement k S R * Ring.inverse v) :=
      (hv.toIsUniversalRMatrix.isUnit_drinfeldElement k h).mul hu.ringInverse
    obtain ⟨r, y, hr⟩ := exists_eq_toCompletion_add_smul k _ R m
    obtain ⟨r', y', hr'⟩ := exists_eq_toCompletion_add_smul k _ (Ring.inverse R) m
    have h1 := mk_beadProduct k m S R (drinfeldElement k S R * Ring.inverse v) r r'
      (by conv_rhs => rw [hr, map_add, map_smul, Truncation.pow_smul, add_zero])
      (by conv_rhs => rw [hr', map_add, map_smul, Truncation.pow_smul, add_zero]) n
      (bottomBeads w n)
    rw [bottomTangleInvariant_eq_beadProduct k S R _ hw, completion_apply_eq_of_mk_eq k h1,
      Hopf.universalInvariant_of_isBottomTangle _ _ hw, Hopf.tangleBeads_eq_bottomBeads hw,
      Truncation.balancingElement_mk k m h hv
        (by rw [mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]),
      ← Truncation.lift_powerClass_mapPower, Hopf.beadProduct,
      ← map_ringInverse (Truncation.mk k A m) hg,
      ← map_ringInverse (Truncation.tensorMk k m A A) hR, tensorMk_eq_mapSquare k hr,
      tensorMk_eq_mapSquare k hr']
    exact congrArg _ (Hopf.mapPower_beadValue (Truncation.mk k A m) (fun a => rfl) r r' _ _ n _ _)
  · rw [Hopf.universalInvariant_of_not_isBottomTangle _ _ hw, map_zero]
    exact congrArg (fun x : completedPower k A n => x.1 m) (if_neg hw)

/-- **Diagrams of the same framed tangle have the same universal invariant**, for a topological
ribbon Hopf algebra `A` over `k⟦X⟧` with universal R-matrix `R`, ribbon element `v` and balancing
element `u v⁻¹`. -/
theorem bottomTangleInvariant_eq_of_framedSetoid (h : IsAntipode k Δ ε S)
    (hv : IsRibbonElement k Δ ε S R v) {n : ℕ} {D E : UnorientedSlicedTangle (2 * n) 0}
    (hDE : (framedSetoid (2 * n) 0).r D E) :
    bottomTangleInvariant k S R (drinfeldElement k S R * Ring.inverse v) D.1 n =
      bottomTangleInvariant k S R (drinfeldElement k S R * Ring.inverse v) E.1 n :=
  completion_ext k _ fun m => by
    let _ := Truncation.hopfAlgebra k m h
    rw [bottomTangleInvariant_apply k h hv, bottomTangleInvariant_apply k h hv,
      Supplements.FramedMoves.universalInvariant_eq_of_framedSetoid
        (Truncation.isRibbonElement_mk k m h hv) hDE]

end Invariance

end Hadic
