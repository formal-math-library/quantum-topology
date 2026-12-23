/-
The universal invariant of bottom tangles for the quantum group over formal power series.
-/
import Canon.Bridge.Proofs.Diagram.DiagramWord
import Canon.Bridge.Proofs.Hopf.BeadNaturality
import Canon.Lemmas.Hadic.BeadProductLevel
import Canon.Lemmas.Hadic.BottomTangleInvariant
import Canon.Lemmas.Links2.Proofs.QuantumGroup.FormalClasp
import Canon.Lemmas.Links2.Proofs.QuantumGroup.FormalRootVector
import Canon.Lemmas.QuantumGroup.CartanProduct
import Canon.Lemmas.QuantumGroup.HadicPBW.BaseAlgebra
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Evaluation
import Canon.QuantumGroup.UhInvariant

/-!
# The universal invariant of bottom tangles over formal power series

The proofs run the bead calculus of a bottom tangle diagram on truncations, which are polynomials
over a free algebra, and take the class of the resulting series. Officially the universal
invariant of a sliced word is a sum that converges in a completed tensor power of
`QuantumGroup.UhB` at `v = e^{h/2}`. Modulo every power of `h` both are the product of the
truncated beads, so the isomorphism `Published2.Links.FormalUh.power` carries one to the other.

## Main statements

* `Published2.Links.FormalUh.power_universalInvariant`: the invariants of a word and its diagram.
* `Published2.Links.FormalUh.exists_power_universalInvariant_eq`: every diagram is that of a word,
  so every value of the invariant of the proofs is an official one.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup Canon.BeadCalculus
open scoped TensorProduct

namespace Published2.Links.FormalUh

open QuantumGroup (CartanDatum UhB)
open QuantumGroup.UhB (halfParameter)
open Diagram.Sliced (bottomBeads IsBottomTangle)

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} {d : I → kˣ} {n : ℕ}
  (hd : ∀ i, (d i : k) = C.d i)

/-- The class of a series over the symbols in the `h`-adic quantum group. -/
abbrev seriesClass (u : PowerSeries (Free I k)) : UhB k C (halfParameter k) :=
  equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d u)

/-- Series that agree below `ℏ ^ K` have classes that are congruent modulo `h ^ K`. -/
theorem mk_seriesClass_congr {K : ℕ} {u v : PowerSeries (Free I k)}
    (h : ∀ m < K, coeff m u = coeff m v) :
    Hadic.Truncation.mk k (UhB k C (halfParameter k)) K (seriesClass hd u) =
      Hadic.Truncation.mk k (UhB k C (halfParameter k)) K (seriesClass hd v) := by
  obtain ⟨w, hw⟩ := (X_pow_dvd_iff (n := K) (φ := u - v)).2 fun m hm => by
    rw [map_sub, h m hm, sub_self]
  rw [← sub_eq_zero, ← map_sub, seriesClass, seriesClass, ← map_sub, ← map_sub, hw]
  refine (Hadic.Truncation.mk_eq_zero_iff k).2 ⟨seriesClass hd w, ?_⟩
  rw [map_mul, map_pow, mk_X, smul_pow, one_pow, smul_one_mul, map_smul]

/-- The class of a polynomial over the symbols in the `h`-adic quantum group. -/
def polyClass : Polynomial (Free I k) →ₐ[k] UhB k C (halfParameter k) where
  toRingHom := ((equiv hd).toRingEquiv.toRingHom.comp
    (Canon.FormalQuantumGroup.mk C.toOther.a d).toRingHom).comp
      (polySeries (k := k) (Free I k)).toRingHom
  commutes' c := by
    change seriesClass hd (polySeries (k := k) (Free I k) (algebraMap k _ c)) = _
    rw [AlgHom.commutes, seriesClass, PowerSeries.algebraMap_apply, mk_C_algebraMap,
      AlgEquiv.commutes]
    rfl

/-- The class of a polynomial is the class of its series. -/
theorem polyClass_apply (p : Polynomial (Free I k)) :
    polyClass hd p = seriesClass hd (p : PowerSeries (Free I k)) :=
  rfl

variable (C d n) in
/-- The class of a tensor of polynomials over the symbols in a completed tensor power. -/
def tensorValue : (⨂[k] _ : Fin n, Polynomial (Free I k)) →ₐ[k] TensorPower C.toOther.a d n :=
  (tensorMk C.toOther.a d).comp (Canon.powerMap (polySeries (k := k) (Free I k)) n)

/-- A polynomial in a leg. -/
theorem legHom_polyClass (i : Fin n) (p : Polynomial (Free I k)) :
    legHom hd i (polyClass hd p) = tensorValue C d n (Canon.LegMerge.inLeg i p) := by
  rw [polyClass_apply, seriesClass, legHom_equiv, tensorLeg_mk]
  simp only [tensorValue, AlgHom.comp_apply, Canon.HAdic.powerMap_single]
  rfl

/-- The image of a tensor of polynomials in the completed tensor power of the proofs. -/
theorem power_mapPower (x : ⨂[k] _ : Fin n, Polynomial (Free I k)) :
    power n hd (Hadic.toCompletion k _ (mapPower k⟦X⟧ (polyClass hd).toLinearMap n x)) =
      tensorValue C d n x := by
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul_tprod r v =>
    have e : ∀ z : TensorPower C.toOther.a d n, r • z = (PowerSeries.C r : k⟦X⟧) • z :=
      fun z => (C_smul_tensorPower r z).symm
    rw [map_smul (mapPower k⟦X⟧ (polyClass hd).toLinearMap n), mapPower_tprod,
      ← algebraMap_smul k⟦X⟧ r (PiTensorProduct.tprod k⟦X⟧ _), map_smul (Hadic.toCompletion k _),
      map_smul (power n hd), map_smul (tensorValue C d n), e]
    refine congrArg _ ?_
    rw [power_tprod, Canon.tprod_eq_prod_single, map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
    exact legHom_polyClass hd i (v i)

/-- A truncated two-tensor has the class of its series modulo `h ^ K`. -/
theorem mk_mapSquare_pairTrunc {K : ℕ} (u : PowerSeries (⨂[k] _ : Fin 2, Free I k))
    (R : Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k)))
    (hR : square hd R = tensorMk C.toOther.a d u) :
    Hadic.Truncation.mk k _ K (Hadic.toCompletion k _
        (mapSquare k⟦X⟧ (polyClass hd).toLinearMap (pairTrunc K u))) =
      Hadic.Truncation.mk k _ K R := by
  have hsq : ∀ z : Polynomial (Free I k) ⊗[k] Polynomial (Free I k),
      square hd (Hadic.toCompletion k _ (mapSquare k⟦X⟧ (polyClass hd).toLinearMap z)) =
        tensorMk C.toOther.a d (pairSeries z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      rw [mapSquare_tmul, pairSeries_tmul, map_mul, ← tensorLeg_mk, ← tensorLeg_mk]
      refine (square_tmul hd _ _).trans ?_
      simp only [AlgHom.toLinearMap_apply, polyClass_apply, seriesClass, legHom_equiv]
    | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨v, hv⟩ := (X_pow_dvd_iff (n := K) (φ := pairSeries (pairTrunc K u) - u)).2 fun m hm => by
    rw [map_sub, coeff_pairSeries_pairTrunc u hm, sub_self]
  rw [← sub_eq_zero, ← map_sub]
  refine (Hadic.Truncation.mk_eq_zero_iff k).2
    ⟨(square hd).symm (tensorMk C.toOther.a d v), (square hd).injective ?_⟩
  rw [map_smul, AlgEquiv.apply_symm_apply, map_sub, hsq, hR, ← map_sub, hv, X_pow_smul_tensorMk]

/-- The truncated antipode agrees with the antipode modulo `h ^ K`. -/
theorem mk_single_polyClass_antipodeTrunc
    {S : UhB k C (halfParameter k) →ₗ[k⟦X⟧] UhB k C (halfParameter k)}
    (hS : ∀ u, S (seriesClass hd u) = seriesClass hd (antipodeLinear d u)) (K : ℕ)
    (i : Fin n) (p : Polynomial (Free I k)) :
    Hadic.Truncation.mk k (⨂[k⟦X⟧] _ : Fin n, UhB k C (halfParameter k)) K
        (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => UhB k C (halfParameter k)) i
          (polyClass hd (antipodeTrunc d K p))) =
      Hadic.Truncation.mk k (⨂[k⟦X⟧] _ : Fin n, UhB k C (halfParameter k)) K
        (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => UhB k C (halfParameter k)) i
          (S (polyClass hd p))) := by
  refine Hadic.mk_algHom_congr k K
    (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => UhB k C (halfParameter k)) i) ?_
  rw [polyClass_apply, polyClass_apply, hS]
  exact mk_seriesClass_congr hd fun m hm => coeff_antipodeTrunc _ p hm

/-- The series of `g ^ e` and `g ^ (-e)` are inverse to each other. -/
theorem balancedSeries_mul_neg [Fintype I] (D : Canon.CartanDatum I) (w : List I) (e : ℤ) :
    balancedSeries D d w e * balancedSeries D d w (-e) = 1 := by
  have : ∑ i, (((-(-e) * ∑ r : Fin w.length, D.wordRoot w r i : ℤ) : k) * half d i) •
        freeH (k := k) i =
      -∑ i, (((-e * ∑ r : Fin w.length, D.wordRoot w r i : ℤ) : k) * half d i) •
        freeH (k := k) i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← neg_smul]; push_cast; ring_nf
  rw [balancedSeries, balancedSeries, this, expSeries_mul_neg]

section Data

variable [Fintype I] [DecidableEq I] {w : List I} (h : IsStandardData C.toOther d w)

variable (n) in
/-- The product of the truncated beads along the strands of a code. -/
def truncatedProduct (K : ℕ) (code : List (List Diagram.Sliced.Bead)) :
    ⨂[k] _ : Fin n, Polynomial (Free I k) :=
  PiTensorProduct.lift
    (Hopf.beadMul k (antipodeTrunc d K) n (Hopf.beadSlots code).length (Hopf.beadSlots code))
    (List.ofFn (Hopf.slotElement k (pairTrunc K (rMatrixSeries C.toOther d w h))
      (pairTrunc K (rMatrixInvSeries C.toOther d w h))
      (PowerSeries.trunc K (balancedSeries C.toOther d w 1))
      (PowerSeries.trunc K (balancedSeries C.toOther d w (-1)))
      (Hopf.beadSlots code).length (Hopf.beadSlots code))).prod

/-- The universal invariant of the diagram of a word is congruent to the product of the truncated
beads. -/
theorem exists_universalInvariant_sub_eq (K : ℕ) {T : List (List Diagram.Elementary)}
    (hT : IsBottomTangle T n) :
    ∃ y : TensorPower C.toOther.a d n,
      tensorMk C.toOther.a d (universalInvariantSeries C.toOther d w h hT.toDiagram) -
        tensorValue C d n (truncatedProduct n h K (bottomBeads T n)) = (X : k⟦X⟧) ^ K • y := by
  have hcr : crossingTrunc C.toOther d w h K =
      fun o => if o then pairTrunc K (rMatrixSeries C.toOther d w h)
        else pairTrunc K (rMatrixInvSeries C.toOther d w h) :=
    funext fun o => by cases o <;> rfl
  have hval : Canon.powerMap (polySeries (k := k) (Free I k)) n
      (truncatedProduct n h K (bottomBeads T n)) = truncValue d C.toOther h K hT.toDiagram := by
    rw [← Hopf.tangleBeads_eq_bottomBeads hT, truncatedProduct, truncValue, hcr]
    exact congrArg (Canon.powerMap (polySeries (k := k) (Free I k)) n)
      (hT.readFrom_decorate_eq_lift_beadMul
        ⟨antipodeTrunc d K, PowerSeries.trunc K (balancedSeries C.toOther d w 1),
          PowerSeries.trunc K (balancedSeries C.toOther d w (-1))⟩ _ _).symm
  obtain ⟨v, hv⟩ := (X_pow_dvd_iff (n := K)
    (φ := universalInvariantSeries C.toOther d w h hT.toDiagram -
      truncValue d C.toOther h K hT.toDiagram)).2 fun m hm => by
    rw [map_sub, coeff_universalInvariantSeries d C.toOther h _ hm, sub_self]
  refine ⟨tensorMk C.toOther.a d v, ?_⟩
  rw [X_pow_smul_tensorMk, ← hv, map_sub, ← hval]
  rfl

variable {S : UhB k C (halfParameter k) →ₗ[k⟦X⟧] UhB k C (halfParameter k)}
  {R : Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k))}
  {g : UhB k C (halfParameter k)}
  (hS : ∀ u, S (seriesClass hd u) = seriesClass hd (antipodeLinear d u))
  (hR : square hd R = tensorMk C.toOther.a d (rMatrixSeries C.toOther d w h))
  (hg : g = seriesClass hd (balancedSeries C.toOther d w 1))

include hR in
/-- The inverse of the R-matrix. -/
theorem square_ringInverse :
    square hd (Ring.inverse R) = tensorMk C.toOther.a d (rMatrixInvSeries C.toOther d w h) := by
  obtain ⟨hR'R, hRR'⟩ := rMatrixInvSeries_mul_rMatrixSeries C.toOther d w h
  refine (congrArg _ (Hopf.ringInverse_eq_of_mul_eq_one (y := (square hd).symm
    (tensorMk C.toOther.a d (rMatrixInvSeries C.toOther d w h))) ?_ ?_)).trans
      ((square hd).apply_symm_apply _) <;>
    refine (square hd).injective ?_ <;>
    simp only [map_mul, map_one, AlgEquiv.apply_symm_apply, hR] <;> rw [← map_mul]
  · rw [hRR', map_one]
  · rw [hR'R, map_one]

include hS hR hg in
/-- The bead product of a word is congruent to the product of the truncated beads. -/
theorem mk_beadProduct_bottomBeads (K : ℕ) (T : List (List Diagram.Elementary)) :
    Hadic.Truncation.mk k _ K (Hadic.beadProduct k S R g n (bottomBeads T n)) =
      Hadic.Truncation.mk k _ K (Hadic.toCompletion k _
        (mapPower k⟦X⟧ (polyClass hd).toLinearMap n
          (truncatedProduct n h K (bottomBeads T n)))) := by
  have hginv : Ring.inverse g = seriesClass hd (balancedSeries C.toOther d w (-1)) := by
    refine Hopf.ringInverse_eq_of_mul_eq_one ?_ ?_ <;> rw [hg, seriesClass, seriesClass, ← map_mul,
      ← map_mul]
    · rw [balancedSeries_mul_neg, map_one, map_one]
    · have := balancedSeries_mul_neg (d := d) C.toOther w (-1)
      rw [neg_neg] at this
      rw [this, map_one, map_one]
  have htr : ∀ e, Hadic.Truncation.mk k (UhB k C (halfParameter k)) K
      (seriesClass hd (balancedSeries C.toOther d w e)) =
        Hadic.Truncation.mk k (UhB k C (halfParameter k)) K (polyClass hd
          (PowerSeries.trunc K (balancedSeries C.toOther d w e))) := fun e => by
    rw [polyClass_apply]
    exact mk_seriesClass_congr hd fun m hm => by simp [coeff_trunc, hm]
  rw [Hadic.mk_beadProduct k K S R g _ _
    (mk_mapSquare_pairTrunc hd (rMatrixSeries C.toOther d w h) R hR)
    (mk_mapSquare_pairTrunc hd (rMatrixInvSeries C.toOther d w h) _
      (square_ringInverse hd h hR))]
  refine Hadic.mk_algHom_congr k K (T := Hadic.completedPower k (UhB k C (halfParameter k)) n)
    (Hadic.toCompletion k (⨂[k⟦X⟧] _ : Fin n, UhB k C (halfParameter k))) ?_
  set slots := Hopf.beadSlots (bottomBeads T n) with hslots
  rw [truncatedProduct, Hopf.apply_mapPower_lift_beadMul (k' := k⟦X⟧) (polyClass hd) (S' := S)
      (Hadic.Truncation.mk k (⨂[k⟦X⟧] _ : Fin n, UhB k C (halfParameter k)) K)
      (fun i a => mk_single_polyClass_antipodeTrunc hd hS K i a), Hopf.mapPower_listProd,
    List.map_ofFn]
  refine Hadic.mk_linearMap_congr k K _ ?_
  rw [map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun p => ?_))
  simp only [Function.comp_apply, Hopf.mapPower_slotElement, ← hslots]
  rcases hp : slots[p.val]? with _ | ⟨i, ⟨c, _ | _, inv, anti⟩ | inv⟩
  all_goals simp only [Hopf.slotElement, hp]
  · rfl
  refine Hadic.mk_algHom_congr k K
    (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => UhB k C (halfParameter k)) p) ?_
  cases inv <;> simp only [Bool.false_eq_true, if_false, if_true]
  exacts [hg ▸ htr 1, hginv ▸ htr (-1)]

include hS hR hg in
/-- When the antipode, the R-matrix and the balanced element correspond, the universal invariant
of a sliced word is that of its bottom tangle diagram. -/
theorem power_bottomTangleInvariant {T : List (List Diagram.Elementary)}
    (hT : IsBottomTangle T n) :
    power n hd (Hadic.bottomTangleInvariant k S R g T n) =
      universalInvariant C.toOther d w h hT.toDiagram := by
  rw [Hadic.bottomTangleInvariant_eq_beadProduct k S R g hT]
  refine sub_eq_zero.1 (tensorPower_separated _ fun K => ?_)
  obtain ⟨y, hy⟩ := (Hadic.Truncation.mk_eq_zero_iff k).1
    ((map_sub (Hadic.Truncation.mk k
      (Hadic.completedPower k (UhB k C (halfParameter k)) n) K) _ _).trans
      (sub_eq_zero.2 (mk_beadProduct_bottomBeads hd h hS hR hg K T)))
  obtain ⟨y', hy'⟩ := exists_universalInvariant_sub_eq h K hT
  refine ⟨power n hd y - y', ?_⟩
  rw [smul_sub, ← hy', ← map_smul, hy, map_sub, power_mapPower]
  exact (sub_sub_sub_cancel_right _ _ _).symm

omit [Fintype I] [DecidableEq I] in
/-- The antipode of the class of a series is the class of its antipode. -/
theorem antipode_seriesClass
    (hsym : ∀ i j, (d i : k) * (C.toOther.a i j : k) = (d j : k) * (C.toOther.a j i : k))
    (hoff : ∀ i j, i ≠ j → C.toOther.a i j ≤ 0) (u : PowerSeries (Free I k)) :
    UhB.antipode k C (halfParameter k) (seriesClass hd u) =
      seriesClass hd (antipodeLinear d u) := by
  rw [seriesClass, ← equiv_antipodeHom hd hsym hoff, unop_antipodeHom_mk]
  rfl

omit [DecidableEq I] in
/-- The balanced element `K_(-2ρ)` is the class of the balanced series of a longest word. -/
theorem rootK_neg_twoRho (hw : C.IsLongestWord w) :
    ((UhB.rootK k C (halfParameter k) (-C.twoRho) : (UhB k C (halfParameter k))ˣ) :
        UhB k C (halfParameter k)) = seriesClass hd (balancedSeries C.toOther d w 1) := by
  rw [← equiv_K_eq_rootK hd, seriesClass, balancedSeries, Canon.FormalQuantumGroup.K]
  congr 3
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ∀ r, C.toOther.wordRoot w r = C.wordRoot w r := fun r => by
    rw [Canon.CartanDatum.wordRoot, CartanDatum.wordRoot, CartanDatum.wordProd_toOther_apply]
  rw [← C.sum_wordRoot_eq_twoRho hw]
  simp [e]

/-- **The universal invariants agree**: the isomorphism of completed tensor powers carries the
official universal invariant of a sliced word of a bottom tangle to the invariant of the diagram of
the word in the proofs. -/
theorem power_universalInvariant (hC : C.IsFiniteType) (hw : C.IsLongestWord w)
    {T : List (List Diagram.Elementary)} (hT : IsBottomTangle T n) :
    power n hd (UhB.universalInvariant k C hC ⟨w, hw⟩ T n) =
      universalInvariant C.toOther d w h hT.toDiagram :=
  power_bottomTangleInvariant hd h
    (antipode_seriesClass hd h.symmetric fun _ _ hij => C.toOther.a_nonpos hij)
    (square_universalRMatrix hd h hC hw) (rootK_neg_twoRho hd hw) hT

/-- Every bottom tangle diagram is the diagram of a sliced word, and its invariant in the proofs is
the official universal invariant of this word. -/
theorem exists_power_universalInvariant_eq (hC : C.IsFiniteType) (hw : C.IsLongestWord w)
    (B : Canon.BottomTangleDiagram n) :
    ∃ (T : List (List Diagram.Elementary)) (hT : IsBottomTangle T n), hT.toDiagram = B ∧
      power n hd (UhB.universalInvariant k C hC ⟨w, hw⟩ T n) =
        universalInvariant C.toOther d w h B := by
  obtain ⟨T, hT, rfl⟩ := B.exists_toDiagram_eq
  exact ⟨T, hT, rfl, power_universalInvariant hd h hC hw hT⟩

end Data

end Published2.Links.FormalUh
