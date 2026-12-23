import Canon.Lemmas.Jacobi.Forest.SplitSumStack
import Canon.Lemmas.Jacobi.GaussianParts.Balanced
import Canon.Lemmas.Jacobi.SplitMap
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Products of wheels elements are group-like

Splitting the components of a coloured open diagram in two gives an algebra map to the tensor
square. It takes the logarithm of the wheels element at a colour to a sum of primitive terms, so
it takes every product of wheels elements to the tensor square of the product, and the split sums
of such a series are the sums of the values on pairs of its terms.

## Main definitions and results

* `Jacobi.GaussianParts.splitHom`: the splitting as an algebra map.
* `Jacobi.GaussianParts.groupLikeSeries`: the series that it takes to their squares.
* `Jacobi.GaussianParts.splitMap_component_of_mem`: their split sums.
-/

noncomputable section

open scoped TensorProduct

namespace Jacobi

namespace GaussianParts

open Diagram TangleSpace TangleDiagram

section split

variable {k : Type*} [CommRing k] {q : ℕ}

/-- No colour has a circled site. -/
theorem colourKinds_ne_circledAsterisk (s : Colour q) :
    colourKinds q s ≠ SiteKind.circledAsterisk := by
  simp [colourKinds]

variable (k q) in
/-- The sum over the ways of splitting the components of a diagram in two, in the tensor
square. -/
def splitTensor : TangleSpace k (colourKinds q) →ₗ[k]
    TangleSpace k (colourKinds q) ⊗[k] TangleSpace k (colourKinds q) :=
  splitMap colourKinds_ne_circledAsterisk (TensorProduct.mk k _ _)

/-- Splitting takes one to one. -/
theorem splitTensor_one : splitTensor k q 1 = 1 := by
  rw [colouredOpenAlgebra.one_def, splitTensor, splitMap_of, splitSum_empty]
  rfl

/-- Splitting is multiplicative. -/
theorem splitTensor_mul (a b : TangleSpace k (colourKinds q)) :
    splitTensor k q (a * b) = splitTensor k q a * splitTensor k q b := by
  induction a using TangleSpace.induction_on with
  | h0 => simp
  | hof D =>
    induction b using TangleSpace.induction_on with
    | h0 => simp
    | hof E =>
      rw [colouredOpenAlgebra.of_mul_of, splitTensor, splitMap_of, splitMap_of, splitMap_of,
        splitSum_stack]
      simp only [splitSum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
      by_cases h : D.IsNodeColoring c ∧ E.IsNodeColoring e
      · rw [dif_pos h, dif_pos h.1, dif_pos h.2, TensorProduct.mk_apply, TensorProduct.mk_apply,
          TensorProduct.mk_apply, Algebra.TensorProduct.tmul_mul_tmul,
          colouredOpenAlgebra.of_mul_of, colouredOpenAlgebra.of_mul_of]
      · rw [dif_neg h]
        rcases not_and_or.mp h with h | h <;> rw [dif_neg h] <;> simp
    | hadd y y' hy hy' => rw [mul_add, map_add, map_add, mul_add, hy, hy']
    | hsmul c y hy => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hy]
  | hadd x x' hx hx' => rw [add_mul, map_add, map_add, add_mul, hx, hx']
  | hsmul c x hx => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx]

variable (k q) in
/-- The splitting in two as an algebra map. -/
def splitHom : TangleSpace k (colourKinds q) →ₐ[k]
    TangleSpace k (colourKinds q) ⊗[k] TangleSpace k (colourKinds q) :=
  AlgHom.ofLinearMap (splitTensor k q) splitTensor_one splitTensor_mul

/-- Splitting a connected diagram. -/
theorem splitHom_of_connected (D : TangleDiagram (Colour q)) (hD : D.graph.Connected) :
    splitHom k q (of k _ D) = of k _ D ⊗ₜ 1 + 1 ⊗ₜ of k _ D := by
  rw [splitHom, AlgHom.ofLinearMap_apply, splitTensor, splitMap_of, splitSum_of_connected _ D hD,
    colouredOpenAlgebra.one_def]
  rfl

variable (k q) in
/-- The first copy in the tensor square. -/
abbrev leftCopy : TangleSpace k (colourKinds q) →ₐ[k]
    TangleSpace k (colourKinds q) ⊗[k] TangleSpace k (colourKinds q) :=
  Algebra.TensorProduct.includeLeft

variable (k q) in
/-- The second copy in the tensor square. -/
abbrev rightCopy : TangleSpace k (colourKinds q) →ₐ[k]
    TangleSpace k (colourKinds q) ⊗[k] TangleSpace k (colourKinds q) :=
  Algebra.TensorProduct.includeRight

variable (k q) in
/-- The series that the splitting takes to the products of their two copies. -/
def groupLikeSeries : Submonoid (GradedCompletion (degreePart k (colourKinds q))) where
  carrier := {G | PowerSeries.mapAlgHom (splitHom k q) G.1 =
    PowerSeries.mapAlgHom (leftCopy k q) G.1 * PowerSeries.mapAlgHom (rightCopy k q) G.1}
  one_mem' := by
    change PowerSeries.mapAlgHom (splitHom k q) (1 : PowerSeries _) =
      PowerSeries.mapAlgHom (leftCopy k q) (1 : PowerSeries _) *
        PowerSeries.mapAlgHom (rightCopy k q) (1 : PowerSeries _)
    rw [map_one]
    exact ((congrArg₂ (· * ·) (map_one _) (map_one _)).trans (one_mul 1)).symm
  mul_mem' {G H} hG hH := by
    have hc : Commute (PowerSeries.mapAlgHom (rightCopy k q) G.1)
        (PowerSeries.mapAlgHom (leftCopy k q) H.1) := by
      refine PowerSeries.ext fun d => ?_
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [PowerSeries.mapAlgHom_apply]
    change PowerSeries.mapAlgHom (splitHom k q) (G.1 * H.1) =
      PowerSeries.mapAlgHom (leftCopy k q) (G.1 * H.1) *
        PowerSeries.mapAlgHom (rightCopy k q) (G.1 * H.1)
    rw [map_mul, hG, hH, map_mul, map_mul]
    exact hc.mul_mul_mul_comm _ _

/-- The split sums of a series in `groupLikeSeries`. -/
theorem splitMap_component_of_mem {M : Type*} [AddCommGroup M] [Module k M]
    (β : TangleSpace k (colourKinds q) →ₗ[k] TangleSpace k (colourKinds q) →ₗ[k] M)
    {G : GradedCompletion (degreePart k (colourKinds q))} (hG : G ∈ groupLikeSeries k q) (d : ℕ) :
    splitMap colourKinds_ne_circledAsterisk β (GradedCompletion.component _ d G) =
      ∑ x ∈ Finset.antidiagonal d,
        β (GradedCompletion.component _ x.1 G) (GradedCompletion.component _ x.2 G) := by
  have hmem : PowerSeries.mapAlgHom (splitHom k q) G.1 =
      PowerSeries.mapAlgHom (leftCopy k q) G.1 * PowerSeries.mapAlgHom (rightCopy k q) G.1 := hG
  have h := congrArg (PowerSeries.coeff d) hmem
  simp only [PowerSeries.coeff_mul, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map] at h
  have h' := congrArg (TensorProduct.lift β) h
  rw [map_sum] at h'
  have hβ : (TensorProduct.mk k _ _).compr₂ (TensorProduct.lift β) = β := by
    ext a b
    simp
  have hl : TensorProduct.lift β (splitHom k q (GradedCompletion.component _ d G)) =
      splitMap colourKinds_ne_circledAsterisk β (GradedCompletion.component _ d G) := by
    rw [splitHom, AlgHom.ofLinearMap_apply, splitTensor, map_splitMap, hβ]
  rw [← hl]
  refine Eq.trans h' (Finset.sum_congr rfl fun x _ => ?_)
  simp

end split

variable {k : Type*} [Field k] [CharZero k] {q : ℕ}

/-- The degrees are forgotten in the tensor square. -/
def anyDegree (A : Type*) [AddCommGroup A] [Module k A] (_ : ℕ) : Submodule k A := ⊤

instance gradedMonoid_anyDegree (A : Type*) [Ring A] [Algebra k A] :
    SetLike.GradedMonoid (anyDegree (k := k) A) where
  one_mem := Submodule.mem_top
  mul_mem := fun _ _ _ _ _ _ => Submodule.mem_top

omit [CharZero k] in
/-- Every element is in any degree of the trivial filtration. -/
theorem mem_anyDegree {A : Type*} [AddCommGroup A] [Module k A] (d : ℕ) (a : A) :
    a ∈ anyDegree (k := k) A d :=
  Submodule.mem_top

/-- The exponential of a series of primitive terms is in `groupLikeSeries`. -/
theorem exp_mem_groupLikeSeries {P : GradedCompletion (degreePart k (colourKinds q))}
    (h0 : GradedCompletion.component _ 0 P = 0)
    (hP : ∀ d, splitHom k q (GradedCompletion.component _ d P) =
      GradedCompletion.component _ d P ⊗ₜ 1 + 1 ⊗ₜ GradedCompletion.component _ d P) :
    GradedCompletion.exp P ∈ groupLikeSeries k q := by
  let A := TangleSpace k (colourKinds q)
  let φ : (A →ₐ[k] A ⊗[k] A) → GradedCompletion (degreePart k (colourKinds q)) →ₐ[k]
      GradedCompletion (anyDegree (k := k) (A ⊗[k] A)) :=
    fun f => GradedCompletion.map f fun d a _ => mem_anyDegree d (f a)
  have hsum : φ (splitHom k q) P =
      φ (leftCopy k q) P + φ (rightCopy k q) P := by
    refine GradedCompletion.ext fun d => ?_
    simp only [φ, map_add]
    rw [GradedCompletion.component_map, GradedCompletion.component_map,
      GradedCompletion.component_map]
    exact hP d
  have hc : Commute (φ (leftCopy k q) P)
      (φ (rightCopy k q) P) := by
    refine GradedCompletion.ext fun d => ?_
    rw [GradedCompletion.component_mul, GradedCompletion.component_mul,
      ← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [φ]
    rw [GradedCompletion.component_map, GradedCompletion.component_map,
      GradedCompletion.component_map, GradedCompletion.component_map]
    simp
  have hz : ∀ f, GradedCompletion.component _ 0 (φ f P) = 0 := fun f => by
    simp only [φ]
    rw [GradedCompletion.component_map, h0, map_zero]
  have h : φ (splitHom k q) (GradedCompletion.exp P) =
      φ (leftCopy k q) (GradedCompletion.exp P) *
        φ (rightCopy k q) (GradedCompletion.exp P) := by
    refine (GradedCompletion.map_exp _ _ P).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· * ·) (GradedCompletion.map_exp _ _ P)
      (GradedCompletion.map_exp _ _ P)).symm
    exact (congrArg GradedCompletion.exp hsum).trans (GradedCompletion.exp_add (hz _) (hz _) hc)
  change PowerSeries.mapAlgHom (splitHom k q) (GradedCompletion.exp P).1 =
    PowerSeries.mapAlgHom (leftCopy k q) (GradedCompletion.exp P).1 *
      PowerSeries.mapAlgHom (rightCopy k q) (GradedCompletion.exp P).1
  exact congrArg Subtype.val h

/-- The wheels element at a colour is in `groupLikeSeries`. -/
theorem wheelsColour_mem_groupLikeSeries (c : Colour q) :
    wheelsColour k c ∈ groupLikeSeries k q := by
  rw [wheelsColour_eq_exp]
  refine exp_mem_groupLikeSeries (component_zero_wheelsLog c) fun d => ?_
  rcases Nat.eq_zero_or_eq_succ_pred d with hd | hd
  · rw [hd, component_zero_wheelsLog]
    simp
  rw [hd, component_wheelsLog, map_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    ← smul_add]
  congr 1
  have hconn := wheelGraph_connected (d.pred)
  have h : atColour k c (wheel k d.pred.succ) = of k (colourKinds q)
      (colouredTangle (wheelDiagram d.pred.succ).graph (fun _ => c)
        (wheelDiagram d.pred.succ).linked_leg) := by
    rw [wheel, atColour, AlgHom.ofLinearMap_apply, recolour_of, openClass_cls]
    exact openValue_of_linked _ _
  rw [h]
  exact splitHom_of_connected _ hconn

end GaussianParts

end Jacobi

end
