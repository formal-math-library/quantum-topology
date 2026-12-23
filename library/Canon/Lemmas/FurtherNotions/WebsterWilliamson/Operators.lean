import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levels
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.NormalForm
import Canon.Lemmas.StatementNotions.WebsterWilliamson.LineSpace

/-!
# Operators for the points of the space of a diagram

The matrices and vectors of a point of the space of a diagram are compared with those that its
second rows and last vectors determine. This gives operators of Hilbert space, on which the numbers
of the strands do not act.
-/

open scoped lp InnerProductSpace MatrixGroups
open Soergel WebsterWilliamson InnerProductSpace Topology

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- The operator that takes a vector to another one and is zero on its orthogonal complement. -/
def carry (u v : ℓ²(ℕ, ℂ)) : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := ((‖u‖ : ℂ) ^ 2)⁻¹ • rankOne ℂ v u

/-- The operator takes the first vector to the second one. -/
theorem carry_apply {u : ℓ²(ℕ, ℂ)} (hu : u ≠ 0) (v : ℓ²(ℕ, ℂ)) : carry u v u = v := by
  have h : (‖u‖ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by simpa using hu)
  change ((‖u‖ : ℂ) ^ 2)⁻¹ • rankOne ℂ v u u = v
  rw [rankOne_apply, inner_self_eq_norm_sq_to_K]
  exact inv_smul_smul₀ h v

/-- The operator does not change if both vectors are multiplied by the same number. -/
theorem carry_smul (c : ℂˣ) (u v : ℓ²(ℕ, ℂ)) :
    carry ((c : ℂ) • u) ((c : ℂ) • v) = carry u v := by
  have hc : (c : ℂ) * (starRingEnd ℂ) c ≠ 0 := by simp
  ext1 x
  change ((‖(c : ℂ) • u‖ : ℂ) ^ 2)⁻¹ • inner ℂ ((c : ℂ) • u) x • (c : ℂ) • v =
    ((‖u‖ : ℂ) ^ 2)⁻¹ • inner ℂ u x • v
  rw [norm_smul, inner_smul_left, smul_smul, smul_smul, smul_smul, Complex.ofReal_mul, mul_pow,
    ← Complex.mul_conj', mul_inv]
  congr 1
  field_simp

/-- The operator depends continuously on the vectors. -/
theorem continuous_carry {X : Type*} [TopologicalSpace X] {u v : X → ℓ²(ℕ, ℂ)}
    (hu : Continuous u) (hv : Continuous v) (hu₀ : ∀ x, u x ≠ 0) :
    Continuous fun x ↦ carry (u x) (v x) :=
  (Continuous.inv₀ (f := fun x ↦ (‖u x‖ : ℂ) ^ 2) (by fun_prop)
    fun x ↦ pow_ne_zero 2 (by simpa using hu₀ x)).smul (continuous_rankOne hv hu)

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

variable (w) in
/-- An operator for each vector and for each matrix. -/
abbrev Operators : Type := (Fin (w.length + 1) → Fin n → ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) ×
  (Fin w.length → ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))

/-- The operators of the vectors and of the matrices. -/
def operators (x : DiagramPoint w) : Operators w :=
  let y := (DiagramPoint.lower x).1
  (fun a q ↦ carry (level y a q) (x.2 a q),
    fun a ↦ carry (level y a.castSucc (lo n (w.get a).1))
      (coefficient y a (x.1.1 a) • level y a.castSucc (hi n (w.get a).1)))

/-- The numbers of the strands do not act on the operators. -/
theorem operators_smul (t : torus w) (x : DiagramPoint w) :
    operators (Subgroup.inclusion torus_le_edgeGroup t • x) = operators x := by
  have h : (DiagramPoint.lower (Subgroup.inclusion torus_le_edgeGroup t • x)).1 =
    t • (DiagramPoint.lower x).1 := congrArg Prod.fst (DiagramPoint.lower_smul t x)
  refine Prod.ext (funext fun a ↦ funext fun q ↦ ?_) (funext fun a ↦ ?_)
  · change carry (level (DiagramPoint.lower _).1 a q) ((t.1 a q : ℂ) • (x.2 a q).1) = _
    rw [h, level_smul, carry_smul]
    rfl
  · change carry (level (DiagramPoint.lower _).1 a.castSucc (lo n (w.get a).1))
      (coefficient (DiagramPoint.lower _).1 a (block (w.get a).1 (t.1 a.castSucc) * x.1.1 a *
        (block (w.get a).1 (t.1 a.succ))⁻¹) •
          level (DiagramPoint.lower _).1 a.castSucc (hi n (w.get a).1)) = _
    rw [h, level_smul, level_smul, coefficient_smul, smul_smul, mul_right_comm,
      div_mul_cancel₀ _ (Units.ne_zero _), mul_smul, carry_smul]
    rfl

/-- The value of an operator at a vector, if it is not zero. -/
def valueAt (T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) (v : {v : ℓ²(ℕ, ℂ) // v ≠ 0}) : {v : ℓ²(ℕ, ℂ) // v ≠ 0} :=
  open scoped Classical in if h : T v.1 = 0 then v else ⟨T v.1, h⟩

/-- The values of the operators at the vectors. -/
def values (y : ClosedCoordinates w) (T : Operators w) (a : Fin (w.length + 1)) (q : Fin n) :
    {v : ℓ²(ℕ, ℂ) // v ≠ 0} := valueAt (T.1 a q) ⟨_, level_ne_zero y.1 a q⟩

/-- The number of the operator of a matrix. -/
def number (y : ClosedCoordinates w) (T : Operators w) (a : Fin w.length) : ℂ :=
  ⟪level y.1 a.castSucc (hi n (w.get a).1), T.2 a (level y.1 a.castSucc (lo n (w.get a).1))⟫_ℂ /
    ‖level y.1 a.castSucc (hi n (w.get a).1)‖ ^ 2

/-- The point with given second rows, last vectors and closing numbers, and given operators. -/
def pointOf (y : ClosedCoordinates w) (T : Operators w) : DiagramPoint w :=
  ((fun a ↦ letterMatrix y.1 a (number y T a), y.2),
    Function.update (values y T) (Fin.last _) y.1.2)

/-- The last vectors of this point are the given ones. -/
theorem pointOf_last (y : ClosedCoordinates w) (T : Operators w) :
    (pointOf y T).2 (Fin.last _) = y.1.2 := by
  change Function.update (values y T) (Fin.last _) y.1.2 (Fin.last _) = _
  exact Function.update_self ..

/-- This point has the given coordinates. -/
theorem lower_pointOf (y : ClosedCoordinates w) (T : Operators w) :
    DiagramPoint.lower (pointOf y T) = y :=
  Prod.ext (Prod.ext rfl (pointOf_last y T)) rfl

/-- A point with determinants one is given by its coordinates and operators. -/
theorem pointOf_operators {x : DiagramPoint w} (hx : ∀ a, (x.1.1 a).det = 1) :
    pointOf (DiagramPoint.lower x) (operators x) = x := by
  refine Prod.ext (Prod.ext (funext fun a ↦ ?_) rfl) (Function.update_eq_iff.2
    ⟨rfl, fun a _ ↦ funext fun q ↦ ?_⟩)
  · have h := level_ne_zero (DiagramPoint.lower x).1 a.castSucc (hi n (w.get a).1)
    refine Eq.trans ?_ (letterMatrix_coefficient (x := (DiagramPoint.lower x).1) (hx a) rfl rfl)
    change ((letterMatrix _ a (⟪_, carry _ _ _⟫_ℂ / _) : SL(2, ℂ)) : GL (Fin 2) ℂ) = _
    rw [carry_apply (level_ne_zero _ _ _), inner_smul_right, inner_self_eq_norm_sq_to_K]
    congr 2
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 (by simpa using h))
  · have h : carry (level (DiagramPoint.lower x).1 a q) (x.2 a q).1
        (level (DiagramPoint.lower x).1 a q) = (x.2 a q).1 := carry_apply (level_ne_zero _ _ _) _
    have h' := (x.2 a q).2
    rw [← h] at h'
    exact (dif_neg h').trans (Subtype.ext h)

/-- The value of an operator is multiplied by the same number as the vector. -/
theorem valueAt_smul (c : ℂˣ) (T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) {u v : {v : ℓ²(ℕ, ℂ) // v ≠ 0}}
    (h : v.1 = (c : ℂ) • u.1) : (valueAt T v).1 = (c : ℂ) • (valueAt T u).1 := by
  have h' : T v.1 = (c : ℂ) • T u.1 := by rw [h, map_smul]
  by_cases hu : T u.1 = 0
  · have hv : T v.1 = 0 := by rw [h', hu, smul_zero]
    rw [valueAt, dif_pos hv, valueAt, dif_pos hu, h]
  · have hv : T v.1 ≠ 0 := by rw [h']; exact smul_ne_zero c.ne_zero hu
    rw [valueAt, dif_neg hv, valueAt, dif_neg hu]
    exact h'

/-- The numbers of the strands act on the point. -/
theorem pointOf_smul (t : torus w) (y : ClosedCoordinates w) (T : Operators w) :
    pointOf (t • y) T = Subgroup.inclusion torus_le_edgeGroup t • pointOf y T := by
  refine Prod.ext (Prod.ext (funext fun a ↦ ?_) rfl) (Function.update_eq_iff.2
    ⟨funext fun q ↦ Subtype.ext ?_, fun a ha ↦ funext fun q ↦ Subtype.ext ?_⟩)
  · refine Eq.trans ?_ (letterMatrix_smul t y.1 a _)
    change ((letterMatrix (t • y.1) a (⟪level (t • y.1) _ _, T.2 a (level (t • y.1) _ _)⟫_ℂ /
      ‖level (t • y.1) _ _‖ ^ 2) : SL(2, ℂ)) : GL (Fin 2) ℂ) = _
    rw [level_smul, level_smul]
    congr 2
    rw [map_smul, inner_smul_left, inner_smul_right, norm_smul, Complex.ofReal_mul, mul_pow,
      ← Complex.mul_conj']
    have h : (t.1 a.castSucc (hi n (w.get a).1) : ℂ) ≠ 0 := Units.ne_zero _
    have h' : (starRingEnd ℂ) (t.1 a.castSucc (hi n (w.get a).1) : ℂ) ≠ 0 := by simp
    rw [number]
    field_simp
  · exact congrArg (fun v : Fin n → {v : ℓ²(ℕ, ℂ) // v ≠ 0} ↦ (t.1 (Fin.last _) q : ℂ) • (v q).1)
      (pointOf_last y T).symm
  · have h : Function.update (values y T) (Fin.last _) y.1.2 a = values y T a :=
      Function.update_of_ne ha ..
    refine (valueAt_smul _ _ (u := ⟨_, level_ne_zero y.1 a q⟩) (level_smul t y.1 a q)).trans ?_
    exact congrArg (fun v : Fin n → {v : ℓ²(ℕ, ℂ) // v ≠ 0} ↦ (t.1 a q : ℂ) • (v q).1) h.symm

/-- The operators depend continuously on the point. -/
theorem continuous_operators : Continuous (operators : DiagramPoint w → Operators w) := by
  have h : Continuous fun x : DiagramPoint w ↦ (DiagramPoint.lower x).1 :=
    continuous_fst.comp DiagramPoint.continuous_lower
  have h' (a : Fin (w.length + 1)) (q : Fin n) :
      Continuous fun x : DiagramPoint w ↦ level (DiagramPoint.lower x).1 a q :=
    (continuous_level a q).comp h
  refine .prodMk (continuous_pi fun a ↦ continuous_pi fun q ↦ continuous_carry (h' a q)
    (DiagramPoint.continuous_vector a q) fun _ ↦ level_ne_zero _ _ _) (continuous_pi fun a ↦
      continuous_carry (h' _ _) (.fun_smul ?_ (h' _ _)) fun _ ↦ level_ne_zero _ _ _)
  have h₁ := (continuous_firstRow a).comp h
  exact ((DiagramPoint.continuous_entry a 0 1).mul h₁.fst).sub
    ((DiagramPoint.continuous_entry a 0 0).mul h₁.snd)

variable (w) in
/-- The coordinates and operators for which no vector is sent to zero. -/
def regular : Set (ClosedCoordinates w × Operators w) :=
  {p | ∀ a q, p.2.1 a q (level p.1.1 a q) ≠ 0}

/-- The values of the operators at the vectors depend continuously on both. -/
theorem continuous_value (a : Fin (w.length + 1)) (q : Fin n) : Continuous
    fun p : ClosedCoordinates w × Operators w ↦ p.2.1 a q (level p.1.1 a q) :=
  Continuous.clm_apply (by fun_prop)
    ((continuous_level a q).comp (continuous_fst.comp continuous_fst))

/-- These coordinates and operators form an open set. -/
theorem isOpen_regular : IsOpen (regular w) := by
  simp_rw [regular, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun a ↦ isOpen_iInter_of_finite fun q ↦
    isOpen_ne_fun (continuous_value a q) continuous_const

/-- On these coordinates and operators, the values are continuous. -/
theorem continuousOn_values :
    ContinuousOn (fun p : ClosedCoordinates w × Operators w ↦ values p.1 p.2) (regular w) := by
  refine continuousOn_pi.2 fun a ↦ continuousOn_pi.2 fun q ↦
    IsInducing.subtypeVal.continuousOn_iff.2 ?_
  exact (continuous_value a q).continuousOn.congr fun p hp ↦ congrArg Subtype.val (dif_neg (hp a q))

/-- The numbers depend continuously on the coordinates and operators. -/
theorem continuous_number (a : Fin w.length) :
    Continuous fun p : ClosedCoordinates w × Operators w ↦ number p.1 p.2 a := by
  have h (q : Fin n) : Continuous fun p : ClosedCoordinates w × Operators w ↦
    level p.1.1 a.castSucc q := (continuous_level _ q).comp (continuous_fst.comp continuous_fst)
  have h' : Continuous fun p : ClosedCoordinates w × Operators w ↦ p.2.2 a := by fun_prop
  exact ((h _).inner (h'.clm_apply (h _))).div
    ((Complex.continuous_ofReal.comp (h _).norm).pow 2)
      fun p ↦ pow_ne_zero 2 (by simpa using level_ne_zero p.1.1 _ _)

/-- On these coordinates and operators, the point is continuous. -/
theorem continuousOn_pointOf :
    ContinuousOn (fun p : ClosedCoordinates w × Operators w ↦ pointOf p.1 p.2) (regular w) := by
  have h : Continuous fun p : ClosedCoordinates w × Operators w ↦ p.1.1 :=
    continuous_fst.comp continuous_fst
  have h₁ (a : Fin w.length) := Matrix.SpecialLinearGroup.continuous_toGL.comp
    ((continuous_letterMatrix a).comp (h.prodMk (continuous_number a)))
  have h₂ : ContinuousOn (fun p : ClosedCoordinates w × Operators w ↦
      Function.update (values p.1 p.2) (Fin.last _) p.1.1.2) (regular w) := fun p hp ↦
    (continuousOn_values p hp).tendsto.update _ (continuous_snd.comp h).continuousWithinAt
  exact ((continuous_pi h₁).prodMk (continuous_snd.comp continuous_fst)).continuousOn.prodMk h₂

end FurtherNotions.WebsterWilliamson
