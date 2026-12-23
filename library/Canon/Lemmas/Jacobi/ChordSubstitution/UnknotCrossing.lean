/-
The unknot as closure of one crossing: uniqueness of the correction of the round circle.
-/
import Canon.Lemmas.Jacobi.ChordSubstitution.Normalisation
import Canon.Lemmas.Jacobi.Cabling.ChordBridge
import Canon.Lemmas.Jacobi.OfChordClosure
import Canon.Lemmas.Jacobi.Wheeling.WheelsClosure
import Canon.Lemmas.StrandChord.CoilClosure
import Canon.Lemmas.StrandChord.ZigzagUnit
import Canon.Lemmas.StrandChord.ClosureBijective
import Canon.Lemmas.Jacobi.Resolution.Bijective

/-!
# The unknot as closure of one crossing

On two strands the closure of `exp (± t₁₂/2)`, times a series `y` on one strand cabled on both
strands, is a series of closed diagrams whose first term that depends on `y` is the cabling of the
closure of that term of `y`.  The inverse `ν` of the zigzag of an associator gives
`closure (ν) exp (± θ/2)`, the framed value of the unknot.  So a series `v` that gives
`closure (v) exp (± α/2)` for some series `α` has the closure of `ν`, and then `α = θ`.  This fixes
the value of the round circle in the comparison of the configuration space integrals with the
Kontsevich integral, and shows that the anomaly is the image of one chord.

## Main definitions

* `Jacobi.closedOfStrand`: a series on one strand, closed and read as closed Jacobi diagrams.
* `Jacobi.crossingClosure`: the closure of a series on two strands times a cabled one.

## Main results

* `Jacobi.crossingClosure_rMatrix_inverse_zigzag`,
  `Jacobi.crossingClosure_rMatrix_inv_inverse_zigzag`: the two equations of `ν`.
-/

noncomputable section

namespace Jacobi

open StrandChord CompletedChordAlgebra TangleSpace GradedCompletion Braid BraidGroup

variable (k : Type*) [Field k] [CharZero k]

/-- A series of chord diagrams on one strand, closed and read as a series of closed Jacobi
diagrams. -/
def closedOfStrand : CompletedChordAlgebra k (Fin 1) →ₗ[k]
    GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)) :=
  mapL (ofChordSpace k ∘ₗ ChordAlgebra.closure k [0]) fun d _ hx =>
    ofChordSpace_mem_degreePart k d _ (ChordAlgebra.closure_mem_degree k [0] hx)

/-- The terms of a closed series on one strand. -/
theorem component_closedOfStrand (d : ℕ) (y : CompletedChordAlgebra k (Fin 1)) :
    component _ d (closedOfStrand k y) = ofChordSpace k (ChordAlgebra.closure k [0]
      (component (ChordAlgebra.degreePart k (Fin 1)) d y)) :=
  component_mapL _ _ d y

/-- The closure along the exchange of two strands of `a` times `y` cabled on both strands, read as
a series of closed Jacobi diagrams. -/
def crossingClosure (a : CompletedChordAlgebra k (Fin 2)) : CompletedChordAlgebra k (Fin 1) →ₗ[k]
    GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)) :=
  mapL (ofChordSpace k ∘ₗ ChordAlgebra.closurePerm k (finRotate 2) 0)
      (fun d _ hx => ofChordSpace_mem_degreePart k d _
        (ChordAlgebra.closure_mem_degree k _ hx)) ∘ₗ
    LinearMap.mulLeft k a ∘ₗ (pull k fun _ : Fin 2 => some (0 : Fin 1)).toLinearMap

/-- The terms of the closure of a crossing. -/
theorem component_crossingClosure (a : CompletedChordAlgebra k (Fin 2)) (d : ℕ)
    (y : CompletedChordAlgebra k (Fin 1)) :
    component _ d (crossingClosure k a y) =
      ofChordSpace k (ChordAlgebra.closurePerm k (finRotate 2) 0
        (component (ChordAlgebra.degreePart k (Fin 2)) d
          (a * pull k (fun _ : Fin 2 => some (0 : Fin 1)) y))) := by
  unfold crossingClosure
  simp only [LinearMap.comp_apply, component_mapL, LinearMap.mulLeft_apply,
    AlgHom.toLinearMap_apply]

variable {k}

/-- For `a` with constant term `1`, the first non-vanishing term of the closed `y` enters the
closure of the crossing as its cabling, if `y` vanishes below it. -/
theorem component_crossingClosure_of_forall_lt {a : CompletedChordAlgebra k (Fin 2)}
    (ha : component (ChordAlgebra.degreePart k (Fin 2)) 0 a = 1) {d : ℕ}
    {y : CompletedChordAlgebra k (Fin 1)}
    (hy : ∀ e < d, component _ e (closedOfStrand k y) = 0)
    (hinj : Function.Injective (ofChordSpace k ∘ₗ ChordAlgebra.closure k ([0] : List (Fin 1)))) :
    component _ d (crossingClosure k a y) = cabling k 2 (component _ d (closedOfStrand k y)) := by
  have hy0 : ∀ e < d, component (ChordAlgebra.degreePart k (Fin 1)) e y = 0 := fun e he =>
    hinj (by rw [map_zero]; exact (component_closedOfStrand k e y).symm.trans (hy e he))
  rw [component_crossingClosure, component_mul,
    Finset.sum_eq_single (0, d) (fun p hp hne => ?_) (fun h => absurd (by simp) h), ha, one_mul,
    component_closedOfStrand]
  · exact ofChordSpace_closurePerm_pull k y 1 d
  · have hlt : p.2 < d := by
      have := Finset.mem_antidiagonal.mp hp
      by_contra h
      exact hne (Prod.ext (by simp only; omega) (by simp only; omega))
    rw [component_pull, hy0 _ hlt, map_zero, mul_zero]

variable {Φ : CompletedChordAlgebra k (Fin 3)}

/-- On two strands the image of the crossing is `exp (± t₁₂/2)`. -/
theorem letter_two (h : IsAssociator k Φ) (b : Bool) :
    BraidRep.letter k Φ 2 0 b = if b then (rMatrix k (0 : Fin 2) 1).val
      else ((rMatrix k (0 : Fin 2) 1)⁻¹).val := by
  have e : BraidRep.cab 2 ((0 : Fin (2 - 1)) : ℕ) = fun a => some ((0 : Fin 3).succAbove a) := by
    decide
  have h1 : pull k (BraidRep.cab 2 ((0 : Fin (2 - 1)) : ℕ)) Φ = 1 := by
    rw [e]; exact h.delete_zero
  have h2 : pull k (BraidRep.cab 2 ((0 : Fin (2 - 1)) : ℕ)) (permute k (Equiv.swap 0 2) Φ) = 1 := by
    have := congrArg (pull k (BraidRep.cab 2 ((0 : Fin (2 - 1)) : ℕ))) h.permute_mul
    rwa [map_mul, h1, mul_one, map_one] at this
  unfold BraidRep.letter
  rw [h1, h2, map_one, one_mul, mul_one]
  rfl

/-- The closure of one crossing of either sign times the cabled inverse zigzag is the framed
unknot. -/
theorem closurePerm_component_rMatrix_mul_inverse_zigzag (h : IsAssociator k Φ) (b : Bool)
    (d : ℕ) :
    ChordAlgebra.closurePerm k (finRotate 2) 0
        (component (ChordAlgebra.degreePart k (Fin 2)) d
          ((if b then (rMatrix k (0 : Fin 2) 1).val else ((rMatrix k (0 : Fin 2) 1)⁻¹).val) *
            pull k (fun _ : Fin 2 => some (0 : Fin 1)) (Ring.inverse (zigzag k Φ)))) =
      ChordAlgebra.closure k [0] (component (ChordAlgebra.degreePart k (Fin 1)) d
        (Ring.inverse (zigzag k Φ) * exp (algebraMap ℚ k (if b then 2⁻¹ else -2⁻¹) •
          ofDiagram k (Diagram.chord (0 : Fin 1) 0)))) := by
  set ν := Ring.inverse (zigzag k Φ) with hν
  set γ : BraidGroup 2 := if b then σ (0 : Fin 1) else (σ (0 : Fin 1))⁻¹ with hγ
  have hperm : toPerm 2 γ = adjSwap 2 (0 : Fin 1) := by
    cases b
    · simp [hγ, adjSwap]
    · simp [hγ, toPerm_σ]
  have hrot : adjSwap 2 (0 : Fin 1) = finRotate 2 := by decide
  have hleft : ((braidRep h 2 γ).left).val =
      if b then (rMatrix k (0 : Fin 2) 1).val else ((rMatrix k (0 : Fin 2) 1)⁻¹).val := by
    cases b
    · exact (BraidRep.val_left_braidRep_σ_inv h 2 0).trans (letter_two h false)
    · exact (BraidRep.val_left_braidRep_σ h 2 0).trans (letter_two h true)
  have hglue : glue k (glueLast (0 : Fin 1)) (fun _ => false)
      ((braidRep h 2 γ).left.val * pull k (fun _ => some 0) ν) =
        exp (algebraMap ℚ k (if b then 2⁻¹ else -2⁻¹) •
          ofDiagram k (Diagram.chord (0 : Fin 1) 0)) * pull k (fun _ => some 0) ν := by
    cases b
    · refine (BraidRep.glue_glueLast_braidRep_σ_inv_mul h
        (BraidRep.glue_braidRep_σ_inv_mul_pull_inverse_zigzag h) 1 0 rfl).trans ?_
      congr 1
      change exp (-halfChord k (0 : Fin 1) 0) = _
      rw [halfChord, ← neg_smul, ← map_neg]
      rfl
    · exact BraidRep.glue_glueLast_braidRep_σ_mul h
        (BraidRep.glue_braidRep_σ_mul_pull_inverse_zigzag h) 1 0 rfl
  have hstab := BraidRep.closurePerm_component_braidRep_inclSucc_mul h (1 : BraidGroup 1)
    (0 : Fin 1) rfl γ hperm (C := pull k (fun _ => some 0) ν)
    (fun s => permute_pull_const k 0 s ν) 0 0 d
  have e1 : (fun _ : Fin 1 => some (0 : Fin 1)) = some :=
    funext fun c => by rw [Fin.fin_one_eq_zero c]
  rw [map_one, one_mul, hperm, hrot, map_one, map_one, SemidirectProduct.one_left, Units.val_one,
    one_mul, hglue, hleft, permute_one, e1, pull_some,
    ChordAlgebra.closurePerm_one_fin_one] at hstab
  rw [hstab]
  congr 2
  have hc := commute_pull_const k (0 : Fin 1) ν (exp (algebraMap ℚ k (if b then 2⁻¹ else -2⁻¹) •
    ofDiagram k (Diagram.chord (0 : Fin 1) 0)))
  rw [e1, pull_some] at hc
  exact hc.eq.symm

/-- The closed series on one strand of a product with the exponential of the chord. -/
theorem closedOfStrand_mul_exp_chord (c : ℚ) (y : CompletedChordAlgebra k (Fin 1)) :
    closedOfStrand k (y * exp (algebraMap ℚ k c • ofDiagram k (Diagram.chord (0 : Fin 1) 0))) =
      closedOfStrand k y *
        exp (algebraMap ℚ k c • closedOfStrand k (ofDiagram k (Diagram.chord (0 : Fin 1) 0))) := by
  have hmul : ∀ a b : CompletedChordAlgebra k (Fin 1),
      closedOfStrand k (a * b) = closedOfStrand k a * closedOfStrand k b := fun a b => by
    refine GradedCompletion.ext fun d => ?_
    rw [component_closedOfStrand, component_mul, component_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ofChordSpace_closure_mul, component_closedOfStrand, component_closedOfStrand]
  have hone : closedOfStrand k 1 = 1 := by
    refine GradedCompletion.ext fun d => ?_
    rw [component_closedOfStrand, component_one, component_one]
    split_ifs
    · exact ofChordSpace_closure_one k
    · rw [map_zero, map_zero]
  rw [hmul]
  congr 1
  refine GradedCompletion.ext fun d => ?_
  rw [component_closedOfStrand, component_exp, component_exp, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, map_smul, ← component_closedOfStrand]
  congr 2
  clear * - hmul hone
  induction n with
  | zero => rw [pow_zero, pow_zero, hone]
  | succ n ih => rw [pow_succ, pow_succ, hmul, ih, map_smul]

/-- **The equation of the inverse zigzag at a positive crossing.** -/
theorem crossingClosure_rMatrix_inverse_zigzag (h : IsAssociator k Φ) :
    crossingClosure k (rMatrix k (0 : Fin 2) 1).val (Ring.inverse (zigzag k Φ)) =
      closedOfStrand k (Ring.inverse (zigzag k Φ)) *
        exp ((2 : k)⁻¹ • closedOfStrand k (ofDiagram k (Diagram.chord (0 : Fin 1) 0))) := by
  rw [← show algebraMap ℚ k 2⁻¹ = (2 : k)⁻¹ by simp, ← closedOfStrand_mul_exp_chord]
  refine GradedCompletion.ext fun d => ?_
  rw [component_crossingClosure, component_closedOfStrand]
  exact congrArg (ofChordSpace k) (closurePerm_component_rMatrix_mul_inverse_zigzag h true d)

/-- **The equation of the inverse zigzag at a negative crossing.** -/
theorem crossingClosure_rMatrix_inv_inverse_zigzag (h : IsAssociator k Φ) :
    crossingClosure k ((rMatrix k (0 : Fin 2) 1)⁻¹).val (Ring.inverse (zigzag k Φ)) =
      closedOfStrand k (Ring.inverse (zigzag k Φ)) *
        exp (-(2 : k)⁻¹ • closedOfStrand k (ofDiagram k (Diagram.chord (0 : Fin 1) 0))) := by
  rw [← show algebraMap ℚ k (-2⁻¹) = -(2 : k)⁻¹ by simp, ← closedOfStrand_mul_exp_chord]
  refine GradedCompletion.ext fun d => ?_
  rw [component_crossingClosure, component_closedOfStrand]
  exact congrArg (ofChordSpace k) (closurePerm_component_rMatrix_mul_inverse_zigzag h false d)

omit [CharZero k] in
/-- The closure of one strand, read as closed Jacobi diagrams, is injective. -/
theorem injective_ofChordSpace_closure :
    Function.Injective (ofChordSpace k ∘ₗ ChordAlgebra.closure k ([0] : List (Fin 1))) :=
  (ofChordSpace_bijective k).1.comp (ChordAlgebra.closure_single_bijective k).1

end Jacobi

end
