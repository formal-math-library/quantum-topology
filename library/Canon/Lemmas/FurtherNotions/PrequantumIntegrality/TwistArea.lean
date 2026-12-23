/-
The pairing of Atiyah and Bott on the sphere of representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Tangent
import Canon.Lemmas.FurtherNotions.PrequantumIntegrality.TwistFamily
import Canon.Lemmas.FurtherNotions.PrequantumIntegrality.TwistPairing

/-!
# The area form of the sphere of representations

## Main result

* `FurtherNotions.PrequantumIntegrality.atiyahBottPairing_twistTuple`: the pairing of the two coordinate
  fields.
-/

open FurtherTheory.Faithful FlatConnection Goldman Matrix QuantumRep.SUn
open scoped commutatorElement ContDiff Matrix.Norms.L2Operator Real

noncomputable section

namespace FurtherNotions.PrequantumIntegrality

variable {g n : ℕ} {d : ZMod n}

/-- The velocity of a curve of representations, from a derivative of matrices. -/
theorem velocity_eq {γ : ℝ → IrreducibleRep g n d} {w : FreeGroup (Fin g × Fin 2)}
    {V : Matrix (Fin n) (Fin n) ℂ} (h : HasDerivAt (fun t => (γ t).holonomy w) V 0) :
    velocity γ w = V * star ((γ 0).holonomy w) := by
  have hV : (Matrix.of fun i j => deriv (fun t => (γ t).holonomy w i j) 0) = V :=
    Matrix.ext fun i j => ((Matrix.entryLinearMap ℝ ℂ
      i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h).deriv
  rw [velocity, hV]

/-- The derivative of a one-parameter group along a function of the time. -/
theorem hasDerivAt_suExp_smul (B : suAlgebra n) {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun t => (suExp (f t • B)).1) (f' • (B.1 * (suExp (f t • B)).1)) t :=
  (hasDerivAt_exp_smul_const' B.1 (f t)).scomp t hf

variable {A Z X Y : suAlgebra n}

/-- Twists of the values on the first handle compose. -/
theorem twistTuple_add {x : Fin g × Fin 2} (hx : x.1.val = 0) (s t u : ℝ) :
    twistTuple g A Z X Y (s, t + u) x =
      suExp (u • X) * twistTuple g A Z X Y (s, t) x * (suExp (u • X))⁻¹ := by
  have h : suExp ((t + u) • X) = suExp (u • X) * suExp (t • X) := by
    rw [add_comm, add_smul, suExp_add (((Commute.refl X.1).smul_left _).smul_right _)]
  simp [twistTuple, hx, h, mul_assoc]

variable {F : ℝ × ℝ → IrreducibleRep g n d} (hF : ∀ y, tuple (F y) = twistTuple g A Z X Y y)
include hF

/-- The velocity of the twists on the first handle. -/
theorem velocity_twist {s t : ℝ} {x : Fin g × Fin 2} (hx : x.1.val = 0) :
    velocity (fun u => F (s, t + u)) (FreeGroup.of x) =
      X.1 - (F (s, t)).holonomy (FreeGroup.of x) * X.1 *
        star ((F (s, t)).holonomy (FreeGroup.of x)) := by
  set R := (F (s, t)).holonomy (FreeGroup.of x)
  have h1 : HasDerivAt (fun u : ℝ => (suExp (u • X)).1 * R * star (suExp (u • X)).1)
      (X.1 * R - R * X.1) 0 := by
    have h2 : HasDerivAt (fun u : ℝ => (suExp (u • X)).1) X.1 0 := by
      simpa using hasDerivAt_suExp_smul X (hasDerivAt_id (0 : ℝ))
    refine ((h2.mul_const R).mul h2.star).congr_deriv ?_
    simp [X.2.1, sub_eq_add_neg]
  have h2 : (fun u => (F (s, t + u)).holonomy (FreeGroup.of x)) =
      fun u : ℝ => (suExp (u • X)).1 * R * star (suExp (u • X)).1 := by
    funext u
    simp only [R, ← values_tuple, values, hF, twistTuple_add hx s t u]
    rfl
  rw [velocity_eq (h2 ▸ h1), add_zero, sub_mul, mul_assoc X.1, IrreducibleRep.holonomy_mul_star,
    mul_one]

/-- The twists do not move the values on the other handles. -/
theorem velocity_twist_eq_zero {s t : ℝ} {x : Fin g × Fin 2} (hx : x.1.val ≠ 0) :
    velocity (fun u => F (s, t + u)) (FreeGroup.of x) = 0 := by
  have h : (fun u => (F (s, t + u)).holonomy (FreeGroup.of x)) =
      fun _ => (F (s, t)).holonomy (FreeGroup.of x) := by
    funext u
    simp only [← values_tuple, values, hF, twistTuple, if_neg hx]
  rw [velocity_eq (h ▸ hasDerivAt_const (0 : ℝ) _), zero_mul]

/-- The commutator of the values on the first handle. -/
theorem holonomy_commutator (hg : 0 < g) (h : Commute A.1 (suAd n (suExp Z) A).1)
    (hX : Commute X.1 (A - suAd n (suExp Z) A).1) (y : ℝ × ℝ) :
    (F y).holonomy ⁅handleA ⟨0, hg⟩, handleB ⟨0, hg⟩⁆ =
      (suExp (step 1 y.1 • (A - suAd n (suExp Z) A))).1 := by
  rw [← commutator_twistTuple (Y := Y) (i := ⟨0, hg⟩) rfl h hX y, ← hF]
  exact congrArg Subtype.val ((map_commutatorElement (FreeGroup.lift (tuple (F y))) _ _).trans (by
    simp [handleA, handleB]))

/-- **The pairing of Atiyah and Bott of the two coordinate fields** of the sphere. -/
theorem atiyahBottPairing_twistTuple (hg : 0 < g) (h : Commute A.1 (suAd n (suExp Z) A).1)
    (hX : Commute X.1 (A - suAd n (suExp Z) A).1) {s t : ℝ}
    (h1 : IsSmoothRepCurve fun u => F (s + u, t)) (h2 : IsSmoothRepCurve fun u => F (s, t + u)) :
    atiyahBottPairing (h1.velocityCocycle (ρ := F (s, t)) (by simp))
      (h2.velocityCocycle (ρ := F (s, t)) (by simp)) =
      deriv (step 1) s * suForm n (A - suAd n (suExp Z) A) X / (8 * π ^ 2) := by
  set L := A - suAd n (suExp Z) A
  set K := ⁅handleA (⟨0, hg⟩ : Fin g), handleB ⟨0, hg⟩⁆
  -- the variation of the commutator
  have e1 : velocity (fun u => F (s + u, t)) K = deriv (step 1) s • L.1 := by
    have e2 := hasDerivAt_suExp_smul L (t := 0) (HasDerivAt.comp_const_add s 0 (by
      rw [add_zero]
      exact ((contDiff_step 1).differentiable (by simp) s).hasDerivAt))
    rw [velocity_eq ((funext fun u => holonomy_commutator hF hg h hX (s + u, t)) ▸ e2),
      holonomy_commutator hF hg h hX, smul_mul_assoc, mul_assoc, su_mul_star, mul_one]
  have e2 : ∀ k, cocycleValue (h2.velocityCocycle (ρ := F (s, t)) (by simp))
      (FreeGroup.of (⟨0, hg⟩, k)) = (⟨X.1, X.2⟩ : skewTraceFree n) -
        adjointAction (F (s, t)) (FreeGroup.of (⟨0, hg⟩, k)) ⟨X.1, X.2⟩ := fun k =>
    Subtype.ext (velocity_twist hF (x := (⟨0, hg⟩, k)) rfl)
  -- it commutes with the commutator
  have e3 : (F (s, t)).holonomy K * L.1 = L.1 * (F (s, t)).holonomy K := by
    rw [holonomy_commutator hF hg h hX]
    exact ((Commute.refl L.1).smul_left _).exp_left
  have e4 : leftTranslated (adjointAction (F (s, t))) (cocycleValue
      (h1.velocityCocycle (ρ := F (s, t)) (by simp))) K = deriv (step 1) s • ⟨L.1, L.2⟩ := by
    refine Subtype.ext ?_
    change (F (s, t)).holonomy K⁻¹ * velocity (fun u => F (s + u, t)) K *
      star ((F (s, t)).holonomy K⁻¹) = deriv (step 1) s • L.1
    rw [e1, holonomy_inv, star_star, mul_smul_comm, smul_mul_assoc, mul_assoc, ← e3, ← mul_assoc,
      ← holonomy_inv, ← IrreducibleRep.holonomy_mul, inv_mul_cancel]
    simp [IrreducibleRep.holonomy]
  rw [atiyahBottPairing_twist hg _ _ ⟨X.1, X.2⟩ e2
    fun x hx => Subtype.ext (velocity_twist_eq_zero hF (x := x) fun h => hx (Fin.ext h)), e4,
    map_smul, LinearMap.smul_apply, suForm_apply]
  change -(1 / (8 * π ^ 2)) * (deriv (step 1) s * (Matrix.trace (L.1 * X.1)).re) = _
  ring

end FurtherNotions.PrequantumIntegrality
