/-
The loop of a representation is smooth and invertible.
-/
import Canon.Geometry.Manifold.FlatConnection.AtiyahBott
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.RelatorLoop

/-!
# Smoothness of the loop of a representation

The path of homomorphisms and the loop of block matrices of a representation depend smoothly on the
entries of the representation.  The loop is constant near its ends.

## Main results

* `FurtherTheory.Faithful.contDiffAt_pathRep`, `FurtherTheory.Faithful.contDiffAt_relatorLoop`: the
  path and the loop are smooth.
* `FurtherTheory.Faithful.pathRep_of_le`: the path at first.
* `FurtherTheory.Faithful.pathRep_relator`: its value at the relator in the end.
* `FurtherTheory.Faithful.relatorLoop_eq_one`: the loop near its ends.
-/

open FlatConnection QuantumRep.SUn Matrix
open scoped ContDiff Topology Real Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

/-- A family of matrices is smooth when its entries are. -/
theorem contDiffAt_matrix {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ν]
    [DecidableEq ν] {k : WithTop ℕ∞} {F : E → Matrix ν ν ℂ} {x : E}
    (h : ∀ i j, ContDiffAt ℝ k (fun y => F y i j) x) : ContDiffAt ℝ k F x := by
  let L : (ν → ν → ℂ) →L[ℝ] Matrix ν ν ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
  exact L.contDiff.contDiffAt.comp x (contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => h i j)

theorem contDiff_angle {g : ℕ} (y : Fin g × Fin 2) : ContDiff ℝ ∞ (angle y) := by
  unfold angle
  split_ifs
  · exact contDiff_const
  · exact contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem contDiff_lineProj (a b : Fin 2) : ContDiff ℝ ∞ fun α => lineProj α a b := by
  have hc : ContDiff ℝ ∞ fun α => (Real.cos α : ℂ) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_cos
  have hs : ContDiff ℝ ∞ fun α => (Real.sin α : ℂ) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_sin
  fin_cases a <;> fin_cases b
  · exact hc.pow 2
  · exact hc.mul hs
  · exact hc.mul hs
  · exact hs.pow 2

variable {g n : ℕ}

/-- The values of the path of homomorphisms at the generators are smooth. -/
theorem contDiff_letter (y : Fin g × Fin 2) :
    ContDiff ℝ ∞ fun z : (Fin g × Fin 2 → Fin n → Fin n → ℂ) × ℝ =>
      blockEmbed (lineProj (angle y z.2)) (Matrix.of (z.1 y)) :=
  contDiff_iff_contDiffAt.2 fun z => contDiffAt_matrix fun i j => by
    have h := fun a b => (((contDiff_lineProj a b).comp (contDiff_angle y)).comp
      (contDiff_snd (E := Fin g × Fin 2 → Fin n → Fin n → ℂ))).contDiffAt (x := z)
    simp only [blockEmbed, Matrix.add_apply, kroneckerMap_apply, Matrix.sub_apply]
    refine ContDiffAt.add (ContDiffAt.mul ?_ (h _ _))
      (contDiffAt_const.mul (contDiffAt_const.sub (h _ _)))
    simp only [Matrix.of_apply]
    fun_prop

/-- A homomorphism for which the values at `aᵢ` and `bᵢ` commute is trivial on the relator of a
surface group. -/
theorem map_surfaceWord {M : Type*} [Monoid M] (φ : FreeGroup (Fin g × Fin 2) →* M)
    (h : ∀ i, Commute (φ (FreeGroup.of (i, 0))) (φ (FreeGroup.of (i, 1)))) :
    φ (FreeGroup.mk (surfaceWord g)) = 1 := by
  have key : ∀ L : List (Fin g), φ (FreeGroup.mk (L.flatMap fun i =>
      [((i, (0 : Fin 2)), true), ((i, 1), true), ((i, 0), false), ((i, 1), false)])) = 1 := by
    intro L
    induction L with
    | nil => exact map_one φ
    | cons i L ih =>
      have e : FreeGroup.mk [((i, (0 : Fin 2)), true), ((i, 1), true), ((i, 0), false),
          ((i, 1), false)] = FreeGroup.of (i, 0) * FreeGroup.of (i, 1) *
            ((FreeGroup.of (i, 0))⁻¹ * (FreeGroup.of (i, 1))⁻¹) := rfl
      rw [List.flatMap_cons, ← FreeGroup.mul_mk, map_mul, ih, mul_one, e, map_mul, map_mul,
        (h i).eq, ← map_mul, ← map_mul, ← _root_.mul_inv_rev, mul_inv_cancel, map_one]
  exact key _

/-- The projections to the lines of the plane are idempotent. -/
theorem lineProj_mul_self (α : ℝ) : lineProj α * lineProj α = lineProj α := by
  have h := Complex.cos_sq_add_sin_sq α
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [lineProj, Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_cos, Complex.ofReal_sin,
      Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · linear_combination Complex.cos α ^ 2 * h
  · linear_combination Complex.cos α * Complex.sin α * h
  · linear_combination Complex.cos α * Complex.sin α * h
  · linear_combination Complex.sin α ^ 2 * h

/-- The block matrices of a projection, as a homomorphism. -/
def blockHom {p : Matrix (Fin 2) (Fin 2) ℂ} (hp : p * p = p) :
    Matrix (Fin n) (Fin n) ℂ →* Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ where
  toFun := blockEmbed p
  map_one' := by
    rw [blockEmbed, ← kronecker_add, add_sub_cancel, one_kronecker_one]
  map_mul' x y := by
    have h1 : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
    have h2 : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp, sub_self]
    have h3 : (1 - p) * (1 - p) = 1 - p := by rw [mul_sub, mul_one, h2, sub_zero]
    simp only [blockEmbed, add_mul, mul_add, ← mul_kronecker_mul, hp, h1, h2, h3, kronecker_zero,
      mul_one, one_mul, add_zero, zero_add]

variable {d : ZMod n} (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d))

/-- The block matrices of the values of a representation are invertible. -/
theorem isUnit_letter (α : ℝ) (y : Fin g × Fin 2) :
    IsUnit (blockEmbed (lineProj α) (Matrix.of (entries ρ y))) :=
  ((Group.isUnit (ρ.1 (some y))).map (specialUnitaryGroup (Fin n) ℂ).subtype).map
    (blockHom (lineProj_mul_self α))

/-- The values of the path of homomorphisms at the generators. -/
theorem pathRep_of (t : ℝ) (y : Fin g × Fin 2) : pathRep (entries ρ, t) (FreeGroup.of y) =
    blockEmbed (lineProj (angle y t)) (Matrix.of (entries ρ y)) :=
  liftUnits_of (a := fun y => blockEmbed (lineProj (angle y t)) (Matrix.of (entries ρ y)))
    (isUnit_letter ρ _ y)

/-- The path of homomorphisms is smooth near a representation. -/
theorem contDiffAt_pathRep (t : ℝ) (w : FreeGroup (Fin g × Fin 2)) :
    ContDiffAt ℝ ∞ (fun z => pathRep z w) (entries ρ, t) := by
  have h := fun y => (contDiff_letter (n := n) y).contDiffAt (x := (entries ρ, t))
  exact contDiffAt_liftUnits (fun y => ⟨h y, isUnit_letter ρ (angle y t) y⟩) w

/-- The path of homomorphisms at first. -/
theorem pathRep_of_le {t : ℝ} (ht : t ≤ 1 / 5) (w : FreeGroup (Fin g × Fin 2)) :
    pathRep (entries ρ, t) w =
      blockEmbed (lineProj 0) (FreeGroup.lift (fun x => ρ.1 (some x)) w).1 := by
  have h : ∀ y : Fin g × Fin 2, angle y t = 0 := fun y => by
    rw [angle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, ite_self]
  have e : pathRep (entries ρ, t) = liftUnits fun y => (blockHom (lineProj_mul_self 0)).comp
      (specialUnitaryGroup (Fin n) ℂ).subtype (ρ.1 (some y)) :=
    congrArg liftUnits (funext fun y => by rw [h]; rfl)
  rw [e, liftUnits_comp]
  rfl

/-- The path of homomorphisms is trivial on the relator in the end. -/
theorem pathRep_relator {t : ℝ} (ht : 2 / 5 ≤ t) :
    pathRep (entries ρ, t) (FreeGroup.mk (surfaceWord g)) = 1 := by
  refine map_surfaceWord _ fun i => ?_
  have h0 : angle (i, 0) t = 0 := if_pos rfl
  have h1 : angle (i, 1) t = π / 2 := by
    rw [angle, if_neg (by simp), Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  have e1 : lineProj 0 * lineProj (π / 2) = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [lineProj, Matrix.mul_apply, Fin.sum_univ_two]
  have e2 : lineProj (π / 2) * lineProj 0 = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [lineProj, Matrix.mul_apply, Fin.sum_univ_two]
  rw [pathRep_of, pathRep_of, h0, h1]
  simp only [commute_iff_eq, blockEmbed, add_mul, mul_add, ← mul_kronecker_mul, mul_sub, sub_mul,
    e1, e2, mul_one, one_mul, kronecker_zero, sub_zero, zero_add]
  rw [sub_right_comm]
  exact add_left_comm _ _ _

/-- The phase is constant at first. -/
theorem phase_of_le {t : ℝ} (ht : t ≤ 3 / 5) :
    phase d t = Complex.exp ((2 * π * d.val / n : ℝ) * Complex.I) := by
  rw [phase, Real.smoothTransition.zero_of_nonpos (by linarith)]
  simp

/-- The phase is one in the end. -/
theorem phase_of_ge {t : ℝ} (ht : 4 / 5 ≤ t) : phase d t = 1 := by
  rw [phase, Real.smoothTransition.one_of_one_le (by linarith)]
  simp

theorem contDiff_phase : ContDiff ℝ ∞ (phase d) :=
  ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
      contDiff_const))))).mul contDiff_const).cexp

/-- The block matrix of a scalar. -/
theorem blockEmbed_smul_one (p : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) :
    blockEmbed (n := n) p (c • 1) = c • (1 ⊗ₖ p) + 1 ⊗ₖ (1 - p) := by
  rw [blockEmbed, smul_kronecker]

/-- The loop of a representation is smooth. -/
theorem contDiffAt_relatorLoop (t : ℝ) : ContDiffAt ℝ ∞ (relatorLoop d) (entries ρ, t) := by
  have h : relatorLoop d = fun z => (phase d z.2 • (1 ⊗ₖ lineProj 0) + 1 ⊗ₖ (1 - lineProj 0)) *
      pathRep z (FreeGroup.mk (surfaceWord g))⁻¹ := funext fun z => by
    rw [relatorLoop, blockEmbed_smul_one]
  rw [h]
  exact ((((contDiff_phase (d := d)).comp contDiff_snd).smul contDiff_const).add
    contDiff_const).contDiffAt.mul (contDiffAt_pathRep ρ t _)

/-- The loop of a representation is invertible. -/
theorem isUnit_relatorLoop (z : (Fin g × Fin 2 → Fin n → Fin n → ℂ) × ℝ) :
    IsUnit (relatorLoop d z) := by
  refine IsUnit.mul ?_ ((Group.isUnit _).map (pathRep z))
  have h : IsUnit (phase d z.2 • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
    (isUnit_smul_iff (Units.mk0 (phase d z.2) (Complex.exp_ne_zero _)) _).2 isUnit_one
  exact h.map (blockHom (lineProj_mul_self 0))

/-- The loop of a representation is constant near its ends. -/
theorem relatorLoop_eq_one {t : ℝ} (ht : t ≤ 1 / 5 ∨ 4 / 5 ≤ t) :
    relatorLoop d (entries ρ, t) = 1 := by
  rcases ht with ht | ht
  · have h : (ρ.1 none)⁻¹ =
        (FreeGroup.lift fun x => ρ.1 (some x)) (FreeGroup.mk (surfaceWord g))⁻¹ := by
      rw [map_inv, centralHolonomyVariety.lift_relator ρ, ρ.2.2]
    have h' : phase d t • (1 : Matrix (Fin n) (Fin n) ℂ) = (ρ.1 none).1 := by
      rw [phase_of_le (by linarith), ρ.2.2]
      rfl
    rw [relatorLoop, pathRep_of_le ρ ht, ← h, h']
    refine (map_mul (blockHom (lineProj_mul_self 0)) _ _).symm.trans ?_
    rw [← Submonoid.coe_mul, mul_inv_cancel]
    exact map_one (blockHom (lineProj_mul_self 0))
  · have h := pathRep_relator ρ (t := t) (by linarith)
    have h' := map_inv_mul_map (pathRep (entries ρ, t)) (FreeGroup.mk (surfaceWord g))
    rw [h, mul_one] at h'
    rw [relatorLoop, phase_of_ge ht, one_smul, h', mul_one]
    exact map_one (blockHom (lineProj_mul_self 0))

end FurtherTheory.Faithful
