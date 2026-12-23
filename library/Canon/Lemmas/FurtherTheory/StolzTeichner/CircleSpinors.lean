import Canon.Lemmas.FurtherTheory.StolzTeichner.Coefficients
import Canon.Lemmas.FurtherTheory.StolzTeichner.Cylinder

/-!
# Harmonic spinors on the cylinder

On the cylinder of circumference one with the periodic spin structure the spinors `exp (2πik z̄) θ`
are harmonic.  Their restrictions to the core are the spinors `exp (2πikx) θ` on the circle.

## Main definitions

* `FurtherTheory.SuperCylinder.harmonicMode V q k`: the spinor `exp (2πik z̄) θ`.
* `FurtherTheory.SuperCylinder.mode V q k`: the spinor `exp (2πikx) θ` on the circle.

## Main results

* `FurtherTheory.SuperCylinder.harmonicMode_mem`: the first are harmonic.
-/

open TopologicalSpace Set
open scoped ContDiff Topology ComplexConjugate

noncomputable section

universe u

namespace FurtherTheory

open CSManifold Supermanifold

namespace SuperCylinder

theorem wind_int_mul_conj (k : ℤ) (z : ℂ) : wind (k * conj z) = conj (wind z) ^ (-k) := by
  rw [wind, wind, ← Complex.exp_conj, ← Complex.exp_int_mul]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  push_cast
  ring

theorem hasDerivAt_wind_int_mul (k : ℤ) (u : ℂ) :
    HasDerivAt (fun u => wind (k * u)) (wind (k * u) * (2 * Real.pi * Complex.I * k)) u := by
  have := (((hasDerivAt_id u).const_mul (k : ℂ)).const_mul (2 * Real.pi * Complex.I)).cexp
  rwa [mul_one] at this

variable {p : ℕ} (V : Opens (EuclideanSpace ℝ (Fin p))) (q : ℕ)

/-- The function `exp (2πik z̄)` on the cylinder. -/
def conjMode (k : ℤ) : (planeDomain q (cylinderOpens V)).functions ⊤ :=
  ofSmooth (q + 1) ⟨fun x : openImage (⊤ : Opens (joinOpens (cylinderOpens V))) =>
    conj (splitPlane p x.1).2 ^ (-k), mem_smoothFunctions
      (F := fun x => conj (splitPlane p x).2 ^ (-k)) fun x hx =>
        (analyticAt_id.zpow ((map_ne_zero (starRingEnd ℂ)).2
          (mem_openImage ⟨x, hx⟩).1.2)).contDiffAt.comp x
            (Complex.conjCLE.contDiff.comp (splitPlane p).contDiff.snd).contDiffAt⟩

variable {V} in
theorem hasValue_conjMode (k : ℤ) (y : joinOpens (cylinderOpens V)) :
    (planeDomain q (cylinderOpens V)).HasValue (conjMode V q k) y
      (conj (splitPlane p y.1).2 ^ (-k)) :=
  hasValue_ofSmooth (U := ⊤) _ y trivial

/-- The spinor `exp (2πik z̄) θ` on the cylinder. -/
def harmonicMode (k : ℤ) : (planeDomain q (cylinderOpens V)).functions ⊤ :=
  conjMode V q k * oddCoord (Fin.last q)

theorem parity_harmonicMode (k : ℤ) : ((planeDomain q (cylinderOpens V)).functions ⊤).parity
    (harmonicMode V q k) = -harmonicMode V q k := by
  have h : ((planeDomain q (cylinderOpens V)).functions ⊤).parity (conjMode V q k) =
      conjMode V q k :=
    Subtype.ext (funext fun _ => AlgHom.commutes CliffordAlgebra.involute _)
  rw [harmonicMode, map_mul, h, parity_oddCoord, mul_neg]

/-- The spinors `exp (2πik z̄) θ` are harmonic. -/
theorem harmonicMode_mem (k : ℤ) : harmonicMode V q k ∈ harmonicSpinors (cylinderFamily V q) ⊤ := by
  refine ⟨parity_harmonicMode V q k, ?_⟩
  rintro _ ⟨a, rfl⟩ x hx -
  refine ⟨fun z => wind (k * conj z), ?_⟩
  filter_upwards [(branchChart V q a).domain.2.mem_nhds hx] with y hy
  refine ⟨_, _, hasValue_planeFunction (contDiffOn_branch a) y hy, ?_,
    ((hasDerivAt_wind_int_mul k _).hasFDerivAt.restrictScalars ℝ).comp _
      Complex.conjCLE.hasFDerivAt, dirac_eq_zero_iff_apply.2 (by simp [← mul_assoc])⟩
  rw [wind_int_mul_conj, wind_branch a (branchOpens_le a hy).2]
  exact ⟨(branchChart V q a).domain, le_top, le_rfl,
    (planeDomain q (cylinderOpens V)).restrict le_top (conjMode V q k), hy,
    (hasValue_conjMode q k y).restrict _ hy, map_mul _ _ _⟩

/-- The spinor `exp (2πikx) θ` on the core of the circle. -/
def mode (k : ℤ) : (circle V q).core.oddFunctions ⊤ :=
  ⟨(circle V q).incl.onGlobal (harmonicMode V q k),
    ((circle V q).incl.onGlobal.map_parity _).symm.trans ((congrArg
      (circle V q).incl.onGlobal.toAlgHom (parity_harmonicMode V q k)).trans (map_neg _ _))⟩

end SuperCylinder

end FurtherTheory

end
