import Canon.Lemmas.FurtherTheory.StolzTeichner.OddCoordinates
import Canon.Lemmas.FurtherTheory.StolzTeichner.TurnedFamily

/-!
# Spinors on the super Euclidean plane

The odd functions on an open set of the super Euclidean plane are `F(z) θ`, with smooth functions
`F` of a complex variable.

## Main definitions

* `FurtherTheory.pointPlane`: the super Euclidean plane as a supermanifold.
* `FurtherTheory.planeOpens O`: its part over an open set `O` of complex numbers.
* `FurtherTheory.planeSpinor hF`: the function `F(z) θ` on it.

## Main results

* `FurtherTheory.exists_eq_planeSpinor`: all odd functions are of this form.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

open CSManifold
open Supermanifold (openImage)

/-- The point of the plane given by a complex number. -/
def ofComplex : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.reCLM.smulRight (EuclideanSpace.single 0 1) +
    Complex.imCLM.smulRight (EuclideanSpace.single 1 1)

/-- The open set of the plane given by an open set of complex numbers. -/
def fibreOpens (O : Opens ℂ) : Opens (EuclideanSpace ℝ (Fin 0) × ℂ) :=
  ⟨Prod.snd ⁻¹' O, O.2.preimage continuous_snd⟩

theorem mapsTo_snd_fibreOpens (O : Opens ℂ) :
    MapsTo Prod.snd (fibreOpens O : Set (EuclideanSpace ℝ (Fin 0) × ℂ)) O := fun _ h => h

theorem ofComplex_splitPlane (x : EuclideanSpace ℝ (Fin (0 + 2))) :
    ofComplex (splitPlane 0 x).2 = x := by
  ext i
  fin_cases i
  · simp [ofComplex, splitPlane]
  · simp [ofComplex, splitPlane]

theorem ofComplex_mem {O : Opens ℂ} (w : O) : ofComplex w.1 ∈ joinOpens (fibreOpens O) := by
  change (splitPlane 0 (ofComplex w.1)).2 ∈ O
  have : (splitPlane 0 (ofComplex w.1)).2 = w := by
    apply Complex.ext
    · simp [ofComplex, splitPlane]
    · simp [ofComplex, splitPlane]
  rw [this]
  exact w.2

theorem fst_mem_top {D : Opens (EuclideanSpace ℝ (Fin 0) × ℂ)} (x : EuclideanSpace ℝ (Fin 0) × ℂ)
    (_ : x ∈ D) : x.1 ∈ (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) :=
  trivial

section Line

theorem exists_eq_algebraMap_add (x : ExteriorAlgebra ℂ (Fin 1 → ℂ)) : ∃ a b : ℂ,
    x = algebraMap ℂ _ a + b • ExteriorAlgebra.ι ℂ (Pi.single 0 1) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => exact ⟨r, 0, by rw [zero_smul, add_zero]⟩
  | ι v =>
    refine ⟨0, v 0, ?_⟩
    rw [map_zero, zero_add, ← map_smul]
    exact congrArg _ (funext fun i => by simp [Subsingleton.elim i 0])
  | mul x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨a', b', rfl⟩ := hy
    refine ⟨a * a', b * a' + a * b', ?_⟩
    simp only [add_mul, mul_add, smul_mul_smul_comm, ExteriorAlgebra.ι_sq_zero, smul_zero,
      Algebra.algebraMap_eq_smul_one, one_mul, mul_one, add_zero, add_smul, add_assoc]
  | add x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨a', b', rfl⟩ := hy
    exact ⟨a + a', b + b', by rw [map_add, add_smul, add_add_add_comm]⟩

/-- The coefficient of the generator in the exterior algebra of a line. -/
def lineCoeff : ExteriorAlgebra ℂ (Fin 1 → ℂ) →ₗ[ℂ] ℂ :=
  (LinearMap.proj (φ := fun _ : Fin 1 => ℂ) 0).comp ExteriorAlgebra.ιInv

theorem lineCoeff_apply (a b : ℂ) : lineCoeff (algebraMap ℂ _ a +
    b • ExteriorAlgebra.ι ℂ (Pi.single 0 1)) = b := by
  have h : ExteriorAlgebra.ιInv (algebraMap ℂ (ExteriorAlgebra ℂ (Fin 1 → ℂ)) a) = 0 := by
    simp only [ExteriorAlgebra.ιInv, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.commutes]
    rfl
  rw [lineCoeff, LinearMap.comp_apply, map_add, map_smul, h, ExteriorAlgebra.ι_leftInverse,
    zero_add, LinearMap.proj_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]

theorem lineCoeff_smul (b : ℂ) :
    lineCoeff (b • ExteriorAlgebra.ι ℂ (Pi.single 0 1)) = b := by
  have h := lineCoeff_apply 0 b
  rwa [map_zero, zero_add] at h

theorem eq_smul_of_involute {x : ExteriorAlgebra ℂ (Fin 1 → ℂ)}
    (hx : CliffordAlgebra.involute x = -x) :
    x = lineCoeff x • ExteriorAlgebra.ι ℂ (Pi.single 0 1) := by
  obtain ⟨a, b, rfl⟩ := exists_eq_algebraMap_add x
  rw [map_add, map_smul, AlgHom.commutes, CliffordAlgebra.involute_ι, neg_add, smul_neg] at hx
  rw [lineCoeff_apply, eq_zero_of_eq_neg (add_right_cancel hx), zero_add]

theorem lineCoeff_mul (x : ExteriorAlgebra ℂ (Fin 1 → ℂ)) :
    lineCoeff (x * ExteriorAlgebra.ι ℂ (Pi.single 0 1)) = ExteriorAlgebra.algebraMapInv x := by
  obtain ⟨a, b, rfl⟩ := exists_eq_algebraMap_add x
  rw [add_mul, smul_mul_assoc, ExteriorAlgebra.ι_sq_zero, smul_zero, add_zero, ← Algebra.smul_def,
    lineCoeff_smul, map_add, map_smul, ExteriorAlgebra.algebraMap_leftInverse]
  simp [ExteriorAlgebra.algebraMapInv]

end Line

namespace CSManifold

variable {p : ℕ} {W₀ : Opens (EuclideanSpace ℝ (Fin p))}

/-- A function that is a multiple of the odd coordinate has as coefficient the value of the
factor. -/
theorem lineCoeff_of_restrict_eq {U W : Opens (superDomain p 1 W₀).space}
    {a : (superDomain p 1 W₀).functions U} {h : W ≤ U} {f : (superDomain p 1 W₀).functions W}
    (e : (superDomain p 1 W₀).restrict h a = f * (superDomain p 1 W₀).restrict le_top (oddCoord 0))
    {x : W₀} (hx : x ∈ W) {c : ℂ} (hf : (superDomain p 1 W₀).HasValue f x c) :
    lineCoeff (a.1 ⟨x.1, x, h hx, rfl⟩) = c :=
  (congrArg lineCoeff (congrFun (congrArg Subtype.val e) ⟨x.1, x, hx, rfl⟩)).trans
    ((lineCoeff_mul _).trans ((hasValue_superDomain_iff hx).1 hf))

end CSManifold

/-- The super Euclidean plane. -/
abbrev pointPlane : CSManifold.{0} := wholePlane 0 (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))

/-- The part of the plane over an open set of complex numbers. -/
def planeOpens (O : Opens ℂ) : Opens pointPlane.space :=
  pairOpens 0 (wholeOpens ⊤) (fibreOpens O)

/-- The spinor `F(z) θ` on the part of the plane over `O`. -/
def planeSpinor {O : Opens ℂ} {F : ℂ → ℂ} (hF : ContDiffOn ℝ ∞ F O) :
    pointPlane.functions (planeOpens O) :=
  planeFunction 0 (wholeOpens ⊤) (U := fibreOpens O) (F := fun x => F x.2)
    (hF.comp contDiff_snd.contDiffOn (mapsTo_snd_fibreOpens O)) *
      pointPlane.restrict le_top (oddCoord 0)

theorem planeSpinor_apply {O : Opens ℂ} {F : ℂ → ℂ} (hF : ContDiffOn ℝ ∞ F O)
    (x : openImage (planeOpens O)) :
    (planeSpinor hF).1 x = F (splitPlane 0 x.1).2 • ExteriorAlgebra.ι ℂ (Pi.single 0 1) :=
  (Algebra.smul_def (F (splitPlane 0 x.1).2)
    (ExteriorAlgebra.ι ℂ (Pi.single 0 1 : Fin 1 → ℂ))).symm

theorem parity_planeSpinor {O : Opens ℂ} {F : ℂ → ℂ} (hF : ContDiffOn ℝ ∞ F O) :
    (pointPlane.functions (planeOpens O)).parity (planeSpinor hF) = -planeSpinor hF := by
  refine Subtype.ext (funext fun x => (congrArg CliffordAlgebra.involute
    (planeSpinor_apply hF x)).trans (Eq.trans ?_ (congrArg (-·) (planeSpinor_apply hF x)).symm))
  rw [map_smul, CliffordAlgebra.involute_ι, smul_neg]

theorem splitPlane_ofComplex (w : ℂ) : (splitPlane 0 (ofComplex w)).2 = w := by
  apply Complex.ext <;> simp [ofComplex, splitPlane]

/-- The odd functions on the plane are the spinors. -/
theorem exists_eq_planeSpinor {O : Opens ℂ} {a : pointPlane.functions (planeOpens O)}
    (ha : (pointPlane.functions (planeOpens O)).parity a = -a) :
    ∃ (F : ℂ → ℂ) (hF : ContDiffOn ℝ ∞ F O), a = planeSpinor hF := by
  have h : ContDiffOn ℝ ∞ (fun w => extendZero (applyForm lineCoeff a).1 (ofComplex w)) O :=
    fun w hw => ((contDiffAt_extendZero (applyForm lineCoeff a)
      ⟨ofComplex w, ⟨ofComplex w, trivial⟩, ofComplex_mem ⟨w, hw⟩, rfl⟩).comp w
        ofComplex.contDiff.contDiffAt).contDiffWithinAt
  refine ⟨_, h, Subtype.ext (funext fun x => ?_)⟩
  rw [planeSpinor_apply, ofComplex_splitPlane, extendZero_apply]
  exact eq_smul_of_involute (congrFun (congrArg Subtype.val ha) x)

end FurtherTheory

end
