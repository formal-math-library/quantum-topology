/-
Lengths of theta functions on spaces of unitary representations.
-/
import Canon.Goldman.RepresentationSpace
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Pairing
import Canon.Lemmas.Goldman.Symplectic.SmoothLocus
import Canon.Lemmas.Goldman.Symplectic.SurfaceGroupCocycle
import Canon.Lemmas.FurtherProofs.LaszloRoute.Basic
import Canon.Lemmas.FurtherProofs.LaszloSection.Periods
import Canon.Lemmas.FurtherProofs.LaszloTheta.SectionCovectors
import Canon.Lemmas.StatementNotions.ChernForm.TwistedDifferential

/-!
# Lengths of theta functions

A unitary representation `V` of a compact group turns a representation `φ` of a surface group into
a flat vector bundle.  For covectors `lam` the determinant of the equations on its sections with a
pole is a theta function of `φ`.

## Main definitions

* `ThetaMetric.rep`: the representation `V ∘ φ` as a point of the space of flat connections.
* `ThetaMetric.IsLengthAt`: the square of a length on a family of representations, for a metric
  whose curvature is a multiple of the pairing form.
* `ThetaMetric.IsPeriodRotation`: the complex structure of a space of classes, by periods.
* `ThetaMetric.IsThetaLength`: the squares of the lengths of the theta functions for a metric with
  given Chern form.
-/

noncomputable section

open FlatConnection Goldman LaszloRoute LaszloTheta QuantumRep.SUn StatementNotions
open UpperHalfPlane
open scoped Manifold ContDiff MatrixGroups Topology

namespace ThetaMetric

variable {g N : ℕ}

/-! ### Families of representations in `SU(N)` -/

/-- The value of a representation at a word in the generators, as a matrix. -/
def holonomy (ρ : Rep g N) (w : FreeGroup (Fin g × Fin 2)) : Matrix (Fin N) (Fin N) ℂ :=
  (FreeGroup.lift (fun x => ρ.1 (some x)) w).1

section Family

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The velocity of a family of representations at the parameter `t` in the direction `v`: to a
word it gives the derivative of the value times the inverse of the value. -/
def velocity (ρ : T → Rep g N) (t v : T) (w : FreeGroup (Fin g × Fin 2)) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of (fun i j => lineDeriv ℝ (fun s => holonomy (ρ s) w i j) t v) * star (holonomy (ρ t) w)

/-- The family of representations is smooth near `t`. -/
def IsSmoothFamilyAt (ρ : T → Rep g N) (t : T) : Prop :=
  ∀ᶠ s in 𝓝 t, ∀ x i j, ContDiffAt ℝ ∞ (fun s => (ρ s).value x i j) s

/-- The pairing of two cocycles on the relator, for the form `tr (X Y) / 8π²`. -/
def relatorPairing (c c' : FreeGroup (Fin g × Fin 2) → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  let P := fun l => FreeGroup.mk ((surfaceWord g).take l)
  1 / (16 * Real.pi ^ 2) * (∑ l ∈ Finset.range (surfaceWord g).length,
    Matrix.trace (c (P l) * c' (P (l + 1)) - c' (P l) * c (P (l + 1)))).re

theorem relatorPairing_eq {d : ZMod N} {ρ : IrreducibleRep g N d} (c c' : ρ.tangentCocycles) :
    relatorPairing c.1 c'.1 = atiyahBottPairing c c' := rfl

/-- The cocycle `c' - √-1 c` gives the periods of a holomorphic function: `c'` is the cocycle `c`
rotated by the complex structure of the conjugate of the curve of `h`. -/
def IsRotation (h : SurfaceGroupExtension g →* SL(2, ℝ)) (ρ : Rep g N)
    (c c' : FreeGroup (Fin g × Fin 2) → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∃ H, DifferentiableOn ℂ H upperHalfPlaneSet ∧ FurtherProofs.LaszloSection.HasPeriods h ρ.value
    (fun x => c' (FreeGroup.of x) - Complex.I • c (FreeGroup.of x)) H

/-- Along the family `ρ` the function `L` of representations is near `t` the square of a length, for
a metric whose connection form is `β`: it is complex linear, and its curvature at `t` is that of
level `k`. -/
structure IsLengthAt (h : SurfaceGroupExtension g →* SL(2, ℝ)) (k : ℕ) (L : Rep g N → ℝ)
    (ρ : T → Rep g N) (t : T) (β : T → T →L[ℝ] ℂ) : Prop where
  pos : ∀ᶠ s in 𝓝 t, 0 < L (ρ s)
  contDiffAt : ContDiffAt ℝ ∞ β t
  hasFDerivAt : ∀ᶠ s in 𝓝 t,
    HasFDerivAt (fun s => Real.log (L (ρ s))) (-2 • Complex.reCLM ∘L β s) s
  apply_rotation : ∀ᶠ s in 𝓝 t, ∀ u v,
    IsRotation h (ρ s) (velocity ρ s u) (velocity ρ s v) → β s v = Complex.I * β s u
  fderiv_sub : ∀ u v, fderiv ℝ β t u v - fderiv ℝ β t v u =
    4 * Real.pi * Complex.I * k * relatorPairing (velocity ρ t u) (velocity ρ t v)

end Family

/-! ### Representations in a compact group -/

/-- The generators of the surface group, in pairs. -/
def pairGenerator (g : ℕ) (x : Fin g × Fin 2) : SurfaceGroup g :=
  if x.2 = 0 then surfaceA g x.1 else surfaceB g x.1

/-- The relation between the generators. -/
theorem lift_pairGenerator_surfaceWord (g : ℕ) :
    FreeGroup.lift (pairGenerator g) (FreeGroup.mk (surfaceWord g)) = 1 := by
  rw [← FurtherTheory.Faithful.handleWord_self, FurtherTheory.Faithful.mk_handleWord le_rfl,
    map_commutatorPrefix, ← commutatorPrefix_surface]
  rfl

variable {π G : Type*} [Group π] [Group G]

/-- The representation `V ∘ φ` of the surface group in `SU(N)`. -/
def rep (V : G →* Matrix.specialUnitaryGroup (Fin N) ℂ) (e : π ≃* SurfaceGroup g) (φ : π →* G) :
    Rep g N :=
  ⟨fun o => o.elim 1 fun x => V (φ (e.symm (pairGenerator g x))), by
    have h0 : (specialUnitaryCentre N 0).1 = 1 := Subtype.ext (by simp [specialUnitaryCentre])
    refine ⟨?_, h0.symm⟩
    rintro r (rfl | ⟨x, rfl⟩)
    · have h1 : (FreeGroup.lift fun o : Option (Fin g × Fin 2) =>
          o.elim 1 fun x => V (φ (e.symm (pairGenerator g x)))).comp (FreeGroup.map some) =
          (V.comp (φ.comp e.symm.toMonoidHom)).comp (FreeGroup.lift (pairGenerator g)) :=
        FreeGroup.ext_hom _ _ fun x => by simp
      rw [map_mul, ← MonoidHom.comp_apply, h1, MonoidHom.comp_apply,
        lift_pairGenerator_surfaceWord]
      simp
    · simp⟩

/-- The covectors `lam` are independent on the functions with a pole: the theta function does not
vanish at the trivial representation. -/
def IsGoodCovector (h : SurfaceGroupExtension g →* SL(2, ℝ)) (n : ℕ) {q r : ℕ} (x : Fin q → ℍ)
    (lam : Fin q → Fin r → ℂ) : Prop :=
  (sectionEquations h (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) n x lam).ker = ⊥

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  [ChartedSpace E G] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {M : Type*}
  [TopologicalSpace M] [ChartedSpace F M] {U : Set (π →* G)}

variable (E) in
/-- The complex structure `J` of the manifold of classes, by periods: it rotates the velocities of
curves of representations. -/
def IsPeriodRotation (h : SurfaceGroupExtension g →* SL(2, ℝ)) (R : U → Rep g N) (p : U → M)
    (J : ∀ y : M, TangentSpace 𝓘(ℝ, F) y →L[ℝ] TangentSpace 𝓘(ℝ, F) y) : Prop :=
  ∀ a b : ℝ → U, a 0 = b 0 → IsSmoothCurve 𝓘(ℝ, E) (fun t => (a t).1) →
    IsSmoothCurve 𝓘(ℝ, E) (fun t => (b t).1) →
      J (p (a 0)) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (p ∘ a) 0 (1 : ℝ)) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (p ∘ b) 0 (1 : ℝ) →
      IsRotation h (R (a 0)) (velocity (R ∘ a) 0 1) (velocity (R ∘ b) 0 1)

variable [IsManifold 𝓘(ℝ, F) ∞ M]

/-- The functions `f lam` on the manifold of classes are the squares of the lengths of the theta
functions for a Hermitian metric with Chern form `w`, where the theta functions do not vanish. -/
structure IsThetaLength (h : SurfaceGroupExtension g →* SL(2, ℝ)) (n : ℕ) {q r : ℕ} (x : Fin q → ℍ)
    (R : U → Rep g N) (p : U → M)
    (J : ∀ y : M, TangentSpace 𝓘(ℝ, F) y →L[ℝ] TangentSpace 𝓘(ℝ, F) y)
    (w : (y : M) → TangentSpace 𝓘(ℝ, F) y [⋀^Fin 2]→L[ℝ] ℝ)
    (f : (Fin q → Fin r → ℂ) → M → ℝ) : Prop where
  eq_mul : ∀ {lam lam'}, IsGoodCovector (mirrorMarking h) n x lam →
    IsGoodCovector (mirrorMarking h) n x lam' → ∀ {φ},
      (sectionEquations (mirrorMarking h) (R φ).value n x lam).ker = ⊥ →
        ∀ {B : Module.End ℂ (Fin q → Fin N → ℂ)},
          B ∘ₗ sectionEquations (mirrorMarking h) (R φ).value n x lam =
            sectionEquations (mirrorMarking h) (R φ).value n x lam' →
              f lam' (p φ) = ‖LinearMap.det B‖ ^ 2 * f lam (p φ)
  eq_extDeriv : ∀ {lam}, IsGoodCovector (mirrorMarking h) n x lam → ∀ {φ},
    (sectionEquations (mirrorMarking h) (R φ).value n x lam).ker = ⊥ →
      0 < f lam (p φ) ∧ ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ (f lam) (p φ) ∧
        w (p φ) = (4 * Real.pi)⁻¹ • Manifold.extDeriv 𝓘(ℝ, F)
          (twistedDifferential J fun y => Real.log (f lam y)) (p φ)

end Manifold

end ThetaMetric
