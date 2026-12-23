/-
The family of all flat bundles with values in the special unitary group over marked surfaces.
-/
import Canon.Lemmas.FurtherProofs.LaszloGluing.Frame
import Canon.Lemmas.FurtherProofs.LaszloGluing.Independence
import Canon.Lemmas.FurtherProofs.LaszloGluing.MirrorFamily
import Canon.Lemmas.FurtherProofs.LaszloRoute.Basic

/-!
# The family of all flat bundles

The flat bundles with values in `SU(N)` over the conjugates of the curves of a smooth family of
markings form one family.  Its parameters are those of the marking and the values of the representation
at the generators.

## Main definitions

* `LaszloRoute.surfaceFactor`: the factors of automorphy.

## Main results

* `LaszloRoute.isFactorFamily_surfaceFactor`
-/

noncomputable section

open Set Filter Topology FurtherTheory.Faithful FlatConnection LowDimensionalTopology.TwistedHodge
open QuantumRep.SUn FurtherProofs.LaszloSection
open UpperHalfPlane (upperHalfPlaneSet)
open scoped MatrixGroups ContDiff Matrix.Norms.L2Operator

namespace LaszloRoute

variable {g N : ℕ} [NeZero N]

/-- The values of a representation are smooth functions of those at the generators. -/
theorem exists_contDiff_value (γ : RelatorGroup g) :
    ∃ F : (Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) → Matrix (Fin N) (Fin N) ℂ, ContDiff ℝ ∞ F ∧
      ∀ ρ : Rep g N, F ρ.value = (surfaceHom ρ γ).1 := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨fun _ => 1, contDiff_const, fun ρ => by simp⟩
  | of x =>
    exact ⟨fun e => e x, contDiff_apply _ _ x, fun ρ => congrArg Subtype.val (surfaceHom_of ρ x).symm⟩
  | inv_of x hx =>
    obtain ⟨F, hF, h⟩ := hx
    refine ⟨fun e => star (F e), (starL' ℝ : Matrix (Fin N) (Fin N) ℂ ≃L[ℝ] _).contDiff.comp hF,
      fun ρ => ?_⟩
    rw [map_inv, map_inv]
    exact congrArg star (h ρ)
  | mul v w hv hw =>
    obtain ⟨F, hF, hv⟩ := hv
    obtain ⟨G, hG, hw⟩ := hw
    refine ⟨fun e => F e * G e, hF.mul hG, fun ρ => ?_⟩
    rw [map_mul, map_mul]
    exact congrArg₂ _ (hv ρ) (hw ρ)

/-- The factor of automorphy of the flat bundle with given values at the generators. -/
def surfaceFactor {T : Type*} (γ : RelatorGroup g)
    (y : T × (Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ)) (_ : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  star ((exists_contDiff_value γ).choose y.2)

/-- The unitary representation of the surface group. -/
def unitaryHom (ρ : Rep g N) : RelatorGroup g →* Matrix.unitaryGroup (Fin N) ℂ :=
  (Submonoid.inclusion inf_le_left).comp (surfaceHom ρ)

/-- The factor of a representation. -/
theorem surfaceFactor_eq {T : Type*} (t : T) (ρ : Rep g N) :
    (fun γ => surfaceFactor γ (t, ρ.value)) = flatFactor (unitaryHom ρ) :=
  funext fun γ => funext fun _ => congrArg star ((exists_contDiff_value γ).choose_spec.2 ρ)

/-- The factor has values in the special unitary group. -/
theorem isFlat_surfaceFactor {T : Type*} (t : T) (ρ : Rep g N) :
    IsFlat fun γ => surfaceFactor γ (t, ρ.value) := fun γ =>
  ⟨((surfaceHom ρ γ)⁻¹).1, ((surfaceHom ρ γ)⁻¹).2, fun z _ =>
    congrFun (congrFun (surfaceFactor_eq t ρ) γ) z⟩

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {t₀ : T} {z : ℂ}

/-- **The family of all flat bundles** over the conjugate curves of a smooth family of markings. -/
theorem isFactorFamily_surfaceFactor (hg : 2 ≤ g) (hh : ∀ t, IsTeichmullerPoint (h t))
    (hs : ∀ x i k, ContDiffAt ℝ ∞ (fun t => (markedGenerator (h t) x).1 i k) t₀) (ρ₀ : Rep g N) :
    IsFactorFamily (univ ×ˢ range Rep.value) (t₀, ρ₀.value)
      (fun y : T × (Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) => mirrorHom (h y.1))
      (fun γ y => moebius (mirrorHom (h y.1) γ)) surfaceFactor where
  mem := ⟨mem_univ _, mem_range_self ρ₀⟩
  isProperCocompact := isProperCocompact_mirrorHom hg (hh t₀)
  continuousWithinAt γ i k := ((contDiffAt_mirrorHom hg hh hs γ i k).continuousAt.comp
    (f := fun y : T × (Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) => y.1) (x := (t₀, ρ₀.value))
    continuousAt_fst).continuousWithinAt
  contDiffAt_moebius γ z hz := (contDiffAt_moebius_mirrorHom hg hh hs γ hz).comp
    ((t₀, ρ₀.value), z) (f := fun y : (T × (Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ)) × ℂ =>
      (y.1.1, y.2)) (by fun_prop)
  contDiffAt_factor γ z _ := (starL' ℝ : Matrix (Fin N) (Fin N) ℂ ≃L[ℝ] _).contDiff.contDiffAt.comp _
    ((exists_contDiff_value γ).choose_spec.1.contDiffAt.comp ((t₀, ρ₀.value), z)
      (f := fun y : (T × (Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ)) × ℂ => y.1.2) (by fun_prop))
  eq_moebius _ _ _ _ _ := rfl
  isFactor := by
    rintro ⟨t, _⟩ ⟨-, ρ, rfl⟩
    exact (surfaceFactor_eq t ρ).symm ▸ isFactor_flatFactor _ _
  differentiableOn _ _ _ := differentiableOn_const _

end LaszloRoute

end
