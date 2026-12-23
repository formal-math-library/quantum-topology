/-
The box of a crossing as coordinates.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Joined
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Detour.Coordinates

/-!
# The box of a crossing

In the coordinates of the tube of a circle the box of a crossing is embedded, and a point of the
plane of the crossing off the origin lies off the circle.

## Main definitions

* `HandleCalculus.stripModel`: the box in the coordinates of the model of a detour.

## Main results

* `HandleCalculus.contMDiff_stripModel`, `HandleCalculus.injective_mfderiv_stripModel`,
  `HandleCalculus.injOn_stripModel`
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace HandleCalculus

open Cerf

private abbrev Model := (ℝ × ℝ) × ℝ

variable {N : Type*}

/-- The box of a crossing at `θ₀` on the tube `K`, in the coordinates of the model. -/
def stripModel (K : ℝ × ℂ → N) (θ₀ ε : ℝ) (c : ℂ) (s : ℂ → ℂ) (p : Model) : N :=
  stripMap K θ₀ ε c s (Detour.planeModel p)

/-- The box of the model. -/
def stripCube : Set Model := {p | |p.1.1| < 8 ∧ |p.1.2| < 8 ∧ |p.2| < 1}

/-- The box of the model is open. -/
theorem isOpen_stripCube : IsOpen stripCube :=
  (isOpen_lt (continuous_fst.fst.abs) continuous_const).inter
    ((isOpen_lt (continuous_fst.snd.abs) continuous_const).inter
      (isOpen_lt (continuous_snd.abs) continuous_const))

/-- The box of the model is the box of a crossing. -/
theorem planeModel_mem_stripBox {p : Model} (hp : p ∈ stripCube) :
    Detour.planeModel p ∈ stripBox := by
  rw [Detour.planeModel_apply]
  exact hp

variable {θ₀ ε : ℝ} {c : ℂ} {s : ℂ → ℂ}

/-- The box is the tube after an affine map. -/
theorem exists_stripModel_eq (hc : c ≠ 0) (hε : ε ≠ 0) (hs : s = id ∨ s = starRingEnd ℂ) :
    ∃ A : Model →L[ℝ] ℝ × ℂ, Injective A ∧
      ∀ (K : ℝ × ℂ → N) (p : Model), stripModel K θ₀ ε c s p = K ((θ₀, 0) + A p) := by
  obtain ⟨S, hS⟩ : ∃ S : ℂ ≃L[ℝ] ℂ, ∀ z, S z = c * s z := by
    rcases hs with rfl | rfl
    · exact ⟨ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 c hc), fun z => rfl⟩
    · exact ⟨Complex.conjCLE.trans (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 c hc)),
        fun z => rfl⟩
  refine ⟨((ε • ContinuousLinearMap.snd ℝ ℂ ℝ).prod ((S : ℂ →L[ℝ] ℂ).comp
    (ContinuousLinearMap.fst ℝ ℂ ℝ))).comp (Detour.planeModel : Model →L[ℝ] ℂ × ℝ),
    fun p q e => Detour.planeModel.injective ?_, fun K p => ?_⟩
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] at e
    exact Prod.ext (S.injective (congrArg Prod.snd e :))
      (mul_left_cancel₀ hε (congrArg Prod.fst e :))
  · simp [stripModel, stripMap, hS, smul_eq_mul]

variable [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {k : ℕ} {τ : Fin k → ℝ × ℂ → N}

omit [IsManifold (𝓡 3) ∞ N] in
/-- The box is smooth. -/
theorem contMDiff_stripModel (hτ : IsTubes τ) (hc : c ≠ 0) (hε : ε ≠ 0)
    (hs : s = id ∨ s = starRingEnd ℂ) (a : Fin k) :
    ContMDiff 𝓘(ℝ, Model) (𝓡 3) ∞ (stripModel (τ a) θ₀ ε c s) := by
  obtain ⟨A, -, hA⟩ := exists_stripModel_eq (N := N) (θ₀ := θ₀) hc hε hs
  rw [funext (hA (τ a))]
  refine ContMDiff.comp (I' := 𝓘(ℝ, ℝ × ℂ)) ?_ (contDiff_const.add A.contDiff).contMDiff
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact hτ.contMDiff a

omit [IsManifold (𝓡 3) ∞ N] in
/-- The box is immersed. -/
theorem injective_mfderiv_stripModel (hτ : IsTubes τ) (hc : c ≠ 0) (hε : ε ≠ 0)
    (hs : s = id ∨ s = starRingEnd ℂ) (a : Fin k) (p : Model) :
    Injective (mfderiv 𝓘(ℝ, Model) (𝓡 3) (stripModel (τ a) θ₀ ε c s) p) := by
  obtain ⟨A, hAi, hA⟩ := exists_stripModel_eq (N := N) (θ₀ := θ₀) hc hε hs
  have hK : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ a) ((θ₀, 0) + A p) ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ a) ((θ₀, 0) + A p)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact ⟨(hτ.contMDiff a).mdifferentiableAt (by simp), (hτ.mfderiv_bijective a _).1⟩
  have hd : HasMFDerivAt 𝓘(ℝ, Model) 𝓘(ℝ, ℝ × ℂ) (fun p => ((θ₀, 0) + A p : ℝ × ℂ)) p A :=
    (A.hasFDerivAt.const_add _).hasMFDerivAt
  rw [funext (hA (τ a)), show (fun p => τ a ((θ₀, 0) + A p)) = τ a ∘ fun p => (θ₀, 0) + A p from rfl,
    mfderiv_comp p hK.1 hd.mdifferentiableAt, hd.mfderiv]
  exact hK.2.comp hAi

omit [IsManifold (𝓡 3) ∞ N] in
/-- The box is embedded. -/
theorem injOn_stripModel (hτ : IsTubes τ) (hc : c ≠ 0) (hε : ε ≠ 0) (hε1 : |ε| ≤ 1)
    (hs : s = id ∨ s = starRingEnd ℂ) (a : Fin k) :
    InjOn (stripModel (τ a) θ₀ ε c s) stripCube := fun p hp q hq e => by
  simp only [stripModel, Detour.planeModel_apply, stripMap] at e
  obtain ⟨-, hw, n, hn⟩ := hτ.injective _ _ _ _ _ _ e
  have hsi : Injective s := by
    rcases hs with rfl | rfl
    exacts [injective_id, (starRingEnd ℂ).injective]
  have hz := hsi (mul_left_cancel₀ hc hw)
  have hb : |ε * (p.2 - q.2)| < 2 := by
    rw [abs_mul]
    nlinarith [abs_sub p.2 q.2, hp.2.2, hq.2.2, abs_nonneg ε, abs_nonneg (p.2 - q.2)]
  have hn' : ε * (p.2 - q.2) = n * (2 * π) := by linarith
  have hn0 : n = 0 := by
    by_contra h
    rw [hn', abs_mul, abs_of_pos two_pi_pos] at hb
    have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h
    nlinarith [pi_gt_three]
  rw [hn0, Int.cast_zero, zero_mul, mul_eq_zero] at hn'
  refine Prod.ext (Prod.ext (congrArg Complex.re hz :) (congrArg Complex.im hz :)) ?_
  linarith [hn'.resolve_left hε]

end HandleCalculus

end
