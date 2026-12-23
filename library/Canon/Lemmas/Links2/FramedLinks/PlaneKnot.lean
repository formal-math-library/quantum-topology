/-
Framings of knots in a plane of three-space.
-/
import Canon.Published2.FramedLinks.NormalFraming
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Framings of knots in a plane of three-space

A knot in a horizontal plane is framed by any constant vector that is not horizontal.
-/

namespace Published2.FramedLinks

open scoped Manifold ContDiff
open Real

/-- Three-space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {K : Knot.Link 𝓘(ℝ, Space) Space 1} {ν : ℝ → TangentBundle 𝓘(ℝ, Space) Space}

/-- The field with the constant vector `v` along the curve `c` of three-space. -/
def constField (v : Space) (c : ℝ → Space) (t : ℝ) : TangentBundle 𝓘(ℝ, Space) Space := ⟨c t, v⟩

/-- The vectors of a field along a curve of three-space. -/
def vectors (ν : ℝ → TangentBundle 𝓘(ℝ, Space) Space) (t : ℝ) : Space := (ν t).2

/-- A field frames a knot of three-space exactly when it sits over the knot and its vectors are
smooth, periodic and nowhere tangent. -/
theorem isNormalFraming_iff_vectors : (IsNormalFraming K fun _ => ν) ↔ (∀ t, (ν t).proj = K 0 t) ∧
    ContDiff ℝ ∞ (vectors ν) ∧ (∀ t, vectors ν (t + 2 * π) = vectors ν t) ∧
      ∀ t, LinearIndependent ℝ ![deriv (K 0) t, vectors ν t] := by
  have hsm : ContMDiff 𝓘(ℝ) 𝓘(ℝ, Space).tangent ∞ ν ↔
      ContDiff ℝ ∞ (fun t => (ν t).proj) ∧ ContDiff ℝ ∞ (vectors ν) := by
    have h : ∀ t, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, Space).tangent ∞ ν t ↔
        ContDiffAt ℝ ∞ (fun t => (ν t).proj) t ∧ ContDiffAt ℝ ∞ (vectors ν) t := fun t => by
      rw [Bundle.contMDiffAt_totalSpace]
      simp only [TangentSpace, trivializationAt_model_space_apply, contMDiffAt_iff_contDiffAt]
      exact and_congr Iff.rfl (contMDiffAt_iff_contDiffAt (f := vectors ν))
    simp only [ContMDiff, h, forall_and, contDiff_iff_contDiffAt]
  have hd : ∀ t, (mfderiv 𝓘(ℝ) 𝓘(ℝ, Space) (K 0) t (1 : ℝ) : Space) = deriv (K 0) t := fun t => by
    rw [mfderiv_eq_fderiv]
    rfl
  have hp : (∀ t, (ν t).proj = K 0 t) → (Function.Periodic ν (2 * π) ↔
      ∀ t, vectors ν (t + 2 * π) = vectors ν t) := fun h =>
    ⟨fun h' t => congrArg (fun x : TangentBundle 𝓘(ℝ, Space) Space => (x.2 : Space)) (h' t),
      fun h' t => Bundle.TotalSpace.ext ((h _).trans ((K.periodic 0 t).trans (h t).symm))
        (heq_of_eq (h' t))⟩
  refine ⟨fun h => ?_, fun ⟨h1, h2, h3, h4⟩ i => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h 0
    exact ⟨h3, (hsm.1 h2).2, (hp h3).1 h1, fun t => hd t ▸ h4 t⟩
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    refine ⟨(hp h1).2 h3, hsm.2 ⟨?_, h2⟩, h1, fun t => ?_⟩
    · rw [funext h1]
      exact K.contDiff 0
    · have := h4 t
      rw [← hd t] at this
      exact this

/-- A knot in a horizontal plane is framed by a constant vector that is not horizontal. -/
theorem isNormalFraming_constField (hK : ∀ t, K 0 t 2 = 0) {v : Space} (hv : v 2 ≠ 0) :
    IsNormalFraming K fun _ => constField v (K 0) := by
  refine isNormalFraming_iff_vectors.2 ⟨fun _ => rfl, contDiff_const, fun _ => rfl, fun t => ?_⟩
  have h2 : deriv (K 0) t 2 = 0 := by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      ((K.contDiff 0).differentiable (by simp) t).hasDerivAt)
    have h0 : (⇑(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) ∘ K 0) = fun _ => 0 := funext hK
    rw [h0] at h
    exact h.unique (hasDerivAt_const t 0)
  rw [LinearIndependent.pair_iff]
  intro x y (hxy : x • deriv (K 0) t + y • v = 0)
  have hy : y = 0 := by
    have := congrArg (fun w : Space => w 2) hxy
    simpa [h2, hv] using this
  subst hy
  simpa [K.deriv_ne_zero 0 t] using hxy

/-- The tangent vectors of a map into a horizontal plane are horizontal. -/
theorem tangentMap_apply_two {b : ℝ × ℝ → Space} (hb : ContDiff ℝ ∞ b) (hb2 : ∀ p, b p 2 = 0)
    (x : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :
    EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
      (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Space) b x).2 = 0 := by
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp x.proj
    (hb.differentiable (by simp) x.proj).hasFDerivAt)
  have h0 : (⇑(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) ∘ b) = fun _ => 0 := funext hb2
  rw [h0] at h
  have h1 := h.unique (hasFDerivAt_const (0 : ℝ) x.proj)
  have h2 := congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A x.2) h1
  simp only [tangentMap, mfderiv_eq_fderiv]
  exact h2

end Published2.FramedLinks
