import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Other.Proofs.Manifold.ChernSimons
import Canon.Published2.LocalParametrisation

/-!
# Positive parametrisations of a three-manifold

In the proofs the coordinates of a positive parametrisation of an oriented three-manifold are the
triples of real numbers, with the maximum norm, and the coordinate vectors go to positive frames.
Officially the coordinates are the points of Euclidean space, of any dimension, and the
parametrisation preserves the orientation. In dimension three this is the same notion.

## Main result

* `Published2.Links.LocalParametrisation.isPositiveParametrisation_iff`
-/

open Module Canon
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.LocalParametrisation

/-- A linear map preserves orientations exactly when it sends one positive basis to a positive
frame. -/
private theorem preservesOrientation_iff {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ E] {A : E →ₗ[ℝ] F}
    {o' : _root_.Orientation ℝ F (Fin (finrank ℝ F))} (b : Basis (Fin (finrank ℝ E)) ℝ E) :
    PreservesOrientation A b.orientation o' ↔
      ∃ h : finrank ℝ F = finrank ℝ E, IsPositiveFrame o' (frameMap A h b) := by
  have key (h : finrank ℝ F = finrank ℝ E) :
      PreservesOrientation A b.orientation o' ↔ IsPositiveFrame o' (frameMap A h b) := by
    induction o' using Module.Ray.ind with | h g hg =>
    rw [Basis.orientation, preservesOrientation_rayOfNeZero_iff _ _ h b, Basis.det_self, one_mul,
      isPositiveFrame_rayOfNeZero]
  exact ⟨fun hA => ⟨hA.finrank_eq, (key _).1 hA⟩, fun ⟨h, hb⟩ => (key h).2 hb⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A differentiable map preserves the orientation at a point exactly when the coordinate vectors go
to a positive frame. -/
private theorem preservesAt_iff {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} {t : Fin 3 → ℝ}
    (hφ : MDifferentiableAt (𝓡 3) I φ (WithLp.toLp 2 t)) :
    (Manifold.Orientation.euclidean 3).PreservesAt o φ (WithLp.toLp 2 t) ↔
      ∃ h : finrank ℝ E = 3, IsPositiveFrame (o.toOther.orient (φ (WithLp.toLp 2 t)))
        fun k => mfderiv 𝓘(ℝ, Fin 3 → ℝ) I (fun t => φ (WithLp.toLp 2 t)) t
          (coordinateVector (Fin.cast h k)) := by
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr h3.symm)
  have hb : (Manifold.Orientation.euclidean 3).toFun (WithLp.toLp 2 t) = b.orientation :=
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation_reindex _).symm
  have hL : mfderiv 𝓘(ℝ, Fin 3 → ℝ) I (fun t => φ (WithLp.toLp 2 t)) t =
      (mfderiv (𝓡 3) I φ (WithLp.toLp 2 t)).comp
        ((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    have h1 := (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt (x := t)
    exact (HasMFDerivAt.comp t (g := φ) hφ.hasMFDerivAt h1.hasMFDerivAt).mfderiv
  rw [Manifold.Orientation.preservesAt_iff_other, hb]
  have hf (h : finrank ℝ E = 3) (h' : finrank ℝ E = finrank ℝ (EuclideanSpace ℝ (Fin 3))) :
      (fun k => mfderiv 𝓘(ℝ, Fin 3 → ℝ) I (fun t => φ (WithLp.toLp 2 t)) t
        (coordinateVector (Fin.cast h k))) =
      frameMap (differential (𝓡 3) I φ (WithLp.toLp 2 t)).toLinearMap h' b := by
    refine funext fun k => (DFunLike.congr_fun hL _).trans ?_
    refine congrArg (mfderiv (𝓡 3) I φ (WithLp.toLp 2 t)) ?_
    simp [b]
    rfl
  exact (preservesOrientation_iff b).trans ⟨fun ⟨h, h1⟩ => ⟨h.trans h3, hf (h.trans h3) h ▸ h1⟩,
    fun ⟨h, h1⟩ => ⟨h.trans h3.symm, hf h (h.trans h3.symm) ▸ h1⟩⟩

/-- **The positive parametrisations of a three-manifold agree**, for every orientation and every
subset `U` of the coordinate space. -/
theorem isPositiveParametrisation_iff {o : Manifold.Orientation I M}
    {U : Set (EuclideanSpace ℝ (Fin 3))} {φ : EuclideanSpace ℝ (Fin 3) → M} :
    IsPositiveParametrisation o.toOther (WithLp.toLp 2 ⁻¹' U) (fun t => φ (WithLp.toLp 2 t)) ↔
      Published2.LocalParametrisation.IsPositive o U φ := by
  let L := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hs : ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) I ∞ (fun t => φ (WithLp.toLp 2 t)) (WithLp.toLp 2 ⁻¹' U) ↔
      ContMDiffOn (𝓡 3) I ∞ φ U :=
    ⟨fun h => h.comp L.symm.contDiff.contMDiff.contMDiffOn fun x hx => hx,
      fun h => h.comp L.contDiff.contMDiff.contMDiffOn fun t ht => ht⟩
  have ho : IsOpen ((WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ⁻¹' U) ↔ IsOpen U :=
    L.toHomeomorph.isOpen_preimage
  have hd (hU : IsOpen U) (h : ContMDiffOn (𝓡 3) I ∞ φ U) {t : Fin 3 → ℝ}
      (ht : WithLp.toLp 2 t ∈ U) : MDifferentiableAt (𝓡 3) I φ (WithLp.toLp 2 t) :=
    (h.contMDiffAt (hU.mem_nhds ht)).mdifferentiableAt (by simp)
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨ho.1 h1, hs.1 h3, fun x hx y hy h => congrArg (WithLp.toLp 2)
      (h2 (x₁ := x.ofLp) (x₂ := y.ofLp) hx hy h), fun x hx => (preservesAt_iff (t := x.ofLp)
        (hd (ho.1 h1) (hs.1 h3) hx)).2 (h4 _ hx)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨ho.2 h1, fun t ht t' ht' h => congrArg WithLp.ofLp (h3 ht ht' h), hs.2 h2,
      fun t ht => (preservesAt_iff (hd h1 h2 ht)).1 (h4 _ ht)⟩

end Published2.Links.LocalParametrisation
