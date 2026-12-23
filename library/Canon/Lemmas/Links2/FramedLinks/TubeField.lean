/-
The normal field towards the parallels of solid tori around a link.
-/
import Canon.Published2.FramedLinks.NormalFraming
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The normal field of solid tori around a link

Solid tori around the components of a link frame the link: the field of the velocities towards the
parallels is nowhere tangent.

## Main result

* `Published2.FramedLinks.isNormalFraming_of_solidTori`.
-/

namespace Published2.FramedLinks

open scoped Manifold ContDiff

/-- The field with the constant vector `(0, 1)` along the core of `ℝ × ℂ`. -/
def coreField (t : ℝ) : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) := ⟨(t, 0), (0, 1)⟩

/-- The constant field along the core is smooth. -/
theorem contMDiff_coreField : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℂ).tangent ∞ coreField := fun t => by
  rw [Bundle.contMDiffAt_totalSpace]
  simp only [coreField, TangentSpace, trivializationAt_model_space_apply]
  exact ⟨(contDiff_id.prodMk contDiff_const).contMDiff t, contMDiffAt_const⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {L : Knot.Link I M n}

/-- **The velocities towards the parallels of solid tori around a link frame the link.** -/
theorem isNormalFraming_of_solidTori {κ : Fin n → ℝ × ℂ → M}
    (hκ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) I ∞ (κ i))
    (hper : ∀ i t w, κ i (t + 2 * Real.pi, w) = κ i (t, w))
    (hinj : ∀ i t, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) I (κ i) (t, 0)))
    (hL : ∀ i t, κ i (t, 0) = L i t) :
    IsNormalFraming L fun i t => tangentMap 𝓘(ℝ, ℝ × ℂ) I (κ i) (coreField t) := by
  intro i
  have hd : MDifferentiable 𝓘(ℝ, ℝ × ℂ) I (κ i) := (hκ i).mdifferentiable (by simp)
  refine ⟨fun t => ?_, ((hκ i).contMDiff_tangentMap (m := ∞) (by simp)).comp contMDiff_coreField,
    hL i, fun t => ?_⟩
  · have h := tangentMap_comp (I := 𝓘(ℝ, ℝ × ℂ)) (I' := 𝓘(ℝ, ℝ × ℂ)) (I'' := I) (g := κ i)
      (f := fun x : ℝ × ℂ => (x.1 + 2 * Real.pi, x.2)) hd
      ((differentiable_fst.add_const _).prodMk differentiable_snd).mdifferentiable
    rw [show (κ i ∘ fun x : ℝ × ℂ => (x.1 + 2 * Real.pi, x.2)) = κ i from
      funext fun x => hper i x.1 x.2] at h
    have h1 : HasFDerivAt (fun x : ℝ × ℂ => (x.1 + 2 * Real.pi, x.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, 0) :=
      (hasFDerivAt_fst.add_const _).prodMk hasFDerivAt_snd
    have h2 : tangentMap 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun x : ℝ × ℂ => (x.1 + 2 * Real.pi, x.2))
        (coreField t) = coreField (t + 2 * Real.pi) := by
      rw [coreField, tangentMap, mfderiv_eq_fderiv, h1.fderiv]
      rfl
    show tangentMap _ _ (κ i) (coreField (t + 2 * Real.pi)) = _
    rw [← h2]
    exact (congrFun h _).symm
  · have hg : HasFDerivAt (fun s : ℝ => (s, (0 : ℂ)))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℂ)) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const (0 : ℂ) t)
    have hL' : L i = κ i ∘ fun s : ℝ => (s, (0 : ℂ)) := funext fun s => (hL i s).symm
    let D : ℝ × ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℂ) I (κ i) (t, 0)
    have h1 : (mfderiv 𝓘(ℝ) I (L i) t (1 : ℝ) : E) = D (1, 0) := by
      rw [hL', mfderiv_comp t (hd _) hg.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hg.fderiv]
      rfl
    have key : LinearIndependent ℝ ![(mfderiv 𝓘(ℝ) I (L i) t (1 : ℝ) : E), D (0, 1)] := by
      refine LinearIndependent.pair_iff.2 fun a b hab => ?_
      have h2 : D (a, b) = D 0 := by
        have h3 : ((a, (b : ℂ)) : ℝ × ℂ) = a • (1, 0) + b • (0, 1) := by simp
        rw [h3, map_add, map_smul, map_smul, map_zero]
        exact (congrArg (fun u : E => a • u + b • D (0, 1)) h1).symm.trans hab
      have h3 := hinj i t h2
      exact ⟨congrArg Prod.fst h3, by simpa using congrArg Prod.snd h3⟩
    exact key

end Published2.FramedLinks
