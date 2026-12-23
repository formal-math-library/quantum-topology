/-
The field along the core of a tube that points into the disc direction.
-/
import Canon.Lemmas.Knot.TubeParallelField

/-!
# The core field of a tube

A tube of a link gives along each component, for every vector of the disc, the smooth field of its
images.  It has period `2π`, and is nowhere tangent to the link if the vector is not zero.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n}

/-- The image of the vector `w` of the disc at the point of parameter `t` of the `i`-th core. -/
def coreField (T : Tube L) (w : ℂ) (i : Fin n) (t : ℝ) : TangentBundle (𝓡 3) M :=
  T.parallelField 0 w i t

omit [IsManifold (𝓡 3) ∞ M] in
/-- The core field lies over the link. -/
theorem proj_coreField (T : Tube L) (w : ℂ) (i : Fin n) (t : ℝ) : (T.coreField w i t).proj = L i t :=
  T.core i t

/-- The core field is smooth. -/
theorem contMDiff_coreField (T : Tube L) (w : ℂ) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3).tangent ∞ (T.coreField w i) :=
  T.contMDiff_parallelField 0 w i

omit [IsManifold (𝓡 3) ∞ M] in
/-- The core field has period `2π`. -/
theorem periodic_coreField (T : Tube L) (w : ℂ) (i : Fin n) :
    Function.Periodic (T.coreField w i) (2 * Real.pi) :=
  T.periodic_parallelField 0 w i

omit [IsManifold (𝓡 3) ∞ M] in
/-- The core field of a vector other than zero is nowhere tangent to the link. -/
theorem coreField_ne (T : Tube L) {w : ℂ} (hw : w ≠ 0) (i : Fin n) (t c : ℝ) :
    T.coreField w i t ≠ ⟨L i t, c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ)⟩ := fun h => by
  have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (t, (0 : ℂ)) :=
    ((T.contMDiff i).mdifferentiable (by simp)) _
  have e : L i = T i ∘ fun s : ℝ => (s, (0 : ℂ)) := funext fun s => (T.core i s).symm
  have hc : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (fun s : ℝ => (s, (0 : ℂ))) t
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℂ)) :=
    (hasMFDerivAt_id t).prodMk (hasMFDerivAt_const (0 : ℂ) t)
  have hL : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (t, (0 : ℂ)) ((1 : ℝ), (0 : ℂ)) := by
    rw [e, mfderiv_comp t hd hc.mdifferentiableAt, hc.mfderiv]
    rfl
  have h2 := (Bundle.TotalSpace.mk.injEq _ _ _ _).mp h
  have h3 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (t, (0 : ℂ)) ((0 : ℝ), w) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (t, (0 : ℂ)) (c • ((1 : ℝ), (0 : ℂ))) :=
    (eq_of_heq h2.2).trans ((congrArg (c • ·) hL).trans (map_smul _ _ _).symm)
  have h4 := congrArg Prod.snd (T.mfderiv_injective i _ h3)
  simp at h4
  exact hw h4

omit [IsManifold (𝓡 3) ∞ M] in
/-- Core fields of different vectors have no value in common. -/
theorem coreField_injective (T : Tube L) {w w' : ℂ} {i j : Fin n} {s t : ℝ}
    (h : T.coreField w i s = T.coreField w' j t) : w = w' := by
  have hp : L i s = L j t := ((T.proj_coreField w i s).symm.trans
    ((congrArg Bundle.TotalSpace.proj h).trans (T.proj_coreField w' j t)))
  obtain ⟨rfl, m, hm⟩ := L.injective hp
  have e : T.coreField w' i s = T.coreField w' i t := by
    rw [show s = t + (m : ℝ) * (2 * Real.pi) from by linarith]
    exact (T.periodic_coreField w' i).int_mul m t
  have h' := eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp (h.trans e.symm)).2
  exact (Prod.ext_iff.1 (T.mfderiv_injective i _ h')).2

end Knot.Tube

end
