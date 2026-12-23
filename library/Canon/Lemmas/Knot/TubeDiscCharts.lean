/-
The disc coordinate of a tube in charts.
-/
import Canon.Lemmas.Knot.CoreGeneralPosition.Core
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.AdaptedChart

/-!
# The disc coordinate of a tube in charts

## Main results

* `Knot.Tube.exists_disc`: the disc coordinate is a function on the manifold, smooth on the tube.
* `Knot.Tube.exists_disc_charts`: its imaginary and its real part are the first two coordinates of
  charts.
-/

open Set
open scoped Manifold ContDiff

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- **The disc coordinate of a tube** is a function on the manifold that is smooth on the tube. -/
theorem exists_disc (T : Tube L) : ∃ g : M → ℂ, ∀ i p, g (T i p) = p.2 ∧
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ g (T i p) := by
  have := L.isManifold
  have h1 (x : M) : ∃ w : ℂ, ∀ i p, T i p = x → p.2 = w := by
    by_cases hx : ∃ i p, T i p = x
    · obtain ⟨i, p, rfl⟩ := hx
      exact ⟨p.2, fun j q hq => (T.injective hq).2.1⟩
    · exact ⟨0, fun i p hp => (hx ⟨i, p, hp⟩).elim⟩
  choose g hg using h1
  have hgT (i p) : g (T i p) = p.2 := (hg _ i p rfl).symm
  have hgs (i p) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ g (T i p) := by
    have h1 := T.isLocalDiffeomorphAt_self i p
    refine (contDiff_snd.contMDiff.contMDiffAt.comp _
      h1.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [h1.localInverse.open_source.mem_nhds h1.localInverse_mem_source] with y hy
    rw [← h1.localInverse_right_inv hy, hgT, h1.localInverse_right_inv hy]
    rfl
  exact ⟨g, fun i p => ⟨hgT i p, hgs i p⟩⟩

/-- **The disc coordinate of a tube in charts**: near each point of the tube its imaginary and real
parts are the first two coordinates of a chart. -/
theorem exists_disc_charts (T : Tube L) : ∃ g : M → ℂ, (∀ i p, g (T i p) = p.2) ∧
    ∀ i p, ∀ U : Set M, IsOpen U → T i p ∈ U → ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M,
      T i p ∈ φ.source ∧ φ.source ⊆ U ∧ ∀ x ∈ φ.source, φ x 0 = (g x).im ∧ φ x 1 = (g x).re := by
  have := L.isManifold
  obtain ⟨g, hg⟩ := T.exists_disc
  have hgT i p := (hg i p).1
  have hgs i p := (hg i p).2
  refine ⟨g, hgT, fun i p U hU hp => ?_⟩
  have hd (l : ℂ →L[ℝ] ℝ) (v : ℂ) : mfderiv (𝓡 3) 𝓘(ℝ) (fun x => l (g x)) (T i p)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p (0, v)) = l v := by
    have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun x => l (g x)) (T i p) :=
      (l.contDiff.contMDiff.contMDiffAt.comp _ (hgs i p)).mdifferentiableAt (by simp)
    have h3 := mfderiv_comp p h2 ((T.contMDiff_self i).mdifferentiable (by simp) p)
    have h4 : (fun x => l (g x)) ∘ T i = l.comp (.snd ℝ ℝ ℂ) := funext fun q => by simp [hgT]
    rw [h4, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h3
    exact (DFunLike.congr_fun h3 ((0 : ℝ), v)).symm
  have hs (l : ℂ →L[ℝ] ℝ) : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ (fun x => l (g x)) (U ∩ range (T i)) := by
    rintro _ ⟨-, q, rfl⟩
    exact (l.contDiff.contMDiff.contMDiffAt.comp _ (hgs i q)).contMDiffWithinAt
  obtain ⟨φ, hφ, hpφ, hφU, hφx⟩ := Manifold.exists_mem_maximalAtlas_of_mfderiv
    (hU.inter (T.isOpenMap i).isOpen_range) ⟨hp, mem_range_self p⟩ (hs Complex.imCLM)
    (hs Complex.reCLM) (v := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p (0, Complex.I))
    (w := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p (0, 1))
    (fun h => one_ne_zero (α := ℝ) ((hd Complex.imCLM Complex.I).symm.trans h))
    (hd Complex.imCLM 1) (fun h => one_ne_zero (α := ℝ) ((hd Complex.reCLM 1).symm.trans h))
  exact ⟨φ, hφ, hpφ, hφU.trans inter_subset_left, hφx⟩

end Knot.Tube
