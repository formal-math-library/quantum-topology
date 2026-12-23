/-
Transport of tubular neighbourhoods of links along embeddings; tubular neighbourhoods of links in
the 3-sphere; the fundamental group of a complement in Euclidean 3-space and in the 3-sphere.
-/
import Canon.Lemmas.Knot.StereographicParallel
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Knot.TubeFamily
import Canon.Lemmas.Knot.TubeShrink
import Canon.Lemmas.Knot.TubeTransfer

/-!
# Thinned tubes

A tube thinned radially is a tube with the same framing, and a tube in the 3-sphere that misses
the pole is the image of a tube in space.

## Main definitions

* `Knot.Tube.squeeze`: the thinned tube.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Function Metric

namespace Knot.Tube

variable {n : ℕ}

/-- Two tubes with the same parametrizations are equal. -/
@[ext] theorem ext {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {L : Link (𝓡 3) M n} {T T' : Tube L} (h : ∀ i p, T i p = T' i p) : T = T' := by
  cases T; cases T'
  congr
  funext i p
  exact h i p

section Squeeze

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Link (𝓡 3) M n}

/-- A tube thinned radially: `(t, w) ↦ T i (t, w / √(1 + s i ‖w‖²))`, which for `s i > 0` runs
over the open disc of radius `1 / √(s i)` only. -/
def squeeze (T : Tube L) (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) : Tube L where
  toFun i p := T i (p.1, radialShrink (s i) p.2)
  contMDiff' i := by
    have hg : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ fun q : ℝ × ℂ =>
        (q.1, radialShrink (s i) q.2) :=
      contMDiff_iff_contDiff.2 (contDiff_fst.prodMk (contDiff_radialShrink
        (g := fun _ : ℝ × ℂ => s i) contDiff_const contDiff_snd fun _ => hs i))
    have h := (T.contMDiff_self i).comp hg
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h
  periodic' i t w := T.periodic i t _
  mfderiv_injective' i p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    have hg : ContDiff ℝ ∞ fun q : ℝ × ℂ => (q.1, radialShrink (s i) q.2) :=
      contDiff_fst.prodMk (contDiff_radialShrink
        (g := fun _ : ℝ × ℂ => s i) contDiff_const contDiff_snd fun _ => hs i)
    intro v v' hv
    have hc : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ fun q : ℝ × ℂ => (q.1, radialShrink (s i) q.2)) p =
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (p.1, radialShrink (s i) p.2)).comp
          (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun q : ℝ × ℂ => (q.1, radialShrink (s i) q.2)) p) :=
      mfderiv_comp p ((T.contMDiff_self i).mdifferentiable (by simp) _)
        (hg.contMDiff.mdifferentiable (by simp) p)
    rw [mfderiv_eq_fderiv] at hc
    have h2 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ fun q : ℝ × ℂ => (q.1, radialShrink (s i) q.2)) p
        v = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
          (T i ∘ fun q : ℝ × ℂ => (q.1, radialShrink (s i) q.2)) p v' := hv
    rw [hc] at h2
    exact fderiv_prod_radialShrink_injective (hs i) p (T.mfderiv_self_injective i _ h2)
  injective' i j a b w w' h := by
    obtain ⟨rfl, hw, hk⟩ := T.injective h
    exact ⟨rfl, radialShrink_injective (hs i) hw, hk⟩
  core' i t := by
    show T i (t, radialShrink (s i) 0) = L i t
    rw [radialShrink_zero]
    exact T.core i t

/-- The maps of a squeezed tube. -/
@[simp] theorem squeeze_apply (T : Tube L) (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) (i : Fin n)
    (t : ℝ) (w : ℂ) : T.squeeze s hs i (t, w) = T i (t, radialShrink (s i) w) := rfl

/-- Thinning a tube does not change whether its parallel is null-homologous in the complement of
its component. -/
theorem isZeroFramed_squeeze_iff (T : Tube L) (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) :
    (T.squeeze s hs).IsZeroFramed ↔ T.IsZeroFramed := by
  refine forall_congr' fun i => ?_
  obtain ⟨F, hF, hFt⟩ := T.exists_isSmoothFamily_of_isCoreFamily i
    (isCoreFamily_radialShrink (hs i)) (c := fun t => (t, 1)) (contDiff_id.prodMk contDiff_const)
    0 (D := T.parallel i) (fun t => by simp [parallel, smoothTransition.zero])
  refine (T.parallelHomology_eq_one_iff_of_isSmoothFamily (T.squeeze s hs) i F hF
    (fun u t => ?_) (fun t => ?_) fun t => ?_).symm
  · rw [hFt]
    exact T.apply_isCoreFamily_notMem_range i (isCoreFamily_radialShrink (hs i)) u
      (p := (t, 1)) one_ne_zero
  · simp [hFt, smoothTransition.zero]
  · simp [hFt, smoothTransition.one]

/-- A tube copied to the same link with another description has the same framing. -/
theorem isZeroFramed_copy_iff (T : Tube L) (L' : Link (𝓡 3) M n) (h : ∀ i t, L' i t = L i t) :
    (T.copy L' h).IsZeroFramed ↔ T.IsZeroFramed := by
  obtain rfl : L' = L := Link.ext h
  exact Iff.rfl

end Squeeze

/-- **A tube of a link of the 3-sphere that misses the pole is the image of a tube in space.** -/
theorem exists_toSphere_eq {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Tube k.toSphere)
    (h : ∀ i p, T i p ≠ spherePole) : ∃ S : Tube k, S.toSphere = T := by
  have hback : ∀ i p, stereoInv (stereoProj (T i p : EuclideanSpace ℝ (Fin 4))) = T i p :=
    fun i p => stereoInv_stereoProj_of_ne_spherePole (h i p)
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞
      fun p => stereoProj (T i p : EuclideanSpace ℝ (Fin 4)) := fun i =>
    contMDiffOn_stereoProj_coe.comp_contMDiff (T.contMDiff_self i) fun p => h i p
  have hinj : ∀ i p, Injective
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p => stereoProj (T i p : EuclideanSpace ℝ (Fin 4))) p) := by
    intro i p v v' hv
    have hc := mfderiv_comp p ((contMDiff_stereoInv.mdifferentiable (by simp)) _)
      ((hsm i).mdifferentiable (by simp) p)
    rw [show stereoInv ∘ (fun p => stereoProj (T i p : EuclideanSpace ℝ (Fin 4))) = T i from
      funext (hback i)] at hc
    apply T.mfderiv_self_injective i p
    rw [hc]
    exact congrArg (mfderiv (𝓡 3) (𝓡 3) stereoInv _) hv
  refine ⟨{ toFun := fun i p => stereoProj (T i p : EuclideanSpace ℝ (Fin 4))
            contMDiff' := fun i => ?_
            periodic' := fun i t w => by simp only [T.periodic]
            mfderiv_injective' := fun i p => ?_
            injective' := fun i j a b w w' e => T.injective ?_
            core' := fun i t => ?_ }, ext hback⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hsm i
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hinj i p
  · rw [← hback i (a, w), e, hback]
  · rw [T.core, Link.toSphere_apply, stereoProj_stereoInv]

end Knot.Tube

end
