/-
Every framed link over a plane region has a diagram in the region.
-/
import Canon.Lemmas.Homfly.DiagramSkein.RegionReidemeister
import Canon.Lemmas.Skein.Kauffman.Tilt

/-!
# Links over a plane region have diagrams in the region

A small shear moves a link over a plane region to one with a regular vertical projection.

## Main results

* `Homfly.exists_hasDiagram`: every framed link over `F` has a diagram.
-/

open Diagram Set
open Knot.RegularProjection (shear shear_apply shear_injective deriv_shear_comp)
open scoped ContDiff Manifold

noncomputable section

namespace Homfly

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F : Set ℂ}

/-- The curves of a framed link over `F` lie over the interior of `F`. -/
theorem IsSurfaceTangle.link_mem {L : FramedCurves} (hL : IsSurfaceTangle F ∅ ∅ L) (i : Fin L.2.1)
    (t : ℝ) : hL.link i t ∈ thickening F :=
  hL.2.2.2.2.2.2.1 i _

/-- **Every framed link over `F` has a diagram in `F`.** -/
theorem exists_hasDiagram (L : ClosedLink F) : ∃ D : PlaneDiagram L.1.2.1, HasDiagram L D := by
  set K := L.2.link with hKdef
  have hKs : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => K i p.2 := fun i => (K.contDiff i).comp contDiff_snd
  obtain ⟨ε, hε, hnear⟩ := exists_pos_forall_mem_of_dist_le (isOpen_planeInterior F)
    (F := fun _ => K) hKs fun _ _ i t => L.2.link_mem i t
  -- a bound for the heights
  obtain ⟨M, hM, hMb⟩ : ∃ M > 0, ∀ i t, |K i t 2| ≤ M := by
    have h1 : ∀ i, ∃ M, ∀ t, |K i t 2| ≤ M := fun i => by
      have hc : Continuous fun t => |K i t 2| :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (K.contDiff i).continuous).abs
      obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (f := fun t => |K i t 2|)
        (K := Icc 0 (2 * Real.pi)) hc.continuousOn
      refine ⟨M, fun t => ?_⟩
      obtain ⟨t', ht', e⟩ := (K.periodic i).exists_mem_Ico₀ Real.two_pi_pos t
      rw [e]
      exact hM ⟨t', ⟨ht'.1, ht'.2.le⟩, rfl⟩
    choose M hM using h1
    exact ⟨1 + ∑ i, |M i|, by positivity, fun i t => (hM i t).trans ((le_abs_self _).trans
      ((Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)).trans (by linarith)))⟩
  obtain ⟨w, hw2, hw0, hw1, himm, htr, htri⟩ :=
    Skein.KauffmanSphere.exists_shear_regular K (show 0 < ε / (2 * M) by positivity)
  have hcurve : ∀ (u : ℝ) i, ContDiff ℝ ∞ fun t => shear w u (K i t) := fun u i =>
    (shear w u).contDiff.comp (K.contDiff i)
  have hd : ∀ (u : ℝ) i t, deriv (fun x => shear w u (K i x)) t = shear w u (deriv (K i) t) :=
    fun u i t => deriv_shear_comp w u ((K.contDiff i).differentiable (by simp) t)
  let G : ℝ → Knot.Link (𝓡 3) R3 L.1.2.1 := fun u => Knot.Link.ofContDiff
    (fun i t => shear w (Real.smoothTransition u) (K i t)) (hcurve _)
    (fun i t => congrArg (shear w _) (K.periodic i t))
    (fun i t h => K.deriv_ne_zero i t (shear_injective hw2 _ ((hd _ i t).symm.trans
      (h.trans (map_zero _).symm))))
    fun i j s t h => K.injective (shear_injective hw2 _ h)
  have hG1 : ∀ i t, G 1 i t = shear w 1 (K i t) := fun i t => by
    show shear w (Real.smoothTransition 1) (K i t) = _
    rw [Real.smoothTransition.one]
  have hG1d : ∀ i t, deriv (G 1 i) t = shear w 1 (deriv (K i) t) := fun i t => by
    rw [show (G 1 i : ℝ → R3) = fun t => shear w 1 (K i t) from funext (hG1 i), hd]
  refine ⟨PlaneDiagram.ofLink (G 1) (fun i t => ?_) (fun i j s t h hne => ?_)
    fun i j k s t u h h' => ?_, G, fun i => ?_, fun u i t => ?_, Knot.Link.ext fun i t => ?_,
    PlaneDiagram.isProjectionOf_ofLink (G 1) _ _ _⟩
  · rw [hG1d]
    exact himm i t
  · rw [hG1, hG1] at h
    rw [hG1d, hG1d]
    exact htr i j s t h hne
  · rw [hG1, hG1] at h h'
    exact htri i j k s t u h h'
  · have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => K i p.2 2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (hKs i)
    have h3 : (fun p : ℝ × ℝ => G p.1 i p.2) =
        fun p => K i p.2 - Real.smoothTransition p.1 • (K i p.2 2 • w) := funext fun p =>
      shear_apply w _ _
    rw [h3]
    exact (hKs i).sub ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
      (h2.smul contDiff_const))
  · show vertProj (G u i t) ∈ planeInterior F
    refine hnear 0 (left_mem_Icc.2 zero_le_one) i t _ ?_
    show dist (vertProj (shear w (Real.smoothTransition u) (K i t))) (vertProj (K i t)) ≤ ε
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    have hk : ∀ k : Fin 3, |w k| < ε / (2 * M) →
        |Real.smoothTransition u * (K i t 2 * w k)| ≤ ε / 2 := fun k hk => by
      rw [abs_mul, abs_mul, abs_of_nonneg h0]
      have h2 : |K i t 2| * |w k| ≤ M * (ε / (2 * M)) :=
        mul_le_mul (hMb i t) hk.le (abs_nonneg _) hM.le
      have h3 : M * (ε / (2 * M)) = ε / 2 := by field_simp
      nlinarith [mul_nonneg (abs_nonneg (K i t 2)) (abs_nonneg (w k))]
    have e : vertProj (shear w (Real.smoothTransition u) (K i t)) - vertProj (K i t) =
        !₂[-(Real.smoothTransition u * (K i t 2 * w 0)),
          -(Real.smoothTransition u * (K i t 2 * w 1))] := by
      rw [shear_apply]
      ext k
      fin_cases k <;> simp [vertProj]
    rw [dist_eq_norm, e, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_iff.2 ⟨hε.le, ?_⟩
    have h4 := hk 0 hw0
    have h5 := hk 1 hw1
    have h6 := sq_abs (Real.smoothTransition u * (K i t 2 * w 0))
    have h7 := sq_abs (Real.smoothTransition u * (K i t 2 * w 1))
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
    nlinarith [abs_nonneg (Real.smoothTransition u * (K i t 2 * w 0)),
      abs_nonneg (Real.smoothTransition u * (K i t 2 * w 1))]
  · show shear w (Real.smoothTransition 0) (K i t) = _
    rw [Real.smoothTransition.zero, shear_apply, zero_smul, sub_zero]

end Homfly
