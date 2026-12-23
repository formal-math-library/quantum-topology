/-
Disjoint tubes inside the tubes of a family.
-/
import Canon.Lemmas.Homfly.EmbeddingPath
import Canon.Lemmas.Homfly.Satellite.CoreLink
import Canon.Lemmas.Homfly.Satellite.TubeExistence
import Canon.Lemmas.Knot.Framed
import Canon.Homfly.SkeinPushMap

/-!
# Tubes inside tubes

A pattern whose parts lie in disjoint tubes inside the thickened annulus gives the same satellite
as these parts in the images of the tubes.

## Main results

* `Homfly.IsEmbeddingFamily.comp_inner`: tubes inside tubes are disjoint embeddings.
* `Homfly.IsEmbeddingFamily.mk_push_comp_inner`: the satellites agree.
* `Homfly.exists_framedLink_of_isEmbeddingFamily`: the cores of disjoint tubes as a framed link.
-/

noncomputable section

namespace Homfly

open Set Function Annulus
open Braid.ClosedBraid (cyl cyl_eq_cyl contDiff_cyl)
open scoped ContDiff Manifold

variable {k k' : ℕ} {F : Set ℂ} {E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {G : Fin k' → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {c : Fin k' → Fin k}

namespace IsEmbeddingFamily

/-- **Tubes inside tubes** are disjoint embeddings. -/
theorem comp_inner (hE : IsEmbeddingFamily (fun _ => region) F E)
    (hG : ∀ j, IsEmbeddingFamily (fun _ => region) region fun _ : Fin 1 => G j)
    (hd : ∀ j j', c j = c j' → j ≠ j' → ∀ p ∈ thickening region, ∀ q ∈ thickening region,
      G j p ≠ G j' q) : IsEmbeddingFamily (fun _ => region) F fun j => E (c j) ∘ G j := by
  refine ⟨fun j p hp => ?_, fun j p hp => ?_, fun i j p hp q hq e => ?_, fun j p hp => ?_⟩
  · exact ((hE.contDiffAt (c j) ((hG j).mapsTo 0 hp)).comp p
      ((hG j).contDiffAt 0 hp)).contDiffWithinAt
  · exact (hE.preservesAt (c j) _ ((hG j).mapsTo 0 hp)).comp (f := G j) ((hG j).preservesAt 0 p hp)
      (hE.differentiableAt (c j) ((hG j).mapsTo 0 hp)).mdifferentiableAt
      ((hG j).differentiableAt 0 hp).mdifferentiableAt
  · obtain ⟨h1, h2⟩ := hE.eq_imp _ _ _ ((hG i).mapsTo 0 hp) _ ((hG j).mapsTo 0 hq) e
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, ((hG i).eq_imp 0 0 p hp q hq h2).2⟩
    · exact absurd h2 (hd i j h1 hij p hp q hq)
  · exact hE.mapsTo (c j) ((hG j).mapsTo 0 hp)

/-- **Patterns of several parts**: if the parts of the patterns `D` are the images of the links `D'`
under the inner tubes, the two satellites are isotopic. -/
theorem mk_push_comp_inner (hE : IsEmbeddingFamily (fun _ => region) F E)
    (hG : ∀ j, IsEmbeddingFamily (fun _ => region) region fun _ : Fin 1 => G j)
    (hEG : IsEmbeddingFamily (fun _ => region) F fun j => E (c j) ∘ G j)
    {D : Fin k → ClosedLink region} {D' : Fin k' → ClosedLink region}
    (hD : ∀ i, (D i).1.points = ⋃ (j) (_ : c j = i), pushPoints (G j) '' (D' j).1.points) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) (hE.push D) =
      Quot.mk _ (hEG.push D') := by
  refine IsSurfaceTangle.mk_eq_of_points_eq _ _ ((hE.points_pushUnion fun i => (D i).2).trans
    (Eq.trans ?_ (hEG.points_pushUnion fun j => (D' j).2).symm))
  have h : ∀ j, pushPoints (E (c j) ∘ G j) '' (D' j).1.points =
      pushPoints (E (c j)) '' (pushPoints (G j) '' (D' j).1.points) := fun j => by
    rw [image_image]
    refine image_congr fun q hq => ?_
    have hq' := fst_mem_thickening (D' j).2 hq
    exact pushPoints_comp (hE.differentiableAt _ ((hG j).mapsTo 0 hq'))
      ((hG j).differentiableAt 0 hq')
  simp only [h, hD, image_iUnion]
  ext q
  simp only [mem_iUnion]
  constructor
  · rintro ⟨_, j, rfl, hq⟩
    exact ⟨j, hq⟩
  · rintro ⟨j, hq⟩
    exact ⟨_, j, rfl, hq⟩

end IsEmbeddingFamily

/-- **The cores of disjoint tubes** form a framed link, which the tubes follow. -/
theorem exists_framedLink_of_isEmbeddingFamily
    (hE : IsEmbeddingFamily (fun _ => region) univ E) :
    ∃ L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k, IsTubularFamily L E ∧
      ∀ i t, L.framing i t = fderiv ℝ (E i) (cyl (3 / 2, 0) t) vertical := by
  have hcyl : ContDiff ℝ ∞ fun t => cyl (3 / 2, 0) t := contDiff_cyl contDiff_const contDiff_id
  have hper : Periodic (fun t => cyl ((3 / 2 : ℝ), (0 : ℝ)) t) (2 * Real.pi) := fun t => by
    simpa using Braid.ClosedBraid.cyl_add_int_mul_two_pi ((3 / 2 : ℝ), (0 : ℝ)) t 1
  have hcd : ∀ t, deriv (fun t => cyl ((3 / 2 : ℝ), (0 : ℝ)) t) t = coreVelocity t := fun t => by
    simpa using (hasDerivAt_core 1 t).deriv
  have hd : ∀ i t, deriv (fun s => E i (cyl (3 / 2, 0) s)) t =
      fderiv ℝ (E i) (cyl (3 / 2, 0) t) (coreVelocity t) := fun i t => by
    rw [← hcd]
    exact hE.deriv_comp i (hcyl.differentiable (by simp) t) (mem_thickening_core t)
  refine ⟨.ofContDiff (fun i t => E i (cyl (3 / 2, 0) t))
    (fun i t => fderiv ℝ (E i) (cyl (3 / 2, 0) t) vertical)
    (fun i => hE.contDiff_comp i hcyl mem_thickening_core) (fun i => hper.comp (E i))
    (fun i t e => ?_) (fun i j s t e => ?_)
    (fun i => hE.contDiff_fderiv_comp i hcyl contDiff_const mem_thickening_core)
    (fun i => hper.comp fun p => fderiv ℝ (E i) p vertical) fun i t r e => ?_,
    ⟨hE, fun i t => ⟨rfl, 1, 0, one_pos, by simp⟩⟩, fun _ _ => rfl⟩
  · rw [hd, ← map_zero (fderiv ℝ (E i) (cyl (3 / 2, 0) t))] at e
    exact coreVelocity_ne_zero t (hE.fderiv_injective i (mem_thickening_core t) e)
  · obtain ⟨h, e'⟩ := hE.eq_imp i j _ (mem_thickening_core s) _ (mem_thickening_core t) e
    exact ⟨h, (cyl_eq_cyl (by norm_num) (by norm_num) e').2⟩
  · rw [hd, ← map_smul] at e
    have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2)
      (hE.fderiv_injective i (mem_thickening_core t) e)
    simp [coreVelocity, vertical] at e2

end Homfly
