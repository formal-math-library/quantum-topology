/-
The framed spheres of a generic system of chains over the offset curves.
-/
import Canon.Lemmas.Knot.AlexanderOne.Chain.Counting
import Canon.Lemmas.FurtherProofs.UpsilonSplit.SliceDisc.Proofs.ChainSpheres

/-!
# The spheres of a system of chains

A generic system of chains without triple points, over the offset curves of compression data and at
low heights, gives framed immersed spheres of the exterior of all sufficiently thin rims: their
cores are the cores of the chains, with self-intersections transverse double points.

## Main results

* `Knot.AlexanderOne.CutData.OffsetData.exists_framedSpheres`
-/

open scoped Manifold ContDiff Topology
open Set Real Function Filter Metric TopManifold
open TopManifold.Compression (Coords)
open Knot.AlexanderOne.Rim (IsRim exterior)

noncomputable section

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace FurtherProofs.UpsilonSplit.Knot.AlexanderOne.CutData

open _root_.Knot _root_.Knot.AlexanderOne
open FurtherProofs.UpsilonSplit

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {D : CutData K}

namespace OffsetData

variable (C : D.OffsetData)

/-- **The spheres of a system.**  For all thin enough rims every chain of a generic system without
triple points is, with its fibres shrunk, a framed immersed sphere of the exterior. -/
theorem exists_framedSpheres {P : Chain.WalkSteps (Option (Fin D.genus ⊕ Fin D.genus))}
    (M : P.Movies C.curve (fun y t => D.normal (C.curve y t)) C.width) {hinj hoff}
    {m A T δ : ℝ} {hA : 0 < A} {hT : 0 ≤ T}
    (hg : (M.system hinj hoff m hA hT).IsGeneric)
    (h3 : (M.system hinj hoff m hA hT).HasNoTriple)
    (hAm : A < m) (hfloor : m + A < C.floor) (hlow : m + A / 2 < 3 / 4 * (1 - D.level))
    (htop : 1 - D.level + D.rimScale / 4 < m + A + T) (hle : m + A + T + δ ≤ 1)
    (hshift : ∀ z, M.shift z < δ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ (η : ℝ) (ρ : Fin D.genus → OpenPartialHomeomorph Coords
        (EuclideanSpace ℝ (Fin 4))), 0 < η → η ≤ η₀ →
      (Fin D.genus → η ≤ Surface.StandardSolid.bandWidth D.genus) →
      ∀ (hρ : ∀ k, IsRim (ρ k) D.ballCompl)
        (hd : Pairwise fun i j => Disjoint (ρ i).target (ρ j).target),
      (∀ k r t a u, 0 < r → ρ k (polarPoint r t, a, u) =
        (1 - D.level + D.rimScale * (r - 1)) •
          (stereoInv (D.band k (t, η * squash a) +
            (η * squash u) • D.normal (D.band k (t, η * squash a))) :
            EuclideanSpace ℝ (Fin 4))) →
      letI := Rim.exteriorCharts hρ hd D.isOpen_ballCompl
      haveI := Manifold.SubdomainChart.isManifold
        (Rim.exists_subdomainChart hρ hd D.isOpen_ballCompl)
      ∀ j, ∃ (g : Manifold.FramedImmersedSphere (exterior D.ballCompl ρ))
        (β : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        ContDiff ℝ ∞ β ∧ β 0 = 0 ∧ Injective β ∧
          ∀ u v, (g.toFun (u, v) : EuclideanSpace ℝ (Fin 4)) =
            ((M.system hinj hoff m hA hT).chain j).depthMap (u, β v) := by
  set S := M.system hinj hoff m hA hT with hS
  have hwidth : ∀ j (p : Fin (P.length j)),
      (P.sign j p : ℝ) * M.shift ⟨j, p⟩ ≠ 0 ∧
        |(P.sign j p : ℝ) * M.shift ⟨j, p⟩| ≤ C.width := fun j p => by
    have h0 := M.shift_pos ⟨j, p⟩
    have h1 := M.shift_lt ⟨j, p⟩
    rcases P.sign_eq j p with h | h <;> simp [h, abs_of_pos h0, h0.ne', h1.le]
  have hrim := fun j => C.exists_rim_width (S.chain j) (P.label j)
    (fun p => (P.sign j p : ℝ) * M.shift ⟨j, p⟩) (hwidth j) (fun p => M.curve_zero _)
    (fun p => M.field_zero _) hAm (show m + A / 2 < C.floor by linarith) hlow
    fun p => ⟨show 1 - D.level + D.rimScale / 4 < m + A + (T + M.shift ⟨j, p⟩) by
        linarith [M.shift_pos ⟨j, p⟩],
      show m + A + (T + M.shift ⟨j, p⟩) < 1 by linarith [hshift ⟨j, p⟩]⟩
  choose η' hη' hcore using hrim
  obtain ⟨η₀, hη₀, hall⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
    (eventually_all.2 fun j => Ioc_mem_nhdsGT (hη' j))).exists
  refine ⟨η₀, hη₀, fun η ρ hη hle' hw hρ hd hform j => ?_⟩
  refine exists_framedSphere hρ hd (S.chain j) hAm
    (hcore j η ρ hη (hle'.trans (hall j).2) hw hρ hd hform) (fun y => ?_) fun u u' hne he => ?_
  · rcases eq_empty_or_nonempty {u | (S.chain j).depthMap (u, 0) = y} with h | ⟨u₀, hu₀⟩
    · simp [h]
    refine le_trans (encard_le_encard fun u hu => ?_)
      (h3.encard_core_le_two j ((S.chain j).point (u₀, 0)))
    exact Chain.eq_of_depthPoint_eq ((S.chain j).point_zero_snd_pos hAm u)
      ((S.chain j).point_zero_snd_pos hAm u₀) (hu.trans hu₀.symm)
  · obtain ⟨hsol, hsig⟩ := S.core_pairs hg (fun _ => hAm) j j
    obtain ⟨z, hz, hzq⟩ := (hsol (u, u')).1 ⟨.inr hne, he⟩
    have h := hsig z hz
    rw [hzq] at h
    rw [h]
    refine mul_ne_zero Chain.depthSign_ne_zero
      (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero ?_ ?_) ?_))
    · unfold Chain.ChainSystem.branchSign; split_ifs <;> simp
    · unfold Chain.ChainSystem.branchSign; split_ifs <;> simp
    · unfold Chain.crossingSign; split_ifs <;> simp

end OffsetData

end FurtherProofs.UpsilonSplit.Knot.AlexanderOne.CutData
