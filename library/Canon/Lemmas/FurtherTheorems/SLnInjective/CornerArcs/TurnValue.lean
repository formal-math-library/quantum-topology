/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.CornerGeneration.Push
import Canon.Lemmas.FurtherTheorems.SLnInjective.CornerArcs.CornerChart
import Canon.Lemmas.FurtherTheorems.SLnInjective.CornerArcs.SlitChart
import Canon.Lemmas.FurtherTheorems.SLnInjective.CornerArcs.TurnedArc

/-!
# Arcs at a boundary puncture with both ends on one boundary ray

## Main results

* `FurtherTheorems.SLnInjective.mk_riseWeb_of_turn`: such an arc is trivial, and its value is that of
  an arc of the half-plane.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein SLnTriangle RiseArcs WebPicture

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {n : ℕ}
  {ψ : EuclideanHalfSpace 2 → S}

/-- **An arc at a boundary puncture with both ends on one boundary ray** is trivial. -/
theorem mk_riseWeb_of_turn (hψ : IsOrientedCorner o ψ) {R : Type*} [CommRing R] {v : Rˣ} {ε q : ℝ}
    (hε : ε ≠ 0) {c : ℝ → EuclideanHalfSpace 2} (hc : IsArcs (𝓡∂ 2) fun _ : Fin 1 => c)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (c t).1 0 = 0 → 0 < ε * ((c t).1 1 - q))
    (hlt : (c 0).1 1 < (c 1).1 1) {d : ℝ → S} {η : ℝ → ℝ} (hd : IsArcs (𝓡∂ 2) fun _ : Fin 1 => d)
    (hcd : ∀ t ∈ Icc (0 : ℝ) 1, ψ (toCorner q (c t)) = d t)
    (hs : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => d) (fun _ => η) fun _ _ => False) (hη : η 1 < η 0)
    (s : Fin 1 → Bool → Fin n) :
    StatedSLnSkein.mk o R v (riseWeb hd hs s) =
      (if s 0 true = (s 0 false).rev then (((SLnSkein.wallConst v (s 0 false))⁻¹ : Rˣ) : R)
        else 0) • 1 := by
  obtain ⟨b, hb, hbc⟩ := exists_isArcs_slit hε hc h
  have hne : ∀ y, (slit ε q y).1 0 = 0 → (slit ε q y).1 1 ≠ q := fun y h0 h1 => by
    rw [slit_val_zero] at h0
    rw [slit_val_one, h0] at h1
    have := Real.exp_pos (ε * y.1 1)
    refine mul_ne_zero hε this.ne' ?_
    linarith
  have hΨ := contMDiff_comp_toCorner hψ hne (contMDiff_slit (ε := ε) (a := q))
  have ho := preserves_comp_toCorner hψ hne contMDiff_slit (preserves_slit hε)
  have hP := isPushMap_prodMap_halfPlane hΨ (injective_comp_toCorner hψ hne (injective_slit hε)) ho
    (mem_boundary_comp_toCorner_iff hψ hne)
  obtain ⟨A, hA⟩ := FurtherTheory.CornerGeneration.exists_algHom_pushWeb (n := n) (R := R) (v := v)
    hP hΨ ho
  have hsb : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => b) (fun _ => η) fun _ _ => False :=
    isSeparated_single (hs.contDiffOn 0) fun _ => hη.ne'
  have hzero : ∀ x : Bool, (b (endTime x)).1 0 = 0 := fun x => by
    rw [← mem_boundary_halfPlane, hb.mem_boundary_iff 0 _ (endTime_mem_Icc x)]
    cases x <;> simp [endTime]
  have hlt' : (b 0).1 1 < (b 1).1 1 := by
    rw [← hbc 0 (by simp), ← hbc 1 (by simp), slit_val_one, slit_val_one,
      show (b 0).1 0 = 0 from hzero false, show (b 1).1 0 = 0 from hzero true] at hlt
    exact (strictMono_slit hε 0).lt_iff_lt.1 hlt
  rw [← RiseArcs.pushWeb_riseWeb hΨ hP hb hsb hd hs (fun _ t ht => by rw [hbc t ht, hcd t ht]) s,
    ← hA, mk_riseWeb_turned hb hsb hlt' hη s, map_smul, map_one]

end FurtherTheorems.SLnInjective
